#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Deterministic 3-gate validator for `PaperLib` `annotations/` (`literature-links` v1.0.2).

Gates:
  1. SCHEMA: Official `literature_links.discovery.collect` validation.
  2. LEAN_DECL: Every `lean` object resolves to an existing module (disk or `HEAD` blob in
     sparse checkouts), valid line bounds, and a real declaration FQN when `declaration` is set.
  3. AUTHORITY: External `subject` ends include `citation.title`, checksum-valid ISBNs, and a
     verified `openalex`, `mathlib_bib` (checked against Mathlib `references.bib`), or
     `zbmath`/`mr` identifier (monographs without OpenAlex/Mathlib need valid ISBN or both
     `zbmath` and `mr`). Internal provenance ends verify their target `.tex` exists.
"""

from __future__ import annotations

import argparse
from collections.abc import Sequence
import dataclasses
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any
import unicodedata
from urllib import parse as urllib_parse

SCRIPT_DIR = Path(__file__).resolve().parent
THIRD_PARTY_DIR = SCRIPT_DIR / "third_party"
for _p in (SCRIPT_DIR, THIRD_PARTY_DIR):
  if str(_p) not in sys.path:
    sys.path.insert(0, str(_p))

from literature_links import discovery  # noqa: E402
import search_paper_lib  # noqa: E402

PROVENANCE_ROLES = frozenset({"used_to_build", "imported_by"})
OPENALEX_ID_RE = re.compile(r"^W[1-9]\d{3,14}$")
ZBMATH_RE = re.compile(r"^(?:\d{4}\.\d{5}|\d{7,8})$")
MR_RE = re.compile(r"^(?:MR)?\d{4,10}$")
DOI_RE = re.compile(r"^10\.\d{4,9}/[^\s\"'`]+$")
_DOI_URI_RE = re.compile(r"^https?://(?:dx\.)?doi\.org/(.+)$", re.IGNORECASE)
_BIB_FIELD_HEAD_RE = re.compile(r"\s*,?\s*([A-Za-z0-9_-]+)\s*=\s*")
_TEX_ACCENT_RE = re.compile(
    r"\\(?:[`'^\"~=.]\s*\{?\s*|[uvHtcdbk](?:\s*\{\s*|\s+))\\?([A-Za-z])\}?"
)
_FOLD_TRANS = str.maketrans({"ß": "ss", "ø": "o", "Ø": "O", "ł": "l", "Ł": "L"})


@dataclasses.dataclass(frozen=True)
class GateError:
  gate: str
  location: str
  message: str

  def __str__(self) -> str:
    return f"[{self.gate}] {self.location}: {self.message}"


def detex(s: str) -> str:
  """Strips common LaTeX accents, macros, braces, and math delimiters."""
  s = _TEX_ACCENT_RE.sub(r"\1", re.sub(r"\\([&%$#_])", r"\1", s))
  s = re.sub(r"\\[A-Za-z]+\s*", " ", re.sub(r"\\ss\b", "ss", s))
  return re.sub(r"\s+", " ", s.translate(str.maketrans("", "", "{}$"))).strip()


def _scan_braced(text: str, pos: int) -> int:
  depth, n = 1, len(text)
  while pos < n and depth:
    depth += (text[pos] == "{") - (text[pos] == "}")
    pos += 1
  return pos


def parse_mathlib_bib(bib_path: Path) -> dict[str, dict[str, Any]]:
  """Parses Mathlib `references.bib` into `{bibkey: {"title": str, "year": int | None}}`."""
  if not bib_path.is_file():
    return {}
  text = bib_path.read_text(encoding="utf-8", errors="replace")
  entries: dict[str, dict[str, Any]] = {}
  for m in re.finditer(r"@[A-Za-z]+\s*\{\s*([^,\s]+)\s*,", text):
    end = _scan_braced(text, m.end())
    body, j = text[m.end() : end - 1], 0
    fields: dict[str, str] = {}
    while fm := _BIB_FIELD_HEAD_RE.match(body, j):
      fk, j = fm.group(1).lower(), fm.end()
      if j < len(body) and body[j] == "{":
        k = _scan_braced(body, j + 1)
        raw_val, j = body[j + 1 : k - 1], k
      elif j < len(body) and body[j] == '"':
        q = body.find('"', j + 1)
        end_q = len(body) if q < 0 else q
        raw_val, j = body[j + 1 : end_q], end_q + 1
      else:
        c = body.find(",", j)
        comma = len(body) if c < 0 else c
        raw_val, j = body[j:comma].strip(), comma
      fields[fk] = detex(raw_val)
    if "title" in fields:
      ym = re.search(r"\b(1[5-9]\d\d|20\d\d)\b", fields.get("year", ""))
      entries[m.group(1).strip()] = {"title": fields["title"], "year": int(ym.group(1)) if ym else None}
  return entries


def _fold_title(s: str) -> str:
  s = (detex(s) if ("\\" in s or "{" in s) else s).translate(_FOLD_TRANS)
  return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))


def _titles_compatible(claimed: str, canonical: str) -> bool:
  tokens = lambda s: {w for w in re.sub(r"[^a-z0-9]+", " ", _fold_title(s).lower()).split() if len(w) >= 3}
  t_claim, t_canon = tokens(claimed), tokens(canonical)
  if not t_claim and not t_canon:
    a, b = re.sub(r"\s+", "", _fold_title(claimed)), re.sub(r"\s+", "", _fold_title(canonical))
    return bool(a) and a == b
  if not t_claim or not t_canon:
    return False
  return len(t_claim & t_canon) / min(len(t_claim), len(t_canon)) >= 0.6


def _extract_csl_years(citation: dict[str, Any]) -> list[int]:
  years: list[int] = []
  for field in ("issued", "original-date"):
    val = citation.get(field)
    dp = val.get("date-parts") if isinstance(val, dict) else None
    if (
        isinstance(dp, list) and dp and isinstance(dp[0], list) and dp[0]
        and isinstance(dp[0][0], int) and dp[0][0] not in years
    ):
      years.append(dp[0][0])
  return years


def isbn_valid(raw: str) -> bool:
  """Validates ISBN-10 (mod 11, trailing `X` = 10) or ISBN-13 (mod 10, weights 1/3)."""
  d = re.sub(r"[^0-9Xx]", "", raw or "").upper()
  if len(d) == 10 and re.fullmatch(r"\d{9}[\dX]", d):
    return sum((10 - i) * (10 if c == "X" else int(c)) for i, c in enumerate(d)) % 11 == 0
  if len(d) == 13 and d.isdigit() and d.startswith(("978", "979")):
    return sum(int(c) * (1 if i % 2 == 0 else 3) for i, c in enumerate(d)) % 10 == 0
  return False


def _subject_isbns(s_end: dict[str, Any]) -> list[str]:
  out = [
      p
      for raw in ((s_end.get("citation") or {}).get("ISBN"), (s_end.get("identifiers") or {}).get("isbn"))
      if isinstance(raw, str) and raw.strip()
      for p in re.split(r"[;,]\s*|\s+(?=97[89])", raw.strip())
      if p.strip()
  ]
  if (uri := s_end.get("uri") or "").lower().startswith("urn:isbn:"):
    out.append(uri[9:])
  return out


def git_sparse_skipped_paths(repo_root: Path, rel_paths: Sequence[str]) -> list[str]:
  """Returns the subset of `rel_paths` marked skip-worktree (`S`/`s`) in git's index."""
  if not rel_paths:
    return []
  git_env = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
  uniq = sorted(set(rel_paths))
  wanted = set(uniq)
  cmd = (
      ["git", "--literal-pathspecs", "ls-files", "-v", "-z", "--", *uniq]
      if len(uniq) <= 400
      else ["git", "ls-files", "-v", "-z"]
  )
  proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, env=git_env, check=False)
  if proc.returncode != 0:
    return []
  skipped = {
      rec[2:]
      for rec in proc.stdout.decode("utf-8", "replace").split("\0")
      if len(rec) >= 3 and rec[0] in ("S", "s") and rec[1] == " " and rec[2:] in wanted
  }
  return [p for p in uniq if p in skipped]


def _validate_object_uri(
    uri: str,
    rec_path: Path,
    *,
    repo_root: Path,
    annotations_dir: Path,
    require_http: bool,
) -> str | None:
  """Validates `object[].uri`, rejecting non-HTTP(S) schemes, bare paths, and `..` traversal."""
  raw = uri.strip()
  if not raw:
    return "must specify a non-empty URI"
  parsed = urllib_parse.urlsplit(raw)
  if parsed.scheme:
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
      return f"disallowed non-HTTP(S) URI {raw!r}"
    if any(seg == ".." for seg in re.split(r"[/\\]", urllib_parse.unquote(parsed.path))):
      return f"URI {raw!r} must not contain '..' path traversal"
    return None
  if require_http:
    return f"must use an HTTP(S) URI matching `_defaults.json`, got {raw!r}"
  # Relative repo-root references (`..`, `../..`, ...) per `literature-links` are permitted
  # only when `_defaults.json` is not HTTP(S) and the target stays inside the repo root.
  norm = raw.rstrip("/")
  segs = norm.split("/") if norm else []
  if segs and all(s == ".." for s in segs):
    try:
      target = (rec_path.parent / raw).resolve()
    except (OSError, ValueError):
      return f"invalid relative URI {raw!r}"
    if target.is_relative_to(repo_root) or target.is_relative_to(annotations_dir.parent):
      return None
    return f"relative URI {raw!r} escapes repository root"
  return f"disallowed non-HTTP(S) URI {raw!r}"


def git_read_blobs(repo_root: Path, rel_paths: list[str]) -> dict[str, str]:
  """Reads `HEAD:<rel_path>` blobs via batched `git cat-file --batch` for sparse checkouts."""
  if not rel_paths:
    return {}
  # `GIT_NO_LAZY_FETCH` (git >= 2.45) is ignored by older git, unlike `--no-lazy-fetch`.
  git_env = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
  sha_of: dict[str, str] = {}
  uniq = sorted(set(rel_paths))
  for i in range(0, len(uniq), 400):
    proc = subprocess.run(
        ["git", "ls-tree", "-z", "HEAD", "--", *uniq[i : i + 400]],
        cwd=repo_root, capture_output=True, env=git_env, check=False,
    )
    if proc.returncode != 0:
      print(f"git ls-tree failed ({proc.returncode}): "
            f"{proc.stderr.decode('utf-8', 'replace').strip()}", file=sys.stderr)
      continue
    for rec in proc.stdout.decode("utf-8", "replace").split("\0"):
      meta, sep, path = rec.partition("\t")
      if sep and len(parts := meta.split()) == 3 and parts[1] == "blob":
        sha_of[path] = parts[2]
  if not sha_of:
    return {}
  shas = sorted(set(sha_of.values()))
  proc = subprocess.run(
      ["git", "cat-file", "--batch"],
      cwd=repo_root, input=("\n".join(shas) + "\n").encode(),
      capture_output=True, env=git_env, check=False,
  )
  data, pos, blobs = proc.stdout, 0, {}
  for _ in shas:
    if (nl := data.find(b"\n", pos)) < 0:
      break
    hdr = data[pos:nl].decode("utf-8", "replace").split()
    pos = nl + 1
    if len(hdr) >= 3 and hdr[-1] != "missing":
      size = int(hdr[2])
      blobs[hdr[0]] = data[pos : pos + size].decode("utf-8", "replace")
      pos += size + 1
  return {path: blobs[sha] for path, sha in sha_of.items() if sha in blobs}


def check_annotations(
    repo_root: Path,
    annotations_dir: Path,
    *,
    files: Sequence[Path] | None = None,
    mathlib_bib_path: Path | None = None,
    require_authorities: bool = False,
) -> tuple[list[GateError], dict[str, int]]:
  """Runs all 3 deterministic gates (`SCHEMA`, `LEAN_DECL`, `AUTHORITY`) on `annotations_dir`."""
  if files is not None:
    targets = [str(Path(f)) for f in files]
    if not targets:
      col = discovery.Collection()
    else:
      col = discovery.collect(targets, root=str(annotations_dir))
      if all(Path(t).name == discovery.DEFAULTS for t in targets):
        col.problems = [p for p in col.problems if p.code != "NO_ANNOTATIONS"]
  else:
    col = discovery.collect([str(annotations_dir)], root=str(annotations_dir))
  errors = [GateError("SCHEMA", p.path, f"{p.code}: {p.message}") for p in col.problems]

  def err(gate: str, loc: str, msg: str) -> None:
    errors.append(GateError(gate, loc, msg))

  resolved_repo_root = repo_root.resolve()
  resolved_annotations_dir = annotations_dir.resolve()
  require_http_object_uri = False
  defaults_path = resolved_annotations_dir / discovery.DEFAULTS
  if defaults_path.is_file():
    try:
      defaults_doc = json.loads(defaults_path.read_text(encoding="utf-8"))
      if isinstance(defaults_doc, dict) and isinstance(defaults_doc.get("object"), dict):
        uri_val = defaults_doc["object"].get("uri")
        if isinstance(uri_val, str) and uri_val.strip().lower().startswith(("http://", "https://")):
          require_http_object_uri = True
    except (OSError, UnicodeError, ValueError):
      pass

  missing_rels = [
      rel
      for rec in col.records
      for o_end in rec.annotation.get("object", [])
      if isinstance(mod := (o_end.get("location") or {}).get("module"), str)
      and (segs := search_paper_lib.split_lean_name(mod))
      and not (repo_root / (rel := "/".join(segs) + ".lean")).is_file()
  ]
  sparse_missing = git_sparse_skipped_paths(repo_root, missing_rels)
  git_blobs = git_read_blobs(repo_root, sparse_missing)
  lean_cache: dict[str, tuple[int, set[str], set[str]] | None] = {}

  def load_module(mod_name: str) -> tuple[int, set[str], set[str]] | None:
    if mod_name not in lean_cache:
      segs = search_paper_lib.split_lean_name(mod_name)
      rel = "/".join(segs) + ".lean" if segs else ""
      src = (
          disk.read_text(encoding="utf-8", errors="replace")
          if rel and (disk := repo_root / rel).is_file()
          else git_blobs.get(rel)
      )
      if src is None:
        lean_cache[mod_name] = None
      else:
        _, decls = search_paper_lib.parse_lean_file_text(src, segs[0], mod_name)
        lean_cache[mod_name] = (
            len(src.splitlines()),
            {search_paper_lib.normalize_fqn(d[2]) for d in decls},
            {search_paper_lib.normalize_fqn(d[2]) for d in decls if d[1] in ("megatheorem", "axiom")},
        )
    return lean_cache[mod_name]

  bib_path = mathlib_bib_path or (repo_root / ".lake/packages/mathlib/docs/references.bib")
  has_bib = bib_path.is_file()
  mathlib_bib = parse_mathlib_bib(bib_path) if has_bib else {}

  stats = {
      "files": len(col.files), "annotations": len(col.records),
      "external_citations": 0, "provenance_links": 0, "decl_links": 0, "module_links": 0,
      "skipped_authority_checks": 0, "openalex_checked": 0,
      "mathlib_bib_verified": 0, "registry_verified": 0,
  }

  for rec in col.records:
    loc_tag = f"{rec.path}:{rec.line}" if rec.line is not None else str(rec.path)
    ann = rec.annotation

    linked_megatheorems: list[str] = []
    objects = ann.get("object")
    if not isinstance(objects, list) or not objects:
      err("LEAN_DECL", loc_tag, "annotation must specify at least one lean object end")
    for o_idx, o_end in enumerate(objects if isinstance(objects, list) else ()):
      if o_end.get("type") != "lean":
        err("LEAN_DECL", loc_tag, f"object[{o_idx}] has non-lean type {o_end.get('type')!r}")
        continue
      if uri_err := _validate_object_uri(
          str(o_end.get("uri") or ""),
          Path(rec.path),
          repo_root=resolved_repo_root,
          annotations_dir=resolved_annotations_dir,
          require_http=require_http_object_uri,
      ):
        err("LEAN_DECL", loc_tag, f"object[{o_idx}].uri {uri_err}")
      o_loc = o_end.get("location") or {}
      if not (mod_name := o_loc.get("module")):
        err("LEAN_DECL", loc_tag, f"object[{o_idx}] must specify location.module")
        continue
      if (loaded := load_module(mod_name)) is None:
        err("LEAN_DECL", loc_tag, f"module '{mod_name}' not found on disk or in git")
        continue
      n_lines, fqns, mega_fqns = loaded
      if decl_name := o_loc.get("declaration"):
        stats["decl_links"] += 1
        norm_decl = search_paper_lib.normalize_fqn(decl_name)
        if norm_decl not in fqns:
          err(
              "LEAN_DECL", loc_tag,
              f"declaration '{decl_name}' not found among public declarations of '{mod_name}'",
          )
        elif norm_decl in mega_fqns:
          linked_megatheorems.append(decl_name)
      else:
        stats["module_links"] += 1
      if isinstance(lines := o_loc.get("lines"), list) and lines and max(lines) > n_lines:
        err("LEAN_DECL", loc_tag, f"location.lines {lines} exceeds {n_lines} lines in '{mod_name}'")

    for s_idx, s_end in enumerate(ann.get("subject", [])):
      idents = s_end.get("identifiers") or {}
      cit = s_end.get("citation") or {}
      uri = s_end.get("uri") or ""
      role = str(s_end.get("role") or "").strip()

      if role in PROVENANCE_ROLES:
        stats["provenance_links"] += 1
        if s_end.get("type") != "latex":
          err("AUTHORITY", loc_tag, f"provenance link subject[{s_idx}] must have type 'latex'")
        else:
          try:
            tex_path = (Path(rec.path).parent / uri).resolve()
          except (OSError, ValueError):
            err("AUTHORITY", loc_tag, f"provenance latex file '{uri}' is not a valid path")
          else:
            if not tex_path.is_relative_to(resolved_repo_root):
              err("AUTHORITY", loc_tag, f"provenance latex file '{uri}' escapes repo root")
            elif not tex_path.is_file():
              err("AUTHORITY", loc_tag, f"provenance latex file '{uri}' ({uri.lstrip('./')}) does not exist")
        continue

      if linked_megatheorems and role == "proves":
        err(
            "LEAN_DECL", loc_tag,
            f"subject[{s_idx}] uses role 'proves' for unproved megatheorem/axiom "
            f"{linked_megatheorems!r}; use 'states' or 'exposition'",
        )

      stats["external_citations"] += 1
      if not cit.get("title"):
        err("AUTHORITY", loc_tag, f"external literature subject[{s_idx}] must include CSL-JSON citation.title")
        continue

      n_before = len(errors)
      subj_isbns = _subject_isbns(s_end)
      for raw_isbn in subj_isbns:
        if not isbn_valid(raw_isbn):
          err("AUTHORITY", loc_tag, f"subject[{s_idx}] ISBN '{raw_isbn}' fails ISBN-10/13 checksum")

      seen_dois: list[tuple[str, str]] = []
      for field_lbl, raw_doi in (
          ("identifiers.doi", idents.get("doi")),
          ("citation.DOI", cit.get("DOI")),
      ):
        if raw_doi not in (None, ""):
          doi_s = str(raw_doi).strip()
          if not DOI_RE.fullmatch(doi_s):
            err(
                "AUTHORITY", loc_tag,
                f"subject[{s_idx}] invalid {field_lbl} '{doi_s}' (expected canonical 10.<registrant>/<suffix>)",
            )
          else:
            seen_dois.append((field_lbl, doi_s))
      if m_doi_uri := _DOI_URI_RE.match(uri.strip()):
        uri_doi = urllib_parse.unquote(m_doi_uri.group(1)).strip()
        if not DOI_RE.fullmatch(uri_doi):
          err(
              "AUTHORITY", loc_tag,
              f"subject[{s_idx}] invalid DOI URI '{uri}' (expected https://doi.org/10.<registrant>/<suffix>)",
          )
        else:
          seen_dois.append(("uri", uri_doi))
      if len(seen_dois) >= 2:
        norm_dois = {d.lower() for _, d in seen_dois}
        if len(norm_dois) > 1:
          detail = ", ".join(f"{k}={v!r}" for k, v in seen_dois)
          err("AUTHORITY", loc_tag, f"subject[{s_idx}] inconsistent DOI values ({detail})")

      zb_id = str(idents.get("zbmath") or "").strip()
      mr_id = str(idents.get("mr") or "").strip()
      if zb_id and not ZBMATH_RE.fullmatch(zb_id):
        err("AUTHORITY", loc_tag, f"invalid zbMATH identifier syntax '{zb_id}' (expected dddd.ddddd)")
      if mr_id and not MR_RE.fullmatch(mr_id):
        err("AUTHORITY", loc_tag, f"invalid MR identifier syntax '{mr_id}' (expected MR<digits>)")

      oa_id, mb_id = idents.get("openalex"), idents.get("mathlib_bib")
      if oa_id not in (None, ""):
        if not OPENALEX_ID_RE.fullmatch(str(oa_id)):
          err("AUTHORITY", loc_tag, f"invalid OpenAlex ID syntax '{oa_id}' (expected W<digits>)")
        elif len(errors) == n_before:
          stats["openalex_checked"] += 1

      if mb_id:
        if not has_bib:
          if require_authorities:
            err("AUTHORITY", loc_tag, "Mathlib references.bib missing (--require-authorities)")
          else:
            stats["skipped_authority_checks"] += 1
          continue
        if not (mb_entry := mathlib_bib.get(mb_id)):
          err("AUTHORITY", loc_tag, f"mathlib_bib key '{mb_id}' not found in Mathlib references.bib")
          continue
        n_mb = len(errors)
        if not _titles_compatible(cit["title"], mb_entry["title"]):
          err(
              "AUTHORITY", loc_tag,
              f"title mismatch for mathlib_bib '{mb_id}': claimed {cit['title']!r} vs {mb_entry['title']!r}",
          )
        claimed_yrs, mb_yr = _extract_csl_years(cit), mb_entry.get("year")
        if claimed_yrs and mb_yr and not any(abs(cy - int(mb_yr)) <= 2 for cy in claimed_yrs):
          err("AUTHORITY", loc_tag, f"year mismatch for mathlib_bib '{mb_id}': claimed {claimed_yrs} vs {mb_yr}")
        if len(errors) == n_mb:
          stats["mathlib_bib_verified"] += 1
      elif not oa_id:
        if not zb_id and not mr_id:
          err(
              "AUTHORITY", loc_tag,
              f"external subject[{s_idx}] must carry verified identifiers.openalex, "
              "identifiers.mathlib_bib, or registry identifiers.zbmath / identifiers.mr",
          )
        elif cit.get("type") == "book" and not any(map(isbn_valid, subj_isbns)) and not (zb_id and mr_id):
          err(
              "AUTHORITY", loc_tag,
              f"classic monograph subject[{s_idx}] without OpenAlex/Mathlib record needs a "
              "checksum-valid ISBN plus identifiers.zbmath or identifiers.mr (or both zbmath and mr)",
          )
        elif len(errors) == n_before:
          stats["registry_verified"] += 1

  return errors, stats


def main(argv: Sequence[str] | None = None) -> int:
  ap = argparse.ArgumentParser(description=__doc__)
  ap.add_argument(
      "files",
      nargs="*",
      help="Optional annotation file(s) to check instead of scanning --annotations-dir.",
  )
  ap.add_argument("--repo-root", default=str(SCRIPT_DIR.parent))
  ap.add_argument("--annotations-dir", default="annotations")
  ap.add_argument("--require-authorities", action="store_true")
  args = ap.parse_args(argv)

  repo_root = Path(args.repo_root).resolve()
  explicit_files: list[Path] | None = None
  if args.files:
    explicit_files = []
    for raw in args.files:
      p = Path(raw)
      explicit_files.append(p.absolute() if p.is_absolute() else (repo_root / p).absolute())
  errors, stats = check_annotations(
      repo_root,
      (repo_root / args.annotations_dir).resolve(),
      files=explicit_files,
      require_authorities=args.require_authorities,
  )
  for e in errors:
    print(e, file=sys.stderr)
  skip_note = (
      f" [skipped {stats['skipped_authority_checks']} Mathlib references.bib lookup(s); "
      "pass --require-authorities to enforce]"
      if stats["skipped_authority_checks"]
      else ""
  )
  print(
      f"Checked {stats['annotations']} annotation(s) across {stats['files']} file(s) "
      f"(external={stats['external_citations']}, provenance={stats['provenance_links']}, "
      f"decl={stats['decl_links']}, module={stats['module_links']}; "
      f"openalex={stats['openalex_checked']}, mathlib_bib={stats['mathlib_bib_verified']}, "
      f"registry={stats['registry_verified']}): {len(errors)} error(s).{skip_note}"
  )
  return 1 if errors else 0


if __name__ == "__main__":
  raise SystemExit(main())
