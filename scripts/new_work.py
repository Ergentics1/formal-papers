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

"""Scaffold a standalone Formal Papers work package in one command.

Usage:
  python3 scripts/new_work.py --arxiv 2407.14091 --out /path/to/formal-papers-2024
  python3 scripts/new_work.py --slug my-paper --year 2025 --category journals \
      --url https://doi.org/10.1234/example --out /path/to/formal-papers-2025
"""

from __future__ import annotations

import argparse
from collections.abc import Sequence
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import urllib.request

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

import formalization_yaml  # noqa: E402

DEFAULT_PAPERLIB_URL = "https://github.com/google-deepmind/formal-papers"
_DEFAULT_BUILDS_ON = (
    {"id": DEFAULT_PAPERLIB_URL, "relationship": "builds-on"},
    {"id": "https://github.com/leanprover-community/mathlib4", "relationship": "builds-on"},
)
_LAKEFILE_TEMPLATE = """\
name = "{pkg_name}"
defaultTargets = ["{lib_name}"]
platformIndependent = true
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false
maxSynthPendingDepth = 3
warn.sorry = true
warningAsError = true
weak.linter.flexible = true
weak.linter.mathlibStandardSet = true
weak.linter.sorryStatement = true
weak.linter.structurePropField = true
weak.linter.style.header = false
weak.linter.style.longFile = 1500
weak.linter.style.longFileDefValue = 1500

[[require]]
name = "PaperLib"
git = "{paperlib_url}"
rev = "{rev}"

[[lean_lib]]
name = "{lib_name}"
roots = []
globs = ["Papers.{mod_id}.+"]
"""
_GITIGNORE_TEMPLATE = """\
# Lake build artifacts and dependency checkouts
/.lake/
*.olean
*.olean.server
*.olean.private
*.ilean
*.trace
*.hash
*.tmp

# Never commit raw upstream manuscripts (staged locally only)
/.source/
/source/

# Scratch / disallowed files
.gemini/
PROGRESS.md
Papers/*/PROGRESS.md
ERRATA*.md
Papers/*/ERRATA*.md
__pycache__/
*.pyc
"""


def _git_head() -> str:
  proc = subprocess.run(
      ["git", "--no-optional-locks", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
      text=True, capture_output=True, check=False,
  )
  return proc.stdout.strip() if proc.returncode == 0 else ""


def _parse_arxiv_id(raw: str) -> tuple[str, str, str]:
  """Returns `(canonical_id, version, year_str)` from an arXiv ID or URL."""
  s = re.sub(r"^https?://(?:www\.|export\.)?arxiv\.org/(?:abs|pdf|html|e-print|src)/", "", raw.strip())
  s = re.sub(r"^arXiv:", "", s, flags=re.IGNORECASE).removesuffix(".pdf")
  ver = ""
  if m_ver := re.search(r"(v[0-9]+)$", s, flags=re.IGNORECASE):
    ver, s = m_ver.group(1).lower(), s[: m_ver.start()]
    if not re.fullmatch(r"v[1-9][0-9]*", ver):
      raise ValueError(f"Unrecognized arXiv version in identifier: {raw!r}")
  if re.fullmatch(r"[0-9]{4}\.[0-9]{4,5}", s):
    return s, ver, "20" + s[:2]
  if re.fullmatch(r"[a-z-]+/[0-9]{7}", s):
    yy = int(s.split("/", 1)[1][:2])
    return s, ver, str(1900 + yy if yy >= 91 else 2000 + yy)
  raise ValueError(f"Unrecognized arXiv identifier: {raw!r}")


def _download_arxiv_source(arxiv_id: str, version: str, dest: Path) -> str:
  """Downloads and unpacks a versioned arXiv e-print, returning verified `vN`."""
  import prepare_source  # pylint: disable=import-outside-toplevel

  resolved_ver = version.lower() if re.fullmatch(r"v[1-9]\d*", version, flags=re.I) else ""
  if not resolved_ver:
    try:
      meta = prepare_source.fetch_arxiv_metadata(arxiv_id)
    except Exception:
      meta = None
    if meta is not None and re.fullmatch(r"v[1-9]\d*", meta.latest_version or "", flags=re.I):
      resolved_ver = meta.latest_version.lower()
  dest.mkdir(parents=True, exist_ok=True)
  req = urllib.request.Request(
      f"https://arxiv.org/e-print/{arxiv_id}{resolved_ver}",
      headers={"User-Agent": "FormalPapersNewWork/1.0"},
  )
  with urllib.request.urlopen(req, timeout=30) as resp:
    raw = resp.read()
    if not resolved_ver:
      cdisp = resp.headers.get("Content-Disposition") or ""
      if m_cd := re.search(
          r"arXiv-[A-Za-z0-9._\-]+(v[1-9]\d*)\.(?:tar\.gz|gz|pdf|ps|tex)",
          cdisp,
          flags=re.I,
      ):
        resolved_ver = m_cd.group(1).lower()
  stem = prepare_source.sanitize_slug(arxiv_id)
  prepare_source.unpack_bytes_bundle(raw, dest, dest, default_stem=stem)
  if resolved_ver:
    prepare_source.safe_write_bytes(dest, ".arxiv_version", f"{resolved_ver}\n".encode("utf-8"))
  return resolved_ver


_CATEGORIES = (
    "journals",
    "books",
    "other",
)
_LEGACY_ARXIV_DIR_RE = re.compile(r"^([a-z-]+)-([0-9]{7}(?:v[0-9]+)?)$")


def _resolve_scope(
    scope: str, year: int | None
) -> tuple[str | None, str | None, int | None, str]:
  """Parses `[<yyyy>/]{arxiv/<id>,{journals,books,other}/<slug>}`."""
  parts = scope.strip().strip("/").split("/")
  if len(parts) == 3 and re.fullmatch(r"[0-9]{4}", parts[0]):
    scope_year, cat, dir_id = int(parts[0]), parts[1], parts[2]
  elif len(parts) == 2:
    scope_year, cat, dir_id = year, parts[0], parts[1]
  else:
    raise ValueError(f"Unrecognized work scope: {scope!r}")
  if cat == "arxiv":
    raw = _LEGACY_ARXIV_DIR_RE.sub(r"\1/\2", dir_id)
    return raw, None, scope_year, "arxiv"
  if cat in _CATEGORIES:
    return None, dir_id, scope_year, cat
  raise ValueError(f"Unrecognized work category in scope: {scope!r}")


def _normalize_arxiv_version(raw: str | None) -> str:
  s = (raw or "").strip().lower()
  if not s:
    return ""
  if s.isdigit():
    s = f"v{s}"
  if not re.fullmatch(r"v[1-9][0-9]*", s):
    raise ValueError(f"Unrecognized arXiv version (expected `v<N>` with N >= 1): {raw!r}")
  return s


def _read_staged_arxiv_version(work_dir: Path) -> str:
  """Returns verified `vN` from `<work_dir>/.source/.arxiv_version` if present, else `""`."""
  marker = work_dir / ".source" / ".arxiv_version"
  if not marker.is_file():
    return ""
  raw = marker.read_text(encoding="utf-8", errors="replace").strip().lower()
  if not raw:
    return ""
  if not re.fullmatch(r"v[1-9][0-9]*", raw):
    raise ValueError(f"Invalid staged arXiv version in {marker}: {raw!r}")
  return raw


def _write_text(path: Path, content: str, *, skip_existing: bool) -> None:
  if skip_existing and path.exists():
    return
  path.parent.mkdir(parents=True, exist_ok=True)
  path.write_text(content, encoding="utf-8")


def scaffold_work(
    *,
    out_repo: Path,
    arxiv: str | None = None,
    arxiv_version: str | None = None,
    scope: str | None = None,
    slug: str | None = None,
    year: int | None = None,
    category: str = "journals",
    title: str | None = None,
    authors: Sequence[str] | None = None,
    source_url: str | None = None,
    raw_license: str = "CC-BY-4.0",
    paperlib_rev: str | None = None,
    fetch_source: bool = True,
    in_place: bool = False,
) -> Path:
  """Creates a standalone work package under `out_repo` and returns its path."""
  if scope:
    if arxiv or slug:
      raise ValueError("Pass either --scope or --arxiv/--slug, not both.")
    arxiv, slug, year, category = _resolve_scope(scope, year)
  extra_ver = _normalize_arxiv_version(arxiv_version)
  arxiv_id = arxiv_ver = default_url = ""
  if arxiv:
    arxiv_id, arxiv_ver, y_str = _parse_arxiv_id(arxiv)
    if arxiv_ver and extra_ver and arxiv_ver != extra_ver:
      raise ValueError(
          f"Conflicting arXiv versions for `arxiv:{arxiv_id}`: {arxiv_ver!r} vs {extra_ver!r}."
      )
    arxiv_ver = arxiv_ver or extra_ver
    if source_url and (
        m_url := re.fullmatch(
            rf"https?://(?:www\.|export\.)?arxiv\.org/(?:abs|pdf|html|e-print|src)/"
            rf"{re.escape(arxiv_id)}(v[0-9]+)(?:\.pdf)?/?",
            source_url.strip(),
            flags=re.IGNORECASE,
        )
    ):
      url_ver = _normalize_arxiv_version(m_url.group(1))
      if arxiv_ver and url_ver != arxiv_ver:
        raise ValueError(
            f"Conflicting arXiv versions for `arxiv:{arxiv_id}`: "
            f"{arxiv_ver!r} vs --url {source_url!r}."
        )
      arxiv_ver = arxiv_ver or url_ver
    work_year, dir_id = int(y_str), arxiv_id.replace("/", "-")
    work_id, eff_cat = f"arxiv-{dir_id}", "arxiv"
    mod_id = "arxiv_" + re.sub(r"[^a-zA-Z0-9]+", "_", arxiv_id)
    default_url = f"https://arxiv.org/abs/{arxiv_id}{arxiv_ver}"
  else:
    if not slug or year is None:
      raise ValueError("Provide --arxiv, --scope, or both --slug and --year.")
    raw_slug = slug.strip()
    work_id = ""
    if not work_id:
      if not (work_id := re.sub(r"[^a-zA-Z0-9_-]+", "-", raw_slug).strip("-")):
        raise ValueError(f"Slug must contain at least one alphanumeric character: {slug!r}")
      work_year, dir_id, eff_cat = year, work_id, category
      mod_id = re.sub(r"[^a-zA-Z0-9]+", "_", work_id)

  if in_place:
    work_dir = out_repo
    if (work_dir / "formalization.yaml").exists():
      return work_dir
  else:
    work_dir = out_repo / f"{f'{work_year}/' if work_year < 2000 else ''}{eff_cat}/{dir_id}"
    if work_dir.exists():
      raise FileExistsError(f"Work directory already exists: {work_dir}")

  if arxiv_id:
    if staged_ver := _read_staged_arxiv_version(work_dir):
      if arxiv_ver and staged_ver != arxiv_ver:
        raise ValueError(
            f"Conflicting arXiv versions for `arxiv:{arxiv_id}`: "
            f"{arxiv_ver!r} vs staged `.source/.arxiv_version` {staged_ver!r}."
        )
      arxiv_ver = arxiv_ver or staged_ver
    if fetch_source:
      created_fresh = not work_dir.exists()
      try:
        resolved_ver = _download_arxiv_source(arxiv_id, arxiv_ver, work_dir / ".source")
      except Exception as exc:
        if not arxiv_ver:
          if created_fresh and not in_place and work_dir.exists():
            shutil.rmtree(work_dir, ignore_errors=True)
          raise ValueError(
              f"Could not fetch/resolve exact arXiv version for `arxiv:{arxiv_id}` ({exc}); "
              f"pass `--arxiv {arxiv_id}v<N>` or `--arxiv-version v<N>`."
          ) from exc
        print(
            f"warning: could not fetch arXiv source ({exc}); stage manually into .source/",
            file=sys.stderr,
        )
      else:
        if resolved_ver:
          arxiv_ver = arxiv_ver or resolved_ver
    if not arxiv_ver:
      if not in_place and work_dir.exists() and not (work_dir / "formalization.yaml").exists():
        shutil.rmtree(work_dir, ignore_errors=True)
      raise ValueError(
          f"arXiv work `arxiv:{arxiv_id}` requires a verified version (e.g. "
          f"`--arxiv {arxiv_id}v1`, `--arxiv-version v1`, or staged `.source/.arxiv_version`)."
      )
    default_url = f"https://arxiv.org/abs/{arxiv_id}{arxiv_ver}"
    if (
        not fetch_source
        and (work_dir / ".source").is_dir()
        and not (work_dir / ".source" / ".arxiv_version").exists()
    ):
      (work_dir / ".source" / ".arxiv_version").write_text(f"{arxiv_ver}\n", encoding="utf-8")
  rev = paperlib_rev or _git_head() or "main"
  canonical_url = source_url or default_url or "https://example.org/source"
  (work_dir / "Papers" / mod_id).mkdir(parents=True, exist_ok=True)
  for fname in ("LICENSE", "lean-toolchain"):
    dst = work_dir / fname
    if (src := REPO_ROOT / fname).is_file() and not (in_place and dst.exists()):
      shutil.copy2(src, dst)

  _write_text(
      work_dir / "lakefile.toml",
      _LAKEFILE_TEMPLATE.format(
          pkg_name=re.sub(r"[^a-zA-Z0-9_-]+", "-", work_id),
          lib_name=f"Papers_{mod_id}",
          paperlib_url=DEFAULT_PAPERLIB_URL,
          rev=rev,
          mod_id=mod_id,
      ),
      skip_existing=in_place,
  )

  manifest_src = REPO_ROOT / "lake-manifest.json"
  manifest = (
      json.loads(manifest_src.read_text(encoding="utf-8"))
      if manifest_src.is_file()
      else {"version": "1.3.0", "packagesDir": ".lake/packages", "packages": []}
  )
  manifest["packages"] = [
      {
          "url": DEFAULT_PAPERLIB_URL, "type": "git", "subDir": None, "scope": "",
          "rev": rev, "name": "PaperLib", "manifestFile": "lake-manifest.json",
          "inputRev": rev, "inherited": False, "configFile": "lakefile.toml",
      },
      *({**pkg, "inherited": True} for pkg in manifest.get("packages", [])),
  ]
  _write_text(
      work_dir / "lake-manifest.json",
      json.dumps(manifest, indent=1) + "\n",
      skip_existing=in_place,
  )

  license_id = (raw_license or "").strip() or "CC-BY-4.0"
  src_id = f"arxiv:{arxiv_id}" if arxiv_id else work_id
  record = formalization_yaml.build_formalization_record(
      slug=work_id,
      project_name=work_id,
      title=(title or "").strip() or src_id,
      authors=[a.strip() for a in (authors or ()) if a.strip()] or ["Source Author"],
      raw_license=license_id,
      source_category=eff_cat,
      source_id=src_id,
      url=canonical_url,
      year=work_year,
      arxiv_id=arxiv_id,
      arxiv_version=arxiv_ver,
      related_formalizations=_DEFAULT_BUILDS_ON,
  )
  _write_text(
      work_dir / "formalization.yaml",
      formalization_yaml.dump_formalization_yaml(record),
      skip_existing=in_place,
  )
  lic_display = record["sources"][0].get("license", license_id)
  version_notice = formalization_yaml.format_readme_version_notice(record["sources"])
  _write_text(
      work_dir / "README.md",
      f"# Formalization of `{src_id}`\n\n{version_notice}\n\n## Source & Attribution\n\n"
      f"- **Source:** <{canonical_url}>\n"
      f"- **License:** `{lic_display}` (Lean 4 formalization licensed under Apache-2.0)\n\n"
      "## Main Results\n\n| Source Result | Lean Declaration |\n| :--- | :--- |\n"
      f"| Theorem 1 | `Papers.{mod_id}.main_theorem` |\n",
      skip_existing=in_place,
  )
  _write_text(work_dir / ".gitignore", _GITIGNORE_TEMPLATE, skip_existing=in_place)
  _write_text(
      work_dir / "Papers" / mod_id / "Main.lean",
      f"module\n\nnamespace Papers.{mod_id}\n\n"
      f"-- Replace with formalized definitions and theorems.\n\nend Papers.{mod_id}\n",
      skip_existing=in_place,
  )
  return work_dir


def main(argv: list[str] | None = None) -> int:
  parser = argparse.ArgumentParser(description="Scaffold a standalone Formal Papers work package.")
  parser.add_argument("--arxiv", help="arXiv ID or URL")
  parser.add_argument("--arxiv-version", help="arXiv version (e.g. v2 or 2)")
  parser.add_argument("--scope", help="Period-repo work scope ([<yyyy>/]<category>/<id>)")
  parser.add_argument("--slug", help="Work slug for non-arXiv works")
  parser.add_argument("--year", type=int, help="Publication year for non-arXiv works")
  parser.add_argument("--category", default="journals", choices=list(_CATEGORIES))
  parser.add_argument("--title", help="Source title (defaults to canonical source ID)")
  parser.add_argument("--author", action="append", default=[], help="Source author (repeatable)")
  parser.add_argument("--url", help="Canonical public source URL")
  parser.add_argument("--license", default="CC-BY-4.0", help="Source license identifier")
  parser.add_argument("--paperlib-rev", help="Pinned PaperLib Git SHA (defaults to HEAD)")
  parser.add_argument("--no-fetch", action="store_true", help="Skip downloading arXiv TeX sources")
  parser.add_argument("--in-place", action="store_true", help="Scaffold directly into --out")
  parser.add_argument("--out", required=True, type=Path, help="Target repo or (--in-place) work dir")
  args = parser.parse_args(argv)

  work_dir = scaffold_work(
      out_repo=args.out, arxiv=args.arxiv, arxiv_version=args.arxiv_version,
      scope=args.scope, slug=args.slug, year=args.year,
      category=args.category, title=args.title, authors=args.author,
      source_url=args.url, raw_license=args.license,
      paperlib_rev=args.paperlib_rev, fetch_source=not args.no_fetch,
      in_place=args.in_place,
  )
  print(f"Scaffolded work package: {work_dir}\nNext: cd {work_dir} && lake exe cache get && lake build")
  return 0


if __name__ == "__main__":
  raise SystemExit(main())
