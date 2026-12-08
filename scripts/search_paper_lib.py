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

"""Offline declaration, carrier, topic, signature, taxonomy, revdep & citation search.

Self-contained stdlib search tool across `Mathlib`, `TauCeti`, `Cslib`,
`CslibFrontier`, and `PaperLib` (backed by `.lake/horizon_decl_index.tsv` with
automatic git/worktree delta overlay, or live-scan fallback when unindexed).

Usage:
  python3 scripts/search_paper_lib.py <query>...
  python3 scripts/search_paper_lib.py --carriers <query>... | --topics [<topic>...]
  python3 scripts/search_paper_lib.py --conjectures [<query>...] | --sig "<pattern>"
  python3 scripts/search_paper_lib.py --module <ModOrPath>... | --fuzzy <Ident>...
  python3 scripts/search_paper_lib.py --suggest-module <ConceptOrPath>...
  python3 scripts/search_paper_lib.py --check-l2 [--strict-l2] [--diff-base REF] <Path>...
  python3 scripts/search_paper_lib.py --check-file [--strict-l2] [--diff-base REF] <File>...
  python3 scripts/search_paper_lib.py --check-name <Full.Decl>... | --revdeps <ModOrDecl>...
  python3 scripts/search_paper_lib.py --doi <Ref>... | --bib <file.bib|file.bbl|file.tex>...
  python3 scripts/search_paper_lib.py --build-index [PATH]
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor
import difflib
import json
import math
import mmap
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import threading
from typing import Any, Callable, Iterable, Sequence, TypeVar
import zlib

if str(Path(__file__).resolve().parent) not in sys.path:
  sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_source  # noqa: E402

_T = TypeVar("_T")

_TOK_STRATUM_CAP = 2048
_TYPE_TOK_STRATUM_CAP = 2048
DEFAULT_SIG_MAX_LEN = 512

LAYER_ORDER: tuple[str, ...] = ("Mathlib", "TauCeti", "Cslib", "CslibFrontier", "PaperLib")
LAYER_RANK: dict[str, int] = {ly: i for i, ly in enumerate(LAYER_ORDER)}
_LAYER_BY_LOWER: dict[str, str] = {ly.lower(): ly for ly in LAYER_ORDER}
_LAYER_RANK_BYTES: dict[bytes, int] = {ly.encode("ascii"): i for i, ly in enumerate(LAYER_ORDER)}
_UPSTREAM_LAYER_MAP: dict[str, str] = {
    "tauceti": "TauCeti", "cslib": "Cslib", "cslibfrontier": "CslibFrontier",
    "cslib-frontier": "CslibFrontier", "mathlib": "Mathlib",
}
_TRANSPARENT_ROOT_NS_LOWER = frozenset({"paperlib", "tauceti", "cslib", "cslibfrontier"})

# Ten `(layer, is_carrier)` posting strata so large upstream layers never starve `PaperLib`.
_LAYER_CODES = (("Mathlib", "m"), ("TauCeti", "t"), ("Cslib", "c"), ("CslibFrontier", "f"), ("PaperLib", "h"))
_STRATUM_META: dict[str, tuple[str, bool]] = {
    f"{lc}{kc}": (ly, is_c) for is_c, kc in ((True, "c"), (False, "p")) for ly, lc in _LAYER_CODES
}
_STRATUM_ORDER: tuple[str, ...] = tuple(_STRATUM_META)
_STRATUM_CODE: dict[tuple[str, bool], str] = {v: k for k, v in _STRATUM_META.items()}

INDEX_HEADER_PREFIX = b"#FORMAL_PAPERS_DECL_INDEX\tv3\t"
DEFAULT_INDEX_REL = ".lake/horizon_decl_index.tsv"
DEFAULT_COMMIT_REL = ".lake/horizon_decl_index.commit"
DEFAULT_DELTA_REL = ".lake/horizon_decl_index.delta.tsv"
DEFAULT_SHARED_DELTA_REL = ".lake/horizon_decl_delta.tsv"
SHARED_DELTA_SCHEMA_VERSION = "1"
DELTA_SHORTSHA_PREFIX = "horizon_decl_delta."
_SHORT_SHA_DELTA_RE = re.compile(r"^horizon_decl_delta\.[0-9a-f]{12}\.tsv$")
_DELTA_HEADER_PREFIX = "#FORMAL_PAPERS_DELTA\tv1\t"
_META_HEADER_PREFIX = b"# meta\t"
_HEX_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
_BAKED_COMMIT_HEADER_RE = re.compile(rb"^#(?:\s*baked_commit:\s*|COMMIT\t)([0-9a-f]{40})(?:\t.*)?\s*$")

TAXONOMY_REL = "scripts/canonical_l2_taxonomy.json"
ANNOTATIONS_ROOT_REL = "annotations"
ANNOTATIONS_HORIZON_REL = "annotations/PaperLib"
_LL_DEFAULTS_NAME = "_defaults.json"
_LL_LINE_SUFFIXES = (".jsonl", ".ndjson")
_LL_ANNOTATION_SUFFIXES = (*_LL_LINE_SUFFIXES, ".json")
_LL_PROVENANCE_ROLES = frozenset({"used_to_build", "imported_by"})
_BIB_FILE_SUFFIXES = (".bib", ".bbl", ".tex")
_TITLE_QUERY_STOPWORDS = frozenset({"and", "the", "for", "with"})

_DeclRow5 = tuple[str, str, str, int, str]
_DeltaState = tuple[list[tuple[str, Path]], list[_DeclRow5], set[str], int, bool]
_ScoredEntry = tuple[float, int, int, str, dict[str, Any]]

_INMEM_DELTA_CACHE: dict[tuple[str, str, str, str], tuple[str, dict[str, list[_DeclRow5]], set[str]]] = {}
_LAST_DELTA_MOD_STATE: dict[tuple[str, str], tuple[frozenset[str], frozenset[str], str, str]] = {}
_PARSED_SCHEMA1_DELTA_CACHE: dict[tuple[str, int, int], tuple[dict[str, str], dict[str, list[_DeclRow5]], set[str]]] = {}
_EMITTED_DELTA_WARNINGS: set[tuple[str, str]] = set()

TYPE_KINDS = frozenset({"structure", "class", "inductive"})
CARRIER_KINDS = TYPE_KINDS | {"def", "abbrev"}
PROOF_KINDS = frozenset({"megatheorem", "theorem", "lemma", "axiom"})
ALL_KINDS = CARRIER_KINDS | PROOF_KINDS
KIND_RANK: dict[str, int] = {
    "structure": 0, "class": 0, "inductive": 1, "def": 2, "abbrev": 3,
    "megatheorem": 4, "axiom": 5, "theorem": 6, "lemma": 7,
}

# Canonical 30 Tier-1 mathematical areas for `PaperLib/`.
CANONICAL_AREAS: frozenset[str] = frozenset((
    "Algebra AlgebraicGeometry AlgebraicTopology Analysis CategoryTheory Combinatorics "
    "Computability Condensed Data Dynamics FieldTheory Geometry GroupTheory InformationTheory "
    "KnotTheory LinearAlgebra Logic LowDimTopology MeasureTheory ModelTheory NumberTheory "
    "NumericalAnalysis Optimization Order Probability RepresentationTheory RingTheory "
    "SetTheory Statistics Topology"
).split())

AREA_ROUTING_REDIRECTS: dict[str, str] = {
    "commutativealgebra": (
        "`PaperLib/CommutativeAlgebra/` is RETIRED; place commutative algebra modules under "
        "`PaperLib/RingTheory/<Subarea>/<Module>.lean`."
    ),
    "quantumgroups": (
        "`PaperLib/QuantumGroups/` is RETIRED; place quantum-group modules under "
        "`PaperLib/Algebra/QuantumGroup/` or `PaperLib/RepresentationTheory/QuantumGroup/` "
        "(analytic LCQGs -> `PaperLib/Analysis/OperatorAlgebras/`)."
    ),
    "noncommutativegeometry": (
        "`PaperLib/NoncommutativeGeometry/` is RETIRED; place spectral triples, C*-correspondences "
        "& KK-theory under `PaperLib/Analysis/OperatorAlgebras/NoncommutativeGeometry/` and algebraic "
        "NCG / differential calculi under `PaperLib/RingTheory/Noncommutative/`."
    ),
    "conjectures": (
        "`PaperLib/Conjectures/` is RETIRED; define open-conjecture `Prop` predicates directly in "
        "domain leaf modules `PaperLib/<Area>/<Subarea>/<Module>.lean`."
    ),
    "basic": "`PaperLib/Basic/` is forbidden; place modules in their canonical `<Area>/<Subarea>/`.",
    "examples": "`PaperLib/Examples/` is forbidden; co-locate benchmark examples in `<Area>/<Subarea>/`.",
}
AREA_BOUNDARY_NOTES: dict[str, str] = {
    "analysis": (
        "Boundary note: route optimization/proximal/monotone/Bregman to `Optimization/`, "
        "discretization/FEM/quadrature/numerical-LA to `NumericalAnalysis/`, estimation/testing "
        "to `Statistics/`, and analytic NCG to `Analysis/OperatorAlgebras/NoncommutativeGeometry/`."
    ),
    "topology": (
        "Boundary note: route knots/links/braids/Khovanov/knot-Floer to canonical `KnotTheory/`, and "
        "3-/4-manifolds/Heegaard/Dehn-surgery/mapping-class-groups to canonical `LowDimTopology/`."
    ),
    "knottheory": (
        "Canonical home for knots, links, braids, link polynomials, Khovanov & knot Floer homology "
        "(do not place new modules in `Topology/KnotTheory/` or `Topology/FloerKnotHomology/`)."
    ),
    "lowdimtopology": (
        "Canonical home for 3-/4-manifolds, Heegaard splittings/Floer, Dehn surgery, plumbing & "
        "surface mapping class groups (do not place new modules in `Topology/LowDimensional/`)."
    ),
}

LEGACY_SUBAREA_RE = re.compile(r"^(?:FormalizedPaper|Sec[0-9A-Z_]*\d.*|Section\d+.*)$")
LEGACY_PATH_RE = re.compile(r"(?:\.|/)(?:FormalizedPaper|Sec[0-9A-Z_]*\d[A-Za-z0-9_]*|Section\d+)(?:\.|/|$)")
CONJECTURE_NAME_RE = re.compile(
    r"(?:Conjecture|Hypothesis|BirchSwinnertonDyer|MartinsAxiom|MartinsMaximum|ProperForcingAxiom"
    r"|DiamondPrinciple|SquarePrinciple|VopenkaPrinciple|ProjectiveDeterminacy|AxiomOfDeterminacy"
    r"|ZeroSharp|NearCoherenceOfFilters|PNeNP|PEqNP|UniqueGames)(?:$|[^a-z])"
)
PROP_SIG_RE = re.compile(r":\s*Prop\b")

_MOD_SEG_RE = re.compile(r"«([^»\r\n]+)»|([^\s.«»/\\]+)")
_IMPORT_RE = re.compile(
    r"^[ \t]*(?P<pub>public[ \t]+)?(?:meta[ \t]+)?import(?:[ \t]+all)?[ \t]+(?P<tail>[^\r\n]+)",
    re.MULTILINE,
)
_MODULE_KW_RE = re.compile(r"^\s*(?:prelude\s+)?module\b")
_ATTR_PREFIX = r"(?:@\[[^\]\n]*\][ \t]*)*"
_MODIFIERS_RE = (
    r"((?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local"
    r"|scoped(?:\[[^\]\n]*\])?)[ \t]+)*)"
)
_DECL_KIND_ALT = (
    r"structure|class|inductive|def|abbrev|irreducible_def|megatheorem|theorem|lemma|axiom"
    r"|instance(?:[ \t]+\([ \t]*priority[ \t]*:=[ \t]*[^)\r\n]+\))?"
)
_QUAL_NAME_PAT = r"(?:«[^»\r\n]+»|[^\s.«»]+)(?:\.(?:«[^»\r\n]+»|[^\s.«»]+))*"
_DECL_NAME_PAT = (
    r"(?:«[^»\r\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'\u00a0-\uffff]*)"
    r"(?:\.(?:«[^»\r\n]+»|[A-Za-z0-9_'\u00a0-\uffff]+))*"
)
_SCOPE_BRANCHES = (
    rf"{_ATTR_PREFIX}(?P<sec_mods>(?:(?:public|private|noncomputable|meta)[ \t]+)*)section"
    rf"(?:[ \t]+(?P<sec_name>{_QUAL_NAME_PAT}))?[ \t]*$"
    rf"|namespace[ \t]+(?P<ns_name>{_QUAL_NAME_PAT})[ \t]*$"
    rf"|(?P<mutual>(?:(?:public|private|noncomputable|meta)[ \t]+)*mutual)[ \t]*$"
    rf"|end(?:[ \t]+(?P<end_name>{_QUAL_NAME_PAT}))?[ \t]*$"
)
_COMMAND_RE = re.compile(
    rf"^[ \t]{{0,4}}(?:{_SCOPE_BRANCHES}|{_ATTR_PREFIX}(?P<mods>{_MODIFIERS_RE})"
    rf"(?P<kind>{_DECL_KIND_ALT})[ \t]+(?P<name>{_DECL_NAME_PAT})(?P<rest>[^\n]*))",
    re.MULTILINE,
)
_NEXT_CMD_LINE_RE = re.compile(
    r"^(?:@\[|/--|/-!|(?:(?:public|private|protected|noncomputable|partial|unsafe|meta|local"
    r"|scoped(?:\[[^\]]*\])?)\s+)*(?:structure|class|inductive|def|abbrev|irreducible_def"
    r"|megatheorem|theorem|lemma|axiom|instance|example|section|namespace|end|mutual|variable"
    r"|open|export|universe|attribute|notation|infix|infixl|infixr|prefix|postfix|syntax|macro"
    r"|elab|#check|#eval)\b)"
)
_MOD_TOKEN_RE = re.compile(r"private|public|local|meta|scoped")
_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|_+")


def _dump_json(obj: object) -> None:
  print(json.dumps(obj, indent=2))


def _with_mmap(
    index_path: Path | None, shared_mm: mmap.mmap | None, fn: Callable[[mmap.mmap], _T], default: _T
) -> _T:
  """Runs `fn(mm)` on `shared_mm` or a read-only mmap of `index_path`, else returns `default`."""
  if shared_mm is not None:
    return fn(shared_mm)
  if index_path is None or not index_path.is_file():
    return default
  try:
    with index_path.open("rb") as fh:
      if os.fstat(fh.fileno()).st_size <= 0:
        return default
      with mmap.mmap(fh.fileno(), 0, access=mmap.ACCESS_READ) as mm:
        return fn(mm)
  except OSError:
    return default


def layer_roots(repo_root: Path) -> list[tuple[str, Path]]:
  """Returns `(layer_name, source_dir)` pairs in canonical search order."""
  pkgs = repo_root / ".lake/packages"
  return [
      ("Mathlib", pkgs / "mathlib/Mathlib"),
      ("TauCeti", pkgs / "TauCeti/TauCeti"),
      ("Cslib", pkgs / "cslib/Cslib"),
      ("CslibFrontier", pkgs / "cslib-frontier/CslibFrontier"),
      ("PaperLib", repo_root / "PaperLib"),
  ]


def _parent_repo_from_worktree(repo_root: Path) -> Path | None:
  """Resolves `<git_common_dir>/..` when `repo_root` is a linked Git worktree."""
  resolved = repo_root.resolve()
  dot_git = resolved / ".git"
  if dot_git.is_file():
    try:
      first = dot_git.read_text(encoding="utf-8", errors="replace").splitlines()[0]
    except (IndexError, OSError):
      first = ""
    if first.startswith("gitdir:"):
      gd_raw = Path(first[7:].strip())
      gitdir = (gd_raw if gd_raw.is_absolute() else resolved / gd_raw).resolve()
      if (cfile := gitdir / "commondir").is_file():
        try:
          rc = cfile.read_text(encoding="utf-8", errors="replace").strip()
        except OSError:
          rc = ""
        if rc:
          cp = Path(rc)
          parent = (cp if cp.is_absolute() else gitdir / cp).resolve().parent
          if parent != resolved:
            return parent
      if gitdir.parent.name == "worktrees" and gitdir.parent.parent.name == ".git":
        if (parent := gitdir.parents[2]) != resolved:
          return parent
  for anc in (resolved, *resolved.parents):
    if anc.name == "worktrees" and anc.parent.name == ".lake" and anc.parents[1] != resolved:
      return anc.parents[1]
  return None


def resolve_default_index_path(repo_root: Path) -> Path:
  """Read fallback: `<repo>/.lake/horizon_decl_index.tsv` -> parent worktree `.lake/`."""
  local_idx = Path(os.path.abspath(repo_root / DEFAULT_INDEX_REL))
  if local_idx.is_file():
    return local_idx
  if (parent := _parent_repo_from_worktree(repo_root)) and (pidx := parent / DEFAULT_INDEX_REL).is_file():
    return pidx
  return local_idx


def split_lean_name(raw: str) -> list[str]:
  """Splits a dotted Lean identifier/module name while unwrapping `«...»`."""
  return [
      seg.replace("«", "").replace("»", "")
      for m in _MOD_SEG_RE.finditer(raw.strip())
      if (seg := m.group(1) if m.group(1) is not None else m.group(2))
  ]


def normalize_fqn(raw: str) -> str:
  """Canonicalizes a Lean declaration or module name (unwrapping `«...»`)."""
  return ".".join(split_lean_name(raw.strip().removeprefix("_root_.")))


def module_name_for_path(layer: str, root: Path, path: Path) -> str:
  return ".".join((layer, *path.relative_to(root).with_suffix("").parts))


def strip_comments_and_strings(src: str) -> str:
  """Masks Lean comments and strings while preserving newlines and `«...»` identifiers."""
  if "/-" not in src and "--" not in src and '"' not in src:
    return src
  out: list[str] = []
  i, n = 0, len(src)
  while i < n:
    cands = [x for x in (src.find("--", i), src.find("/-", i), src.find('"', i)) if x >= 0]
    if not cands:
      out.append(src[i:])
      break
    nxt = min(cands)
    if nxt > i:
      out.append(src[i:nxt])
    if src.startswith("--", nxt):
      if (nl := src.find("\n", nxt + 2)) < 0:
        break
      out.append("\n")
      i = nl + 1
    elif src.startswith("/-", nxt):
      depth, j, nls = 1, nxt + 2, 0
      while j < n and depth > 0:
        o, c = src.find("/-", j), src.find("-/", j)
        if c < 0:
          nls += src.count("\n", j)
          j = n
          break
        step = o + 2 if 0 <= o < c else c + 2
        nls += src.count("\n", j, step)
        depth += 1 if 0 <= o < c else -1
        j = step
      out.append("\n" * nls if nls else " ")
      i = j
    elif 0 < nxt < n - 1 and src[nxt - 1] == "'" and src[nxt + 1] == "'":
      out.append('"')
      i = nxt + 1
    else:
      j, nls = nxt + 1, 0
      while j < n:
        if src[j] == "\\":
          nls += j + 1 < n and src[j + 1] == "\n"
          j += 2
        elif src[j] == '"':
          j += 1
          break
        else:
          nls += src[j] == "\n"
          j += 1
      out.append('""' + "\n" * nls)
      i = j
  return "".join(out)


def _is_ident_ch(ch: str) -> bool:
  return ch.isalnum() or ch in "_'"


def _truncate_signature(raw_sig: str, max_len: int = DEFAULT_SIG_MAX_LEN) -> str:
  """Extracts binder + return-type signature before depth-0 `:=`, `where`, or `deriving`."""
  depth, n, end = 0, len(raw_sig), len(raw_sig)
  for i, ch in enumerate(raw_sig):
    if ch in "([{⦃":
      depth += 1
    elif ch in ")]}⦄":
      depth = max(0, depth - 1)
    elif depth == 0:
      if ch == ":" and raw_sig[i + 1 : i + 2] == "=":
        end = i
        break
      if ch == "|" and (i == 0 or raw_sig[i - 1].isspace()):
        arrow, assign = raw_sig.find("=>", i + 1), raw_sig.find(":=", i + 1)
        if arrow >= 0 and (assign < 0 or arrow < assign):
          if not re.search(r"[≤≥≠=<>→↔∀∃∈⊆∧∨]|\b(?:fun|match|with|by)\b", raw_sig[i + 1 : arrow]):
            end = i
            break
      if ch == "w" and raw_sig.startswith("where", i):
        if (i == 0 or not _is_ident_ch(raw_sig[i - 1])) and (i + 5 >= n or not _is_ident_ch(raw_sig[i + 5])):
          end = i
          break
      if ch == "d" and raw_sig.startswith("deriving", i):
        if (i == 0 or raw_sig[i - 1].isspace()) and (i + 8 >= n or raw_sig[i + 8].isspace()):
          end = i
          break
  compact = " ".join(raw_sig[:end].replace("\t", " ").split())
  return compact[: max_len - 1].rstrip() + "…" if len(compact) > max_len else compact


_HEADER_STOP_MARKERS = (
    "\npublic section", "\n@[expose]", "\nnamespace ", "\nsection", "\nnoncomputable ",
    "\nprivate ", "\ndef ", "\nabbrev ", "\nstructure ", "\nclass ", "\ninductive ",
    "\ntheorem ", "\nlemma ", "\nmegatheorem ",
)


def extract_header_imports_masked(masked: str) -> list[str]:
  """Extracts canonicalized module names imported in a masked Lean header."""
  end = min((pos + 1 for mk in _HEADER_STOP_MARKERS if (pos := masked.find(mk)) >= 0), default=len(masked))
  return [
      norm for m in _IMPORT_RE.finditer(masked, 0, end)
      for tok in m.group("tail").split() if (norm := normalize_fqn(tok))
  ]


def _extract_header_import_records(masked: str, self_mod: str) -> list[tuple[str, int, bool]]:
  """Returns deduplicated `(imported_canon_mod, 1_based_lineno, is_public)` from header."""
  out: list[tuple[str, int, bool]] = []
  seen: set[str] = set()
  for lineno, ln in enumerate(masked.splitlines(), start=1):
    if (im := _IMPORT_RE.match(ln)) is None:
      if (st := ln.strip()) and not st.startswith(("module", "prelude")):
        break
      continue
    is_pub = bool(im.group("pub"))
    for tok in im.group("tail").split():
      if (cn := normalize_fqn(tok)) and cn != self_mod and cn not in seen:
        seen.add(cn)
        out.append((cn, lineno, is_pub))
  return out


def _pop_scope_end(scopes: list[Any], ns_segments: list[str], end_raw: str | None) -> None:
  """Handles `end [Name]` on `(tag, segs, ...)` scope stack and rebuilds `ns_segments`."""
  if not scopes:
    return
  if not end_raw:
    scopes.pop()
  else:
    rem = split_lean_name(end_raw)
    while scopes and rem:
      top = scopes[-1]
      tag, segs = top[0], top[1]
      if tag == "mut":
        scopes.pop()
      elif not segs:
        scopes.pop()
        break
      elif len(segs) <= len(rem) and rem[-len(segs) :] == segs:
        rem = rem[: -len(segs)]
        scopes.pop()
      elif len(segs) > len(rem) and segs[-len(rem) :] == rem:
        scopes[-1] = (tag, segs[: -len(rem)], *top[2:])
        break
      else:
        scopes.pop()
        break
  ns_segments.clear()
  for entry in scopes:
    if entry[0] == "ns_root":
      ns_segments.clear()
    elif entry[0] == "ns":
      ns_segments.extend(entry[1])


def _qualify_lean_name(raw_name: str, ns_segments: Sequence[str]) -> str:
  segs = split_lean_name(raw_name)
  is_root = raw_name.startswith(("_root_.", "«_root_».")) or segs[:1] == ["_root_"]
  if segs[:1] == ["_root_"]:
    segs = segs[1:]
  return ".".join(segs if is_root else (*ns_segments, *segs)) if segs else ""


def _gather_sig_lines(
    masked: str, first: str, end_pos: int, cur_line: int, max_lines: int
) -> tuple[list[str], bool, int]:
  """Collects up to `max_lines` signature continuation lines; returns `(chunks, has_where, stop_line)`."""
  chunks = [first]
  has_where = bool(re.search(r"\bwhere\b", first))
  stop_line, n, pos = cur_line, len(masked), end_pos
  if ":=" not in first and not has_where:
    for _ in range(max_lines):
      if pos >= n or masked[pos] != "\n":
        break
      nl = masked.find("\n", pos + 1)
      nxt_end = n if nl < 0 else nl
      stripped = masked[pos + 1 : nxt_end].strip()
      if not stripped or _NEXT_CMD_LINE_RE.match(stripped):
        break
      chunks.append(stripped)
      stop_line += 1
      pos = nxt_end
      if re.search(r"\bwhere\b", stripped):
        has_where = True
        break
      if ":=" in stripped or (stripped.startswith("|") and "=>" in stripped):
        break
  return chunks, has_where, stop_line


def parse_lean_file_text(
    src: str, layer: str, module: str
) -> tuple[list[str], list[tuple[str, str, str, str, int, str]]]:
  """Parses `(imports, [(layer, kind, fqn, module, line, sig), ...])` for public declarations."""
  masked = strip_comments_and_strings(src)
  imports = extract_header_imports_masked(masked)
  root_pub = not bool(_MODULE_KW_RE.match(masked))
  scopes: list[tuple[str, list[str], bool]] = []
  ns_segments: list[str] = []
  decls: list[tuple[str, str, str, str, int, str]] = []

  def _vis(mod_str: str) -> bool:
    smods = set(_MOD_TOKEN_RE.findall(mod_str))
    if smods & {"private", "meta"}:
      return False
    return True if "public" in smods else (scopes[-1][2] if scopes else root_pub)

  last_pos, cur_line = 0, 1
  for m in _COMMAND_RE.finditer(masked):
    cur_line += masked.count("\n", last_pos, m.start())
    last_pos = m.start()
    cur_pub = scopes[-1][2] if scopes else root_pub

    if (ns_name := m.group("ns_name")) is not None:
      segs = split_lean_name(ns_name)
      if segs == ["_root_"]:
        scopes.append(("ns_root", [], cur_pub))
        ns_segments.clear()
      elif segs:
        segs = segs[1:] if segs[0] == "_root_" else segs
        scopes.append(("ns", segs, cur_pub))
        ns_segments.extend(segs)
    elif (sec_mods := m.group("sec_mods")) is not None:
      sraw = m.group("sec_name") or ""
      scopes.append(("sec", split_lean_name(sraw) if sraw else [], _vis(sec_mods)))
    elif (mut_mods := m.group("mutual")) is not None:
      scopes.append(("mut", [], _vis(mut_mods)))
    elif (kind := m.group("kind")) is None:
      _pop_scope_end(scopes, ns_segments, m.group("end_name"))
    else:
      mods = set(_MOD_TOKEN_RE.findall(m.group("mods") or ""))
      if (mods & {"private", "local", "meta"}) or (kind != "megatheorem" and "public" not in mods and not cur_pub):
        continue
      kind = "def" if kind == "irreducible_def" else ("instance" if kind.startswith("instance") else kind)
      if not (fqn := _qualify_lean_name(m.group("name"), ns_segments)):
        continue
      chunks, _, _ = _gather_sig_lines(masked, m.group("rest") or "", m.end(), cur_line, 24)
      decls.append((layer, kind, fqn, module, cur_line, _truncate_signature(" ".join(chunks))))
  return imports, decls


_DOC_STOPWORDS: frozenset[str] = frozenset((
    "about above across after again against along also always among another any apply applied "
    "applies are arg args argument arguments around assume assuming assumption assumptions aux "
    "auxiliary base based basic because been before being below between both but call called can "
    "canonical carrier case cases check claim class code coercion common companion compute computed "
    "conclusion condition conditions consider const constant constants construct constructed "
    "construction contains content context convenience corollary correspond correspondence "
    "corresponding corresponds data decl declaration declarations def define defined defines "
    "defining definition definitions denote denoted denotes depend depends derived describe "
    "describes direct directly doc docs does done each either element elements else empty end entry "
    "equal equality equals equiv equivalent errata every exact exactly example examples exist exists "
    "explicit explicitly export exported expr expression ext extend extended extends extension fact "
    "false field fields file files first fix fixed follow following follows for form formal "
    "formalization formalize formalized formalizes formula found from full fun func function "
    "functions further general generalization generalizes generated get gets give given gives giving "
    "goal has have having header helper helpers hence here hold holding holds horizon how hyp "
    "hypotheses hypothesis ident identity iff imp impl implementation implicit implied implies "
    "import imported imports include includes including index indexed indices induced induces "
    "inductive info input inputs inst instance instances instead interface internal into introduce "
    "introduced introduces its just keep keeps key kind known label labels large last later layer "
    "layers leaf lean left lem lemma lemmas less let level lhs lib library like line lines list "
    "local main make makes map mapped mapping maps math mathematical mathematics mathlib may means "
    "member meta method module modules more most move must name named names namespace natural "
    "naturally need needed needs never new next non none not notation note notes now number numbers "
    "obj object objects obtain obtained off old one ones only open operation operator optional other "
    "otherwise our out output over own pair pairs paper paperlib papers param parameter parameters "
    "parametrized part particular parts path per point points predicate predicates preliminaries "
    "preliminary preserve preserved preserves previous private problem proof proofs prop properties "
    "property proposition prove proved proven proves provide provided provides public pure put "
    "quantity range raw read record ref reference references related relation remark replace respect "
    "respectively result results return returns rewrite rewrites rhs right role rule rules same "
    "satisfies satisfy satisfying say says scoped sec second section sections see self sense set "
    "sets setting several shape shared short show shown shows side sides sig signature simp simple "
    "simply since single size small some sort source space spaces special specialized specific "
    "specification src standard state stated statement statements states step steps strict strictly "
    "struct structure structures sub such sufficient summary suppose symbol system tag take taken "
    "takes target tauceti term terms test tex text textbook than that the their them then theorem "
    "theorems theory there therefore these they this those three through thus todo together top "
    "topic total trivial true tuple two type typeclass types under underlying unfold unfolding "
    "unfolds univ universe unless until upon use used useful uses using usual val valid value valued "
    "values var variable variables variant version via view viewed way well were what when whenever "
    "where whether which while whose will with within without witness word work wrapper write "
    "written yield yields zero"
).split())
_DOC_WORD_RE = re.compile(r"[A-Za-zÀ-ÖØ-öø-ÿ]{4,}(?:[-–][A-Za-zÀ-ÖØ-öø-ÿ]{3,})?")
_DOC_LATEX_CMD_RE = re.compile(r"\\[A-Za-z]+")
_ATTR_OR_MOD_PREFIX_RE = re.compile(
    r"^(?:@\[.*\]|(?:public|protected|noncomputable|unsafe|partial|scoped)\b.*|[\s\]]*)$"
)
_DIACRITIC_FOLD_TABLE = str.maketrans({
    ch: dst for dst, chars in (
        ("a", "àáâãäåā"), ("c", "çćč"), ("d", "ď"), ("e", "èéêëēě"), ("g", "ğ"),
        ("i", "ìíîïī"), ("l", "ł"), ("n", "ñńň"), ("o", "òóôõöøōő"), ("r", "ř"),
        ("s", "śšş"), ("t", "ť"), ("u", "ùúûüūű"), ("y", "ýÿ"), ("z", "źżž"),
    ) for ch in chars
})


def _fold_ascii_word(word: str) -> str:
  return word.lower().translate(_DIACRITIC_FOLD_TABLE)


def _extract_docstring_tokens(doc: str, max_tokens: int = 10) -> tuple[str, ...]:
  """Extracts distinctive mathematical keywords & eponyms from a `/-- ... -/` docstring."""
  if not doc:
    return ()
  out: list[str] = []
  seen: set[str] = set()
  for m in _DOC_WORD_RE.finditer(_DOC_LATEX_CMD_RE.sub(" ", doc)):
    raw = m.group(0)
    if "-" in raw or "–" in raw:
      parts = [p for w in re.split(r"[-–]", raw) if len(p := _fold_ascii_word(w)) >= 4 and p.isascii() and p.isalpha()]
      if len(parts) == 2:
        for cand in (parts[0] + parts[1], *parts):
          if len(cand) <= 32 and (cand == parts[0] + parts[1] or cand not in _DOC_STOPWORDS) and cand not in seen:
            seen.add(cand)
            out.append(cand)
    else:
      f = _fold_ascii_word(raw)
      if 5 <= len(f) <= 28 and f.isascii() and f.isalpha() and f not in _DOC_STOPWORDS and f not in seen:
        seen.add(f)
        out.append(f)
    if len(out) >= max_tokens:
      break
  return tuple(out)


def extract_decl_docstring_keywords(src: str, decl_lines: Sequence[int]) -> dict[int, tuple[str, ...]]:
  """Fast backward lookup of `/-- ... -/` docstring keywords per declaration line."""
  if not decl_lines or "/--" not in src:
    return {}
  lines = src.splitlines()
  out: dict[int, tuple[str, ...]] = {}
  for lineno in decl_lines:
    if 0 <= lineno - 1 < len(lines):
      cur = lines[lineno - 1].lstrip()
      if cur.startswith("/--") and "-/" in cur:
        if toks := _extract_docstring_tokens(cur[3 : cur.find("-/")]):
          out[lineno] = toks
        continue
    idx, steps = lineno - 2, 0
    while idx >= 0 and steps < 5 and (not (st := lines[idx].strip()) or _ATTR_OR_MOD_PREFIX_RE.match(st)):
      idx -= 1
      steps += 1
    if idx < 0 or not lines[idx].rstrip().endswith("-/"):
      continue
    start = next(
        (k for k in range(idx, max(-1, idx - 18), -1) if lines[k].lstrip().startswith(("/--", "/-!"))), -1
    )
    if start >= 0 and lines[start].lstrip().startswith("/--"):
      snippet = " ".join(lines[start : min(idx + 1, start + 5)]).strip().removeprefix("/--").removesuffix("-/")
      if toks := _extract_docstring_tokens(snippet):
        out[lineno] = toks
  return out


def _index_batch_worker(
    batch: list[tuple[str, str, str]],
) -> tuple[
    dict[str, int],
    list[tuple[str, str, str, str, int, str, tuple[str, ...]]],
    list[tuple[str, str, int, bool]],
]:
  """Parses a batch of `(layer, root_str, file_str)` files for `build_index`."""
  fanin: dict[str, int] = defaultdict(int)
  all_decls: list[tuple[str, str, str, str, int, str, tuple[str, ...]]] = []
  mh_edges: list[tuple[str, str, int, bool]] = []
  for layer, root_str, file_str in batch:
    fpath = Path(file_str)
    try:
      src = fpath.read_text(encoding="utf-8", errors="replace")
    except OSError:
      continue
    mod = module_name_for_path(layer, Path(root_str), fpath)
    imports, decls = parse_lean_file_text(src, layer, mod)
    for imp in set(imports) - {mod}:
      fanin[imp] += 1
    if layer == "PaperLib":
      for imp_cn, lno, is_pub in _extract_header_import_records(strip_comments_and_strings(src[:65536]), normalize_fqn(mod)):
        if imp_cn.startswith(("PaperLib.", "TauCeti.", "Cslib.", "CslibFrontier.")):
          mh_edges.append((imp_cn, mod, lno, is_pub))
    doc_map = extract_decl_docstring_keywords(src, [d[4] for d in decls if d[1] != "instance"])
    all_decls.extend((lyr, knd, fqn, dmod, lno, sig, doc_map.get(lno, ())) for lyr, knd, fqn, dmod, lno, sig in decls)
  return dict(fanin), all_decls, mh_edges


def _collect_lean_files(root: Path, *, skip_meta: bool = False) -> list[str]:
  """Fast `os.scandir` recursive `.lean` collector (follows package root symlinks)."""
  if not root.is_dir():
    return []
  root_str = str(root)
  stack, result = [root_str], []
  while stack:
    cur = stack.pop()
    try:
      with os.scandir(cur) as it:
        for entry in it:
          nm = entry.name
          if nm.startswith("."):
            continue
          if entry.is_dir(follow_symlinks=False):
            if not (skip_meta and cur == root_str and nm == "Meta"):
              stack.append(entry.path)
          elif nm.endswith(".lean") and entry.is_file(follow_symlinks=False):
            if not (skip_meta and cur == root_str and nm in ("Meta.lean", "SmokeTest.lean")):
              result.append(entry.path)
    except OSError:
      continue
  result.sort()
  return result


def _atomic_write_no_follow(dest: Path, payload: bytes) -> bool:
  """Atomically replaces `dest` (breaking any symlink; never mutating symlink target)."""
  abs_dest = Path(os.path.abspath(dest))
  try:
    abs_dest.parent.mkdir(parents=True, exist_ok=True)
  except OSError:
    return False
  tmp = abs_dest.parent / f".{abs_dest.name}.tmp.{os.getpid()}.{threading.get_ident()}"
  try:
    tmp.write_bytes(payload)
    os.replace(tmp, abs_dest)
    return True
  except OSError:
    tmp.unlink(missing_ok=True)
    return False
  except BaseException:
    tmp.unlink(missing_ok=True)
    raise


def _read_sha_file(path: Path) -> str:
  try:
    if path.is_file():
      for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        if (s := raw.strip().lower()) and not s.startswith("#"):
          return s if _HEX_SHA_RE.match(s) else ""
  except OSError:
    pass
  return ""


def _read_index_meta_header(index_path: Path) -> dict[str, str]:
  """Reads `# meta\\tbase_sha=<sha>\\t...` (and `# baked_commit:`) from TSV header."""
  meta: dict[str, str] = {}
  try:
    with index_path.open("rb") as fh:
      for i in range(10):
        if not (ln := fh.readline(1024)):
          break
        if i == 0 and ln.startswith(b"#FORMAL_PAPERS_DECL_INDEX\t"):
          continue
        if not ln.startswith(b"#") or ln.startswith((b"#TOPIC\t", b"#UTOPIC\t", b"#CONJ\t", b"#MEGA\t")):
          break
        if ln.startswith(_META_HEADER_PREFIX):
          for fld in ln[len(_META_HEADER_PREFIX) :].decode("utf-8", "ignore").strip().split("\t"):
            if "=" in fld:
              k, v = fld.split("=", 1)
              meta[k.strip()] = v.strip()
        elif m := _BAKED_COMMIT_HEADER_RE.match(ln):
          meta.setdefault("base_sha", m.group(1).decode("ascii").lower())
  except OSError:
    return {}
  bsha = meta.get("base_sha", "").strip().lower()
  if _HEX_SHA_RE.match(bsha):
    meta["base_sha"] = bsha
  else:
    meta.pop("base_sha", None)
  return meta


def _read_baked_commit_from_tsv_header(index_path: Path) -> str:
  return _read_index_meta_header(index_path).get("base_sha", "")


def _git_run_bytes(repo_root: Path, args: Sequence[str]) -> tuple[int, bytes]:
  try:
    proc = subprocess.run(
        ["git", "--no-optional-locks", "-c", "core.quotepath=false", "-C", str(repo_root), *args],
        capture_output=True, check=False,
    )
    return proc.returncode, proc.stdout
  except OSError:
    return 127, b""


def _git_rev_parse(repo_root: Path, spec: str) -> str:
  rc, out = _git_run_bytes(repo_root, ["rev-parse", "--verify", "-q", spec])
  sha = out.decode("ascii", "ignore").strip().lower() if rc == 0 else ""
  return sha if _HEX_SHA_RE.match(sha) else ""


def _git_rev_parse_head(repo_root: Path) -> str:
  return _git_rev_parse(repo_root, "HEAD^{commit}") if (repo_root / ".git").exists() else ""


def _git_commit_exists(repo_root: Path, sha: str) -> bool:
  return bool(_HEX_SHA_RE.match(sha)) and _git_run_bytes(repo_root, ["cat-file", "-e", f"{sha}^{{commit}}"])[0] == 0


def _git_is_ancestor(repo_root: Path, anc: str, desc: str) -> bool:
  return bool(anc and desc) and (
      anc == desc or _git_run_bytes(repo_root, ["merge-base", "--is-ancestor", anc, desc])[0] == 0
  )


def _git_merge_base(repo_root: Path, a: str, b: str) -> str:
  if not (a and b):
    return ""
  if a == b:
    return a
  rc, out = _git_run_bytes(repo_root, ["merge-base", a, b])
  mb = out.decode("ascii", "ignore").strip().lower() if rc == 0 else ""
  return mb if _HEX_SHA_RE.match(mb) else ""


def _git_resolve_freshest_target(repo_root: Path, head_sha: str) -> tuple[str, str]:
  """Returns `(target_sha, local_merge_base)` preferring `origin/main` when ahead of `HEAD`."""
  if not head_sha:
    return "", ""
  rsha = _git_rev_parse(repo_root, "refs/remotes/origin/main^{commit}")
  if not rsha or rsha == head_sha or _git_is_ancestor(repo_root, rsha, head_sha):
    return head_sha, ""
  mb = _git_merge_base(repo_root, head_sha, rsha)
  return rsha, (mb if mb and mb != head_sha else "")


def _horizon_mod_from_relpath(rel: str) -> str:
  """Converts `PaperLib/A/B.lean` -> `PaperLib.A.B` ('' if non-leaf/meta)."""
  if not (rel.startswith("PaperLib/") and rel.endswith(".lean")):
    return ""
  inner = rel[9:]
  if not inner or inner in ("Meta.lean", "SmokeTest.lean") or inner.startswith("Meta/") or any(
      s.startswith(".") for s in inner.split("/")
  ):
    return ""
  return "PaperLib." + inner[:-5].replace("/", ".")


def _git_diff_tree_horizon_status(repo_root: Path, from_sha: str, to_sha: str) -> tuple[list[str], list[str]]:
  """Returns `(added_or_modified_relpaths, deleted_relpaths)` under `PaperLib/`."""
  if not (from_sha and to_sha) or from_sha == to_sha:
    return [], []
  rc, out = _git_run_bytes(
      repo_root, ["diff-tree", "-r", "--name-status", "--no-renames", "-z", from_sha, to_sha, "--", "PaperLib/"]
  )
  if rc != 0 or not out:
    return [], []
  am_rels, del_rels = [], []
  toks, i = out.split(b"\x00"), 0
  while i + 1 < len(toks):
    if not (st_b := toks[i]):
      i += 1
      continue
    rel = toks[i + 1].decode("utf-8", "surrogateescape")
    i += 2
    if _horizon_mod_from_relpath(rel):
      if st_b[:1] == b"D":
        del_rels.append(rel)
      elif st_b[:1] in (b"A", b"M", b"T"):
        am_rels.append(rel)
  return am_rels, del_rels


def _git_z_horizon_paths(repo_root: Path, args: Sequence[str]) -> list[str]:
  rc, out = _git_run_bytes(repo_root, args)
  if rc != 0 or not out:
    return []
  return [
      rel for raw in out.split(b"\x00")
      if raw and _horizon_mod_from_relpath(rel := raw.decode("utf-8", "surrogateescape"))
  ]


def _short_sha_delta_path(delta_dir: Path, target_sha: str) -> Path:
  return Path(os.path.abspath(delta_dir / f"{DELTA_SHORTSHA_PREFIX}{target_sha[:12]}.tsv"))


def _cleanup_short_sha_deltas(delta_dir: Path, keep_name: str = "") -> None:
  try:
    if delta_dir.is_dir():
      with os.scandir(delta_dir) as it:
        for entry in it:
          if _SHORT_SHA_DELTA_RE.match(entry.name) and entry.name != keep_name:
            try:
              os.unlink(entry.path)
            except OSError:
              pass
  except OSError:
    pass


def _index_identity(index_path: Path) -> tuple[Path, int, str]:
  """Returns `(resolved_path, mtime_ns, base_id)` following symlinks."""
  resolved = index_path.resolve()
  st = resolved.stat()
  head_crc = 0
  try:
    with resolved.open("rb") as fh:
      head_crc = zlib.adler32(fh.read(256)) & 0xFFFFFFFF
  except OSError:
    pass
  return resolved, st.st_mtime_ns, f"{st.st_size}:{st.st_mtime_ns}:{head_crc:08x}"


def _load_delta_cache(
    delta_path: Path, expected_commit: str, expected_base_id: str
) -> tuple[str, dict[str, list[_DeclRow5]], set[str]] | None:
  try:
    lines = delta_path.read_text(encoding="utf-8", errors="replace").splitlines() if delta_path.is_file() else []
  except OSError:
    return None
  if not lines or not lines[0].startswith(_DELTA_HEADER_PREFIX):
    return None
  hdr = dict(f.split("=", 1) for f in lines[0][len(_DELTA_HEADER_PREFIX) :].split("\t") if "=" in f)
  if hdr.get("commit") != expected_commit or hdr.get("base_id") != expected_base_id:
    return None
  mod_decls: dict[str, list[_DeclRow5]] = {}
  deleted: set[str] = set()
  for ln in lines[1:]:
    if ln.startswith("#MOD\t"):
      if mod := ln[5:].strip():
        mod_decls.setdefault(mod, [])
    elif ln.startswith("#DEL\t"):
      if mod := ln[5:].strip():
        deleted.add(mod)
    elif ln and not ln.startswith("#") and len(parts := ln.split("\t", 4)) == 5:
      kind, fqn, mod, ls, sig = parts
      mod_decls.setdefault(mod, []).append((kind, fqn, mod, int(ls) if ls.isdigit() else 1, sig))
  return hdr.get("base", ""), mod_decls, deleted


def _save_delta_cache(
    delta_path: Path | None,
    commit_path: Path | None,
    *,
    head_sha: str,
    base_sha: str,
    base_id: str,
    mod_decls: dict[str, list[_DeclRow5]],
    deleted_mods: set[str],
    resolved_idx: Path | None = None,
) -> None:
  if resolved_idx is not None and head_sha:
    key = (str(resolved_idx), base_id, base_sha, head_sha)
    if len(_INMEM_DELTA_CACHE) >= 8 and key not in _INMEM_DELTA_CACHE:
      _INMEM_DELTA_CACHE.pop(next(iter(_INMEM_DELTA_CACHE)), None)
    _INMEM_DELTA_CACHE[key] = (base_sha, {m: list(r) for m, r in mod_decls.items()}, set(deleted_mods))
  if delta_path is None:
    return
  lines = [
      f"{_DELTA_HEADER_PREFIX}commit={head_sha}\tbase={base_sha}\tbase_id={base_id}",
      *(f"#DEL\t{m}" for m in sorted(deleted_mods) if m not in mod_decls),
  ]
  for mod in sorted(mod_decls):
    lines.append(f"#MOD\t{mod}")
    for kind, fqn, d_mod, lno, sig in mod_decls[mod]:
      lines.append(f"{kind}\t{fqn}\t{d_mod}\t{lno}\t{sig.replace(chr(9), ' ').replace(chr(10), ' ')}")
  payload = ("\n".join(lines) + "\n").encode("utf-8")
  if _HEX_SHA_RE.match(head_sha) and _HEX_SHA_RE.match(base_sha):
    short_p = _short_sha_delta_path(delta_path.parent, head_sha)
    if _atomic_write_no_follow(short_p, payload):
      _cleanup_short_sha_deltas(delta_path.parent, short_p.name)
  if commit_path is not None and _atomic_write_no_follow(delta_path, payload):
    _atomic_write_no_follow(commit_path, f"{head_sha}\n".encode("ascii"))


def _warn_delta_once(delta_path: Path, message: str) -> None:
  key = (str(delta_path), message)
  if key not in _EMITTED_DELTA_WARNINGS:
    _EMITTED_DELTA_WARNINGS.add(key)
    print(f"search_paper_lib: warning: {message}", file=sys.stderr)


def load_horizon_decl_delta_tsv(
    delta_path: Path,
) -> tuple[dict[str, str], dict[str, list[_DeclRow5]], set[str]] | None:
  """Parses a `# schema: 1` `.lake/horizon_decl_delta.tsv` file (or `None` if absent)."""
  try:
    if not delta_path.is_file():
      return None
    real_p = os.path.realpath(delta_path)
    st = os.stat(real_p)
  except OSError:
    return None
  ckey = (real_p, st.st_size, st.st_mtime_ns)
  if (hit := _PARSED_SCHEMA1_DELTA_CACHE.get(ckey)) is not None:
    return dict(hit[0]), {m: list(r) for m, r in hit[1].items()}, set(hit[2])
  try:
    raw = Path(real_p).read_text(encoding="utf-8", errors="replace")
  except OSError:
    return None

  meta: dict[str, str] = {}
  mod_decls: dict[str, list[_DeclRow5]] = {}
  deleted: set[str] = set()
  for ln in raw.splitlines():
    if not ln:
      continue
    if ln[0] == "#":
      if ":" in ln:
        k, v = ln[1:].split(":", 1)
        key, val = k.strip().lower(), v.strip()
        if key == "deleted_file" and (mod := _horizon_mod_from_relpath(val)) and mod not in mod_decls:
          deleted.add(mod)
        elif key == "modified_file" and (mod := _horizon_mod_from_relpath(val)):
          deleted.discard(mod)
          mod_decls.setdefault(mod, [])
        elif key in ("schema", "base_sha", "delta_tip_sha"):
          meta[key] = val if key == "schema" else val.lower()
      continue
    if len(p7 := ln.split("\t", 6)) == 7:
      layer, kind, fqn, mod, ls, _, sig = p7
      if layer != "PaperLib" or not mod:
        continue
    elif len(p5 := ln.split("\t", 4)) == 5 and p5[2]:
      kind, fqn, mod, ls, sig = p5
    else:
      continue
    deleted.discard(mod)
    mod_decls.setdefault(mod, []).append((kind, fqn, mod, int(ls) if ls.isdigit() else 1, sig))

  valid = (
      meta.get("schema") == SHARED_DELTA_SCHEMA_VERSION
      and _HEX_SHA_RE.match(meta.get("base_sha", ""))
      and _HEX_SHA_RE.match(meta.get("delta_tip_sha", ""))
  )
  if not valid:
    return meta, {}, set()
  if len(_PARSED_SCHEMA1_DELTA_CACHE) >= 4:
    _PARSED_SCHEMA1_DELTA_CACHE.pop(next(iter(_PARSED_SCHEMA1_DELTA_CACHE)), None)
  _PARSED_SCHEMA1_DELTA_CACHE[ckey] = (dict(meta), {m: list(r) for m, r in mod_decls.items()}, set(deleted))
  return meta, mod_decls, deleted


def resolve_shared_delta_index_candidates(repo_root: Path, index_path: Path | None = None) -> list[Path]:
  cands = [Path(os.path.abspath(repo_root / DEFAULT_SHARED_DELTA_REL))]
  if (parent := _parent_repo_from_worktree(repo_root)) is not None:
    cands.append(Path(os.path.abspath(parent / DEFAULT_SHARED_DELTA_REL)))
  if index_path is not None:
    cands.append(Path(os.path.abspath(Path(os.path.abspath(index_path)).parent / "horizon_decl_delta.tsv")))
    try:
      cands.append(Path(os.path.abspath(index_path.resolve().parent / "horizon_decl_delta.tsv")))
    except OSError:
      pass
  out, seen = [], set()
  for p in cands:
    if (key := os.path.realpath(p) if p.exists() else str(p)) not in seen:
      seen.add(key)
      out.append(p)
  return out


def _apply_horizon_status_at_commit(
    repo_root: Path, commit_sha: str, am_rels: Sequence[str], del_rels: Sequence[str],
    mod_decls: dict[str, list[_DeclRow5]], deleted_mods: set[str],
) -> None:
  for rel in del_rels:
    if mod := _horizon_mod_from_relpath(rel):
      mod_decls.pop(mod, None)
      deleted_mods.add(mod)
  am_items = [(rel, mod) for rel in sorted(set(am_rels)) if (mod := _horizon_mod_from_relpath(rel))]
  for i in range(0, len(am_items), 256):
    chunk = am_items[i : i + 256]
    specs = "".join(f"{commit_sha}:{rel}\n" for rel, _ in chunk).encode("utf-8", "surrogateescape")
    try:
      proc = subprocess.run(
          ["git", "--no-optional-locks", "-C", str(repo_root), "cat-file", "--batch"],
          input=specs, capture_output=True, check=False,
      )
    except OSError:
      return
    if proc.returncode != 0:
      continue
    buf, pos = proc.stdout, 0
    for _, mod in chunk:
      if (nl := buf.find(b"\n", pos)) < 0:
        break
      hdr, pos = buf[pos:nl].decode("utf-8", "replace"), nl + 1
      if hdr.endswith(" missing"):
        mod_decls.pop(mod, None)
        deleted_mods.add(mod)
        continue
      hparts = hdr.rsplit(" ", 2)
      if len(hparts) < 3 or not hparts[2].isdigit():
        break
      sz = int(hparts[2])
      src = buf[pos : pos + sz].decode("utf-8", errors="replace")
      pos += sz + 1
      deleted_mods.discard(mod)
      mod_decls[mod] = [(k, f, dm, ln, sg) for _, k, f, dm, ln, sg in parse_lean_file_text(src, "PaperLib", mod)[1]]


def _apply_horizon_diff_tree(
    repo_root: Path, from_sha: str, to_sha: str,
    mod_decls: dict[str, list[_DeclRow5]], deleted_mods: set[str],
) -> bool:
  am_rels, del_rels = _git_diff_tree_horizon_status(repo_root, from_sha, to_sha)
  if am_rels or del_rels:
    _apply_horizon_status_at_commit(repo_root, to_sha, am_rels, del_rels, mod_decls, deleted_mods)
    return True
  return False


def _cache_sidecar_paths(repo_root: Path, index_path: Path) -> tuple[Path | None, Path | None, bool]:
  abs_idx = Path(os.path.abspath(index_path))
  local_def = Path(os.path.abspath(repo_root / DEFAULT_INDEX_REL))
  parent = _parent_repo_from_worktree(repo_root)
  def_pair = (Path(os.path.abspath(repo_root / DEFAULT_COMMIT_REL)), Path(os.path.abspath(repo_root / DEFAULT_DELTA_REL)))
  if abs_idx == local_def or (parent is not None and abs_idx == Path(os.path.abspath(parent / DEFAULT_INDEX_REL))):
    return *def_pair, True
  if abs_idx.parent == Path(os.path.abspath(repo_root / ".lake")):
    return abs_idx.with_suffix(".commit"), abs_idx.with_suffix(".delta.tsv"), False
  if abs_idx.name == "horizon_decl_index.tsv" and (
      not local_def.exists() or os.path.realpath(local_def) == os.path.realpath(abs_idx)
  ):
    return *def_pair, False
  return None, None, False


def _collect_worktree_dirty_horizon(repo_root: Path, include_worktree: bool) -> tuple[list[tuple[str, Path]], set[str]]:
  if not include_worktree:
    return [], set()
  rc, out = _git_run_bytes(repo_root, ["status", "--porcelain=v1", "-z", "-uall", "--", "PaperLib/"])
  dirty_rels: set[str] = set()
  if rc == 0:
    entries, i = out.split(b"\x00"), 0
    while i < len(entries):
      ent = entries[i]
      i += 1
      if len(ent) < 4:
        continue
      if _horizon_mod_from_relpath(p1 := ent[3:].decode("utf-8", "surrogateescape")):
        dirty_rels.add(p1)
      if (ent[:1] in (b"R", b"C") or ent[1:2] in (b"R", b"C")) and i < len(entries):
        if _horizon_mod_from_relpath(p2 := entries[i].decode("utf-8", "surrogateescape")):
          dirty_rels.add(p2)
        i += 1
  else:
    dirty_rels = set(_git_z_horizon_paths(repo_root, ["diff", "--name-only", "-z", "HEAD", "--", "PaperLib/"])) | set(
        _git_z_horizon_paths(repo_root, ["ls-files", "--others", "--exclude-standard", "-z", "--", "PaperLib/"])
    )
  d_files, d_mods = [], set()
  for rel in sorted(dirty_rels):
    if mod := _horizon_mod_from_relpath(rel):
      d_mods.add(mod)
      if (fp := repo_root / rel).is_file():
        d_files.append((mod, fp))
  d_files.sort(key=lambda x: x[0])
  return d_files, d_mods


def _resolve_horizon_delta_state(
    repo_root: Path, index_path: Path, *, include_worktree: bool = True
) -> _DeltaState:
  """Computes `(delta_files, cached_decls, delta_mods, idx_mtime_ns, git_exact)`."""
  try:
    resolved_idx, idx_mtime_ns, base_id = _index_identity(index_path)
  except OSError:
    return [], [], set(), 0, False

  if head_sha := _git_rev_parse_head(repo_root):
    local_cp, local_dp, is_ws_def = _cache_sidecar_paths(repo_root, index_path)
    abs_idx = Path(os.path.abspath(index_path))
    target_sha, local_mb = _git_resolve_freshest_target(repo_root, head_sha)

    def _assemble(mod_decls: dict[str, list[_DeclRow5]], deleted_mods: set[str]) -> _DeltaState:
      dirty_files, dirty_mods = _collect_worktree_dirty_horizon(repo_root, include_worktree)
      if local_mb and local_mb != head_sha:
        loc_am, loc_del = _git_diff_tree_horizon_status(repo_root, local_mb, head_sha)
        if loc_am or loc_del:
          mod_decls, deleted_mods = dict(mod_decls), set(deleted_mods)
          _apply_horizon_status_at_commit(repo_root, head_sha, loc_am, loc_del, mod_decls, deleted_mods)
      live_d = {m for m, _ in dirty_files}
      del_d = dirty_mods - live_d
      _LAST_DELTA_MOD_STATE[(str(repo_root), str(resolved_idx))] = (
          frozenset((set(mod_decls) - del_d) | live_d),
          frozenset((set(deleted_mods) - live_d) | del_d),
          target_sha, head_sha,
      )
      cached = [row for mod, rows in mod_decls.items() if mod not in dirty_mods for row in rows]
      return dirty_files, cached, set(mod_decls) | set(deleted_mods) | dirty_mods, idx_mtime_ns, True

    # 1. Local (or parent-worktree) `.commit` + `.delta.tsv` cache.
    local_sha = _read_sha_file(local_cp) if local_cp else ""
    if local_dp and local_cp:
      cache_sha, cached, need_save = "", None, False
      if local_sha and _git_commit_exists(repo_root, local_sha):
        shared_fresh = local_sha != target_sha and any(
            (sl := load_horizon_decl_delta_tsv(sc)) is not None and sl[0].get("delta_tip_sha") == target_sha
            for sc in resolve_shared_delta_index_candidates(repo_root, index_path)
        )
        if not shared_fresh:
          cache_sha, need_save = local_sha, local_sha != target_sha
          if local_sha == target_sha:
            cached = _load_delta_cache(_short_sha_delta_path(local_dp.parent, target_sha), target_sha, base_id)
          cached = cached or _load_delta_cache(local_dp, local_sha, base_id)
      elif is_ws_def and not local_sha and (parent := _parent_repo_from_worktree(repo_root)):
        if (p_sha := _read_sha_file(parent / DEFAULT_COMMIT_REL)) and _git_commit_exists(repo_root, p_sha):
          cache_sha, need_save = p_sha, True
          cached = _load_delta_cache(parent / DEFAULT_DELTA_REL, p_sha, base_id)
      if cached is not None:
        base_sha, mod_decls, deleted_mods = cached
        if cache_sha != target_sha:
          changed = _apply_horizon_diff_tree(repo_root, cache_sha, target_sha, mod_decls, deleted_mods)
          if changed and cache_sha == local_sha and _HEX_SHA_RE.match(base_sha):
            f_am, f_del = _git_diff_tree_horizon_status(repo_root, base_sha, target_sha)
            keep_am = {m for r in f_am if (m := _horizon_mod_from_relpath(r))}
            mod_decls = {m: r for m, r in mod_decls.items() if m in keep_am}
            deleted_mods = {m for r in f_del if (m := _horizon_mod_from_relpath(r))}
        if need_save:
          _save_delta_cache(
              local_dp, local_cp, head_sha=target_sha, base_sha=base_sha, base_id=base_id,
              mod_decls=mod_decls, deleted_mods=deleted_mods, resolved_idx=resolved_idx,
          )
        return _assemble(mod_decls, deleted_mods)

    # 2. Resolve baked `base_sha` from `.commit` sidecars, TSV header, or `baked_head`.
    cand_shas = [local_sha] if local_sha else []
    for ic in dict.fromkeys((abs_idx, resolved_idx)):
      if (cp := ic.with_suffix(".commit")) != local_cp and not ic.with_suffix(".delta.tsv").is_file():
        cand_shas.append(_read_sha_file(cp))
    cand_shas.extend((
        _read_baked_commit_from_tsv_header(index_path),
        _read_sha_file(resolved_idx.parent / "baked_head"),
        _read_sha_file(repo_root / ".lake/baked_head"),
    ))
    base_sha = next((c for c in cand_shas if c and _git_commit_exists(repo_root, c)), "")
    extra_sha = ""
    if base_sha and base_sha == local_sha:
      res_cp = resolved_idx.with_suffix(".commit")
      under = (
          _read_sha_file(res_cp) if res_cp != local_cp and not resolved_idx.with_suffix(".delta.tsv").is_file() else ""
      ) or _read_baked_commit_from_tsv_header(index_path)
      if under and under != base_sha and _git_commit_exists(repo_root, under):
        extra_sha = under

    if base_sha:
      eff_base = extra_sha or base_sha
      mem_hit = _INMEM_DELTA_CACHE.get((str(resolved_idx), base_id, eff_base, target_sha))
      if mem_hit is None and local_dp is not None:
        ds = _load_delta_cache(_short_sha_delta_path(local_dp.parent, target_sha), target_sha, base_id)
        if ds is not None and ds[0] == eff_base:
          mem_hit = ds
      if mem_hit is not None:
        return _assemble(dict(mem_hit[1]), set(mem_hit[2]))

      # 2b. Shared `.lake/horizon_decl_delta.tsv`.
      best_s1: tuple[int, bool, dict[str, list[_DeclRow5]], set[str], list[str], list[str]] | None = None
      for s1_p in resolve_shared_delta_index_candidates(repo_root, index_path):
        if (loaded := load_horizon_decl_delta_tsv(s1_p)) is None:
          continue
        s1_meta, s1_decls, s1_del = loaded
        s1_tip = s1_meta.get("delta_tip_sha", "")
        if s1_meta.get("schema") != SHARED_DELTA_SCHEMA_VERSION:
          _warn_delta_once(s1_p, f"ignoring delta index {s1_p} (unsupported schema)")
          continue
        if s1_meta.get("base_sha") != eff_base:
          _warn_delta_once(s1_p, f"ignoring stale delta index {s1_p} (base_sha mismatch)")
          continue
        if not _git_commit_exists(repo_root, s1_tip):
          _warn_delta_once(s1_p, f"ignoring delta index {s1_p} (tip {s1_tip[:12]} missing)")
          continue
        s1_anc = _git_is_ancestor(repo_root, s1_tip, target_sha)
        if not s1_anc:
          mb_tip = _git_merge_base(repo_root, s1_tip, target_sha)
          if not mb_tip or not _git_is_ancestor(repo_root, eff_base, mb_tip):
            continue
        tr_am, tr_del = ([], []) if s1_tip == target_sha else _git_diff_tree_horizon_status(repo_root, s1_tip, target_sha)
        cost = len(tr_am) + len(tr_del)
        if best_s1 is None or (cost, not s1_anc) < (best_s1[0], not best_s1[1]):
          best_s1 = (cost, s1_anc, s1_decls, s1_del, tr_am, tr_del)
        if cost == 0 and s1_anc:
          break

      full_diff: tuple[list[str], list[str]] | None = None
      if best_s1 is not None and not best_s1[1]:
        full_diff = _git_diff_tree_horizon_status(repo_root, eff_base, target_sha)
        if len(best_s1[4]) > len(full_diff[0]):
          best_s1 = None

      if best_s1 is not None:
        _, _, mod_decls, deleted_mods, tr_am, tr_del = best_s1
        if tr_am or tr_del:
          f_am, f_del = full_diff or _git_diff_tree_horizon_status(repo_root, eff_base, target_sha)
          full_am = {m for r in f_am if (m := _horizon_mod_from_relpath(r))}
          _apply_horizon_status_at_commit(
              repo_root, target_sha, [r for r in tr_am if _horizon_mod_from_relpath(r) in full_am],
              tr_del, mod_decls, deleted_mods,
          )
          mod_decls = {m: r for m, r in mod_decls.items() if m in full_am}
          deleted_mods = {m for r in f_del if (m := _horizon_mod_from_relpath(r))}
          if missing := [r for r in f_am if _horizon_mod_from_relpath(r) not in mod_decls]:
            _apply_horizon_status_at_commit(repo_root, target_sha, missing, (), mod_decls, deleted_mods)
        _save_delta_cache(
            None, None, head_sha=target_sha, base_sha=eff_base, base_id=base_id,
            mod_decls=mod_decls, deleted_mods=deleted_mods, resolved_idx=resolved_idx,
        )
        return _assemble(mod_decls, deleted_mods)

      mod_decls, deleted_mods = {}, set()
      if extra_sha:
        _apply_horizon_diff_tree(repo_root, base_sha, extra_sha, mod_decls, deleted_mods)
        _apply_horizon_diff_tree(repo_root, extra_sha, target_sha, mod_decls, deleted_mods)
      elif base_sha != target_sha:
        c_am, c_del = full_diff or _git_diff_tree_horizon_status(repo_root, base_sha, target_sha)
        if c_am or c_del:
          _apply_horizon_status_at_commit(repo_root, target_sha, c_am, c_del, mod_decls, deleted_mods)
      _save_delta_cache(
          local_dp, local_cp, head_sha=target_sha, base_sha=eff_base, base_id=base_id,
          mod_decls=mod_decls, deleted_mods=deleted_mods, resolved_idx=resolved_idx,
      )
      return _assemble(mod_decls, deleted_mods)

  # 3. Non-git workspace or unattributed index: `mtime` delta fallback.
  mh_root = repo_root / "PaperLib"
  if not mh_root.is_dir():
    return [], [], set(), idx_mtime_ns, False
  pfx_len = len(str(mh_root).rstrip("/")) + 1
  delta_files: list[tuple[str, Path]] = []
  for fstr in _collect_lean_files(mh_root, skip_meta=True):
    try:
      if os.lstat(fstr).st_mtime_ns > idx_mtime_ns:
        delta_files.append(("PaperLib." + fstr[pfx_len:-5].replace("/", "."), Path(fstr)))
    except OSError:
      continue
  delta_files.sort(key=lambda x: x[0])
  return delta_files, [], {m for m, _ in delta_files}, idx_mtime_ns, False


def _horizon_mod_exists(repo_root: Path, mod: str, cache: dict[str, bool]) -> bool:
  if (hit := cache.get(mod)) is not None:
    return hit
  parts = split_lean_name(mod)
  cache[mod] = ok = bool(parts[:1] == ["PaperLib"] and repo_root.joinpath(*parts).with_suffix(".lean").is_file())
  return ok


def _compute_layer_topics(
    layer: str, layer_files: Sequence[str], layer_root: Path, fanin: dict[str, int],
    *, include_depth2_leaves: bool = False,
) -> list[tuple[str, str, int, int, int, str]]:
  """Returns sorted `(area, subarea, file_cnt, subdir_cnt, fanin_sum, top_mods_csv)`."""
  grouped: dict[tuple[str, str], list[tuple[str, int]]] = defaultdict(list)
  subdirs: dict[tuple[str, str], set[str]] = defaultdict(set)
  root_pfx = str(layer_root).rstrip("/") + "/"
  depth2: list[tuple[str, str, int]] = []

  for fstr in layer_files:
    if not fstr.startswith(root_pfx):
      continue
    rel = fstr[len(root_pfx) :]
    parts = rel.split("/")
    if len(parts) < 2 or (layer == "PaperLib" and parts[0] == "Meta"):
      continue
    fi = fanin.get(f"{layer}.{rel.removesuffix('.lean').replace('/', '.')}", 0)
    if len(parts) == 2:
      if include_depth2_leaves:
        depth2.append((parts[0], parts[1][:-5], fi))
      continue
    key = (parts[0], parts[1])
    if len(parts) >= 4:
      subdirs[key].add(parts[2])
    grouped[key].append(("/".join(parts[2:])[:-5], fi))

  for area, stem, fi in depth2:
    if (area, stem) in grouped:
      grouped[(area, stem)].append((f"{stem}.lean", fi))
    else:
      grouped[(area, "(root)")].append((stem, fi))

  rows: list[tuple[str, str, int, int, int, str]] = []
  for (area, sub), items in sorted(grouped.items()):
    ranked = sorted(items, key=lambda x: (-x[1], x[0] not in ("Basic", "Defs"), x[0].count("/"), x[0]))
    top_csv = ",".join(f"{t}({fi})" if fi > 0 else t for t, fi in ranked[:5])
    rows.append((area, sub, len(items), len(subdirs.get((area, sub), ())), sum(fi for _, fi in items), top_csv))
  return rows


def strip_root_lib_namespace(fqn: str) -> str:
  if "." in fqn:
    head, tail = fqn.split(".", 1)
    if tail and head.lower() in _TRANSPARENT_ROOT_NS_LOWER:
      return tail
  return fqn


_MATH_SYNONYM_MAP: dict[str, tuple[str, ...]] = {
    k: (b if k == a else a,)
    for a, b in (
        ("kldiv", "kullbackleibler"), ("wasserstein", "kantorovich"), ("gagliardo", "slobodeckij"),
        ("moreau", "proximal"), ("cheeger", "isoperimetric"), ("renyidiv", "renyidivergence"),
        ("shannonentropy", "entropy"),
    )
    for k in (a, b)
}

# Ordered longest-symbol-first so `ℝ≥0∞` matches before `ℝ≥0` before `ℝ`, `→ₗᵢ` before `→ₗ`, etc.
UNICODE_MATHLIB_SYMBOL_ALIASES: tuple[tuple[str, str], ...] = (
    ("ℝ≥0∞", "ENNReal"), ("ℝ≥0", "NNReal"),
    ("→ₗᵢ", "LinearIsometry"), ("≃ₗᵢ", "LinearIsometryEquiv"),
    ("→L", "ContinuousLinearMap"), ("≃L", "ContinuousLinearEquiv"),
    ("→ₗ", "LinearMap"), ("≃ₗ", "LinearEquiv"),
    ("→+*", "RingHom"), ("≃+*", "RingEquiv"),
    ("→ₐ", "AlgHom"), ("≃ₐ", "AlgEquiv"),
    ("→*", "MonoidHom"), ("≃*", "MulEquiv"),
    ("→+", "AddMonoidHom"), ("≃+", "AddEquiv"),
    ("→ₜ", "ContinuousMap"), ("≃ₜ", "Homeomorph"),
    ("≃ᵐ", "MeasurableEquiv"), ("≃ᵢ", "IsometryEquiv"),
    ("∫⁻", "lintegral"), ("∑'", "tsum"), ("∏'", "tprod"),
    ("=ᶠ", "EventuallyEq"), ("≤ᶠ", "EventuallyLE"), ("∀ᶠ", "Eventually"), ("∃ᶠ", "Frequently"),
    ("⊗ₜ", "tmul"),
    ("ℝ", "Real"), ("ℂ", "Complex"), ("ℚ", "Rat"), ("ℤ", "Int"), ("ℕ", "Nat"),
    ("‖", "norm"), ("∫", "integral"), ("∑", "sum"), ("∏", "prod"), ("⟪", "inner"),
    ("𝓝", "nhds"), ("∂", "frontier"), ("⨆", "iSup"), ("⨅", "iInf"),
    ("⋃", "iUnion"), ("⋂", "iInter"), ("⊗", "TensorProduct"), ("⨁", "DirectSum"),
)
MATHLIB_TYPE_IDENT_ALIASES: dict[str, str] = {
    **{k: k for k in (
        "ennreal nnreal real complex rat int nat continuouslinearmap continuouslinearequiv "
        "linearmap linearequiv linearisometry linearisometryequiv ringhom ringequiv alghom "
        "algequiv monoidhom mulequiv addmonoidhom addequiv continuousmap homeomorph "
        "measurableequiv isometryequiv norm nnnorm enorm integral lintegral tsum tprod inner "
        "nhds frontier eventuallyeq eventuallyle eventually frequently tensorproduct directsum"
    ).split()},
    "setintegral": "integral", "setlintegral": "lintegral", "finset.sum": "sum", "finset.prod": "prod",
}
_TYPE_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_TYPE_STOP_IDENTS = frozenset((
    "type sort prop fun forall let have match with if then else by do in where true false "
    "and or not iff eq ne le lt ge gt of mk to val fst snd some none inst self outparam "
    "semioutparam autoparam optparam paperlib tauceti cslib cslibfrontier mathlib root _root_"
).split())
_ARROW_MOD_TAILS = ("L", "ₗ", "+*", "*", "+", "ₐ", "ₜ", "ₘ", "ₙ", "ₚ", "ₛ", "ᵢ", "ᶜ", "ᵒ")
_CLOSE_BRACKET = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}


def _is_plain_implication_arrow(s: str, i: int) -> int:
  """Returns arrow length (1 or 2) iff `s[i:]` starts a plain `→` / `->` arrow, else 0."""
  n = len(s)
  if s[i] == "→":
    if i + 1 < n:
      nxt = s[i + 1]
      if any(s.startswith(t, i + 1) for t in _ARROW_MOD_TAILS):
        return 0
      if not nxt.isspace() and nxt not in "([{⦃∀∃¬‖⟪" and (
          nxt.isalpha() or nxt in "₀₁₂ᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ_["
      ):
        return 0
    return 1
  if s[i : i + 2] == "->":
    if i + 2 < n and (any(s.startswith(t, i + 2) for t in _ARROW_MOD_TAILS) or s[i + 2] in "₀₁₂ᵇ_["):
      return 0
    return 2
  return 0


def _split_depth0_arrows(expr: str) -> list[str]:
  parts: list[str] = []
  depth = inner = start = i = 0
  norm_open = False
  while i < len(expr):
    ch = expr[i]
    if ch in "([{⦃":
      depth += 1
    elif ch in ")]}⦄":
      depth = max(0, depth - 1)
    elif ch == "⟪":
      inner += 1
    elif ch == "⟫":
      inner = max(0, inner - 1)
    elif ch == "‖" and not (depth or inner):
      norm_open = not norm_open
    elif not (depth or inner or norm_open) and (alen := _is_plain_implication_arrow(expr, i)):
      if seg := expr[start:i].strip():
        parts.append(seg)
      i += alen
      start = i
      continue
    i += 1
  if tail := expr[start:].strip():
    parts.append(tail)
  return parts


def _parse_binder_group_type(grp: str) -> str:
  inner = grp.strip()
  is_inst = len(inner) >= 2 and inner[0] == "[" and inner[-1] == "]"
  body = inner[1:-1].strip() if (len(inner) >= 2 and inner[0] in "([{⦃" and inner[-1] in ")]}⦄") else inner
  depth = 0
  for i, ch in enumerate(body):
    if ch in "([{⦃":
      depth += 1
    elif ch in ")]}⦄":
      depth = max(0, depth - 1)
    elif depth == 0 and ch == ":" and body[i + 1 : i + 2] != "=" and (i == 0 or body[i - 1] != ":"):
      return body[i + 1 :].strip()
  return body if is_inst else ""


def _peel_leading_forall(expr: str, hyps_out: list[str]) -> str:
  cur = expr.strip()
  while True:
    if cur.startswith("∀"):
      rest = cur[1:].lstrip()
    elif cur.startswith("forall") and (len(cur) == 6 or not cur[6].isalnum()):
      rest = cur[6:].lstrip()
    else:
      return cur
    depth, comma_idx, start_b, open_ch = 0, -1, -1, ""
    binders: list[str] = []
    for i, ch in enumerate(rest):
      if depth == 0 and ch == ",":
        comma_idx = i
        break
      if ch in "([{⦃":
        if depth == 0:
          start_b, open_ch = i, ch
        depth += 1
      elif ch in ")]}⦄":
        depth = max(0, depth - 1)
        if depth == 0 and start_b >= 0 and ch == _CLOSE_BRACKET.get(open_ch):
          binders.append(rest[start_b : i + 1])
          start_b = -1
    if comma_idx < 0:
      return cur
    hyps_out.extend(bt for b in binders if (bt := _parse_binder_group_type(b)))
    if not binders and ":" in (raw_b := rest[:comma_idx].strip()):
      hyps_out.append(raw_b.split(":", 1)[1].strip())
    cur = rest[comma_idx + 1 :].strip()


def split_lean_signature(sig: str) -> tuple[list[str], str]:
  """Splits a Lean declaration signature into `(hypothesis_types, conclusion_type)`."""
  s = sig.strip().removesuffix("…").rstrip()
  if not s:
    return [], ""
  hyps: list[str] = []
  n, i, ret_type = len(s), 0, ""
  while i < n:
    while i < n and s[i].isspace():
      i += 1
    if i >= n:
      break
    if s[i] in "([{⦃":
      depth, j = 1, i + 1
      while j < n and depth > 0:
        depth += (s[j] in "([{⦃") - (s[j] in ")]}⦄")
        j += 1
      if bt := _parse_binder_group_type(s[i:j]):
        hyps.append(bt)
      i = j
    elif s[i] == ":" and s[i + 1 : i + 2] != "=":
      ret_type = s[i + 1 :].strip()
      break
    elif s.startswith("extends", i) and (i + 7 >= n or s[i + 7].isspace()):
      depth, seg_s = 0, i + 7
      for j in range(i + 7, n):
        if s[j] in "([{⦃":
          depth += 1
        elif s[j] in ")]}⦄":
          depth = max(0, depth - 1)
        elif depth == 0 and s[j] == ",":
          if ext := s[seg_s:j].strip():
            hyps.append(ext)
          seg_s = j + 1
        elif depth == 0 and s[j] == ":" and s[j + 1 : j + 2] != "=":
          if ext := s[seg_s:j].strip():
            hyps.append(ext)
          ret_type = s[j + 1 :].strip()
          break
      else:
        if ext := s[seg_s:n].strip():
          hyps.append(ext)
      break
    else:
      ret_type = s[i:].strip()
      break

  if not ret_type:
    return hyps, ""
  cur = ret_type
  for _ in range(16):
    cur = _peel_leading_forall(cur, hyps)
    segs = _split_depth0_arrows(cur)
    if len(segs) <= 1 or segs[-1] == cur:
      break
    hyps.extend(segs[:-1])
    cur = segs[-1]
  return hyps, _peel_leading_forall(cur, hyps)


def extract_type_expr_constants(expr: str) -> set[str]:
  """Extracts canonical lowercase type/operator constants (with Unicode<->Mathlib aliases)."""
  if not expr:
    return set()
  out: set[str] = set()
  work = expr
  for sym, canon in UNICODE_MATHLIB_SYMBOL_ALIASES:
    if sym in work:
      out.add(canon.lower())
      if len(sym) >= 2 and sym[0] in "→≃∫∑∏=≤∀∃⊗":
        work = work.replace(sym, " ")
  if "C(" in work:
    out.add("continuousmap")
  for m in _TYPE_IDENT_RE.finditer(work):
    if not (raw_id := strip_root_lib_namespace(m.group(0))):
      continue
    if a1 := MATHLIB_TYPE_IDENT_ALIASES.get(raw_id.lower()):
      out.add(a1)
    segs = raw_id.split(".")
    last = segs[-1]
    last_l = last.lower()
    if a2 := MATHLIB_TYPE_IDENT_ALIASES.get(last_l):
      out.add(a2)
    if last_l in _TYPE_STOP_IDENTS:
      continue
    if len(segs) == 1 and (
        (len(last) <= 3 and last[0].islower())
        or (last[0] == "h" and len(last) <= 5 and (len(last) == 1 or last[1].isupper() or last[1].isdigit() or last[1] == "_"))
    ):
      continue
    if len(last_l) >= 2 and (last[0].isupper() or len(last_l) >= 4 or len(segs) >= 2):
      out.add(last_l)
    if len(segs) >= 2 and len(last_l) >= 2 and segs[-2].lower() not in _TYPE_STOP_IDENTS:
      out.add(f"{segs[-2].lower()}.{last_l}")
  return out


def extract_signature_type_tokens(sig: str, max_per_side: int = 20) -> set[str]:
  if not sig:
    return set()
  hyps, concl = split_lean_signature(sig)
  toks: set[str] = set()
  for pfx, raw_set in (
      ("c:", extract_type_expr_constants(concl) if concl else set()),
      ("h:", {c for h in hyps for c in extract_type_expr_constants(h)}),
  ):
    chosen = sorted(raw_set, key=lambda x: (-len(x), x))[:max_per_side] if len(raw_set) > max_per_side else raw_set
    toks.update(pfx + c for c in chosen)
  return toks


def _fanin_rank_bonus(fanin: int, carriers_mode: bool = False) -> float:
  return (38.0 if carriers_mode else 25.0) * math.log1p(max(0, fanin))


def _extract_index_tokens(fqn: str, mod: str, doc_tokens: Sequence[str] = ()) -> set[str]:
  toks: set[str] = set()
  fqn_parts = fqn.split(".")
  short = fqn_parts[-1]
  short_l, short_clean = short.lower(), short.replace("_", "").lower()
  if short_l:
    toks.add("=" + short_l)
  for s in (short_l, short_clean):
    if len(s) >= 2:
      toks.add(s)
  if len(words := [w for w in _CAMEL_BOUNDARY_RE.split(short) if w]) > 1:
    for i, w in enumerate(words):
      if len(wl := w.lower()) >= 2:
        toks.add(wl)
      if i > 0 and len(suf := "".join(words[i:]).lower()) >= 3:
        toks.add(suf)
  for seg in fqn_parts[:-1]:
    if (sl := seg.lower()) not in _TRANSPARENT_ROOT_NS_LOWER:
      if len(sl) >= 2:
        toks.add(sl)
      toks.update(wl for w in _CAMEL_BOUNDARY_RE.split(seg) if len(wl := w.lower()) >= 3)
  for seg in mod.split(".")[1:]:
    if len(sl := seg.lower()) >= 3:
      toks.add(sl)
    toks.update(wl for w in _CAMEL_BOUNDARY_RE.split(seg) if len(wl := w.lower()) >= 3)
  toks.update(dt for dt in doc_tokens if len(dt) >= 4)
  return toks


def _int_to_b36(n: int) -> str:
  if n == 0:
    return "0"
  digits, chars = "0123456789abcdefghijklmnopqrstuvwxyz", []
  while n:
    n, r = divmod(n, 36)
    chars.append(digits[r])
  return "".join(reversed(chars))


def _bisect_tok_prefix(mm: mmap.mmap, tok_start: int, tok_end: int, prefix: bytes) -> int:
  lo, hi = tok_start, tok_end
  while lo < hi:
    ls = mm.rfind(b"\n", tok_start, (lo + hi) // 2)
    ls = tok_start if ls < 0 else ls + 1
    if (tab := mm.find(b"\t", ls, tok_end)) < 0:
      break
    if mm[ls:tab] < prefix:
      nl = mm.find(b"\n", tab, tok_end)
      lo = tok_end if nl < 0 else nl + 1
    else:
      hi = ls
  return lo


def _lookup_tok_offsets_ex(
    mm: mmap.mmap, tok_start: int, tok_end: int, token_lower: str, *,
    exact_only: bool = False, carriers_end: int = 0, layers: set[str] | None = None,
    max_offsets: int = 4000, max_prefix_keys: int = 192,
) -> tuple[list[int], bool, set[str], int]:
  """Looks up `(offsets, any_truncated, truncated_layers, total_available)` in stratified `#TOK`/`#TYPE_TOK`."""
  if tok_start >= tok_end or not token_lower:
    return [], False, set(), 0
  key_b = token_lower.encode("utf-8")
  pos = _bisect_tok_prefix(mm, tok_start, tok_end, key_b)
  wanted = [
      sc for sc in _STRATUM_ORDER
      if (not carriers_end or _STRATUM_META[sc][1]) and (layers is None or _STRATUM_META[sc][0] in layers)
  ]
  per_sc: dict[str, list[int]] = {sc: [] for sc in wanted}
  per_seen: dict[str, set[int]] = {sc: set() for sc in wanted}
  collect_cap = max(_TOK_STRATUM_CAP, max_offsets)
  truncated, trunc_layers, total_avail, keys_read = False, set(), 0, 0

  while pos < tok_end and keys_read < max_prefix_keys:
    nl = mm.find(b"\n", pos, tok_end)
    le = tok_end if nl < 0 else nl
    if (tab := mm.find(b"\t", pos, le)) < 0:
      break
    cur_key = mm[pos:tab]
    if (cur_key != key_b) if exact_only else (not cur_key.startswith(key_b)):
      break
    keys_read += 1
    for seg_b in mm[tab + 1 : le].split(b";"):
      if len(seg_b) < 4 or seg_b[2:3] != b":":
        continue
      sc = seg_b[:2].decode("ascii", "ignore")
      if (bucket := per_sc.get(sc)) is None:
        continue
      body_b = seg_b[3:]
      if seg_trunc := body_b.endswith(b"+"):
        truncated = True
        trunc_layers.add(_STRATUM_META[sc][0])
        body_b = body_b[:-1]
      if not body_b:
        continue
      items = body_b.decode("ascii").split(",")
      total_avail += len(items) + (_TOK_STRATUM_CAP if seg_trunc else 0)
      if len(bucket) >= collect_cap:
        truncated = True
        trunc_layers.add(_STRATUM_META[sc][0])
        continue
      bseen = per_seen[sc]
      for item in items:
        off = int(item, 36)
        if (not carriers_end or off < carriers_end) and off not in bseen:
          bseen.add(off)
          bucket.append(off)
          if len(bucket) >= collect_cap:
            if len(items) > len(bucket):
              truncated = True
              trunc_layers.add(_STRATUM_META[sc][0])
            break
    pos = le + 1

  if not exact_only and keys_read >= max_prefix_keys:
    truncated = True
    trunc_layers.update(layers if layers is not None else LAYER_ORDER)

  nonempty = [sc for sc in wanted if per_sc[sc]]
  if not nonempty:
    return [], truncated, trunc_layers, total_avail

  total_collected = sum(len(per_sc[sc]) for sc in nonempty)
  if total_collected <= max_offsets:
    merged = list(dict.fromkeys(off for sc in nonempty for off in per_sc[sc]))
    return merged, truncated, trunc_layers, max(total_avail, len(merged))

  # Fair water-filling quota across all non-empty `(layer, is_carrier)` strata.
  rem, quotas, active = max(1, max_offsets), {sc: 0 for sc in nonempty}, list(nonempty)
  while active and rem > 0:
    share, nxt, progressed = max(1, rem // len(active)), [], False
    for sc in active:
      take = min(len(per_sc[sc]) - quotas[sc], share, rem) if rem > 0 else 0
      if take > 0:
        quotas[sc] += take
        rem -= take
        progressed = True
      if quotas[sc] < len(per_sc[sc]):
        nxt.append(sc)
    if not progressed:
      break
    active = nxt

  merged_out, mseen = [], set()
  for sc in nonempty:
    q, b = quotas[sc], per_sc[sc]
    if q < len(b):
      truncated = True
      trunc_layers.add(_STRATUM_META[sc][0])
    for off in b[:q]:
      if off not in mseen:
        mseen.add(off)
        merged_out.append(off)
  return merged_out, truncated, trunc_layers, max(total_avail, total_collected)


def _serialize_stratified_postings(strata_map: dict[str, list[str]], capped: set[str]) -> str:
  return ";".join(
      f"{sc}:{','.join(lst)}{'+' if sc in capped else ''}"
      for sc in _STRATUM_ORDER if (lst := strata_map.get(sc))
  )


def build_index(
    repo_root: Path, out_path: Path, *, layers: Sequence[str] = LAYER_ORDER, workers: int = 0
) -> dict[str, Any]:
  """Builds the precomputed declaration index TSV with stratified `#TOK` and `#TYPE_TOK`."""
  wanted = set(layers)
  tasks: list[tuple[str, str, str]] = []
  layer_files: dict[str, tuple[Path, list[str]]] = {}
  total_files = 0
  for layer, root in layer_roots(repo_root):
    if layer in wanted and root.is_dir():
      files = _collect_lean_files(root, skip_meta=(layer == "PaperLib"))
      total_files += len(files)
      layer_files[layer] = (root, files)
      tasks.extend((layer, str(root), f) for f in files)

  total_fanin: dict[str, int] = defaultdict(int)
  carriers: list[tuple[str, str, str, str, int, str, tuple[str, ...]]] = []
  proofs: list[tuple[str, str, str, str, int, str, tuple[str, ...]]] = []
  mh_revdeps: dict[str, list[tuple[str, int, bool]]] = defaultdict(list)

  if tasks:
    n_workers = workers if workers > 0 else min(32, max(1, os.cpu_count() or 4))
    chunk = max(32, min(256, len(tasks) // max(1, n_workers * 4)))
    batches = [tasks[i : i + chunk] for i in range(0, len(tasks), chunk)]

    def _consume(it: Iterable[Any]) -> None:
      for fi_part, decl_part, edge_part in it:
        for mod, cnt in fi_part.items():
          total_fanin[mod] += cnt
        for rec in decl_part:
          (carriers if rec[1] in CARRIER_KINDS else proofs).append(rec)
        for imp_cn, src_mod, lno, is_pub in edge_part:
          mh_revdeps[imp_cn].append((src_mod, lno, is_pub))

    if n_workers == 1 or len(batches) == 1:
      _consume(map(_index_batch_worker, batches))
    else:
      with ProcessPoolExecutor(max_workers=n_workers) as pool:
        _consume(pool.map(_index_batch_worker, batches))

  def _sort_key(r: tuple[str, str, str, str, int, str, tuple[str, ...]]) -> tuple[Any, ...]:
    fi = total_fanin.get(r[3], 0)
    return LAYER_RANK.get(r[0], 9), -round(25.0 * math.log1p(max(0, fi)), 6), -fi, KIND_RANK.get(r[1], 9), r[2], r[3], r[4]

  carriers.sort(key=_sort_key)
  proofs.sort(key=_sort_key)

  mh_root, mh_files = layer_files.get("PaperLib", (repo_root / "PaperLib", []))
  topic_rows = _compute_layer_topics("PaperLib", mh_files, mh_root, dict(total_fanin))
  utopic_rows = [
      (up, *row)
      for up in ("TauCeti", "Cslib", "CslibFrontier", "Mathlib") if up in layer_files
      for row in _compute_layer_topics(up, layer_files[up][1], layer_files[up][0], total_fanin, include_depth2_leaves=True)
  ]
  conjecture_rows = [rec[:6] for rec in carriers if _is_conjecture_decl(rec[2], rec[3], rec[5])]
  mega_rows = sorted(
      (thm, mod, m.citation.replace("\t", " ")[:140])
      for m in (lean_source.scan_repo_megatheorems(repo_root) if "PaperLib" in wanted else ())
      if (thm := m.theorem.replace("\t", " ").strip()) and (mod := m.module.replace("\t", " ").strip())
  )

  # Keep `out_path` un-resolved so `os.replace` swaps any symlink leaf without mutating a shared donor.
  out_dest = Path(os.path.abspath(out_path))
  out_dest.parent.mkdir(parents=True, exist_ok=True)
  tmp_path = out_dest.parent / f".{out_dest.name}.tmp.{os.getpid()}"
  hdr_placeholder = (
      b"#FORMAL_PAPERS_DECL_INDEX\tv3\ttopics_end=000000000000\tmeta_end=000000000000"
      b"\tcarriers_end=000000000000\ttok_start=000000000000\ttype_tok_start=000000000000\n"
  )
  postings: dict[str, dict[str, list[str]]] = defaultdict(dict)
  capped_toks: dict[str, set[str]] = defaultdict(set)
  type_postings: dict[str, dict[str, list[str]]] = defaultdict(dict)
  capped_type: dict[str, set[str]] = defaultdict(set)

  def _add_posting(
      tbl: dict[str, dict[str, list[str]]], cap_tbl: dict[str, set[str]], cap: int, tok: str, sc: str, b36: str
  ) -> None:
    smap = tbl[tok]
    if (lst := smap.get(sc)) is None:
      smap[sc] = [b36]
    elif len(lst) < cap:
      lst.append(b36)
    else:
      cap_tbl[tok].add(sc)

  def _write_decls(out: Any, rows: Sequence[Any], is_carrier: bool) -> None:
    for layer, kind, fqn, mod, lineno, sig, doc_toks in rows:
      off = out.tell()
      out.write(f"{layer}\t{kind}\t{fqn}\t{mod}\t{lineno}\t{total_fanin.get(mod, 0)}\t{sig}\n".encode("utf-8"))
      if (sc := _STRATUM_CODE.get((layer, is_carrier))) is None:
        continue
      b36 = _int_to_b36(off)
      for tok in _extract_index_tokens(fqn, mod, doc_toks):
        _add_posting(postings, capped_toks, _TOK_STRATUM_CAP, tok, sc, b36)
      if sig and kind != "instance":
        for ttok in extract_signature_type_tokens(sig):
          _add_posting(type_postings, capped_type, _TYPE_TOK_STRATUM_CAP, ttok, sc, b36)

  baked_sha = _git_rev_parse_head(repo_root)
  total_decls = len(carriers) + len(proofs)
  try:
    with tmp_path.open("wb") as out:
      out.write(hdr_placeholder)
      if baked_sha:
        out.write(f"# meta\tbase_sha={baked_sha}\tfiles={total_files}\tdecls={total_decls}\n".encode("ascii"))
        out.write(f"# baked_commit: {baked_sha}\n".encode("ascii"))
      for area, sub, fcnt, scnt, fi_sum, top_csv in topic_rows:
        out.write(f"#TOPIC\t{area}\t{sub}\t{fcnt}\t{scnt}\t{fi_sum}\t{top_csv}\n".encode("utf-8"))
      for up_lyr, area, sub, fcnt, scnt, fi_sum, top_csv in utopic_rows:
        out.write(f"#UTOPIC\t{up_lyr}\t{area}\t{sub}\t{fcnt}\t{scnt}\t{fi_sum}\t{top_csv}\n".encode("utf-8"))
      topics_end = out.tell()

      for layer, kind, fqn, mod, lineno, sig in conjecture_rows:
        out.write(f"#CONJ\t{layer}\t{kind}\t{fqn}\t{mod}\t{lineno}\t{total_fanin.get(mod, 0)}\t{sig}\n".encode("utf-8"))
      for thm, mod, cit in mega_rows:
        out.write(f"#MEGA\t{thm}\t{mod}\t{cit}\n".encode("utf-8"))
      if "PaperLib" in wanted:
        out.write(b"#IMP_INDEXED\t1\n")
        for imp_cn in sorted(mh_revdeps):
          enc = ",".join(f"{sm}:{ln}:{'1' if pub else '0'}" for sm, ln, pub in sorted(mh_revdeps[imp_cn]))
          out.write(f"#IMP\t{imp_cn}\t{enc}\n".encode("utf-8"))
      meta_end = out.tell()

      _write_decls(out, carriers, True)
      carriers_end = out.tell()
      _write_decls(out, proofs, False)
      tok_start = out.tell()

      for tok in sorted(postings):
        if enc := _serialize_stratified_postings(postings[tok], capped_toks.get(tok, set())):
          out.write(f"{tok}\t{enc}\n".encode("utf-8"))
      type_tok_start = out.tell()
      for ttok in sorted(type_postings):
        if enc := _serialize_stratified_postings(type_postings[ttok], capped_type.get(ttok, set())):
          out.write(f"{ttok}\t{enc}\n".encode("utf-8"))

      final_hdr = (
          f"#FORMAL_PAPERS_DECL_INDEX\tv3\ttopics_end={topics_end:012d}\tmeta_end={meta_end:012d}"
          f"\tcarriers_end={carriers_end:012d}\ttok_start={tok_start:012d}\ttype_tok_start={type_tok_start:012d}\n"
      ).encode("ascii")
      assert len(final_hdr) == len(hdr_placeholder)
      out.seek(0)
      out.write(final_hdr)
    os.replace(tmp_path, out_dest)
  except BaseException:
    tmp_path.unlink(missing_ok=True)
    raise

  for stale in (
      out_dest.with_suffix(".delta.tsv"),
      *((out_dest.parent / "horizon_decl_delta.local.tsv",) if out_dest.name == "horizon_decl_index.tsv" else ()),
  ):
    try:
      Path(os.path.abspath(stale)).unlink(missing_ok=True)
    except OSError:
      pass
  if out_dest.name == "horizon_decl_index.tsv":
    _cleanup_short_sha_deltas(out_dest.parent)
  commit_sidecar = Path(os.path.abspath(out_dest.with_suffix(".commit")))
  if baked_sha:
    _atomic_write_no_follow(commit_sidecar, f"{baked_sha}\n".encode("ascii"))
  else:
    try:
      commit_sidecar.unlink(missing_ok=True)
    except OSError:
      pass
  return {
      "files": total_files, "topics": len(topic_rows), "conjectures": len(conjecture_rows),
      "carriers": len(carriers), "proofs": len(proofs), "total_decls": total_decls,
      "tokens": len(postings), "type_tokens": len(type_postings),
      **({"base_sha": baked_sha} if baked_sha else {}),
  }


def _parse_index_offsets(mm: mmap.mmap) -> tuple[int, int, int, int, int, int]:
  """Returns `(topics_start, topics_end, meta_end, carriers_end, tok_start, type_tok_start)`."""
  size = len(mm)
  if (nl := mm.find(b"\n", 0)) < 0 or not mm[:nl].startswith(INDEX_HEADER_PREFIX):
    return 0, 0, 0, 0, 0, 0
  vals = {"topics_end": nl + 1, "meta_end": nl + 1, "carriers_end": size, "tok_start": size, "type_tok_start": size}
  for fld in mm[len(INDEX_HEADER_PREFIX) : nl].decode("ascii", "ignore").split("\t"):
    if "=" in fld:
      k, v = fld.split("=", 1)
      if k in vals and v.isdigit():
        vals[k] = int(v)
  te = min(vals["topics_end"], size)
  me = min(max(vals["meta_end"], te), size)
  ts = min(vals["tok_start"], size)
  return nl + 1, te, me, min(vals["carriers_end"], size), ts, min(max(vals["type_tok_start"], ts), size)


def _bisect_layer_bound(mm: mmap.mmap, seg_lo: int, seg_hi: int, min_rank: int) -> int:
  lo, hi = seg_lo, seg_hi
  while lo < hi:
    ls = mm.rfind(b"\n", seg_lo, (lo + hi) // 2)
    ls = seg_lo if ls < 0 else ls + 1
    if (tab := mm.find(b"\t", ls, seg_hi)) < 0:
      break
    if _LAYER_RANK_BYTES.get(mm[ls:tab], 9) < min_rank:
      nl = mm.find(b"\n", tab, seg_hi)
      lo = seg_hi if nl < 0 else nl + 1
    else:
      hi = ls
  return lo


def _bisect_layer_range(mm: mmap.mmap, seg_lo: int, seg_hi: int, layer: str) -> tuple[int, int]:
  if seg_lo >= seg_hi or (rank := LAYER_RANK.get(layer)) is None:
    return 0, 0
  start = _bisect_layer_bound(mm, seg_lo, seg_hi, rank)
  return (start, _bisect_layer_bound(mm, start, seg_hi, rank + 1)) if start < seg_hi else (0, 0)


def _is_conjecture_decl(fqn: str, mod: str, sig: str) -> bool:
  return bool((CONJECTURE_NAME_RE.search(fqn) or CONJECTURE_NAME_RE.search(mod)) and PROP_SIG_RE.search(sig))


_LAYER_BONUS = (65.0, 42.0, 40.0, 24.0, 0.0)
_CARRIER_KIND_BONUS = {"structure": 55.0, "class": 55.0, "inductive": 48.0, "def": 25.0, "abbrev": 18.0}
_DECL_KIND_BONUS = {
    "structure": 45.0, "class": 45.0, "inductive": 40.0, "def": 28.0, "abbrev": 20.0,
    "megatheorem": 24.0, "theorem": 8.0, "lemma": 4.0, "axiom": 0.0,
}


def _score_decl(
    *, layer: str, kind: str, fqn: str, mod: str, fanin: int, sig: str,
    tokens_lower: Sequence[str], joined_lower: str, carriers_mode: bool,
    doc_matched: bool = False, exact_root_ns: str = "",
) -> float:
  """Relevance score combining lexical tier, layer priority, importer fan-in, and kind."""
  sfqn = strip_root_lib_namespace(fqn)
  short = sfqn.rsplit(".", 1)[-1]
  short_l, fqn_l, sfqn_l, mod_l = short.lower(), fqn.lower(), sfqn.lower(), mod.lower()
  short_words = {w.lower() for w in _CAMEL_BOUNDARY_RE.split(short) if w}
  eff_toks = [strip_root_lib_namespace(t).lower() for t in tokens_lower if t]
  eff_j = strip_root_lib_namespace(joined_lower).lower() if joined_lower else ""

  if (eff_j and (short_l == eff_j or sfqn_l == eff_j or fqn_l == joined_lower)) or (
      len(eff_toks) == 1 and (short_l == eff_toks[0] or sfqn_l == eff_toks[0])
  ):
    ms = 1000.0
  elif eff_j and sfqn_l.endswith("." + eff_j):
    ms = 940.0
  elif eff_j and short_l.startswith(eff_j):
    ms = 820.0 - min(60.0, 1.5 * max(0, len(short_l) - len(eff_j)))
  elif eff_j and short_l.endswith(eff_j):
    ms = 780.0 - min(60.0, 1.5 * max(0, len(short_l) - len(eff_j)))
  elif eff_toks and all(t in short_words for t in eff_toks):
    ms = 760.0
  elif eff_toks and all(t in short_l for t in eff_toks):
    ms = 700.0 - min(60.0, float(len(short_l)))
  elif eff_toks and all(t in sfqn_l or t in fqn_l for t in eff_toks):
    ms = 580.0
  elif eff_toks and all(t in sfqn_l or t in fqn_l or t in mod_l for t in eff_toks):
    ms = 470.0 + (40.0 if any(t in short_l for t in eff_toks) else 0.0)
  elif any(t in short_l for t in eff_toks):
    ms = 360.0 + (55.0 if doc_matched else 0.0)
  elif any(t in mod_l for t in eff_toks):
    ms = 260.0 + (45.0 if doc_matched else 0.0)
  elif doc_matched:
    ms = 240.0
  elif eff_toks and all(t in sig.lower() for t in eff_toks):
    ms = 200.0
  else:
    ms = 120.0

  if exact_root_ns and fqn_l.startswith(exact_root_ns + "."):
    ms += 2.0
  lr = LAYER_RANK.get(layer, 9)
  l_bonus = _LAYER_BONUS[lr] if lr < len(_LAYER_BONUS) else 0.0
  k_bonus = (_CARRIER_KIND_BONUS if carriers_mode else _DECL_KIND_BONUS).get(kind, 0.0)
  stem_bonus = 18.0 if mod.rsplit(".", 1)[-1].lower() in ("basic", "defs") else 0.0
  return ms + l_bonus + _fanin_rank_bonus(fanin, carriers_mode) + k_bonus + stem_bonus - (
      180.0 if LEGACY_PATH_RE.search(mod) else 0.0
  )


def _parse_layer_module_spec(raw: str) -> tuple[str, str, str, str] | None:
  s = raw.strip().strip("/")
  if not s or re.search(r"[\s\\^$*+?|()\[\]]", s):
    return None
  has_path = "/" in s or s.endswith(".lean")
  segs = split_lean_name(s.removesuffix(".lean").replace("/", "."))
  if len(segs) < 2 or (canon := _LAYER_BY_LOWER.get(segs[0].lower())) is None:
    return None
  if canon != "Mathlib" and not has_path and (
      (segs[-1] and segs[-1][0].islower())
      or (canon == "PaperLib" and segs[1] not in CANONICAL_AREAS and segs[1] != "Meta")
  ):
    return None
  low = [seg.lower() for seg in segs]
  return canon, ".".join(low), (".".join(low[:-1]) if len(low) >= 3 else ""), (low[-1] if len(low) >= 3 else "")


_SIMPLE_PIPE_META_RE = re.compile(r"[\\^$*+?()\[\]{}]")
_PLAIN_TOK_IDENT_RE = re.compile(r"^[A-Za-z0-9_'.]+$")


def _expand_simple_pipe_queries(queries: Sequence[str]) -> list[str]:
  out: list[str] = []
  for raw in queries:
    if not (c := raw.strip()):
      continue
    if "|" in c and not _SIMPLE_PIPE_META_RE.search(c):
      branches = [b.strip() for b in c.split("|")]
      if len(branches) >= 2 and all(branches):
        out.extend(branches)
        continue
    out.append(c)
  return out


def _prepare_query_groups(queries: Sequence[str]) -> list[dict[str, Any]]:
  """Splits each CLI query argument into an AND-matched group; multiple args OR."""
  base = {
      "raw_tokens": [], "exact_root_ns": "", "synonym_tokens": [], "camel_rxs": [],
      "parent_rxs": [], "mod_layer": "", "mod_prefix_canon": "", "mod_prefix_lower": "",
      "parent_mod_lower": "", "tail_seg_lower": "", "has_regex": False,
  }
  groups: list[dict[str, Any]] = []
  for cleaned in _expand_simple_pipe_queries(queries):
    if (ms := _parse_layer_module_spec(cleaned)) is not None:
      canon_layer, mod_pfx, parent_pfx, tail_seg = ms
      csegs = split_lean_name(cleaned.removesuffix(".lean").replace("/", "."))
      groups.append({
          **base, "raw": cleaned,
          "tokens_lower": [s.lower() for s in csegs[1:]],
          "joined_lower": tail_seg or csegs[-1].lower(),
          "byte_rxs": [re.compile(re.escape(mod_pfx).encode("utf-8"), re.I)],
          "parent_rxs": (
              [re.compile(re.escape(x).encode("utf-8"), re.I) for x in (parent_pfx, tail_seg)]
              if parent_pfx and tail_seg else []
          ),
          "mod_layer": canon_layer, "mod_prefix_canon": ".".join((canon_layer, *csegs[1:])),
          "mod_prefix_lower": mod_pfx, "parent_mod_lower": parent_pfx, "tail_seg_lower": tail_seg,
      })
      continue
    if re.search(r"[\\^$*+?|()\[\]]", cleaned):
      try:
        rx = re.compile((r"(?:^|\t)" + cleaned[1:] if cleaned.startswith("^") else cleaned).encode("utf-8"), re.I)
        plain = re.sub(r"[^A-Za-z0-9_'.]+", " ", cleaned).strip().lower().split()
        groups.append({
            **base, "raw": cleaned, "tokens_lower": plain or [cleaned.lower()],
            "joined_lower": "".join(plain), "byte_rxs": [rx], "has_regex": True,
        })
        continue
      except re.error:
        pass
    exact_root_ns, clean_raw = "", []
    for t in re.split(r"[\s/]+", cleaned):
      if crt := t.replace("«", "").replace("»", ""):
        stripped = strip_root_lib_namespace(crt)
        if stripped != crt and not exact_root_ns:
          exact_root_ns = crt.split(".", 1)[0].lower()
        clean_raw.append(stripped)
    if not (toks_l := [t.lower() for t in clean_raw if t]):
      continue
    joined = re.sub(r"[_\s]+", "", "".join(toks_l))
    syn = list(dict.fromkeys([
        *_MATH_SYNONYM_MAP.get(joined, ()),
        *(_MATH_SYNONYM_MAP.get(toks_l[0].replace("_", ""), ()) if len(toks_l) == 1 else ()),
    ]))
    camel_parts: list[str] = []
    if len(clean_raw) == 1 and "." not in clean_raw[0]:
      cw = [w.strip("_").lower() for w in _CAMEL_BOUNDARY_RE.split(clean_raw[0]) if w.strip("_")]
      if len(cw) >= 2 and sum(len(w) for w in cw) >= 7 and any(len(w) >= 4 for w in cw) and all(len(w) >= 2 for w in cw):
        camel_parts = cw
    elif len(clean_raw) == 1:
      if len(ds := [s.lower() for s in clean_raw[0].split(".") if len(s) >= 2]) >= 2:
        camel_parts = ds
    groups.append({
        **base, "raw": cleaned, "raw_tokens": clean_raw, "tokens_lower": toks_l,
        "joined_lower": joined, "exact_root_ns": exact_root_ns, "synonym_tokens": syn,
        "byte_rxs": [re.compile(re.escape(t).encode("utf-8"), re.I) for t in sorted(toks_l, key=len, reverse=True)],
        "camel_rxs": [re.compile(re.escape(w).encode("utf-8"), re.I) for w in sorted(dict.fromkeys(camel_parts), key=len, reverse=True)],
    })
  return groups


def _group_matches_bytes(grp: dict[str, Any], hay: bytes) -> bool:
  rxs, prxs = grp["byte_rxs"], grp["parent_rxs"]
  return bool((rxs and all(rx.search(hay) for rx in rxs)) or (prxs and all(rx.search(hay) for rx in prxs)))


def _group_score_record(
    grp: dict[str, Any], *, layer: str, kind: str, fqn: str, mod: str,
    fanin: int, sig: str, carriers_mode: bool, doc_matched: bool = False,
) -> float | None:
  if mod_pfx := grp["mod_prefix_lower"]:
    mod_l = mod.lower()
    if mod_l == mod_pfx or mod_l.startswith(mod_pfx + "."):
      base = _score_decl(
          layer=layer, kind=kind, fqn=fqn, mod=mod, fanin=fanin, sig=sig,
          tokens_lower=(), joined_lower="", carriers_mode=carriers_mode,
      )
      return (920.0 if mod_l == mod_pfx else 820.0) + (base - 120.0)
    pp, ts = grp["parent_mod_lower"], grp["tail_seg_lower"]
    if pp and ts and (mod_l == pp or mod_l.startswith(pp + ".")) and (ts in fqn.lower() or ts in mod_l):
      return _score_decl(
          layer=layer, kind=kind, fqn=fqn, mod=mod, fanin=fanin, sig=sig,
          tokens_lower=[ts], joined_lower=ts, carriers_mode=carriers_mode,
      ) + 120.0
    return None
  return _score_decl(
      layer=layer, kind=kind, fqn=fqn, mod=mod, fanin=fanin, sig=sig,
      tokens_lower=grp["tokens_lower"], joined_lower=grp["joined_lower"],
      carriers_mode=carriers_mode, doc_matched=doc_matched, exact_root_ns=grp["exact_root_ns"],
  )


def _make_scored_entry(
    layer: str, kind: str, fqn: str, mod: str, lineno: int, fanin: int, sig: str, score: float
) -> _ScoredEntry:
  return (
      -score, LAYER_RANK.get(layer, 9), -fanin, fqn,
      {"layer": layer, "kind": kind, "name": fqn, "module": mod, "line": lineno,
       "fanin": fanin, "signature": sig, "score": round(score, 2)},
  )


def _score_decl_rows(
    rows: Iterable[tuple[str, str, str, str, int, str]],
    groups: Sequence[dict[str, Any]],
    per_group: list[dict[tuple[str, str], _ScoredEntry]],
    *,
    kinds: frozenset[str],
    carriers_mode: bool,
    conjectures_mode: bool,
    fanin_map: dict[str, int],
) -> None:
  """Shared scorer for delta-overlay rows and unindexed live-fallback rows."""
  for layer, kind, fqn, mod, lineno, sig in rows:
    if kind not in kinds or (conjectures_mode and not _is_conjecture_decl(fqn, mod, sig)):
      continue
    fi, key = fanin_map.get(mod, 0), (mod, fqn)
    if not groups:
      sc = 100.0 + _fanin_rank_bonus(fi, carriers_mode) - 10.0 * LAYER_RANK.get(layer, 9)
      per_group[0][key] = _make_scored_entry(layer, kind, fqn, mod, lineno, fi, sig, sc)
      continue
    hay_b = f"{fqn}\t{mod}\t{sig}".encode("utf-8")
    for gi, grp in enumerate(groups):
      if grp["mod_prefix_lower"] or _group_matches_bytes(grp, hay_b):
        sc = _group_score_record(
            grp, layer=layer, kind=kind, fqn=fqn, mod=mod, fanin=fi, sig=sig, carriers_mode=carriers_mode
        )
        if sc is not None:
          per_group[gi][key] = _make_scored_entry(layer, kind, fqn, mod, lineno, fi, sig, sc)


def _rank_group_bucket(
    grp: dict[str, Any] | None, bucket: dict[tuple[str, str], _ScoredEntry]
) -> list[tuple[tuple[str, str], _ScoredEntry]]:
  items = sorted(bucket.items(), key=lambda kv: (*kv[1][:4], kv[0][0]))
  if grp and grp.get("mod_prefix_lower") and len(items) > 4:
    mod_seen: dict[str, int] = defaultdict(int)
    spread = []
    for key, e in items:
      mc = mod_seen[key[0]]
      mod_seen[key[0]] = mc + 1
      spread.append((e[0] + 45.0 * max(0, mc - 2), e[1], e[2], e[3], key, e))
    spread.sort(key=lambda x: (*x[:4], x[4][0]))
    return [(x[4], x[5]) for x in spread]
  return items


def _select_round_robin(
    groups: Sequence[dict[str, Any]], per_group: Sequence[dict[tuple[str, str], _ScoredEntry]],
    *, limit: int, mega_hit_groups: set[int] | None = None,
) -> tuple[list[dict[str, Any]], list[str]]:
  if not groups:
    return ([e[4] for _, e in _rank_group_bucket(None, per_group[0])[:limit]] if per_group else []), []
  mega_hits = mega_hit_groups or set()
  zero_hits, ranked = [], []
  for gi, grp in enumerate(groups):
    if per_group[gi]:
      ranked.append(_rank_group_bucket(grp, per_group[gi]))
    elif gi not in mega_hits:
      zero_hits.append(str(grp["raw"]))
  if len(ranked) <= 1:
    return ([e[4] for _, e in ranked[0][:limit]] if ranked else []), zero_hits

  selected: list[dict[str, Any]] = []
  emitted: set[tuple[str, str]] = set()
  cursors = [0] * len(ranked)
  while len(selected) < limit:
    progressed = False
    for li, rlist in enumerate(ranked):
      cur = cursors[li]
      while cur < len(rlist) and rlist[cur][0] in emitted:
        cur += 1
      cursors[li] = cur + 1
      if cur < len(rlist):
        emitted.add(rlist[cur][0])
        selected.append(rlist[cur][1][4])
        progressed = True
        if len(selected) >= limit:
          break
    if not progressed:
      break
  return selected, zero_hits


def _overlay_delta_horizon_search(
    delta_files: Sequence[tuple[str, Path]], groups: Sequence[dict[str, Any]],
    per_group: list[dict[tuple[str, str], _ScoredEntry]], *, kinds: frozenset[str],
    carriers_mode: bool, conjectures_mode: bool, known_fanin: dict[str, int],
    cached_decls: Sequence[_DeclRow5] = (),
) -> None:
  if cached_decls:
    _score_decl_rows(
        (("PaperLib", *r) for r in cached_decls), groups, per_group,
        kinds=kinds, carriers_mode=carriers_mode, conjectures_mode=conjectures_mode, fanin_map=known_fanin,
    )
  if not delta_files:
    return
  pre_rxs = (
      [re.compile(CONJECTURE_NAME_RE.pattern.encode("utf-8"), re.I)]
      if (conjectures_mode and not groups)
      else [g["byte_rxs"][0] for g in groups if not g["mod_prefix_lower"] and g["byte_rxs"]]
  )
  mod_groups = [g for g in groups if g["mod_prefix_lower"]]
  for mod, fpath in delta_files:
    mod_l, mod_b = mod.lower(), mod.encode("utf-8")
    mod_ok = any(
        mod_l == (p := g["mod_prefix_lower"]) or mod_l.startswith(p + ".")
        or (bool(pp := g["parent_mod_lower"]) and (mod_l == pp or mod_l.startswith(pp + ".")))
        for g in mod_groups
    ) or any(rx.search(mod_b) for rx in pre_rxs)
    try:
      raw_b = fpath.read_bytes()
    except OSError:
      continue
    if not mod_ok and not any(rx.search(raw_b) for rx in pre_rxs):
      continue
    _, decls = parse_lean_file_text(raw_b.decode("utf-8", errors="replace"), "PaperLib", mod)
    _score_decl_rows(
        decls, groups, per_group,
        kinds=kinds, carriers_mode=carriers_mode, conjectures_mode=conjectures_mode, fanin_map=known_fanin,
    )


def _lean_case_variants(raw_tok: str) -> list[bytes]:
  if not raw_tok:
    return []
  cands = [raw_tok, raw_tok[0].upper() + raw_tok[1:], raw_tok[0].lower() + raw_tok[1:], raw_tok.lower()]
  if len(raw_tok) <= 6:
    cands.append(raw_tok.upper())
  return list(dict.fromkeys(v.encode("utf-8") for v in cands if v))


def _camel_subtokens(raw_tokens: Sequence[str]) -> list[str]:
  subs = list(dict.fromkeys(
      wl for rt in raw_tokens for seg in rt.split(".") if seg
      for w in _CAMEL_BOUNDARY_RE.split(seg) if len(wl := w.strip("_").lower()) >= 3
  ))
  subs.sort(key=len, reverse=True)
  return subs


def _search_index_mmap(
    index_path: Path,
    queries: Sequence[str],
    *,
    repo_root: Path | None = None,
    layers: set[str],
    kinds: frozenset[str],
    carriers_mode: bool,
    conjectures_mode: bool,
    limit: int,
    max_candidates: int = 8000,
    tok_only: bool = False,
    precomputed_delta: _DeltaState | None = None,
    shared_mm: mmap.mmap | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, str]], list[str], int]:
  """Sub-100ms `#TOK` + `mmap.find` search with git/worktree `PaperLib/` delta overlay."""
  carriers_only = carriers_mode or (kinds <= CARRIER_KINDS)
  groups = _prepare_query_groups(queries)
  per_group: list[dict[tuple[str, str], _ScoredEntry]] = [{} for _ in range(max(1, len(groups)))]
  known_fanin: dict[str, int] = {}
  exists_cache: dict[str, bool] = {}
  delta_files, cached_delta, delta_mods, _, git_exact = (
      (precomputed_delta or _resolve_horizon_delta_state(repo_root, index_path))
      if (repo_root is not None and "PaperLib" in layers) else ([], [], set(), 0, False)
  )
  megas: list[dict[str, str]] = []
  mega_seen: set[tuple[str, str]] = set()
  mega_hit_gis: set[int] = set()
  seen_lines: set[int] = set()

  def _anchor_lits(grp: dict[str, Any]) -> list[bytes]:
    if grp["has_regex"]:
      return []
    if mc := grp["mod_prefix_canon"]:
      lits = [b"\t" + mc.encode("utf-8")]
      if ts := grp["tail_seg_lower"]:
        lits.extend(vb for vb in _lean_case_variants(ts) if vb not in lits)
      return lits
    rtoks = [t.replace("«", "").replace("»", "") for t in re.split(r"[\s/]+", grp["raw"]) if t.strip()]
    return _lean_case_variants(max(rtoks, key=len)) if rtoks else []

  def _consider_line(raw_line: bytes, *, strip_conj: bool = False, camel_gi: int = -1, doc_gi: int = -1) -> bool:
    if strip_conj:
      if not raw_line.startswith(b"#CONJ\t"):
        return False
      raw_line = raw_line[6:]
    elif not raw_line or raw_line.startswith(b"#"):
      return False

    matched_gis: list[int] = []
    doc_gis: set[int] = set()
    if groups:
      matched_gis = [gi for gi, g in enumerate(groups) if _group_matches_bytes(g, raw_line)]
      if camel_gi >= 0 and camel_gi not in matched_gis and (crxs := groups[camel_gi]["camel_rxs"]):
        cols = raw_line.split(b"\t", 4)
        if len(cols) >= 3 and cols[2]:
          combo = cols[2] + b"\t" + (cols[3] if len(cols) >= 4 else b"")
          if all(rx.search(combo) for rx in crxs):
            matched_gis.append(camel_gi)
      if doc_gi >= 0 and doc_gi not in matched_gis:
        matched_gis.append(doc_gi)
        doc_gis.add(doc_gi)
      if not matched_gis:
        return False

    parts = raw_line.decode("utf-8", "replace").split("\t", 6)
    if len(parts) < 7:
      return False
    layer, kind, fqn, mod, line_s, fanin_s, sig = parts
    fanin = int(fanin_s) if fanin_s.isdigit() else 0
    if mod in delta_mods:
      known_fanin.setdefault(mod, fanin)
      return False
    if layer not in layers or kind not in kinds:
      return False
    if layer == "PaperLib" and not git_exact and repo_root is not None and not _horizon_mod_exists(repo_root, mod, exists_cache):
      return False
    if conjectures_mode and not _is_conjecture_decl(fqn, mod, sig):
      return False

    lineno, key = (int(line_s) if line_s.isdigit() else 1), (mod, fqn)
    if not groups:
      sc = 100.0 + _fanin_rank_bonus(fanin, carriers_mode) - 10.0 * LAYER_RANK.get(layer, 9)
      per_group[0][key] = _make_scored_entry(layer, kind, fqn, mod, lineno, fanin, sig, sc)
      return True
    added = False
    for gi in matched_gis:
      sc = _group_score_record(
          groups[gi], layer=layer, kind=kind, fqn=fqn, mod=mod, fanin=fanin,
          sig=sig, carriers_mode=carriers_mode, doc_matched=(gi in doc_gis),
      )
      if sc is not None:
        per_group[gi][key] = _make_scored_entry(layer, kind, fqn, mod, lineno, fanin, sig, sc)
        added = True
    return added

  def _finalize() -> tuple[list[dict[str, Any]], list[dict[str, str]], list[str], int]:
    if delta_files or cached_delta:
      _overlay_delta_horizon_search(
          delta_files, groups, per_group, kinds=kinds, carriers_mode=carriers_mode,
          conjectures_mode=conjectures_mode, known_fanin=known_fanin, cached_decls=cached_delta,
      )
    if repo_root is not None and not (carriers_mode or conjectures_mode) and "PaperLib" in layers and groups and delta_mods:
      fresh = search_live_megatheorems(
          repo_root, queries, limit=min(10, limit), matched_group_indices=mega_hit_gis, only_modules=delta_mods
      )
      fkeys = {(fm["module"], fm["theorem"]) for fm in fresh}
      megas[:] = (fresh + [m for m in megas if (m["module"], m["theorem"]) not in fkeys and m["module"] not in delta_mods])[: min(10, limit)]
    hits, zero_hits = _select_round_robin(groups, per_group, limit=limit, mega_hit_groups=mega_hit_gis)
    return hits, megas, zero_hits, len(delta_mods)

  def _scan(mm: mmap.mmap) -> tuple[list[dict[str, Any]], list[dict[str, str]], list[str], int]:
    _, topics_end, meta_end, carriers_end, tok_start, type_tok_start = _parse_index_offsets(mm)
    if conjectures_mode and meta_end > topics_end:
      for raw_ln in mm[topics_end:meta_end].splitlines():
        _consider_line(raw_ln, strip_conj=True)
      return _finalize()

    if not carriers_mode and "PaperLib" in layers and groups and meta_end > topics_end:
      mega_cap = min(10, limit)
      for raw_ln in mm[topics_end:meta_end].splitlines():
        if not raw_ln.startswith(b"#MEGA\t"):
          continue
        if (hgis := [gi for gi, g in enumerate(groups) if _group_matches_bytes(g, raw_ln)]) and len(
            mp := raw_ln[6:].decode("utf-8", "replace").split("\t", 2)
        ) == 3:
          thm, mod, cit = mp
          if mod not in delta_mods and (repo_root is None or _horizon_mod_exists(repo_root, mod, exists_cache)):
            mega_hit_gis.update(hgis)
            if (mod, thm) not in mega_seen and len(megas) < mega_cap:
              mega_seen.add((mod, thm))
              megas.append({"theorem": thm, "module": mod, "citation": cit})

    scan_start, scan_end = meta_end, (carriers_end if carriers_only else tok_start)
    if scan_start >= scan_end or not groups:
      return _finalize()

    budget = max(180 if tok_only else 800, max_candidates // len(groups))
    c_cap, c_hi = (carriers_end if carriers_only else 0), min(carriers_end, scan_end)

    def _eval_offs(offs: Sequence[int], *, camel_gi: int = -1, doc_gi: int = -1) -> None:
      for off in offs:
        if (camel_gi < 0 and doc_gi < 0 and off in seen_lines) or not (scan_start <= off < scan_end):
          continue
        seen_lines.add(off)
        le = mm.find(b"\n", off, scan_end)
        _consider_line(mm[off : scan_end if le < 0 else le], camel_gi=camel_gi, doc_gi=doc_gi)

    def _mh_count(gi: int) -> int:
      return sum(1 for e in per_group[gi].values() if e[4]["layer"] == "PaperLib")

    def _tok_lu(pt: str, cap: int, pfx_keys: int = 128) -> tuple[list[int], bool, set[str], int]:
      return _lookup_tok_offsets_ex(
          mm, tok_start, type_tok_start, pt, carriers_end=c_cap, layers=layers, max_offsets=cap, max_prefix_keys=pfx_keys
      )

    def _intersect(probes: Sequence[str], cap: int) -> tuple[list[int], bool, set[str]]:
      fetched, any_tr, tr_lyrs = [], False, set()
      for pt in probes:
        offs, tr, tly, av = _tok_lu(pt, cap, 256)
        any_tr |= tr
        tr_lyrs.update(tly)
        if not offs and not tr:
          return [], False, set()
        if offs:
          fetched.append((tr, av, len(offs), offs))
      if not fetched:
        return [], any_tr, tr_lyrs
      fetched.sort(key=lambda x: x[:3])
      seed_tr, _, _, seed = fetched[0]
      cand = set(seed)
      for tr, _, _, offs in fetched[1:]:
        if not tr:
          cand &= set(offs)
          if not cand:
            return [], any_tr, tr_lyrs
        elif seed_tr and len(inter := cand & set(offs)) >= limit:
          cand = inter
      ordered = [o for o in seed if o in cand]
      if len(ordered) < len(cand):
        oset = set(ordered)
        ordered.extend(sorted(o for o in cand if o not in oset))
      return ordered, any_tr, tr_lyrs

    unresolved, mh_trunc = [], []
    for gi, grp in enumerate(groups):
      if grp["has_regex"] or grp["mod_prefix_lower"] or tok_start >= type_tok_start:
        unresolved.append(gi)
        continue
      toks_l, raw_toks, joined_l = grp["tokens_lower"], grp["raw_tokens"] or grp["tokens_lower"], grp["joined_lower"]
      any_tr, tr_gi = False, set()
      norm_q = list(dict.fromkeys(
          st for tl in toks_l
          for st in ((s.strip("_'") for s in tl.split(".")) if "." in tl else (tl.strip("'"),))
          if len(st) >= 2
      ))
      fcap = max(budget, min(_TOK_STRATUM_CAP * 3, 6144))
      if len(norm_q) >= 2:
        if len(toks_l) > 1 and len(joined_l) >= 3:
          jo, jt, jl, _ = _tok_lu(joined_l, budget)
          any_tr |= jt
          tr_gi.update(jl)
          _eval_offs(jo)
        io, it, il = _intersect(norm_q[:6], max(fcap, 8192))
        any_tr |= it
        tr_gi.update(il)
        if io:
          dotted = len(toks_l) == 1 and "." in toks_l[0]
          _eval_offs(io[:fcap], camel_gi=(gi if dotted else -1), doc_gi=(-1 if (dotted or it) else gi))
      elif norm_q:
        pt = norm_q[0]
        ca = pt.replace("_", "")
        for ptok in ((pt, ca) if len(ca) >= 2 and ca != pt else (pt,)):
          offs, tr, tl, _ = _tok_lu(ptok, fcap)
          any_tr |= tr
          tr_gi.update(tl)
          _eval_offs(offs[: budget * 2], doc_gi=(gi if len(ptok) >= 5 and ptok.isalpha() else -1))

      if not tok_only:
        for sy in grp["synonym_tokens"][:2]:
          _eval_offs(_tok_lu(sy, min(budget, 256))[0][: min(limit * 4, 160)], doc_gi=gi)

      sub_tr, subtoks = False, _camel_subtokens(raw_toks)
      if not per_group[gi] and len(subtoks) >= 2:
        co, sub_tr, sl = _intersect(subtoks[:6], max(budget * 4, 8192))
        tr_gi.update(sl)
        _eval_offs(co[:budget], camel_gi=gi)

      if not per_group[gi]:
        if not tok_only and not (
            bool(raw_toks)
            and all(_PLAIN_TOK_IDENT_RE.match(rt) and len(rt.strip("._'")) >= 3 for rt in raw_toks)
            and ((len(subtoks) >= 2 and not sub_tr) or (len(subtoks) <= 1 and bool(norm_q) and not any_tr))
        ):
          unresolved.append(gi)
      elif not tok_only and "PaperLib" in layers and "PaperLib" in tr_gi and _mh_count(gi) < limit:
        mh_trunc.append(gi)

    def _consume(lo: int, hi: int, ms: int, me: int) -> tuple[int, bool]:
      ls = mm.rfind(b"\n", lo, ms)
      ls = lo if ls < 0 else ls + 1
      le = mm.find(b"\n", me, hi)
      le = hi if le < 0 else le
      if ls in seen_lines:
        return le + 1, False
      seen_lines.add(ls)
      return le + 1, _consider_line(mm[ls:le])

    def _scan_lits(lits: Sequence[bytes], lo: int, hi: int, cap: int) -> int:
      found = 0
      for lit in lits if lo < hi else ():
        pos, per_lit = lo, 0
        while pos < hi and found < cap and per_lit < cap and (hit := mm.find(lit, pos, hi)) >= 0:
          pos, ok = _consume(lo, hi, hit, hit + len(lit))
          found += ok
          per_lit += ok
      return found

    def _scan_rx(pats: Sequence[bytes], lo: int, hi: int, tgis: Sequence[int]) -> None:
      if not pats or lo >= hi:
        return
      rx = re.compile(b"|".join(b"(?:" + p + b")" for p in pats), re.I)
      pos, found, cap = lo, 0, max(max_candidates, budget * len(tgis))
      while pos < hi and found < cap and not all(len(per_group[g]) >= budget for g in tgis):
        if (m := rx.search(mm, pos, hi)) is None:
          break
        pos, ok = _consume(lo, hi, m.start(), m.end())
        found += ok

    def _ranges(lyr: str) -> tuple[tuple[int, int], tuple[int, int]]:
      return _bisect_layer_range(mm, scan_start, c_hi, lyr), (
          _bisect_layer_range(mm, c_hi, scan_end, lyr) if scan_end > c_hi else (0, 0)
      )

    def _scan_pair(lits: Sequence[bytes], r1: tuple[int, int], r2: tuple[int, int], cap: int) -> None:
      got = _scan_lits(lits, *r1, cap)
      if got < cap:
        _scan_lits(lits, *r2, cap - got)

    regex_gis, lit_gis = [], []
    for gi in unresolved:
      grp = groups[gi]
      if grp["has_regex"]:
        regex_gis.append(gi)
      elif ml := grp["mod_layer"]:
        if ml in layers and (lits := _anchor_lits(grp)):
          r1, r2 = _ranges(ml)
          _scan_pair(lits, r1, r2, budget)
          if not per_group[gi] and grp["byte_rxs"]:
            pat = [grp["byte_rxs"][0].pattern]
            _scan_rx(pat, *r1, [gi])
            if not per_group[gi]:
              _scan_rx(pat, *r2, [gi])
      else:
        lit_gis.append(gi)

    sole = next(iter(layers)) if len(layers) == 1 else ""
    er1, er2 = _ranges(sole) if sole in LAYER_RANK else ((scan_start, c_hi), (c_hi, scan_end))
    if len(lit_gis) == 1 and not regex_gis:
      gi = lit_gis[0]
      if lits := _anchor_lits(groups[gi]):
        _scan_pair(lits, er1, er2, budget)
      if not per_group[gi]:
        regex_gis.append(gi)
    else:
      regex_gis.extend(lit_gis)

    if regex_gis:
      pats = [g["byte_rxs"][0].pattern for gi in regex_gis if (g := groups[gi])["byte_rxs"] and len(g["byte_rxs"][0].pattern) >= 2]
      _scan_rx(pats, *er1, regex_gis)
      _scan_rx(pats, *er2, regex_gis)

    if mh_trunc:
      mr1, mr2 = _ranges("PaperLib")
      for gi in mh_trunc:
        if (need := limit - _mh_count(gi)) <= 0:
          continue
        mb = max(need * 4, min(budget, 400))
        if lits := _anchor_lits(groups[gi]):
          _scan_lits(lits, *mr1, mb)
          if (rem := limit - _mh_count(gi)) > 0:
            _scan_lits(lits, *mr2, max(rem * 4, mb))
        if _mh_count(gi) < limit and (rxs := groups[gi]["byte_rxs"]) and len(rxs[0].pattern) >= 2:
          _scan_rx([rxs[0].pattern], *mr1, [gi])
          if _mh_count(gi) < limit:
            _scan_rx([rxs[0].pattern], *mr2, [gi])
    return _finalize()

  res = _with_mmap(index_path, shared_mm, _scan, None)
  return res if res is not None else _finalize()


def _resolve_case_insensitive_subpath(root: Path, segs: Sequence[str]) -> list[Path]:
  cur = root
  for seg in segs[:-1]:
    seg_l = seg.lower()
    try:
      with os.scandir(cur) as it:
        nxt = next((Path(e.path) for e in it if e.is_dir() and e.name.lower() == seg_l), None)
    except OSError:
      return []
    if nxt is None:
      return []
    cur = nxt
  last_l, out = segs[-1].lower(), []
  try:
    with os.scandir(cur) as it:
      for e in it:
        nl = e.name.lower()
        if e.is_file() and nl == f"{last_l}.lean":
          out.append(Path(e.path))
        elif e.is_dir() and nl == last_l:
          out.extend(Path(p) for p in _collect_lean_files(Path(e.path)))
  except OSError:
    return []
  return out


def _search_live_fallback(
    repo_root: Path, queries: Sequence[str], *, layers: set[str], kinds: frozenset[str],
    carriers_mode: bool, conjectures_mode: bool, limit: int, mega_hit_groups: set[int] | None = None,
) -> tuple[list[dict[str, Any]], list[str]]:
  """`rg` (or pure-Python) declaration search when no prebuilt TSV is present."""
  eff_q = list(queries) or ([CONJECTURE_NAME_RE.pattern] if conjectures_mode else [])
  if not (groups := _prepare_query_groups(eff_q)):
    return [], []

  rg_bin = shutil.which("rg")
  rg_base = [rg_bin or "", "-l", "-i", "--follow", "-g", "*.lean", "-g", "!Meta/**", "-g", "!Meta.lean", "-g", "!SmokeTest.lean", "-e"]
  cands: list[tuple[str, Path, Path]] = []
  seen: set[str] = set()
  roots = dict(layer_roots(repo_root))

  def _add(layer: str, root: Path, fp: Path) -> None:
    if (ps := str(fp)) not in seen:
      seen.add(ps)
      cands.append((layer, root, fp))

  text_groups = []
  for grp in groups:
    if ml := grp["mod_layer"]:
      if ml in layers and (lr := roots.get(ml)) and lr.is_dir():
        segs = grp["mod_prefix_canon"].split(".")[1:]
        hits = _resolve_case_insensitive_subpath(lr, segs) or (
            _resolve_case_insensitive_subpath(lr, segs[:-1]) if len(segs) >= 2 else []
        )
        for fp in hits[:400]:
          _add(ml, lr, fp)
    else:
      text_groups.append(grp)

  if anchor_pats := [g["byte_rxs"][0].pattern.decode("utf-8", "ignore") for g in text_groups if g["byte_rxs"]]:
    per_cap = max(80, 600 // len(text_groups))
    for layer, root in layer_roots(repo_root):
      if layer not in layers or not root.is_dir():
        continue
      if rg_bin:
        lines = [p.strip() for p in subprocess.run([*rg_base, "|".join(anchor_pats), str(root)], capture_output=True, text=True, check=False).stdout.splitlines() if p.strip()]
        if len(lines) <= 600 or len(anchor_pats) == 1:
          for ps in lines[:600]:
            _add(layer, root, Path(ps))
        else:
          for pat in anchor_pats:
            for ps in subprocess.run([*rg_base, pat, str(root)], capture_output=True, text=True, check=False).stdout.splitlines()[:per_cap]:
              if ps.strip():
                _add(layer, root, Path(ps.strip()))
      else:
        rxs = [re.compile(p, re.I) for p in anchor_pats]
        cnts = [0] * len(rxs)
        for ps in _collect_lean_files(root, skip_meta=(layer == "PaperLib")):
          if all(c >= per_cap for c in cnts):
            break
          txt: str | None = None
          hit = False
          for ti, rx in enumerate(rxs):
            if cnts[ti] >= per_cap:
              continue
            if not rx.search(ps):
              if txt is None:
                try:
                  txt = Path(ps).read_text(encoding="utf-8", errors="replace")
                except OSError:
                  txt = ""
              if not (txt and rx.search(txt)):
                continue
            cnts[ti] += 1
            hit = True
          if hit:
            _add(layer, root, Path(ps))

  parsed: list[tuple[str, str, str, str, int, str]] = []
  local_fanin: dict[str, int] = defaultdict(int)
  for layer, root, fp in cands:
    try:
      src = fp.read_text(encoding="utf-8", errors="replace")
    except OSError:
      continue
    mod = module_name_for_path(layer, root, fp)
    imps, decls = parse_lean_file_text(src, layer, mod)
    for imp in set(imps) - {mod}:
      local_fanin[imp] += 1
    parsed.extend(decls)

  user_groups = _prepare_query_groups(queries) if conjectures_mode else groups
  per_group: list[dict[tuple[str, str], _ScoredEntry]] = [{} for _ in range(max(1, len(user_groups)))]
  _score_decl_rows(
      parsed, user_groups, per_group, kinds=kinds, carriers_mode=carriers_mode,
      conjectures_mode=conjectures_mode, fanin_map=local_fanin,
  )
  return _select_round_robin(user_groups, per_group, limit=limit, mega_hit_groups=mega_hit_groups)


def _search_decls(
    repo_root: Path, queries: Sequence[str], *, index_path: Path | None, layers: set[str],
    kinds: frozenset[str], carriers_mode: bool, limit: int, max_candidates: int = 8000,
    tok_only: bool = False, precomputed_delta: _DeltaState | None = None, shared_mm: mmap.mmap | None = None,
) -> list[dict[str, Any]]:
  """Unified declaration search helper using `index_path` when present, else live fallback."""
  if shared_mm is not None or (index_path is not None and index_path.is_file()):
    assert index_path is not None
    return _search_index_mmap(
        index_path, queries, repo_root=repo_root, layers=layers, kinds=kinds,
        carriers_mode=carriers_mode, conjectures_mode=False, limit=limit,
        max_candidates=max_candidates, tok_only=tok_only,
        precomputed_delta=precomputed_delta, shared_mm=shared_mm,
    )[0]
  return _search_live_fallback(
      repo_root, queries[:3], layers=layers, kinds=kinds,
      carriers_mode=carriers_mode, conjectures_mode=False, limit=limit,
  )[0]


def _decl_hit_dict(layer: str, kind: str, fqn: str, mod: str, line: int, fanin: int, sig: str) -> dict[str, Any]:
  return {"layer": layer, "kind": kind, "name": fqn, "module": mod, "line": line, "fanin": fanin, "signature": sig}


def check_names(
    repo_root: Path, names: Sequence[str], *, index_path: Path | None, layers: set[str],
    precomputed_delta: _DeltaState | None = None, shared_mm: mmap.mmap | None = None,
) -> dict[str, list[dict[str, Any]]]:
  """Checks whether each public FQN in `names` already exists across `layers`."""
  targets = [cn for nm in names if (cn := normalize_fqn(nm))]
  if not targets:
    return {}
  target_set = set(targets)
  seen_hits: dict[str, dict[tuple[str, str], dict[str, Any]]] = {nm: {} for nm in targets}

  if shared_mm is not None or (index_path is not None and index_path.is_file()):
    delta_files, cached_delta, delta_mods, _, git_exact = (
        (precomputed_delta or _resolve_horizon_delta_state(repo_root, index_path))  # type: ignore[arg-type]
        if ("PaperLib" in layers and (precomputed_delta is not None or index_path is not None))
        else ([], [], set(), 0, False)
    )
    exists_cache: dict[str, bool] = {}

    def _scan_mm(mm: mmap.mmap) -> None:
      _, _, meta_end, _, tok_start, type_tok_start = _parse_index_offsets(mm)

      def _record(target: str, raw: bytes) -> None:
        if len(p := raw.decode("utf-8", "replace").split("\t", 6)) == 7:
          layer, kind, fqn, mod, ls, fs, sig = p
          if layer in layers and fqn == target and mod not in delta_mods and (
              layer != "PaperLib" or git_exact or _horizon_mod_exists(repo_root, mod, exists_cache)
          ):
            seen_hits[target][(mod, fqn)] = _decl_hit_dict(
                layer, kind, fqn, mod, int(ls) if ls.isdigit() else 1, int(fs) if fs.isdigit() else 0, sig
            )

      for target in targets:
        short = target.rsplit(".", 1)[-1].lower()
        if tok_start < type_tok_start and short:
          offs, trunc, _, _ = _lookup_tok_offsets_ex(
              mm, tok_start, type_tok_start, "=" + short, exact_only=True,
              layers=layers, max_offsets=_TOK_STRATUM_CAP * len(_STRATUM_ORDER) + 1,
          )
          if not trunc:
            for off in offs:
              le = mm.find(b"\n", off, tok_start)
              _record(target, mm[off : tok_start if le < 0 else le])
            continue
        needle, pos = f"\t{target}\t".encode("utf-8"), meta_end
        while pos < tok_start and (hit := mm.find(needle, pos, tok_start)) >= 0:
          ls = mm.rfind(b"\n", meta_end, hit)
          le = mm.find(b"\n", hit + len(needle), tok_start)
          le = tok_start if le < 0 else le
          _record(target, mm[meta_end if ls < 0 else ls + 1 : le])
          pos = le + 1

    _with_mmap(index_path, shared_mm, _scan_mm, None)
    for kind, fqn, d_mod, lno, sig in cached_delta:
      if fqn in target_set:
        seen_hits[fqn][(d_mod, fqn)] = _decl_hit_dict("PaperLib", kind, fqn, d_mod, lno, 0, sig)
    if delta_files:
      short_bs = sorted({nm.rsplit(".", 1)[-1].encode("utf-8") for nm in targets})
      for mod, fp in delta_files:
        try:
          raw_b = fp.read_bytes()
        except OSError:
          continue
        if any(sb in raw_b for sb in short_bs):
          for d_lyr, kind, fqn, d_mod, lno, sig in parse_lean_file_text(raw_b.decode("utf-8", errors="replace"), "PaperLib", mod)[1]:
            if fqn in target_set:
              seen_hits[fqn][(d_mod, fqn)] = _decl_hit_dict(d_lyr, kind, fqn, d_mod, lno, 0, sig)
    return {nm: list(seen_hits[nm].values()) for nm in targets}

  # Unindexed live fallback: prefilter by short name (including named `instance` & `«...»`), verify exact FQN.
  short_alt = "|".join(re.escape(s) for s in sorted({nm.rsplit(".", 1)[-1] for nm in targets}))
  decl_pat = rf"\b(?:{_DECL_KIND_ALT})[ \t]+[^\s:({{\[]*(?:«(?:{short_alt})»|(?:{short_alt})(?:$|[.:\s(\[{{⦃]))"
  decl_rx = re.compile(decl_pat)
  rg_bin = shutil.which("rg")
  only_paperlib = all(t.startswith("PaperLib.") for t in targets)
  for layer, root in layer_roots(repo_root):
    if layer not in layers or (only_paperlib and layer != "PaperLib") or not root.is_dir():
      continue
    if rg_bin:
      proc = subprocess.run(
          [rg_bin, "-l", "--follow", "-g", "*.lean", "-g", "!Meta/**", "-g", "!Meta.lean", "-g", "!SmokeTest.lean", "-e", decl_pat, str(root)],
          capture_output=True, text=True, check=False,
      )
      cand_paths = [Path(p.strip()) for p in proc.stdout.splitlines() if p.strip()]
    else:
      cand_paths = []
      for ps in _collect_lean_files(root, skip_meta=(layer == "PaperLib")):
        try:
          if decl_rx.search(Path(ps).read_text(encoding="utf-8", errors="replace")):
            cand_paths.append(Path(ps))
        except OSError:
          continue
    for fp in cand_paths:
      try:
        src = fp.read_text(encoding="utf-8", errors="replace")
      except OSError:
        continue
      mod = module_name_for_path(layer, root, fp)
      for d_lyr, kind, fqn, d_mod, lno, sig in parse_lean_file_text(src, layer, mod)[1]:
        if fqn in target_set:
          seen_hits[fqn][(d_mod, fqn)] = _decl_hit_dict(d_lyr, kind, fqn, d_mod, lno, 0, sig)
  return {nm: list(seen_hits[nm].values()) for nm in targets}


def _load_utopic_rows_from_mm(mm: mmap.mmap, canon_layer: str) -> list[dict[str, Any]]:
  t_start, t_end, _, _, _, _ = _parse_index_offsets(mm)
  prefix_b = f"#UTOPIC\t{canon_layer}\t".encode("utf-8")
  pos = mm.find(prefix_b, t_start, t_end) if t_end > t_start else -1
  rows: list[dict[str, Any]] = []
  while 0 <= pos < t_end:
    nl = mm.find(b"\n", pos, t_end)
    le = t_end if nl < 0 else nl
    if len(p := mm[pos:le].decode("utf-8", "replace").split("\t", 7)) == 8:
      _, _, area, sub, fcnt, scnt, fi_sum, top_csv = p
      rows.append({
          "layer": canon_layer, "area": area, "subarea": sub,
          "files": int(fcnt) if fcnt.isdigit() else 0, "subdirs": int(scnt) if scnt.isdigit() else 0,
          "fanin": int(fi_sum) if fi_sum.isdigit() else 0,
          "top_modules": [x for x in top_csv.split(",") if x],
      })
    pos = mm.find(prefix_b, le + 1, t_end)
  return rows


def _scan_layer_modules_in_mm(
    mm: mmap.mmap, canon_layer: str, prefix_segs: Sequence[str], *,
    prefix_only: bool = False, skip_ci_retry: bool = False,
) -> dict[str, tuple[int, int, list[str]]]:
  """Collects `{mod: (public_decls, fanin, top_carriers)}` for `canon_layer.<prefix_segs>` from `mm`."""
  if not prefix_segs:
    return {}
  _, _, meta_end, carriers_end, tok_start, _ = _parse_index_offsets(mm)
  decl_cnts: dict[str, int] = defaultdict(int)
  mod_fanin: dict[str, int] = {}
  type_c: dict[str, list[str]] = defaultdict(list)
  def_c: dict[str, list[str]] = defaultdict(list)

  def _record(cols: list[bytes], is_carrier: bool) -> None:
    mod = normalize_fqn(cols[3].decode("utf-8", "replace"))
    if decl_cnts[mod] == 0:
      mod_fanin[mod] = int(cols[5]) if len(cols) > 5 and cols[5].isdigit() else 0
    decl_cnts[mod] += 1
    if is_carrier and len(tc := type_c[mod]) < 4:
      kind = cols[1].decode("ascii", "ignore")
      short = cols[2].rsplit(b".", 1)[-1].decode("utf-8", "replace")
      if short and kind in TYPE_KINDS and short not in tc:
        tc.append(short)
      elif short and kind in ("def", "abbrev") and len(dc := def_c[mod]) < 4 and short not in dc and short not in tc:
        dc.append(short)

  segments = [
      (_bisect_layer_range(mm, meta_end, carriers_end, canon_layer), True),
      (_bisect_layer_range(mm, carriers_end, tok_start, canon_layer), False),
  ]
  target_b = ".".join((canon_layer, *prefix_segs)).encode("utf-8")
  dot_b = target_b + b"."
  needle = b"\t" + (dot_b if prefix_only else target_b)
  for (lo, hi), is_c in segments:
    pos = lo
    while pos < hi and (hit := mm.find(needle, pos, hi)) >= 0:
      after = hit + len(needle)
      if not prefix_only and after < hi and mm[after] not in (46, 9):
        pos = after
        continue
      ls = mm.rfind(b"\n", lo, hit)
      le = mm.find(b"\n", after, hi)
      le = hi if le < 0 else le
      cols = mm[lo if ls < 0 else ls + 1 : le].split(b"\t", 6)
      if len(cols) >= 6 and (cols[3].startswith(dot_b) or (not prefix_only and cols[3] == target_b)):
        _record(cols, is_c)
      pos = le + 1

  if not decl_cnts and not skip_ci_retry and not prefix_only:
    target_l, dot_l = target_b.lower(), dot_b.lower()
    ci_rx = re.compile(re.escape(needle) + rb"(?=[.\t])", re.I)
    for (lo, hi), is_c in segments:
      pos = lo
      while pos < hi and (m := ci_rx.search(mm, pos, hi)) is not None:
        ls = mm.rfind(b"\n", lo, m.start())
        le = mm.find(b"\n", m.end(), hi)
        le = hi if le < 0 else le
        cols = mm[lo if ls < 0 else ls + 1 : le].split(b"\t", 6)
        if len(cols) >= 6 and ((ml := cols[3].lower()) == target_l or ml.startswith(dot_l)):
          _record(cols, is_c)
        pos = le + 1

  return {
      mod: (dcnt, mod_fanin.get(mod, 0), list(dict.fromkeys([*type_c.get(mod, ()), *def_c.get(mod, ())]))[:4])
      for mod, dcnt in decl_cnts.items()
  }


def _rank_mod_map(mod_map: dict[str, tuple[int, int, list[str]]], cap: int) -> list[dict[str, Any]]:
  ranked = sorted(
      mod_map.items(),
      key=lambda kv: (-kv[1][1], kv[0].rsplit(".", 1)[-1] not in ("Basic", "Defs"), kv[0].count("."), kv[0]),
  )
  return [
      {"module": mod, "public_decls": dcnt, "fanin": fi, "top_carriers": tcs}
      for mod, (dcnt, fi, tcs) in (ranked[:cap] if cap > 0 else ranked)
  ]


def query_upstream_topics_from_index(
    index_path: Path, spec: str, *, limit: int = 30, shared_mm: mmap.mmap | None = None, skip_ci_retry: bool = False
) -> dict[str, Any]:
  """Serves `--topics <UpstreamLayer>[/<Area>[/<Sub>]]` from the TSV index (<50ms)."""
  cleaned = spec.strip().strip("/").removesuffix(".lean")
  segs = split_lean_name(cleaned.replace("/", "."))
  canon_layer = _UPSTREAM_LAYER_MAP.get(segs[0].lower(), "") if segs else ""
  if not canon_layer:
    return {"query": spec, "module": cleaned, "error": f"invalid upstream prefix: {spec!r}"}
  tail = segs[1:]
  canon_mod = ".".join((canon_layer, *tail))

  def _run(mm: mmap.mmap) -> dict[str, Any]:
    utopics = _load_utopic_rows_from_mm(mm, canon_layer)
    if not tail:
      by_area: dict[str, list[dict[str, Any]]] = defaultdict(list)
      for r in utopics:
        by_area[str(r["area"])].append(r)
      if not by_area:
        return {"query": spec, "module": canon_layer, "layer": canon_layer,
                "error": f"no indexed `{canon_layer}` modules in declaration index"}
      areas_out = []
      for a_nm, rows in sorted(by_area.items()):
        subs = sorted(rows, key=lambda s: (-int(s["fanin"]), -int(s["files"]), str(s["subarea"])))
        top_subs: list[str] = []
        for s in subs:
          top_subs.extend(s["top_modules"][:3] if s["subarea"] == "(root)" else [f"{s['subarea']}({s['files']}f)"])
          if len(top_subs) >= 6:
            break
        areas_out.append({
            "area": a_nm, "subareas": sum(1 for s in subs if s["subarea"] != "(root)"),
            "files": sum(int(s["files"]) for s in subs), "fanin": sum(int(s["fanin"]) for s in subs),
            "top_subareas": top_subs[:6],
        })
      return {
          "query": spec, "module": canon_layer, "layer": canon_layer, "is_layer_root": True,
          "indexed": True, "total_areas": len(areas_out),
          "total_modules": sum(int(a["files"]) for a in areas_out), "areas": areas_out,
      }

    eff_tail, matched_subs, canon_area = list(tail), [], ""
    if utopics:
      canon_area = next((str(r["area"]) for r in utopics if str(r["area"]).lower() == tail[0].lower()), "")
      if canon_area:
        eff_tail[0] = canon_area
        area_rows = [r for r in utopics if r["area"] == canon_area]
        if len(tail) == 1:
          matched_subs = sorted(
              (r for r in area_rows if r["subarea"] != "(root)"),
              key=lambda r: (-int(r["fanin"]), -int(r["files"]), str(r["subarea"])),
          )
          tot_files = sum(int(r["files"]) for r in area_rows)
          if canon_layer == "Mathlib" and tot_files > 120 and matched_subs:
            all_subs = [*matched_subs, *(r for r in area_rows if r["subarea"] == "(root)")]
            return {
                "query": spec, "module": f"{canon_layer}.{canon_area}", "path": f"{canon_layer}/{canon_area}",
                "layer": canon_layer, "is_prefix": True, "indexed": True, "total_modules": tot_files,
                "total_subareas": len(all_subs), "subareas": all_subs[: max(1, limit)], "modules": [],
            }
        elif csub := next(
            (str(r["subarea"]) for r in area_rows if str(r["subarea"]).lower() == tail[1].lower() and r["subarea"] != "(root)"), ""
        ):
          eff_tail[1] = csub

    mod_map = _scan_layer_modules_in_mm(
        mm, canon_layer, eff_tail, skip_ci_retry=(skip_ci_retry or bool(utopics and not canon_area))
    )
    if not mod_map:
      return {"query": spec, "module": canon_mod, "layer": canon_layer, "indexed": True,
              "error": f"module or topic `{canon_mod}` not found in declaration index"}

    depth = 1 + len(eff_tail)
    resolved_pfx = ".".join(next(iter(mod_map)).split(".")[:depth])
    resolved_path = resolved_pfx.replace(".", "/")
    if len(mod_map) == 1 and resolved_pfx in mod_map:
      return {
          "query": spec, "module": resolved_pfx, "path": f"{resolved_path}.lean", "layer": canon_layer,
          "is_prefix": True, "indexed": True, "total_modules": 1, "subareas": [],
          "modules": _rank_mod_map(mod_map, 1),
      }

    if not matched_subs:
      cgroups: dict[str, list[tuple[str, int]]] = defaultdict(list)
      cdirs: dict[str, set[str]] = defaultdict(set)
      for mod, (_, fi, _) in mod_map.items():
        if len(mp := mod.split(".")) > depth + 1:
          cgroups[mp[depth]].append(("/".join(mp[depth + 1 :]), fi))
          if len(mp) >= depth + 3:
            cdirs[mp[depth]].add(mp[depth + 1])
      area_rel = "/".join(resolved_pfx.split(".")[1:])
      for sub_nm, items in cgroups.items():
        rt = sorted(items, key=lambda x: (-x[1], x[0] not in ("Basic", "Defs"), x[0].count("/"), x[0]))
        matched_subs.append({
            "layer": canon_layer, "area": area_rel, "subarea": sub_nm, "files": len(items),
            "subdirs": len(cdirs.get(sub_nm, ())), "fanin": sum(fi for _, fi in items),
            "top_modules": [f"{t}({fi})" if fi > 0 else t for t, fi in rt[:5]],
        })
      matched_subs.sort(key=lambda r: (-int(r["fanin"]), -int(r["files"]), str(r["subarea"])))

    return {
        "query": spec, "module": resolved_pfx, "path": resolved_path, "layer": canon_layer,
        "is_prefix": True, "indexed": True, "total_modules": len(mod_map),
        "total_subareas": len(matched_subs),
        "subareas": matched_subs[: max(1, limit)] if limit > 0 else matched_subs,
        "modules": _rank_mod_map(mod_map, max(12, min(40, limit)) if limit > 0 else 0),
    }

  return _with_mmap(index_path, shared_mm, _run, {"query": spec, "module": canon_mod, "error": "empty declaration index"})


def _topic_row_dict(area: str, sub: str, fcnt: int, scnt: int, fanin: int, top_csv: str) -> dict[str, Any]:
  return {
      "area": area, "subarea": sub, "files": fcnt, "subdirs": scnt, "fanin": fanin,
      "top_modules": [x for x in top_csv.split(",") if x],
      "legacy": bool(LEGACY_SUBAREA_RE.match(sub)) or area not in CANONICAL_AREAS,
  }


def load_topics(
    repo_root: Path, *, index_path: Path | None,
    precomputed_delta: _DeltaState | None = None, shared_mm: mmap.mmap | None = None,
) -> list[dict[str, Any]]:
  """Loads `PaperLib/<Area>/<Subarea>/` directory stats from TSV header + delta or disk."""
  indexed_fi: dict[tuple[str, str], int] = {}
  mh_root = repo_root / "PaperLib"
  if index_path is not None and index_path.is_file():
    _, _, delta_mods, _, _ = precomputed_delta or _resolve_horizon_delta_state(repo_root, index_path)
    rows: dict[tuple[str, str], dict[str, Any]] = {}

    def _read_hdr(mm: mmap.mmap) -> None:
      t0, t1, _, _, _, _ = _parse_index_offsets(mm)
      for ln in (mm[t0:t1].decode("utf-8", "replace").splitlines() if t1 > t0 else ()):
        if ln.startswith("#TOPIC\t") and len(p := ln.split("\t", 6)) == 7:
          fi = int(p[5])
          indexed_fi[(p[1], p[2])] = fi
          rows[(p[1], p[2])] = _topic_row_dict(p[1], p[2], int(p[3]), int(p[4]), fi, p[6])

    def _ingest(files: list[str]) -> None:
      for a2, s2, fc, sc, fi, csv in _compute_layer_topics("PaperLib", files, mh_root, {}):
        rows[(a2, s2)] = _topic_row_dict(a2, s2, fc, sc, indexed_fi.get((a2, s2), fi), csv)

    _with_mmap(index_path, shared_mm, _read_hdr, None)
    if rows:
      if not delta_mods:
        return list(rows.values())
      try:
        mod_state = _LAST_DELTA_MOD_STATE.get((str(repo_root), str(index_path.resolve())))
      except OSError:
        mod_state = None
      present_d, deleted_d, t_sha, h_sha = mod_state or (frozenset(), frozenset(), "", "")
      use_git = bool(t_sha and h_sha and t_sha != h_sha)

      touched_subs: set[tuple[str, str]] = set()
      touched_roots: set[str] = set()
      for mod in delta_mods:
        segs = split_lean_name(mod)
        if segs[:1] == ["PaperLib"] and len(segs) >= 4:
          touched_subs.add((segs[1], segs[2]))
        elif segs[:1] == ["PaperLib"] and len(segs) == 3:
          touched_roots.add(segs[1])

      git_files: dict[tuple[str, str], list[str]] = defaultdict(list)
      if use_git and touched_subs:
        specs = [f"PaperLib/{a}/{s}/" for a, s in sorted(touched_subs)]
        for off in range(0, len(specs), 128):
          for rel in _git_z_horizon_paths(repo_root, ["ls-tree", "-r", "--name-only", "-z", t_sha, "--", *specs[off : off + 128]]):
            rp = rel.split("/")
            if len(rp) >= 4 and (mr := _horizon_mod_from_relpath(rel)) and mr not in deleted_d:
              git_files[(rp[1], rp[2])].append(str(repo_root / rel))
        for pmod in present_d:
          ps = split_lean_name(pmod)
          if ps[:1] == ["PaperLib"] and len(ps) >= 4 and (key := (ps[1], ps[2])) in touched_subs:
            if (fstr := str(repo_root.joinpath(*ps).with_suffix(".lean"))) not in git_files[key]:
              git_files[key].append(fstr)

      for area, sub in touched_subs:
        rows.pop((area, sub), None)
        if use_git:
          sfiles = git_files.get((area, sub), [])
        else:
          sfiles = _collect_lean_files(mh_root / area / sub)
          if (sleaf := mh_root / area / f"{sub}.lean").is_file():
            sfiles.append(str(sleaf))
        _ingest(sfiles)
      for area in touched_roots:
        rows.pop((area, "(root)"), None)
        if (adir := mh_root / area).is_dir():
          root_leaves = []
          try:
            with os.scandir(adir) as it:
              for e in it:
                if e.name.endswith(".lean") and not e.name.startswith(".") and e.is_file(follow_symlinks=False):
                  if (pdir := adir / e.name[:-5]).is_dir():
                    _ingest([*_collect_lean_files(pdir), e.path])
                  else:
                    root_leaves.append(e.path)
          except OSError:
            pass
          _ingest(root_leaves)
      return [rows[k] for k in sorted(rows, key=lambda k: (k[0], -int(rows[k]["fanin"]), -int(rows[k]["files"]), k[1]))]

  return [
      _topic_row_dict(a, s, fc, sc, indexed_fi.get((a, s), fi), csv)
      for a, s, fc, sc, fi, csv in _compute_layer_topics("PaperLib", _collect_lean_files(mh_root, skip_meta=True), mh_root, {})
  ]


def search_live_megatheorems(
    repo_root: Path, queries: Sequence[str], *, limit: int,
    matched_group_indices: set[int] | None = None, only_modules: set[str] | None = None,
) -> list[dict[str, str]]:
  if not queries or not (groups := _prepare_query_groups(queries)):
    return []
  decls = (
      [d for mod in sorted(only_modules) for d in lean_source.scan_module_megatheorems(repo_root, mod)]
      if only_modules is not None else lean_source.scan_repo_megatheorems(repo_root)
  )
  hits: list[dict[str, str]] = []
  for d in decls:
    hay = f"{d.theorem} {d.module} {d.citation}".encode("utf-8")
    if hgis := [gi for gi, g in enumerate(groups) if _group_matches_bytes(g, hay)]:
      if matched_group_indices is not None:
        matched_group_indices.update(hgis)
      if len(hits) < limit:
        hits.append({"theorem": d.theorem, "module": d.module, "citation": d.citation[:110]})
  return hits


# ---------------------------------------------------------------------------
# Module API Summary (`--module`), Collision Check (`--check-file`) & Revdeps
# ---------------------------------------------------------------------------

_MODULE_API_CMD_RE = re.compile(
    rf"^[ \t]{{0,4}}(?:{_SCOPE_BRANCHES}|{_ATTR_PREFIX}(?P<mods>{_MODIFIERS_RE})"
    rf"(?P<kind>{_DECL_KIND_ALT})\b(?P<rest>[^\n]*))",
    re.MULTILINE,
)
_API_IDENT_PAT = r"^(?P<nm>«[^»\r\n]+»|[A-Za-z_\u00a0-\uffff][A-Za-z0-9_'.\u00a0-\uffff«»]*)"
_FIELD_LINE_RE = re.compile(
    r"^[ \t]{2,8}(?:@\[[^\]\n]*\][ \t]*)?(?P<fname>(?:«[^»\r\n]+»|[A-Za-z_][A-Za-z0-9_']*))"
    r"(?P<ftail>[ \t]*(?:[\(\[\{⦃][^\n]*)?:[ \t]*[^\n]+)$"
)
_CTOR_LINE_RE = re.compile(r"^[ \t]{1,8}\|[ \t]*(?P<cname>(?:«[^»\r\n]+»|[A-Za-z_][A-Za-z0-9_']*))")
_EXPOSE_ATTR_TOKEN_RE = re.compile(r"(?:@\[|attribute\s*\[)[^\]]*\bexpose\b[^\]]*\]")
_ATTR_ONLY_LINE_RE = re.compile(
    r"^(?:(?:@\[[^\]]*\]|private|protected|public|noncomputable|partial|unsafe|scoped|local|\s)+$"
    r"|attribute\s*\[[^\]]*\]\s*in\s*$)"
)
_POSTHOC_EXPOSE_CMD_RE = re.compile(
    r"(?m)^[ \t]*(?:local[ \t]+|scoped[ \t]+)?attribute[ \t]*\[[^\]]*\bexpose\b[^\]]*\](?!\s*in\b)"
    r"([ \t]*[^\n]*(?:\n[ \t]{2,}(?:«|[A-Za-z_])[^\n]*)*)"
)
_REVDEP_TOP_MAP: dict[str, str] = {**_UPSTREAM_LAYER_MAP, "paperlib": "PaperLib", "papers": "Papers"}


def _rel_or_str(path: Path, repo_root: Path) -> str:
  for p, r in ((path, repo_root), (path.resolve(), repo_root.resolve())):
    try:
      return p.relative_to(r).as_posix()
    except ValueError:
      continue
  return str(path)


def _resolve_module_target(
    repo_root: Path, spec: str
) -> tuple[str, str, Path | None, list[tuple[str, Path]], str]:
  """Resolves `--module <spec>` into `(mod_name, rel_path, file_or_None, dir_leaves, err)`."""
  cleaned = spec.strip()
  if not cleaned:
    return ("", "", None, [], "empty module specifier")
  wildcard = False
  while cleaned.endswith((".*", "/*")):
    wildcard, cleaned = True, cleaned[:-2].strip()
  if cleaned.endswith("*") and len(cleaned) > 1:
    wildcard, cleaned = True, cleaned.rstrip("*").rstrip("./").strip()
  if not cleaned:
    return ("", "", None, [], f"invalid wildcard module specifier: {spec!r}")

  roots_by_layer = dict(layer_roots(repo_root))
  all_roots = [*roots_by_layer.items(), ("Papers", repo_root / "Papers")]

  def _mod_and_rel(fpath: Path) -> tuple[str, str]:
    fres = fpath.resolve()
    for lyr, lroot in all_roots:
      if lroot.is_dir():
        try:
          sub = fres.relative_to(lroot.resolve()).with_suffix("")
          return (".".join((lyr, *sub.parts)), _rel_or_str(fpath, repo_root))
        except ValueError:
          continue
    rel_s = _rel_or_str(fres, repo_root)
    if rel_s != str(fres):
      return (rel_s.removesuffix(".lean").replace("/", "."), rel_s)
    return (fres.stem, str(fres))

  path_cands = [Path(cleaned), repo_root / cleaned]
  if not cleaned.endswith(".lean") and ("/" in cleaned or os.sep in cleaned):
    path_cands.extend((Path(f"{cleaned}.lean"), repo_root / f"{cleaned}.lean"))
  for pc in path_cands:
    if pc.is_file() and pc.suffix == ".lean":
      return (*_mod_and_rel(pc), pc, [], "")
  for pc in path_cands:
    if pc.is_dir() and ("/" in cleaned or cleaned in roots_by_layer):
      leaves = [(_mod_and_rel(Path(p))[0], Path(p)) for p in _collect_lean_files(pc, skip_meta=(pc.name == "PaperLib"))]
      stripped = cleaned.strip("/")
      return (stripped.replace("/", "."), stripped, None, leaves, "")

  segs = split_lean_name(cleaned.removesuffix(".lean").strip("/").replace("/", "."))
  if not segs:
    return (cleaned, "", None, [], f"invalid module name: {spec!r}")
  top_map = {k.lower(): (k, v) for k, v in all_roots}
  if (matched := top_map.get(segs[0].lower())) is not None:
    canon_lyr, lroot = matched
    tail = segs[1:]
    canon_mod = ".".join((canon_lyr, *tail)) if tail else canon_lyr
    # Coalesce un-guillemeted dot-containing `Papers/<slug>` segments (e.g. `Papers.arxiv-2401.12345.Main`).
    if (
        canon_lyr == "Papers" and len(tail) >= 2 and lroot.is_dir()
        and not (lroot.joinpath(*tail).with_suffix(".lean").is_file() or lroot.joinpath(*tail).is_dir())
    ):
      for join_k in (2, 3):
        if len(tail) >= join_k:
          slug = ".".join(tail[:join_k])
          if (lroot / slug).is_dir() or (lroot / f"{slug}.lean").is_file():
            tail = [slug, *tail[join_k:]]
            canon_mod = ".".join((canon_lyr, f"«{slug}»", *tail[1:]))
            break
    if tail and lroot.is_dir():
      exact_d = lroot.joinpath(*tail)
      exact_f = exact_d.with_suffix(".lean")
      if not wildcard and exact_f.is_file():
        return (canon_mod, _mod_and_rel(exact_f)[1], exact_f, [], "")
      if exact_d.is_dir():
        leaves = [(module_name_for_path(canon_lyr, lroot, Path(p)), Path(p)) for p in _collect_lean_files(exact_d)]
        return (canon_mod, _rel_or_str(exact_d, repo_root), None, leaves, "")
      ci_hits = _resolve_case_insensitive_subpath(lroot, tail)
      if len(ci_hits) == 1 and ci_hits[0].stem.lower() == tail[-1].lower():
        return (*_mod_and_rel(ci_hits[0]), ci_hits[0], [], "")
      if ci_hits:
        leaves = [(module_name_for_path(canon_lyr, lroot, p), p) for p in ci_hits]
        return (canon_mod, canon_mod.replace(".", "/"), None, leaves, "")
    return (canon_mod, "", None, [], f"module `{canon_mod}` not found")

  if segs[0] in CANONICAL_AREAS:
    return _resolve_module_target(repo_root, "PaperLib." + ".".join(segs))
  return (cleaned, "", None, [], f"module `{spec}` not found")


def _is_project_content_module(mod: str) -> bool:
  if mod.startswith("PaperLib."):
    return mod not in ("PaperLib.Meta", "PaperLib.SmokeTest") and not mod.startswith("PaperLib.Meta.")
  return mod.startswith("Papers.")


def _read_header_chunk(fpath: Path) -> str:
  try:
    with fpath.open("r", encoding="utf-8", errors="replace") as fh:
      return strip_comments_and_strings(fh.read(65536))
  except OSError:
    return ""


def compute_static_transitive_megatheorems(
    repo_root: Path, root_mod: str, direct_imports: Sequence[str], *,
    direct_source_megas: Sequence[str] = (), cache: dict[str, object] | None = None,
) -> list[dict[str, object]]:
  """Walks header `import` edges across `PaperLib.*`/`Papers.*` for transitive `megatheorem`s."""
  canon_root = normalize_fqn(root_mod)
  proj_imports = [imp for imp in direct_imports if _is_project_content_module(imp) and imp != canon_root]
  if not direct_source_megas and not proj_imports and not _is_project_content_module(canon_root):
    return []

  ctx = cache if cache is not None else {}
  imp_cache: dict[str, list[str]] = ctx.setdefault("imp_cache", {})  # type: ignore[assignment]
  mega_cache: dict[str, list[str]] = ctx.setdefault("src_mega_cache", {})  # type: ignore[assignment]
  direct_norm = sorted(filter(None, (normalize_fqn(raw) for raw in direct_source_megas)))
  found: dict[tuple[str, str], dict[str, object]] = {
      (canon_root, thm): {"theorem": thm, "module": canon_root, "direct": True} for thm in set(direct_norm)
  }

  def _proj_file(mod: str) -> Path | None:
    segs = split_lean_name(mod) if _is_project_content_module(mod) else []
    return fp if len(segs) >= 2 and (fp := repo_root.joinpath(*segs).with_suffix(".lean")).is_file() else None

  visited = {canon_root, *proj_imports}
  q: deque[str] = deque(dict.fromkeys(proj_imports))
  while q:
    cur = q.popleft()
    cur_fp: Path | None = None
    if (cur_imps := imp_cache.get(cur)) is None:
      cur_fp = _proj_file(cur)
      cur_imps = extract_header_imports_masked(_read_header_chunk(cur_fp)) if cur_fp else []
      imp_cache[cur] = cur_imps
    if cur.startswith("PaperLib.") and not cur.startswith("PaperLib.Meta"):
      if (local_m := mega_cache.get(cur)) is None:
        cur_fp = cur_fp or _proj_file(cur)
        local_m = []
        if cur_fp is not None:
          try:
            _, c_decls = parse_lean_file_text(cur_fp.read_text(encoding="utf-8", errors="replace"), "PaperLib", cur)
            local_m = [t for _, k, fqn, _, _, _ in c_decls if k == "megatheorem" and (t := normalize_fqn(fqn))]
          except OSError:
            pass
        mega_cache[cur] = local_m
      for thm in sorted(set(local_m)):
        found.setdefault((cur, thm), {"theorem": thm, "module": cur, "direct": False})
    for nxt in cur_imps:
      if nxt not in visited and _is_project_content_module(nxt):
        visited.add(nxt)
        q.append(nxt)
  return sorted(found.values(), key=lambda d: (not d["direct"], str(d["module"]), str(d["theorem"])))


def _collect_posthoc_exposed_names(masked: str) -> set[str]:
  out: set[str] = set()
  for pm in _POSTHOC_EXPOSE_CMD_RE.finditer(masked):
    if not pm.group(0).lstrip().startswith("local "):
      for tok in pm.group(1).split():
        if cn := normalize_fqn(tok.strip(",")):
          out.add(cn)
          out.add(cn.rsplit(".", 1)[-1])
  return out


def _line_has_preceding_expose_attr(masked_lines: Sequence[str], lno: int) -> bool:
  if not (1 <= lno <= len(masked_lines)):
    return False
  if _EXPOSE_ATTR_TOKEN_RE.search(masked_lines[lno - 1]):
    return True
  for idx in range(lno - 2, max(-1, lno - 10), -1):
    st = masked_lines[idx].strip()
    if not st:
      continue
    if not _ATTR_ONLY_LINE_RE.match(st):
      break
    if _EXPOSE_ATTR_TOKEN_RE.search(st):
      return True
  return False


def _git_cat_head_module_source(repo_root: Path, spec: str) -> tuple[str, str, str] | None:
  """Sparse-checkout fallback: reads `HEAD:<rel>.lean` via `git cat-file blob`."""
  segs = split_lean_name(spec.strip().strip("/").removesuffix(".lean").replace("/", "."))
  if segs and segs[0] in CANONICAL_AREAS:
    segs = ["PaperLib", *segs]
  if len(segs) < 2 or segs[0] not in ("PaperLib", "Papers"):
    return None
  rel = "/".join(segs) + ".lean"
  rc, out = _git_run_bytes(repo_root, ["cat-file", "blob", f"HEAD:{rel}"])
  return (".".join(segs), rel, out.decode("utf-8", errors="replace")) if rc == 0 else None


def _summarize_module_from_index(
    index_path: Path, spec: str, *, max_decls: int, shared_mm: mmap.mmap | None = None,
) -> dict[str, object] | None:
  """Fast mmap lookup for exact module or directory prefix in the declaration index."""
  cleaned = spec.strip().strip("/")
  if not cleaned:
    return None
  is_leaf = cleaned.endswith(".lean")
  is_glob = cleaned.endswith((".*", "/*"))
  norm = (cleaned[:-2] if is_glob else cleaned).removesuffix(".lean").replace("/", ".")
  if not (segs := split_lean_name(norm)):
    return None
  if segs[0] in CANONICAL_AREAS:
    segs = ["PaperLib", *segs]
  canon_layer = _LAYER_BY_LOWER.get(segs[0].lower(), segs[0])
  segs = [canon_layer, *segs[1:]]
  canon_mod = ".".join(segs)
  exact_needle = f"\t{canon_mod}\t".encode("utf-8")

  def _scan(mm: mmap.mmap) -> dict[str, object] | None:
    _, _, start_off, _, end_off, _ = _parse_index_offsets(mm)
    decls: list[dict[str, object]] = []
    if not is_glob:
      pos, nlen = start_off, len(exact_needle)
      while pos < end_off and (hit := mm.find(exact_needle, pos, end_off)) >= 0:
        ls = mm.rfind(b"\n", start_off, hit)
        ls = start_off if ls < 0 else ls + 1
        le = mm.find(b"\n", hit + nlen, end_off)
        le = end_off if le < 0 else le
        if mm[ls : ls + 1] != b"#":
          parts = mm[ls:le].decode("utf-8", errors="replace").split("\t", 6)
          if len(parts) >= 6 and normalize_fqn(parts[3]) == canon_mod:
            decls.append({
                "kind": parts[1], "name": parts[2],
                "line": int(parts[4]) if parts[4].isdigit() else 1,
                "signature": parts[6] if len(parts) > 6 else "", "detail": "",
            })
        pos = le + 1
    if decls:
      decls.sort(key=lambda d: int(d["line"]))  # type: ignore[arg-type]
      shown = decls[:max_decls] if (max_decls > 0 and len(decls) > max_decls) else decls
      return {
          "query": spec, "module": canon_mod, "path": "/".join(segs) + ".lean (index)",
          "lines": max(int(d["line"]) for d in decls), "imports": [], "namespaces": [],  # type: ignore[arg-type]
          "total_public_decls": len(decls), "omitted_decls": len(decls) - len(shown),
          "declarations": shown, "megatheorems": [], "indexed": True,
      }
    if is_leaf or canon_layer not in LAYER_RANK or len(segs) < 2:
      return None
    mod_map = _scan_layer_modules_in_mm(mm, canon_layer, segs[1:], prefix_only=True, skip_ci_retry=True)
    if not mod_map:
      return None
    shown_mods = _rank_mod_map(mod_map, max_decls)
    return {
        "query": spec, "module": canon_mod, "path": "/".join(segs), "is_prefix": True,
        "indexed": True, "total_modules": len(mod_map),
        "omitted_modules": max(0, len(mod_map) - len(shown_mods)),
        "subareas": [], "modules": shown_mods,
    }

  return _with_mmap(index_path, shared_mm, _scan, None)


def _upstream_layer_is_populated(lroot: Path | None, cache: dict[str, object] | None) -> bool:
  if lroot is None:
    return False
  key = f"_up_pop:{lroot}"
  if cache is not None and key in cache:
    return bool(cache[key])
  pop = False
  try:
    if lroot.is_dir():
      with os.scandir(lroot) as it:
        pop = any(not e.name.startswith(".") for e in it)
  except OSError:
    pass
  if cache is not None:
    cache[key] = pop
  return pop


def summarize_module_api(
    repo_root: Path, spec: str, *, max_decls: int = 200, include_megatheorems: bool = True,
    mega_cache: dict[str, object] | None = None, index_path: Path | None = None,
    shared_mm: mmap.mmap | None = None,
) -> dict[str, object]:
  """Extracts a compact public-API summary (no proof bodies) for `--module`."""
  has_idx = shared_mm is not None or (index_path is not None and index_path.is_file())
  cleaned_sp = spec.strip().strip("/")
  is_glob_sp = cleaned_sp.endswith((".*", "/*"))
  stem_sp = cleaned_sp[:-2] if is_glob_sp else cleaned_sp
  sp_segs = split_lean_name(stem_sp.removesuffix(".lean").replace("/", "."))

  if sp_segs and (canon_lyr := _UPSTREAM_LAYER_MAP.get(sp_segs[0].lower())):
    lroots_map: dict[str, Path] = (
        mega_cache.setdefault("_layer_roots", dict(layer_roots(repo_root)))  # type: ignore[assignment]
        if mega_cache is not None else dict(layer_roots(repo_root))
    )
    lroot, tail_sp = lroots_map.get(canon_lyr), sp_segs[1:]
    local_pop = _upstream_layer_is_populated(lroot, mega_cache)
    has_leaf = bool(tail_sp and lroot and not is_glob_sp and lroot.joinpath(*tail_sp).with_suffix(".lean").is_file())
    has_dir = bool(tail_sp and lroot and not stem_sp.endswith(".lean") and lroot.joinpath(*tail_sp).is_dir())
    if local_pop and tail_sp and not has_leaf and not has_dir:
      if not (lroot and _resolve_case_insensitive_subpath(lroot, tail_sp)):
        return {"query": spec, "error": f"module `{'.'.join((canon_lyr, *tail_sp))}` not found"}
    if has_idx and index_path is not None and not stem_sp.endswith(".lean") and not has_leaf:
      up_res = query_upstream_topics_from_index(
          index_path, stem_sp if is_glob_sp else spec,
          limit=max_decls if max_decls > 0 else 40, shared_mm=shared_mm, skip_ci_retry=has_dir,
      )
      if "error" not in up_res and (up_res.get("modules") or up_res.get("subareas") or up_res.get("areas")):
        up_res["query"] = spec
        return up_res
      if not local_pop:
        return {"query": spec, "error": str(up_res.get("error") or f"module `{spec}` not found")}

  mod_name, rel_path, fpath, dir_leaves, err = _resolve_module_target(repo_root, spec)
  src: str | None = None
  if err:
    if (git_hit := _git_cat_head_module_source(repo_root, spec)) is not None:
      mod_name, rel_path, src, err = *git_hit, ""
    elif has_idx and index_path is not None:
      if (idx_hit := _summarize_module_from_index(index_path, spec, max_decls=max_decls, shared_mm=shared_mm)) is not None:
        return idx_hit
  if err:
    return {"query": spec, "module": mod_name, "error": err}

  if fpath is None and src is None:
    m_ctx = mega_cache if mega_cache is not None else {}
    leaf_summaries: list[dict[str, object]] = []
    for lmod, lpath in dir_leaves[:40]:
      try:
        lsrc = lpath.read_text(encoding="utf-8", errors="replace")
      except OSError:
        continue
      limps, ldecls = parse_lean_file_text(lsrc, lmod.split(".", 1)[0], lmod)
      c_names = list(dict.fromkeys([
          *(d[2].rsplit(".", 1)[-1] for d in ldecls if d[1] in TYPE_KINDS),
          *(d[2].rsplit(".", 1)[-1] for d in ldecls if d[1] in ("def", "abbrev", "megatheorem")),
      ]))[:4]
      entry: dict[str, object] = {
          "module": lmod, "lines": lsrc.count("\n") + 1, "public_decls": len(ldecls), "top_carriers": c_names,
      }
      if include_megatheorems:
        lmegas = compute_static_transitive_megatheorems(
            repo_root, lmod, limps,
            direct_source_megas=[d[2] for d in ldecls if d[1] == "megatheorem"], cache=m_ctx,
        )
        entry["megatheorems"] = [str(m["theorem"]) for m in lmegas]
      leaf_summaries.append(entry)
    return {
        "query": spec, "module": mod_name, "path": rel_path, "is_prefix": True,
        "total_modules": len(dir_leaves), "modules": leaf_summaries,
    }

  if src is None:
    assert fpath is not None
    try:
      src = fpath.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
      return {"query": spec, "module": mod_name, "error": str(exc)}

  masked = strip_comments_and_strings(src)
  masked_lines = masked.split("\n")
  imports = extract_header_imports_masked(masked)
  is_mod = bool(_MODULE_KW_RE.match(masked))
  posthoc_exposed = _collect_posthoc_exposed_names(masked) if is_mod else set()
  scopes: list[tuple[str, list[str], bool, bool]] = []
  ns_segments: list[str] = []
  public_namespaces: list[str] = []
  seen_ns: set[str] = set()
  decls: list[dict[str, object]] = []

  def _cur_vis() -> tuple[bool, bool]:
    return (scopes[-1][2], scopes[-1][3]) if scopes else (not is_mod, not is_mod)

  def _mod_vis(mod_str: str, lno: int) -> tuple[bool, bool]:
    cur_p, cur_e = _cur_vis()
    smods = set(_MOD_TOKEN_RE.findall(mod_str))
    pub = False if (smods & {"private", "meta"}) else ("public" in smods or cur_p)
    return (pub, bool(pub and (cur_e or (is_mod and _line_has_preceding_expose_attr(masked_lines, lno)))))

  last_pos, cur_line = 0, 1
  for m in _MODULE_API_CMD_RE.finditer(masked):
    cur_line += masked.count("\n", last_pos, m.start())
    last_pos = m.start()
    if (ns_name := m.group("ns_name")) is not None:
      segs = split_lean_name(ns_name)
      cur_p, cur_e = _cur_vis()
      ns_exp = cur_e or (is_mod and _line_has_preceding_expose_attr(masked_lines, cur_line))
      if segs == ["_root_"]:
        scopes.append(("ns_root", [], cur_p, ns_exp))
        ns_segments.clear()
      elif segs:
        segs = segs[1:] if segs[0] == "_root_" else segs
        scopes.append(("ns", segs, cur_p, ns_exp))
        ns_segments.extend(segs)
      continue
    if (sec_mods := m.group("sec_mods")) is not None:
      sraw = m.group("sec_name") or ""
      scopes.append(("sec", split_lean_name(sraw) if sraw else [], *_mod_vis(sec_mods, cur_line)))
      continue
    if (mut_mods := m.group("mutual")) is not None:
      scopes.append(("mut", [], *_mod_vis(mut_mods, cur_line)))
      continue
    if (raw_kind := m.group("kind")) is None:
      _pop_scope_end(scopes, ns_segments, m.group("end_name"))
      continue

    mods = set(_MOD_TOKEN_RE.findall(m.group("mods") or ""))
    cur_p, cur_e = _cur_vis()
    if (mods & {"private", "local", "meta"}) or (raw_kind != "megatheorem" and "public" not in mods and not cur_p):
      continue
    kind = "def" if raw_kind == "irreducible_def" else ("instance" if raw_kind.startswith("instance") else raw_kind)
    if ns_segments and (ns_str := ".".join(ns_segments)) not in seen_ns:
      seen_ns.add(ns_str)
      public_namespaces.append(ns_str)

    fqn, sig_first = "", (m.group("rest") or "").strip()
    if kind == "instance":
      sig_first = re.sub(r"^\(\s*priority\s*:=[^)]*\)\s*", "", sig_first)
      if (nm := re.match(_API_IDENT_PAT + r"(?=$|[\s(\[{⦃:])", sig_first)) and nm.group("nm") not in ("where", "deriving"):
        fqn, sig_first = _qualify_lean_name(nm.group("nm"), ns_segments), sig_first[nm.end() :]
    else:
      nm = re.match(_API_IDENT_PAT + r"(?:\.\{[^}\n]*\})?", sig_first)
      if not nm or not (fqn := _qualify_lean_name(nm.group("nm"), ns_segments)):
        continue
      sig_first = sig_first[nm.end() :]

    sig_chunks, has_where, stop_line = _gather_sig_lines(masked, sig_first, m.end(), cur_line, 14)
    sig = _truncate_signature(" ".join(sig_chunks), max_len=210)
    extra = ""
    if kind in ("structure", "class") and has_where:
      fields: list[str] = []
      for raw_fl in masked_lines[stop_line : stop_line + 40]:
        if not (st := raw_fl.strip()):
          continue
        if not raw_fl[0].isspace() or _NEXT_CMD_LINE_RE.match(st) or st.startswith("deriving "):
          break
        if fm := _FIELD_LINE_RE.match(raw_fl):
          fields.append(f"{fm.group('fname')} {_truncate_signature(fm.group('ftail'), max_len=56)}")
          if len(fields) >= 6:
            break
      if fields:
        extra = "{ " + "; ".join(fields) + " }"
        if len(extra) > 180:
          extra = extra[:178].rstrip() + "… }"
    elif kind == "inductive":
      ctors: list[str] = []
      for raw_cl in masked_lines[stop_line - int(sig_chunks[-1].startswith("|")) : stop_line + 40]:
        if not (st := raw_cl.strip()):
          continue
        if (not raw_cl[0].isspace() and not st.startswith("|")) or _NEXT_CMD_LINE_RE.match(st) or st.startswith("deriving "):
          break
        if cm := _CTOR_LINE_RE.match(raw_cl):
          ctors.append(cm.group("cname"))
          if len(ctors) >= 8:
            break
      if ctors:
        extra = "| " + " | ".join(ctors)

    decl_entry: dict[str, object] = {"kind": kind, "name": fqn, "line": cur_line, "signature": sig, "detail": extra}
    if is_mod and kind in ("def", "abbrev"):
      short_fqn = fqn.rsplit(".", 1)[-1] if fqn else ""
      decl_exp = raw_kind != "irreducible_def" and bool(
          cur_e or kind == "abbrev" or _line_has_preceding_expose_attr(masked_lines, cur_line)
          or (fqn and normalize_fqn(fqn) in posthoc_exposed) or (short_fqn and short_fqn in posthoc_exposed)
      )
      decl_entry["exposed"] = decl_exp
      decl_entry["visibility"] = "expose" if decl_exp else "opaque-def"
    decls.append(decl_entry)

  shown_decls = decls
  if 0 < max_decls < len(decls):
    high_kinds = CARRIER_KINDS | {"instance", "megatheorem", "axiom"}
    high = [i for i, d in enumerate(decls) if d["kind"] in high_kinds]
    low = [i for i, d in enumerate(decls) if d["kind"] not in high_kinds]
    keep = set(high[:max_decls]) | set(low[: max(0, max_decls - len(high))])
    shown_decls = [d for i, d in enumerate(decls) if i in keep]

  result: dict[str, object] = {
      "query": spec, "module": mod_name, "path": rel_path, "lines": src.count("\n") + 1,
      "imports": imports, "namespaces": public_namespaces, "total_public_decls": len(decls),
      "omitted_decls": len(decls) - len(shown_decls), "declarations": shown_decls,
  }
  if include_megatheorems:
    result["megatheorems"] = compute_static_transitive_megatheorems(
        repo_root, mod_name, imports,
        direct_source_megas=[str(d["name"]) for d in decls if d["kind"] == "megatheorem" and d.get("name")],
        cache=mega_cache,
    )
  return result


def _format_upstream_leaf_line(lm: dict[str, object]) -> str:
  tops = ", ".join(str(x) for x in lm.get("top_carriers", ()))  # type: ignore[union-attr]
  parts = ([f"{lm['lines']}L"] if "lines" in lm else []) + [f"{lm['public_decls']} public decls"]
  if (fi := int(lm.get("fanin") or 0)) > 0:  # type: ignore[arg-type]
    parts.append(f"fanin={fi}")
  mgs = list(lm.get("megatheorems") or ())  # type: ignore[arg-type]
  return (
      f"  import {lm['module']} ({', '.join(parts)})"
      f"{f' [megatheorems: {len(mgs)}]' if mgs else ''}{f' — carriers: {tops}' if tops else ''}"
  )


def _print_upstream_layer_areas(u: dict[str, object], cap: int | None = None, *, label: str = "present") -> None:
  areas_l: list[dict[str, object]] = u["areas"]  # type: ignore[assignment]
  src_s = ", index" if u.get("indexed") else ""
  print(f"=== {u['layer']} Tier-1 Areas ({len(areas_l)} {label}, {u['total_modules']} modules{src_s}) ===")
  for ar in (areas_l if cap is None else areas_l[:cap]):
    tops = ", ".join(str(x) for x in ar["top_subareas"])  # type: ignore[union-attr]
    print(f"  {u['layer']}/{ar['area']}/ ({ar['subareas']} subareas, {ar['files']} modules){f': {tops}' if tops else ''}")


def _print_modules(
    repo_root: Path, specs: Sequence[str], *, max_decls: int, as_json: bool,
    index_path: Path | None = None, shared_mm: mmap.mmap | None = None,
) -> int:
  mega_cache: dict[str, object] = {}
  expanded: list[str] = []
  for sp in specs:
    sp_s = sp.strip()
    if sp_s.endswith((".*", "/*")) and sp_s.lower().startswith(("papers.", "papers/")):
      _, _, sp_f, sp_leaves, sp_err = _resolve_module_target(repo_root, sp_s)
      if not sp_err and sp_f is None and 0 < len(sp_leaves) <= 24:
        expanded.extend(_rel_or_str(lp, repo_root) for _, lp in sp_leaves)
        continue
    expanded.append(sp)

  def _collect(mm_obj: mmap.mmap | None) -> list[dict[str, object]]:
    return [
        summarize_module_api(
            repo_root, sp, max_decls=max_decls, include_megatheorems=True,
            mega_cache=mega_cache, index_path=index_path, shared_mm=mm_obj,
        )
        for sp in expanded
    ]

  summaries = _with_mmap(index_path, shared_mm, _collect, None)
  if summaries is None:
    summaries = _collect(None)
  any_err = any("error" in s for s in summaries)
  if as_json:
    _dump_json({"modules": summaries})
    return 1 if any_err else 0

  for s in summaries:
    if "error" in s:
      print(f"ERROR (--module {s['query']}): {s['error']}")
    elif s.get("is_layer_root"):
      _print_upstream_layer_areas(s, label="areas")
    elif s.get("is_prefix"):
      mods: list[dict[str, object]] = s.get("modules", [])  # type: ignore[assignment]
      subs: list[dict[str, object]] = s.get("subareas", [])  # type: ignore[assignment]
      tot = int(s["total_modules"])  # type: ignore[arg-type]
      src_s = ", index" if s.get("indexed") else ""
      if mods:
        print(f"=== Module Prefix {s['module']} ({s['path']}, showing {len(mods)} of {tot} leaf modules{src_s}) ===")
        for lm in mods:
          print(_format_upstream_leaf_line(lm))
        if tot > len(mods):
          print(f"  ... (+{tot - len(mods)} more leaf modules)")
      elif subs:
        print(f"=== Module Prefix {s['module']} ({s['path']}, {len(subs)} subareas, {tot} modules{src_s}) ===")
        for sr in subs:
          fi = int(sr["fanin"])  # type: ignore[arg-type]
          tops = ", ".join(str(x) for x in sr["top_modules"])  # type: ignore[union-attr]
          print(f"  {sr['layer']}/{sr['area']}/{sr['subarea']}/ ({sr['files']} files{f', fanin={fi}' if fi > 0 else ''}) — top: {tops}")
    else:
      decls: list[dict[str, object]] = s["declarations"]  # type: ignore[assignment]
      tot_d, omit = int(s["total_public_decls"]), int(s["omitted_decls"])  # type: ignore[arg-type]
      shown_lbl = f"{len(decls)}/{tot_d} public decls" if omit else f"{tot_d} public decls"
      print(f"=== {s['module']} ({s['path']}, {s['lines']}L, {shown_lbl}) ===")
      if imps := list(s["imports"]):  # type: ignore[arg-type]
        more = f" (+{len(imps) - 8} more)" if len(imps) > 8 else ""
        print(f"  imports: {', '.join(imps[:8])}{more}")
      if not (megas_l := list(s.get("megatheorems") or ())):  # type: ignore[arg-type]
        print("  megatheorems: none")
      else:
        cap_mg = len(megas_l) if max_decls == 0 else min(8, len(megas_l))
        mg_s = ", ".join(
            f"{mg['theorem']} ({'direct' if mg.get('direct') else 'via ' + str(mg['module'])})"
            for mg in megas_l[:cap_mg]
        )
        if len(megas_l) > cap_mg:
          mg_s += f" (+{len(megas_l) - cap_mg} more; pass `--limit 0` for all)"
        print(f"  megatheorems ({len(megas_l)}): {mg_s}")
      if nss := list(s["namespaces"]):  # type: ignore[arg-type]
        print(f"  namespaces: {', '.join(nss[:10])}")
      for d in decls:
        vis = d.get("visibility")
        vis_s = f"  [{vis}]" if vis in ("expose", "opaque-def") else ""
        nm_s = f" {d['name']}" if d['name'] else ""
        sig_s = f" {d['signature']}" if d['signature'] else ""
        print(f"  L{d['line']}: {d['kind']}{nm_s}{sig_s}{vis_s}")
        if d["detail"]:
          print(f"    {d['detail']}")
      if not decls:
        print("  (no public declarations)")
      if omit:
        print(f"  ... (+{omit} more theorem/lemma signatures omitted; pass `--limit 0` for all)")
  return 1 if any_err else 0


def _extract_public_fqns_for_file(repo_root: Path, spec: str) -> dict[str, object]:
  """Extracts all public declaration FQNs (plus inductive constructors) for a `.lean` file."""
  mod_name, rel_path, fpath, dir_leaves, err = _resolve_module_target(repo_root, spec)
  if err:
    return {"query": spec, "module": mod_name, "path": rel_path, "error": err}
  if fpath is None:
    return {"query": spec, "module": mod_name, "path": rel_path, "expand_files": [str(lp) for _, lp in dir_leaves]}
  api = summarize_module_api(repo_root, str(fpath), max_decls=0, include_megatheorems=False)
  if "error" in api:
    return {"query": spec, "module": mod_name, "path": rel_path, "error": str(api["error"])}
  rel_disp = _rel_or_str(fpath.resolve(), repo_root)
  if rel_disp == str(fpath.resolve()):
    rel_disp = rel_path or str(fpath)

  entries: list[dict[str, object]] = []
  seen: set[str] = set()
  for d in api["declarations"]:  # type: ignore[union-attr]
    raw_nm = str(d.get("name") or "").strip()
    if not raw_nm or not (fqn := normalize_fqn(raw_nm)) or fqn in seen:
      continue
    seen.add(fqn)
    lno = int(d["line"])  # type: ignore[arg-type]
    entries.append({"kind": str(d["kind"]), "name": fqn, "line": lno, "signature": str(d.get("signature") or "")})
    detail = str(d.get("detail") or "")
    if d["kind"] == "inductive" and detail.startswith("| "):
      for raw_c in detail[2:].split(" | "):
        if (cname := raw_c.strip().replace("«", "").replace("»", "")) and (cfqn := f"{fqn}.{cname}") not in seen:
          seen.add(cfqn)
          entries.append({"kind": "constructor", "name": cfqn, "line": lno, "signature": ""})
  return {"query": spec, "module": normalize_fqn(str(api["module"])), "path": rel_disp, "declarations": entries}


def check_files_collisions(
    repo_root: Path, file_specs: Sequence[str], *, index_path: Path | None,
    layers: set[str], check_l2: bool = True, diff_base: str = "",
) -> dict[str, object]:
  """Checks public declaration FQNs (and optional canonical L2 placement) for `file_specs`."""
  parsed_files: list[dict[str, object]] = []
  queue: deque[str] = deque(s for s in file_specs if s.strip())
  seen_mods: set[str] = set()
  while queue:
    item = _extract_public_fqns_for_file(repo_root, queue.popleft())
    if "expand_files" in item:
      queue.extendleft(reversed(item["expand_files"]))  # type: ignore[arg-type]
      continue
    mod_key = str(item.get("module") or "")
    if "error" not in item and mod_key:
      if mod_key in seen_mods:
        continue
      seen_mods.add(mod_key)
    parsed_files.append(item)

  peer_map: dict[str, list[dict[str, object]]] = defaultdict(list)
  for pf in parsed_files:
    if "error" in pf:
      continue
    pmod = str(pf["module"])
    plyr = pmod.split(".", 1)[0] if "." in pmod else "PaperLib"
    for d in pf["declarations"]:  # type: ignore[union-attr]
      fqn = str(d["name"])
      peer_map[fqn].append(_decl_hit_dict(plyr, str(d["kind"]), fqn, pmod, int(d["line"]), 0, str(d["signature"])))  # type: ignore[arg-type]

  unique_fqns = list(peer_map)
  has_idx = index_path is not None and index_path.is_file()
  shared_delta = (
      _resolve_horizon_delta_state(repo_root, index_path)
      if has_idx and index_path is not None and ((unique_fqns and "PaperLib" in layers) or check_l2)
      else None
  )

  def _evaluate(shared_mm: mmap.mmap | None) -> dict[str, object]:
    indexed_hits = (
        check_names(
            repo_root, unique_fqns, index_path=index_path, layers=layers,
            precomputed_delta=shared_delta, shared_mm=shared_mm,
        )
        if unique_fqns else {}
    )
    file_reports: list[dict[str, object]] = []
    total_checked = total_collisions = l2_issue_count = 0
    has_error = False
    for pf in parsed_files:
      if "error" in pf:
        has_error = True
        file_reports.append(pf)
        continue
      self_mod = str(pf["module"])
      decls: list[dict[str, object]] = pf["declarations"]  # type: ignore[assignment]
      total_checked += len(decls)
      collisions: list[dict[str, object]] = []
      for d in decls:
        fqn = str(d["name"])
        peers = peer_map.get(fqn, ())
        merged = {
            (hmod, fqn): h
            for src_list, is_peer in ((indexed_hits.get(fqn, ()), False), (peers, True))
            for h in src_list
            if (hmod := normalize_fqn(str(h["module"]))) != self_mod and (is_peer or str(h["layer"]) in layers)
        }
        if merged:
          total_collisions += 1
          conflicts = sorted(
              merged.values(),
              key=lambda x: (LAYER_RANK.get(str(x["layer"]), 9), str(x["module"]), int(x["line"])),  # type: ignore[arg-type]
          )
          collisions.append({**d, "conflicts": conflicts})
      file_reports.append({
          "module": self_mod, "path": pf["path"], "checked_decls": len(decls),
          "collision_count": len(collisions), "collisions": collisions,
      })

    if check_l2:
      mh_paths = [
          str(fr["path"]) for fr in file_reports
          if "error" not in fr and str(fr.get("module", "")).startswith("PaperLib.")
      ]
      if mh_paths:
        l2_rep = check_l2_paths(
            repo_root, mh_paths, index_path=index_path, diff_base=diff_base,
            precomputed_delta=shared_delta, shared_mm=shared_mm,
        )
        bad_by_in = {str(r["input"]): r for r in l2_rep["results"] if not r.get("ok", True)}  # type: ignore[union-attr]
        for fr in file_reports:
          if (bad := bad_by_in.get(str(fr.get("path", "")))) is not None:
            fr["l2_issue"] = bad
            l2_issue_count += 1
    return {
        "collisions": total_collisions > 0, "l2_issues": l2_issue_count > 0,
        "l2_issue_count": l2_issue_count, "errors": has_error,
        "indexed": index_path is not None, "total_checked": total_checked,
        "collision_count": total_collisions, "files": file_reports,
    }

  res = _with_mmap(index_path if has_idx else None, None, _evaluate, None)
  return res if res is not None else _evaluate(None)


def _emit_l2_finding(path: object, finding: dict[str, object], *, strict: bool) -> None:
  tail = f"{path} -> {finding['suggested_path']}  ({finding['reason']})"
  if strict:
    print(f"L2-REDIRECT [{finding['category']}]: {tail}")
  else:
    print(f"ADVISORY: [L2:{finding['category']}] {tail}", file=sys.stderr)


def _print_check_files(
    report: dict[str, object], *, layers: Sequence[str], as_json: bool, strict_l2: bool = False,
) -> int:
  any_fail = bool(report["collisions"] or (strict_l2 and report.get("l2_issues")) or report["errors"])
  if as_json:
    _dump_json({**report, "l2_advisory": not strict_l2})
    return 1 if any_fail else 0
  src_lbl = "index+delta" if report["indexed"] else "live-scan"
  layers_lbl = ",".join(layers)
  for fr in report["files"]:  # type: ignore[union-attr]
    if "error" in fr:
      print(f"ERROR (--check-file {fr['query']}): {fr['error']}")
      continue
    if isinstance(l2_bad := fr.get("l2_issue"), dict):
      _emit_l2_finding(fr["path"], l2_bad, strict=strict_l2)
    ccnt, dcnt = int(fr["collision_count"]), int(fr["checked_decls"])  # type: ignore[arg-type]
    if ccnt == 0:
      print(f"OK: {fr['path']} ({dcnt} public decl(s) checked via {src_lbl}, 0 FQN collisions across {layers_lbl}).")
    else:
      print(
          f"COLLISION: {fr['path']} ({ccnt} of {dcnt} public decl(s) collide — "
          "rename, namespace-scope, make `private`, or reuse existing):"
      )
      for col in fr["collisions"]:  # type: ignore[union-attr]
        c_list = ", ".join(f"[{c['layer']}] {c['kind']} ({c['module']}:{c['line']})" for c in col["conflicts"])  # type: ignore[union-attr]
        print(f"  L{col['line']}: {col['kind']} `{col['name']}` collides with {c_list}")
  return 1 if any_fail else 0


def _module_for_repo_lean(repo_root: Path, fpath: Path) -> tuple[str, str, str]:
  rel = fpath.resolve().relative_to(repo_root.resolve()).as_posix()
  parts = rel.removesuffix(".lean").split("/")
  return (parts[0] if parts else "", ".".join(parts), rel)


def _is_module_revdep_target(repo_root: Path, raw: str) -> tuple[bool, list[str]]:
  """Classifies `--revdeps <raw>` into `(is_module, canonical_segments)`."""
  if not (s := raw.strip()):
    return (False, [])
  if s.endswith(".lean") or "/" in s:
    cand = (Path(s) if Path(s).is_absolute() else repo_root / s).resolve()
    try:
      rel = cand.relative_to(repo_root.resolve()).as_posix()
      for lyr, lroot in layer_roots(repo_root):
        try:
          return (True, [lyr, *cand.relative_to(lroot.resolve()).with_suffix("").parts])
        except ValueError:
          continue
      base = rel.removesuffix(".lean")
    except ValueError:
      base = s.removesuffix(".lean").strip("/")
    return (True, [seg.replace("«", "").replace("»", "") for seg in base.split("/") if seg])
  segs = split_lean_name(s)
  if len(segs) >= 2 and (top := _REVDEP_TOP_MAP.get(segs[0].lower())):
    return (True, [top, *segs[1:]])
  return (False, segs)


def _scan_repo_lean_candidates(roots: Sequence[Path], regex_pat: str, literal_hint: bytes) -> list[Path]:
  existing = [r for r in roots if r.is_dir()]
  if not existing:
    return []
  if rg_bin := shutil.which("rg"):
    proc = subprocess.run(
        [rg_bin, "-l", "--color=never", "-g", "*.lean", "-e", regex_pat, *(str(r) for r in existing)],
        capture_output=True, text=True, check=False,
    )
    return sorted(Path(p.strip()) for p in proc.stdout.splitlines() if p.strip())
  rx = re.compile(regex_pat.encode("utf-8"), re.MULTILINE)
  out: list[Path] = []
  for r in existing:
    for p_str in _collect_lean_files(r):
      try:
        raw_b = Path(p_str).read_bytes()
      except OSError:
        continue
      if (not literal_hint or literal_hint in raw_b) and rx.search(raw_b):
        out.append(Path(p_str))
  return sorted(out)


def _load_full_imp_adjacency(index_path: Path | None) -> dict[str, list[dict[str, object]]] | None:
  """Loads full `#IMP` reverse-import graph from `index_path`, or `None` if absent."""
  def _read(mm: mmap.mmap) -> dict[str, list[dict[str, object]]] | None:
    _, topics_end, meta_end, _, _, _ = _parse_index_offsets(mm)
    if meta_end <= topics_end:
      return None
    has_imp, adj, pos = False, {}, topics_end
    while pos < meta_end:
      le = mm.find(b"\n", pos, meta_end)
      le = meta_end if le < 0 else le
      raw = mm[pos:le]
      pos = le + 1
      if raw.startswith(b"#IMP_INDEXED\t"):
        has_imp = True
      elif raw.startswith(b"#IMP\t") and (tab2 := raw.find(b"\t", 5)) > 5:
        has_imp = True
        tgt = raw[5:tab2].decode("utf-8", errors="replace")
        if payload := raw[tab2 + 1 :].decode("utf-8", errors="replace").strip():
          adj[tgt] = [
              {
                  "module": src_mod, "path": "/".join(split_lean_name(src_mod)) + ".lean",
                  "line": int(lno_s) if lno_s.isdigit() else 1, "public": pub_s == "1",
              }
              for item in payload.split(",")
              if len(parts := item.rsplit(":", 2)) == 3
              for src_mod, lno_s, pub_s in (parts,)
          ]
    return adj if has_imp else None

  return _with_mmap(index_path, None, _read, None)


def _collect_dirty_mh_import_map(
    repo_root: Path, index_path: Path
) -> tuple[set[str], dict[str, list[dict[str, object]]]]:
  """Collects delta/dirty `PaperLib/*.lean` paths + parsed imports relative to `index_path`."""
  delta_files, _, delta_mods, _, _ = _resolve_horizon_delta_state(repo_root, index_path)
  dirty_rels = {"/".join(split_lean_name(m)) + ".lean" for m in delta_mods if m.startswith("PaperLib.")}
  dirty_rels.update(_rel_or_str(fp, repo_root) for _, fp in delta_files)
  by_target: dict[str, list[dict[str, object]]] = defaultdict(list)
  for rel in sorted(dirty_rels):
    if not (fp := repo_root / rel).is_file() or not (hdr := _read_header_chunk(fp)):
      continue
    _, fmod, norm_rel = _module_for_repo_lean(repo_root, fp)
    fmod_cn = normalize_fqn(fmod)
    seen_imp: set[str] = set()
    for imp_cn, lno, is_pub in _extract_header_import_records(hdr, fmod_cn):
      if imp_cn != fmod_cn and imp_cn not in seen_imp:
        seen_imp.add(imp_cn)
        by_target[imp_cn].append({"module": fmod, "path": norm_rel, "line": lno, "public": is_pub})
  return dirty_rels, by_target


def _bfs_mh_importer_closure(
    repo_root: Path, seed_mods: set[str], imp_adj: dict[str, list[dict[str, object]]],
    dirty_rels: set[str], dirty_by_target: dict[str, list[dict[str, object]]],
) -> list[Path]:
  """Exact transitive `PaperLib` importer closure of `seed_mods`."""
  visited, stack = set(seed_mods), list(seed_mods)
  rel_paths = {"/".join(split_lean_name(sm)) + ".lean" for sm in seed_mods if sm.startswith("PaperLib.")}
  while stack:
    cur = stack.pop()
    for recs, skip_dirty in ((imp_adj.get(cur, ()), True), (dirty_by_target.get(cur, ()), False)):
      for rec in recs:
        rp = str(rec.get("path") or "")
        if skip_dirty and rp in dirty_rels:
          continue
        if rp:
          rel_paths.add(rp)
        if (im_cn := normalize_fqn(str(rec.get("module") or ""))) and im_cn not in visited:
          visited.add(im_cn)
          stack.append(im_cn)
  return [fp for rp in sorted(rel_paths) if (fp := repo_root / rp).is_file()]


def find_revdeps(
    repo_root: Path, targets: Sequence[str], *, index_path: Path | None, layers: set[str],
) -> list[dict[str, object]]:
  """Finds `PaperLib/` and `Papers/` reverse dependencies for modules or declarations."""
  mh_root, papers_root = repo_root / "PaperLib", repo_root / "Papers"
  scan_roots = [mh_root, papers_root]
  parsed: list[tuple[str, bool, list[str], str]] = []
  qual_decls: list[str] = []
  for raw in targets:
    if not raw.strip():
      continue
    is_mod, segs = _is_module_revdep_target(repo_root, raw)
    if not segs:
      continue
    canon = ".".join(segs)
    parsed.append((raw, is_mod, segs, canon))
    if (is_mod and canon.startswith(("PaperLib.", "TauCeti.", "Mathlib."))) or (not is_mod and len(segs) >= 2):
      qual_decls.append(canon)

  imp_adj = _load_full_imp_adjacency(index_path)
  dirty_rels, dirty_by_tgt = (
      _collect_dirty_mh_import_map(repo_root, index_path)
      if imp_adj is not None and index_path is not None else (set(), {})
  )
  batched_chk = (
      check_names(repo_root, list(dict.fromkeys(qual_decls)), index_path=index_path, layers=layers)
      if qual_decls else {}
  )
  is_sparse = (repo_root / ".git/info/sparse-checkout").is_file()
  results: list[dict[str, object]] = []

  for raw, is_mod, segs, canon in parsed:
    if is_mod:
      mod_pat = r"\.".join(rf"(?:«{re.escape(s)}»|{re.escape(s)})" for s in segs)
      imp_pat = (
          r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import(?:[ \t]+all)?[ \t]+"
          rf"(?:[^\r\n]*[ \t])?{mod_pat}(?:$|[ \t\r]|--|/-)"
      )
      mh_imps: list[dict[str, object]] = []
      if imp_adj is not None:
        mh_imps = sorted(
            [
                *[
                    r for r in imp_adj.get(canon, ())
                    if str(r["path"]) not in dirty_rels and ((repo_root / str(r["path"])).is_file() or is_sparse)
                ],
                *dirty_by_tgt.get(canon, ()),
            ],
            key=lambda r: (str(r["path"]), int(r["line"])),  # type: ignore[arg-type]
        )
      pap_imps: list[dict[str, object]] = []
      seen_pap: set[str] = set()
      for fp in _scan_repo_lean_candidates([papers_root] if imp_adj is not None else scan_roots, imp_pat, segs[-1].encode("utf-8")):
        top, fmod, rel = _module_for_repo_lean(repo_root, fp)
        fmod_cn = normalize_fqn(fmod)
        if fmod_cn == canon or (top != "PaperLib" and rel in seen_pap):
          continue
        for imp_cn, lno, is_pub in _extract_header_import_records(_read_header_chunk(fp), fmod_cn):
          if imp_cn == canon:
            rec = {"module": fmod, "path": rel, "line": lno, "public": is_pub}
            if top == "PaperLib":
              mh_imps.append(rec)
            else:
              seen_pap.add(rel)
              pap_imps.append(rec)
            break
      pap_imps.sort(key=lambda r: (str(r["path"]), int(r["line"])))  # type: ignore[arg-type]
      _, _, exact_f, dir_lvs, _ = _resolve_module_target(repo_root, canon)
      if not (
          exact_f is None and not dir_lvs and not mh_imps and not pap_imps
          and (canon.startswith(("TauCeti.", "PaperLib.")) or bool(batched_chk.get(canon)))
      ):
        results.append({
            "query": raw, "kind": "module", "target": canon, "horizon": mh_imps,
            "papers": pap_imps, "total": len(mh_imps) + len(pap_imps), "sparse_checkout": is_sparse,
        })
        continue

    segs = split_lean_name(canon)
    short, ns_segs = segs[-1], segs[:-1]
    if ns_segs:
      declared_hits = batched_chk.get(canon, [])
    else:
      s_hits = _search_decls(
          repo_root, [short], index_path=index_path, layers=layers,
          kinds=ALL_KINDS, carriers_mode=False, limit=20,
      )
      declared_hits = [h for h in s_hits if str(h["name"]).rsplit(".", 1)[-1] == short]
    decl_locs = {(normalize_fqn(str(h["module"])), int(h["line"])) for h in declared_hits}  # type: ignore[arg-type]
    decl_mods = {normalize_fqn(str(h["module"])) for h in declared_hits}

    short_esc = re.escape(short)
    rg_pat = rf"(?:«{short_esc}»|\b{short_esc}\b{'' if short.isidentifier() else f'|{short_esc}'})"
    tok_rx = re.compile(rf"(?:«{short_esc}»|(?<![A-Za-z0-9_'»]){short_esc}(?![A-Za-z0-9_'«]))")
    fqn_rx = (
        re.compile(
            r"(?<![A-Za-z0-9_'.«])"
            + r"\.".join(rf"(?:«{re.escape(s)}»|{re.escape(s)})" for s in segs)
            + r"(?![A-Za-z0-9_'«])"
        )
        if ns_segs else None
    )
    dot_short_rx = re.compile(rf"\.(?:«{short_esc}»|{short_esc})(?![A-Za-z0-9_'«])")
    def_head_rx = re.compile(rf"\b(?:{_DECL_KIND_ALT})[ \t]+(?:«{short_esc}»|(?:\S+\.)?{short_esc})(?=$|[\s(\[{{⦃:])")
    ns_scope_rx = re.compile(rf"\b(?:open|namespace)\b[^\n]*\b{re.escape(ns_segs[-1])}\b") if ns_segs else None

    short_b = short.encode("utf-8")
    if imp_adj is not None and decl_mods and all(m.startswith(("PaperLib.", "TauCeti.")) for m in decl_mods):
      cands = [
          *_bfs_mh_importer_closure(repo_root, decl_mods, imp_adj, dirty_rels, dirty_by_tgt),
          *_scan_repo_lean_candidates([papers_root], rg_pat, short_b),
      ]
    else:
      cands = _scan_repo_lean_candidates(scan_roots, rg_pat, short_b)

    mh_refs: list[dict[str, object]] = []
    pap_refs: list[dict[str, object]] = []
    for fp in cands:
      try:
        raw_b = fp.read_bytes()
      except OSError:
        continue
      if short_b not in raw_b:
        continue
      top, fmod, rel = _module_for_repo_lean(repo_root, fp)
      fmod_norm = normalize_fqn(fmod)
      masked = strip_comments_and_strings(raw_b.decode("utf-8", errors="replace"))
      if not tok_rx.search(masked):
        continue
      ns_in_scope = bool(
          not ns_segs or fmod_norm in decl_mods
          or (decl_mods and (set(extract_header_imports_masked(masked)) & decl_mods))
          or (ns_scope_rx is not None and ns_scope_rx.search(masked))
      )
      hit_lines = [
          lno for lno, ln in enumerate(masked.splitlines(), 1)
          if (fmod_norm, lno) not in decl_locs and tok_rx.search(ln)
          and not (
              (fmod_norm in decl_mods or not decl_mods) and def_head_rx.search(ln)
              and (fqn_rx is None or fmod_norm in decl_mods or ns_in_scope)
          )
          and (fqn_rx is None or ns_in_scope or fqn_rx.search(ln) or dot_short_rx.search(ln))
      ]
      if hit_lines:
        (mh_refs if top == "PaperLib" else pap_refs).append(
            {"module": fmod, "path": rel, "lines": hit_lines[:8], "hit_count": len(hit_lines)}
        )
    mh_refs.sort(key=lambda r: str(r["path"]))
    pap_refs.sort(key=lambda r: str(r["path"]))
    results.append({
        "query": raw, "kind": "declaration", "target": canon,
        "declared_in": [f"{h['module']}:{h['line']}" for h in declared_hits[:5]],
        "horizon": mh_refs, "papers": pap_refs,
        "total": len(mh_refs) + len(pap_refs), "sparse_checkout": is_sparse,
    })
  return results


def _print_revdeps(reports: Sequence[dict[str, object]], *, limit: int, as_json: bool) -> int:
  if as_json:
    _dump_json({"revdeps": list(reports)})
    return 0
  for rep in reports:
    mh_list: list[dict[str, object]] = rep["horizon"]  # type: ignore[assignment]
    pap_list: list[dict[str, object]] = rep["papers"]  # type: ignore[assignment]
    is_mod = rep["kind"] == "module"
    noun = "importers" if is_mod else "referencing modules"
    decl_in = rep.get("declared_in") or []
    decl_s = f" [declared in {', '.join(decl_in)}]" if decl_in else ""  # type: ignore[arg-type]
    print(f"=== Revdeps ({rep['kind']}) `{rep['target']}`{decl_s}: {len(mh_list)} PaperLib + {len(pap_list)} Papers {noun} ===")
    shown = 0
    for lbl, bucket in (("PaperLib", mh_list), ("Papers", pap_list)):
      for item in bucket:
        if 0 < limit <= shown:
          break
        if is_mod:
          detail = f"{item['line']}, {'public import' if item['public'] else 'import'}"
        else:
          lns: list[int] = item["lines"]  # type: ignore[assignment]
          extra = int(item["hit_count"]) - len(lns)  # type: ignore[arg-type]
          detail = ",".join(f"L{x}" for x in lns) + (f",+{extra}" if extra > 0 else "")
        print(f"  [{lbl}] {item['module']}  ({item['path']}:{detail})")
        shown += 1
    tot = int(rep["total"])  # type: ignore[arg-type]
    if 0 < limit < tot:
      print(f"  ... (+{tot - shown} more; pass `--limit 0` for all)")
    if tot == 0:
      print(f"  (0 {noun} found in local checkout)")
    if rep.get("sparse_checkout") and not pap_list:
      print("  Note: sparse checkout — only checked-out `Papers/` modules were scanned.")
  return 0


def _normalize_topic_term(raw: str, all_areas_lower: dict[str, str]) -> tuple[str, str, str]:
  """Parses a `--topics` arg into `(upstream_layer_mod, area_or_redirect, sub_filter)`."""
  cleaned = raw.strip().strip("/").removesuffix(".lean")
  low = cleaned.lower()
  head0 = re.split(r"[./]", low, maxsplit=1)[0]
  if head0 in _UPSTREAM_LAYER_MAP:
    return (cleaned.replace("/", "."), "", "")
  if low.startswith(("paperlib/", "paperlib.")):
    cleaned = cleaned[9:].strip("/.")
    low = cleaned.lower()
  if sep := ("/" if "/" in cleaned else ("." if "." in cleaned else "")):
    head, tail = cleaned.split(sep, 1)
    if (hl := head.lower()) in all_areas_lower or hl in AREA_ROUTING_REDIRECTS:
      return ("", all_areas_lower.get(hl, head), tail.replace(".", "/").strip("/"))
  if low in all_areas_lower:
    return ("", all_areas_lower[low], "")
  if low in AREA_ROUTING_REDIRECTS:
    return ("", low, "")
  return ("", "", cleaned)


def _print_topics(
    repo_root: Path, topics: Sequence[dict[str, object]], queries: Sequence[str], *,
    limit: int, as_json: bool, index_path: Path | None = None,
    shared_mm: mmap.mmap | None = None, json_collector: dict[str, object] | None = None,
) -> int:
  hints: list[str] = []
  target_area = ""
  all_areas_lower = {a.lower(): a for a in CANONICAL_AREAS}
  all_areas_lower.update({str(r["area"]).lower(): str(r["area"]) for r in topics})

  def _emit_json(obj: dict[str, object]) -> int:
    if json_collector is not None:
      json_collector["topics"] = obj
    else:
      _dump_json(obj)
    return 0

  def _add_hints(area_name: str) -> None:
    for tbl in (AREA_ROUTING_REDIRECTS, AREA_BOUNDARY_NOTES):
      if (note := tbl.get(area_name.lower())) and note not in hints:
        hints.append(note)

  upstream_prefixes: list[dict[str, object]] = []
  area_sub_specs: list[tuple[str, str, str]] = []
  keyword_specs: list[str] = []
  derived_kw: set[str] = set()
  has_non_upstream = False

  for rt in _expand_simple_pipe_queries(queries):
    up_mod, a_part, sub_part = _normalize_topic_term(rt, all_areas_lower)
    if up_mod:
      msum = (
          query_upstream_topics_from_index(index_path, up_mod, limit=limit, shared_mm=shared_mm)
          if index_path is not None and index_path.is_file()
          else summarize_module_api(repo_root, up_mod, max_decls=25, include_megatheorems=False)
      )
      msum["query"] = rt
      upstream_prefixes.append(msum)
      segs = split_lean_name(up_mod)
      if len(segs) >= 2 and segs[1].lower() in all_areas_lower:
        area_sub_specs.append((rt, all_areas_lower[segs[1].lower()], "/".join(segs[2:])))
        _add_hints(segs[1])
      elif len(segs) >= 2:
        keyword_specs.append(segs[-1])
        derived_kw.add(segs[-1].lower())
    elif a_part:
      has_non_upstream = True
      _add_hints(a_part)
      if a_part.lower() in all_areas_lower:
        area_sub_specs.append((rt, a_part, sub_part))
    elif sub_part:
      has_non_upstream = True
      keyword_specs.append(sub_part)
      derived_kw.discard(sub_part.lower())

  if (
      upstream_prefixes and all(bool(u.get("is_layer_root")) for u in upstream_prefixes)
      and not (has_non_upstream or area_sub_specs or keyword_specs)
  ):
    if as_json:
      return _emit_json({"upstream_modules": upstream_prefixes})
    for u in upstream_prefixes:
      _print_upstream_layer_areas(u, limit)
      if (extra := len(u["areas"]) - limit) > 0:  # type: ignore[arg-type]
        print(f"  ... (+{extra} more areas; pass `--limit` for all)")
    return 0

  if len(area_sub_specs) == 1 and not keyword_specs:
    target_area = area_sub_specs[0][1]
    if not area_sub_specs[0][2]:
      area_sub_specs = []
  if target_area:
    _add_hints(target_area)

  if not (target_area or area_sub_specs or keyword_specs or upstream_prefixes or hints):
    by_area: dict[str, list[dict[str, object]]] = defaultdict(list)
    for r in topics:
      by_area[str(r["area"])].append(r)
    summary = [
        {
            "area": a, "canonical": a in CANONICAL_AREAS, "subareas": len(subs),
            "files": sum(int(s["files"]) for s in subs), "fanin": sum(int(s["fanin"]) for s in subs),  # type: ignore[arg-type]
            "top_subareas": [
                f"{s['subarea']}({s['files']}f)"
                for s in sorted(subs, key=lambda s: (-int(s["fanin"]), -int(s["files"]), str(s["subarea"])))  # type: ignore[arg-type]
                if not s["legacy"]
            ][:6],
        }
        for a, subs in sorted(by_area.items())
    ]
    if as_json:
      return _emit_json({"areas": summary})
    print(f"=== PaperLib Tier-1 Areas ({len(summary)} present; {len(CANONICAL_AREAS)} canonical) ===")
    for s in summary:
      tag = "" if s["canonical"] else f" [LEGACY-SPLIT: see --topics {s['area']}]"
      print(f"  PaperLib/{s['area']}/{tag} ({s['subareas']} subareas, {s['files']} files): {', '.join(s['top_subareas'])}")
    print(
        "Tip: run `python3 scripts/search_paper_lib.py --topics <Area>` to list "
        "existing `<Area>/<Subarea>/` homes before adding any new module."
    )
    return 0

  filtered: list[dict[str, object]] = []
  kw_groups = _prepare_query_groups(keyword_specs)
  matched_as: set[int] = set()
  matched_kw: set[int] = set()
  for r in topics:
    r_area_l = str(r["area"]).lower()
    if target_area and r_area_l != target_area.lower():
      continue
    if not area_sub_specs and not kw_groups:
      filtered.append(r)
      continue
    sub_l = str(r["subarea"]).lower()
    tops_s = " ".join(r["top_modules"])  # type: ignore[arg-type]
    sub_and_tops_l = f"{sub_l} {tops_s.lower()}"
    hay_b = f"{r['area']}/{r['subarea']} {tops_s}".encode("utf-8")
    hit = False
    for ai, (_, a_nm, sub_flt) in enumerate(area_sub_specs):
      if r_area_l != a_nm.lower():
        continue
      sub_toks = [t.lower() for t in sub_flt.split("/") if t]
      nested_p = repo_root / "PaperLib" / str(r["area"]) / sub_flt if len(sub_toks) >= 2 else None
      if (
          not sub_flt
          or (nested_p is not None and sub_l == sub_toks[0] and (nested_p.is_dir() or nested_p.with_suffix(".lean").is_file()))
          or (sub_toks and all(t in sub_and_tops_l for t in sub_toks))
      ):
        matched_as.add(ai)
        hit = True
    for ki, grp in enumerate(kw_groups):
      if _group_matches_bytes(grp, hay_b):
        matched_kw.add(ki)
        hit = True
    if hit:
      filtered.append(r)

  up_hit_raws = {str(u["query"]) for u in upstream_prefixes if "error" not in u}
  skip_kw = derived_kw | {
      segs[-1].lower() for u in upstream_prefixes
      if "error" not in u and len(segs := split_lean_name(str(u["module"]))) >= 2
  }
  zero_hits = [
      raw_t for ai, (raw_t, _, sub_flt) in enumerate(area_sub_specs)
      if sub_flt and ai not in matched_as and raw_t not in up_hit_raws
  ] + [
      str(grp["raw"]) for ki, grp in enumerate(kw_groups)
      if ki not in matched_kw and str(grp["raw"]) not in up_hit_raws and str(grp["raw"]).lower() not in skip_kw
  ]
  for u in upstream_prefixes:
    if "error" in u and str(u["query"]) not in zero_hits:
      zero_hits.append(str(u["query"]))

  filtered.sort(key=lambda r: (bool(r["legacy"]), -int(r["fanin"]), -int(r["files"]), str(r["area"]), str(r["subarea"])))  # type: ignore[arg-type]
  shown = filtered[:limit]
  if as_json:
    payload: dict[str, object] = {"hints": hints, "total": len(filtered), "topics": shown}
    if zero_hits:
      payload["zero_hits"] = zero_hits
    if upstream_prefixes:
      payload["upstream_modules"] = upstream_prefixes
    return _emit_json(payload)

  def _fmt_stats(row: dict[str, object]) -> str:
    fi, scnt = int(row.get("fanin") or 0), int(row.get("subdirs") or 0)  # type: ignore[arg-type]
    tops = ", ".join(str(x) for x in row["top_modules"])  # type: ignore[union-attr]
    return f"({row['files']} files{f', {scnt} subdirs' if scnt > 0 else ''}{f', fanin={fi}' if fi > 0 else ''}) — top: {tops}"

  for h in hints:
    print(f"ROUTING: {h}")
  for u in upstream_prefixes:
    if u.get("is_layer_root"):
      _print_upstream_layer_areas(u, min(15, limit))
    elif u.get("is_prefix"):
      tot = int(u["total_modules"])  # type: ignore[arg-type]
      src_s = ", index" if u.get("indexed") else ""
      if u_subs := list(u.get("subareas") or ()):  # type: ignore[arg-type]
        shown_s = u_subs[:limit]
        tot_s = int(u.get("total_subareas") or len(u_subs))  # type: ignore[arg-type]
        print(f"=== Upstream Subareas in {str(u['module']).replace('.', '/')}/ (showing {len(shown_s)} of {tot_s}; {tot} modules{src_s}) ===")
        for sr in shown_s:
          sub_lbl = "" if sr["subarea"] == "(root)" else f"{sr['subarea']}/"
          print(f"  {sr['layer']}/{sr['area']}/{sub_lbl} {_fmt_stats(sr)}")
      if mods := list(u.get("modules") or ()):  # type: ignore[arg-type]
        show_m = min(15, limit, len(mods))
        print(f"=== Upstream Modules in {u['module']} (showing {show_m} of {tot}{src_s}) ===")
        for lm in mods[:show_m]:
          print(_format_upstream_leaf_line(lm))
    elif "declarations" in u:
      print(
          f"=== Upstream Module {u['module']} ({u['path']}, {u['lines']}L, "
          f"{u['total_public_decls']} public decls; pass `--module {u['module']}` for signatures) ==="
      )
  scope_lbl = f"PaperLib/{target_area}/" if target_area else "PaperLib/"
  print(f"=== Existing Subareas in {scope_lbl} (showing {len(shown)} of {len(filtered)}) ===")
  for r in shown:
    legacy_tag = " [LEGACY — DO NOT EXTEND]" if r["legacy"] else ""
    print(f"  PaperLib/{r['area']}/{r['subarea']}/{legacy_tag} {_fmt_stats(r)}")
  if not shown:
    print("  (no matching subareas found)")
    if target_area:
      siblings = [
          str(r["subarea"])
          for r in sorted(
              (t for t in topics if str(t["area"]).lower() == target_area.lower() and not t["legacy"]),
              key=lambda x: (-int(x["fanin"]), -int(x["files"]), str(x["subarea"])),  # type: ignore[arg-type]
          )[:8]
      ]
      if siblings:
        print(f"  Existing subareas in PaperLib/{target_area}/: {', '.join(siblings)}")
  if zero_hits:
    print(f"0 hits: [{', '.join(zero_hits)}]")
  return 0


# ---------------------------------------------------------------------------
# Canonical L2 Taxonomy Cohesion: `--check-l2` & `--suggest-module`
# ---------------------------------------------------------------------------

_CAMEL_WORD_RE = re.compile(r"[A-Z]+(?=[A-Z][a-z]|[0-9]|$)|[A-Z][a-z]+|[a-z]+|[0-9]+")
_GENERIC_LEAF_STEMS = frozenset({"basic", "defs", "def", "core", "main", "intro", "foundations"})
_QUERY_STOP_TOKENS = frozenset((
    "the and for with from into over under on in of to by at is are via lean tex source "
    "paperlib mathlib tauceti papers basic defs def theorem theorems lemma lemmas prop "
    "properties theory general generalized abstract extended new results"
).split())
_GENERIC_L2_TOKENS = frozenset((
    "theory space spaces theorem theorems lemma method methods problem problems system systems "
    "model models type types class classes set sets map maps function functions operator operators "
    "bound bounds inequality inequalities formula formulas property properties structure structures "
    "number numbers general generalized finite infinite discrete continuous linear nonlinear local "
    "global weak strong real complex algebraic analytic geometric topological weighted regular "
    "singular bounded classical higher dual free semi quasi pseudo multi sub non two three "
    "algebra algebras group groups monoid ring rings field fields module modules ideal ideals "
    "product category surface curve point points distance characteristic fractional elliptic "
    "parabolic hyperbolic integral differential symmetric equivariant ordered graded random "
    "stochastic quantum measure vector partial inverse positive normal simple special compact "
    "closed open smooth affine projective form forms order orders value values banach hilbert "
    "matrix matrices"
).split())
_COMBINATORICS_DIVERGENCE_LEAF_RE = re.compile(
    r"(?:kldiv|kullbackleibler|renyidiv|fdivergence|tsallisdiv|alphadiv|hellingerdiv|jensenshannon|pinsker)",
    re.IGNORECASE,
)
_RETIRED_L1_DEFAULT_AREA: dict[str, tuple[str, str]] = {
    "commutativealgebra": ("RingTheory", "Ideal"),
    "quantumgroups": ("Algebra", "QuantumGroup"),
    "noncommutativegeometry": ("Analysis", "OperatorAlgebras"),
}
_FOLDED_L2_TARGETS: dict[tuple[str, str], tuple[str, str, str]] = {
    ("Analysis", "NoncommutativeGeometry"): ("Analysis", "OperatorAlgebras", "NoncommutativeGeometry"),
    ("Analysis", "Optimization"): ("Optimization", "Convex", ""),
    ("Analysis", "Numerical"): ("NumericalAnalysis", "TimeIntegration", ""),
    ("Analysis", "FiniteDifference"): ("NumericalAnalysis", "FiniteDifference", ""),
    ("Topology", "KnotTheory"): ("KnotTheory", "Diagram", ""),
    ("Topology", "FloerKnotHomology"): ("KnotTheory", "FloerHomology", ""),
    ("Topology", "JonesPolynomialBraid"): ("KnotTheory", "JonesPolynomial", ""),
    ("Topology", "LowDimensional"): ("LowDimTopology", "ThreeManifold", ""),
}
_SPELLING_EQUIV_MAP: dict[str, str] = {
    "grobner": "groebner", "kahler": "kaehler", "generalised": "generalized",
    "discretisation": "discretization", "factorisation": "factorization",
    "normalised": "normalized", "localisation": "localization", "optimisation": "optimization",
    "orthogonalisation": "orthogonalization", "parameterized": "parametrized",
    "fibre": "fiber", "centre": "center", "colour": "color", "neighbourhood": "neighborhood",
    "nonassoc": "nonassociative", "noncomm": "noncommutative", "manysorted": "multisorted",
    "holder": "hoelder", "mobius": "moebius", "pruefer": "prufer",
}
_TAXONOMY_CACHE: dict[str, dict[str, object]] = {}
_L2Inventory = tuple[
    dict[tuple[str, str], int], dict[tuple[str, str], int],
    dict[tuple[str, str], list[str]], set[str] | None,
]


def _camel_words(name: str) -> list[str]:
  return [
      w for part in re.split(r"[^A-Za-z0-9]+", name.replace("«", "").replace("»", ""))
      if part for w in _CAMEL_WORD_RE.findall(part)
  ]


def _singularize_token(word_lower: str) -> str:
  w = _SPELLING_EQUIV_MAP.get(word_lower, word_lower)
  if len(w) <= 3:
    return w
  if w.endswith("ices") and len(w) > 5 and w not in ("slices", "lattices", "choices", "notices", "services", "devices"):
    return w[:-4] + "ix"
  if w.endswith("ies") and len(w) > 4 and w not in ("series", "species"):
    return w[:-3] + "y"
  if w.endswith(("halves", "sheaves", "leaves")):
    return w[:-3] + "f"
  if w.endswith(("sses", "xes", "zes", "ches", "shes")) and len(w) > 4:
    return w[:-2]
  if w.endswith("s") and not w.endswith(("ss", "us", "is", "ics", "os", "as", "ous", "ness", "less")):
    return w[:-1]
  return w


def _canonical_l2_key(subarea: str) -> str:
  """Normalizes singular/plural + British/American/umlaut spellings of an L2."""
  if not (words := [w.lower() for w in _camel_words(subarea)]):
    return subarea.lower()
  norm = [_SPELLING_EQUIV_MAP.get(w, w) for w in words[:-1]] + [_singularize_token(words[-1])]
  joined = "".join(norm)
  for src_sp, dst_sp in _SPELLING_EQUIV_MAP.items():
    if src_sp in joined:
      joined = joined.replace(src_sp, dst_sp)
  return joined


def load_canonical_taxonomy(
    repo_root: Path | None = None, *, taxonomy_path: Path | None = None,
) -> dict[str, object]:
  """Loads and caches `scripts/canonical_l2_taxonomy.json` (+ compiled lookup maps)."""
  cands = [
      *([taxonomy_path] if taxonomy_path is not None else ()),
      *([repo_root / TAXONOMY_REL] if repo_root is not None else ()),
      Path(__file__).resolve().parent / "canonical_l2_taxonomy.json",
  ]
  chosen = next((c for c in cands if c.is_file()), None)
  if chosen is None:
    return {
        "areas": {}, "hub_sets": {}, "hub_sing_map": {}, "hub_kw_index": {},
        "all_canon_by_sub": {}, "cross_l1_routing": [], "cross_by_split": {}, "legacy_l2_redirects": {},
    }
  try:
    st = chosen.stat()
    ckey = f"{chosen.resolve()}:{st.st_size}:{st.st_mtime_ns}"
  except OSError:
    ckey = str(chosen)
  if (cached := _TAXONOMY_CACHE.get(ckey)) is not None:
    return cached

  try:
    raw = json.loads(chosen.read_text(encoding="utf-8"))
  except (OSError, json.JSONDecodeError):
    raw = {}
  if not isinstance(raw, dict):
    raw = {}
  areas_raw = raw.get("areas", {}) if isinstance(raw.get("areas"), dict) else {}
  hub_sets: dict[str, set[str]] = {}
  hub_sing_map: dict[str, dict[str, str]] = {}
  hub_kw_index: dict[str, dict[str, list[str]]] = {}
  all_canon_by_sub: dict[str, list[tuple[str, str]]] = defaultdict(list)

  for area, cfg in areas_raw.items():
    if not isinstance(cfg, dict):
      continue
    hubs = [s for h in cfg.get("canonical_hubs", ()) if (s := str(h))]
    hub_sets[area] = set(hubs)
    smap: dict[str, str] = {}
    kw_map: dict[str, list[str]] = {}
    for h in hubs:
      ck = _canonical_l2_key(h)
      smap.setdefault(ck, h)
      all_canon_by_sub[ck].append((area, h))
      own = [h.lower(), ck]
      for cw in _camel_words(h):
        if len(cwl := cw.lower()) >= 4 and cwl not in _GENERIC_L2_TOKENS:
          own.extend((cwl, _singularize_token(cwl)))
      kw_map[h] = list(dict.fromkeys(own))
    if isinstance(raw_hkw := cfg.get("hub_keywords"), dict):
      for h, kws in raw_hkw.items():
        if h in hub_sets[area] and isinstance(kws, list):
          extra = [ks for kw in kws if (ks := re.sub(r"[^a-z0-9]", "", str(kw).lower()))]
          kw_map[h] = list(dict.fromkeys([*kw_map.get(h, ()), *extra]))
    hub_sing_map[area] = smap
    hub_kw_index[area] = kw_map

  cross_rules = [r for r in raw.get("cross_l1_routing", ()) if isinstance(r, dict)]
  cross_by_split: dict[str, list[dict[str, object]]] = defaultdict(list)
  for rule in cross_rules:
    for sn in rule.get("split_names", ()):
      if ck := _canonical_l2_key(str(sn)):
        cross_by_split[ck].append(rule)
  redirects = {
      str(k): {"target": str(v["target"]), "reason": str(v.get("reason", "legacy/twin L2 redirect"))}
      for k, v in (raw.get("legacy_l2_redirects") or {}).items()
      if isinstance(v, dict) and v.get("target")
  } if isinstance(raw.get("legacy_l2_redirects"), dict) else {}

  compiled: dict[str, object] = {
      "path": str(chosen), "areas": areas_raw, "hub_sets": hub_sets,
      "hub_sing_map": hub_sing_map, "hub_kw_index": hub_kw_index,
      "all_canon_by_sub": dict(all_canon_by_sub), "cross_l1_routing": cross_rules,
      "cross_by_split": dict(cross_by_split), "legacy_l2_redirects": redirects,
  }
  if len(_TAXONOMY_CACHE) >= 4:
    _TAXONOMY_CACHE.clear()
  _TAXONOMY_CACHE[ckey] = compiled
  return compiled


def _normalize_horizon_candidate_path(repo_root: Path, raw_spec: str) -> tuple[str, list[str], bool]:
  """Parses a `PaperLib/...` file/module spec into `(rel_lean, parts_after_PaperLib, is_path)`."""
  s = raw_spec.strip()
  if not s or " " in s:
    return ("", [], False)
  if s.startswith("/"):
    try:
      s = Path(s).resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
      if (idx := s.find("/PaperLib/")) < 0:
        return ("", [], False)
      s = s[idx + 1 :]
  s = s.lstrip("./")
  segs: list[str] = []
  if s.startswith("source/PaperLib/") and s.endswith(".tex"):
    segs = [p for p in s[len("source/PaperLib/") : -4].split("/") if p]
  elif s.startswith("PaperLib/"):
    sub = s[len("PaperLib/") :].removesuffix(".lean").removesuffix(".tex").strip("/")
    segs = [p for p in sub.split("/") if p]
  elif s.startswith("PaperLib."):
    segs = split_lean_name(s)[1:]
  elif "/" in s and ((first := s.split("/", 1)[0]) in CANONICAL_AREAS or first.lower() in _RETIRED_L1_DEFAULT_AREA):
    cand = [p for p in s.removesuffix(".lean").removesuffix(".tex").strip("/").split("/") if p]
    segs = cand if len(cand) >= 2 else []
  return (f"PaperLib/{'/'.join(segs)}.lean", segs, True) if segs else ("", [], False)


def _format_suggested_horizon_path(
    repo_root: Path | None, *, target_area: str, target_subarea: str, orig_l2: str,
    rest_segs: Sequence[str], direct_swap: bool = False, residual_sub: str = "",
    extra_l3: str = "", existing_paths: set[str] | None = None,
) -> str:
  """Builds a collision-free `PaperLib/<Area>/<CanonicalSubarea>/...lean`."""
  rest = [r for r in rest_segs if r] or ["Basic"]
  mid, leaf = rest[:-1], rest[-1]
  leaf_l = leaf.lower()
  leaf_generic = leaf_l in _GENERIC_LEAF_STEMS
  base = ["PaperLib", target_area, target_subarea, *([extra_l3] if extra_l3 and extra_l3 != target_subarea else ())]

  if direct_swap or orig_l2 == target_subarea:
    cand = [*base, *mid, leaf]
  elif residual_sub and residual_sub.lower() not in _GENERIC_LEAF_STEMS:
    if leaf_generic and not mid:
      cand = [*base, residual_sub]
    elif residual_sub.lower() in leaf_l:
      cand = [*base, *mid, leaf]
    else:
      cand = [*base, residual_sub, *mid, leaf]
  elif leaf_generic and not mid:
    cand = [*base, orig_l2]
  elif orig_l2.lower() in leaf_l or (leaf_l in orig_l2.lower() and not leaf_generic and len(leaf) >= 6):
    cand = [*base, *mid, leaf if orig_l2.lower() in leaf_l else orig_l2]
  else:
    cand = [*base, orig_l2, *mid, leaf]

  def _occupied(rel_p: str) -> bool:
    if existing_paths is not None:
      return rel_p in existing_paths
    return repo_root is not None and (repo_root / rel_p).is_file()

  cand_rel = "/".join(cand) + ".lean"
  if _occupied(cand_rel):
    if cand[-1].lower() not in _GENERIC_LEAF_STEMS and not _occupied(alt := "/".join((*cand, "Basic")) + ".lean"):
      return alt
    if not _occupied(alt2 := "/".join((*base, orig_l2, *mid, leaf)) + ".lean"):
      return alt2
  return cand_rel


def _strip_hub_affix(new_l2: str, hub: str) -> tuple[str, str]:
  """If `new_l2` is a CamelCase prefix/suffix specialization of `hub`, returns `(kind, residual)`."""
  if new_l2 == hub or len(hub) < 4:
    return ("", "")
  if new_l2.startswith(hub) and len(new_l2) >= len(hub) + 2 and (new_l2[len(hub)].isupper() or new_l2[len(hub)].isdigit()):
    return ("prefix", new_l2[len(hub) :])
  if new_l2.endswith(hub) and len(new_l2) > len(hub) and hub[0].isupper() and new_l2[0].isupper():
    return ("suffix", new_l2[: -len(hub)])
  if len(hub) >= 6 and len(new_l2) >= len(hub) + 3 and new_l2.lower().endswith(hub.lower()) and new_l2[0].isupper():
    return ("suffix", new_l2[: -len(hub)])
  return ("", "")


def _score_hub_keywords(
    area: str, hub: str, query_words: Sequence[str], query_joined: str, tax: dict[str, object],
) -> tuple[float, list[str]]:
  kws = tax["hub_kw_index"].get(area, {}).get(hub, ())  # type: ignore[union-attr]
  if not kws:
    return (0.0, [])
  wl = [w.lower() for w in query_words if w]
  q_set = {w for w in wl if len(w) >= 2}
  q_all = q_set | {_singularize_token(w) for w in q_set}
  q_compounds = {wl[i] + wl[i + 1] for i in range(len(wl) - 1)} | ({query_joined} if query_joined else set())
  starts, acc = set(), 0
  for w in wl:
    starts.add(acc)
    acc += len(w)
  ends = starts | {acc}

  score, matched = 0.0, []
  if query_joined and query_joined in (hub.lower(), _canonical_l2_key(hub)):
    score += 18.0
    matched.append(hub)
  for kw in kws:
    generic = kw in _GENERIC_L2_TOKENS
    if kw in q_compounds:
      score += 12.0 if len(kw) >= 8 else 8.5
      matched.append(kw)
    elif kw in q_all:
      score += 2.2 if generic else (6.5 if len(kw) >= 6 else 4.8)
      matched.append(kw)
    elif len(kw) >= 6 and query_joined and (idx := query_joined.find(kw)) >= 0 and idx in starts and idx + len(kw) in ends:
      score += 1.8 if generic else 5.5
      matched.append(kw)
    elif len(kw) >= 6 and not generic:
      for qt in q_all:
        if len(qt) >= 6 and qt not in _GENERIC_L2_TOKENS and abs(len(qt) - len(kw)) <= 4:
          req = max(6, int(0.8 * min(len(qt), len(kw))))
          if qt[:req] == kw[:req]:
            score += 3.5
            matched.append(kw)
            break
  return (score, list(dict.fromkeys(matched))[:5])


def _load_base_l2_inventory(
    repo_root: Path, *, index_path: Path | None, diff_base: str = "",
    candidate_rels: set[str] | None = None, shared_delta: _DeltaState | None = None,
    shared_mm: mmap.mmap | None = None,
) -> _L2Inventory:
  """Returns `(l2_files, l2_fanin, l2_top_mods, exact_base_files)`."""
  l2_files: dict[tuple[str, str], int] = {}
  l2_fanin: dict[tuple[str, str], int] = {}
  l2_top: dict[tuple[str, str], list[str]] = {}

  if diff_base:
    rc_b, out_b = _git_run_bytes(repo_root, ["ls-tree", "-r", "--name-only", "-z", diff_base, "--", "PaperLib/"])
    if rc_b == 0:
      base_set: set[str] = set()
      sub_mods: dict[tuple[str, str], list[str]] = defaultdict(list)
      for raw_p in out_b.split(b"\x00"):
        if raw_p and _horizon_mod_from_relpath(rel := raw_p.decode("utf-8", "surrogateescape")):
          base_set.add(rel)
          if len(segs := rel.split("/")) >= 4:
            key = (segs[1], segs[2])
            l2_files[key] = l2_files.get(key, 0) + 1
            if len(sub_mods[key]) < 8:
              sub_mods[key].append("/".join(segs[3:])[:-5])
      if index_path is not None and index_path.is_file():
        for row in load_topics(repo_root, index_path=index_path, precomputed_delta=shared_delta, shared_mm=shared_mm):
          if (rk := (str(row["area"]), str(row["subarea"]))) in l2_files:
            l2_fanin[rk] = int(row["fanin"])  # type: ignore[arg-type]
            if row.get("top_modules"):
              l2_top[rk] = list(row["top_modules"])  # type: ignore[arg-type]
      for rk, sm in sub_mods.items():
        l2_top.setdefault(rk, sm)
      return (l2_files, l2_fanin, l2_top, base_set)

  eff_delta = (
      _resolve_horizon_delta_state(repo_root, index_path, include_worktree=False)
      if shared_delta is None and index_path is not None and index_path.is_file()
      else shared_delta
  )
  cand_by_l2: dict[tuple[str, str], int] = defaultdict(int)
  if candidate_rels and eff_delta is not None and eff_delta[0]:
    wt_paths = {p.resolve() for _, p in eff_delta[0]}
    for crel in candidate_rels:
      if (cfp := repo_root / crel).is_file() and cfp.resolve() in wt_paths:
        if len(csegs := crel.split("/")) >= 4 and csegs[0] == "PaperLib":
          cand_by_l2[(csegs[1], csegs[2])] += 1

  for row in load_topics(repo_root, index_path=index_path, precomputed_delta=eff_delta, shared_mm=shared_mm):
    a, s = str(row["area"]), str(row["subarea"])
    if s != "(root)" and (fc := int(row["files"]) - cand_by_l2.get((a, s), 0)) > 0:  # type: ignore[arg-type]
      l2_files[(a, s)] = fc
      l2_fanin[(a, s)] = int(row["fanin"])  # type: ignore[arg-type]
      l2_top[(a, s)] = list(row.get("top_modules", ()))  # type: ignore[arg-type]
  return (l2_files, l2_fanin, l2_top, None)


def _build_base_sing_maps(
    l2_files: dict[tuple[str, str], int], l2_fanin: dict[tuple[str, str], int],
) -> tuple[dict[str, dict[str, tuple[str, int]]], dict[str, list[tuple[str, str, int, int]]]]:
  by_area: dict[str, dict[str, tuple[str, int]]] = defaultdict(dict)
  by_sub: dict[str, list[tuple[str, str, int, int]]] = defaultdict(list)
  for (a, s), fc in l2_files.items():
    if not LEGACY_SUBAREA_RE.match(s):
      ck = _canonical_l2_key(s)
      if (prev := by_area[a].get(ck)) is None or fc > prev[1]:
        by_area[a][ck] = (s, fc)
      by_sub[ck].append((a, s, fc, l2_fanin.get((a, s), 0)))
  return (by_area, by_sub)


def _try_fast_canonical_l2_path(
    repo_root: Path, raw_spec: str, *, tax: dict[str, object],
    ignore_post_redirects: set[str] | None = None,
) -> dict[str, object] | None:
  """Fast taxonomy short-circuit for non-PaperLib, Meta, or canonical Tier-2 hub paths."""
  rel_lean, parts, is_path = _normalize_horizon_candidate_path(repo_root, raw_spec)
  if not is_path or not parts:
    return {"input": raw_spec, "path": raw_spec, "ok": True, "skipped": True, "reason": "not a PaperLib module path"}
  if rel_lean in ("PaperLib/Meta.lean", "PaperLib/SmokeTest.lean") or parts[0] == "Meta":
    return {"input": raw_spec, "path": rel_lean, "ok": True, "status": "meta_exempt"}
  if len(parts) < 3 or (area := parts[0]) not in CANONICAL_AREAS:
    return None
  sub, l2_key = parts[1], f"{parts[0]}/{parts[1]}"
  redirects: dict[str, dict[str, str]] = tax["legacy_l2_redirects"]  # type: ignore[assignment]
  if (
      sub not in tax["hub_sets"].get(area, set())  # type: ignore[union-attr]
      or (area, sub) in _FOLDED_L2_TARGETS
      or (l2_key in redirects and not (ignore_post_redirects and l2_key in ignore_post_redirects))
      or (area == "Combinatorics" and _COMBINATORICS_DIVERGENCE_LEAF_RE.search("".join(parts[1:]).lower()))
  ):
    return None
  return {
      "input": raw_spec, "path": rel_lean, "ok": True, "area": area,
      "subarea": sub, "status": "canonical_hub", "existing_files": 0,
  }


def _check_single_l2_path(
    repo_root: Path, raw_spec: str, *, tax: dict[str, object],
    l2_files: dict[tuple[str, str], int], l2_fanin: dict[tuple[str, str], int],
    l2_top: dict[tuple[str, str], list[str]],
    base_sing_by_area: dict[str, dict[str, tuple[str, int]]],
    base_by_sub_sing: dict[str, list[tuple[str, str, int, int]]],
    existing_paths: set[str] | None, ignore_post_redirects: set[str] | None = None,
    grandfather_existing: bool = True,
) -> dict[str, object]:
  """Evaluates a single `PaperLib/<Area>/<L2>/<Mod>.lean` path for L2 cohesion."""
  if (fast := _try_fast_canonical_l2_path(repo_root, raw_spec, tax=tax, ignore_post_redirects=ignore_post_redirects)) is not None:
    if fast.get("status") == "canonical_hub":
      fast["existing_files"] = l2_files.get((str(fast["area"]), str(fast["subarea"])), 0)
    return fast

  rel_lean, parts, _ = _normalize_horizon_candidate_path(repo_root, raw_spec)
  area = parts[0]
  hub_sets: dict[str, set[str]] = tax["hub_sets"]  # type: ignore[assignment]
  hub_sing_map: dict[str, dict[str, str]] = tax["hub_sing_map"]  # type: ignore[assignment]
  all_canon_by_sub: dict[str, list[tuple[str, str]]] = tax["all_canon_by_sub"]  # type: ignore[assignment]
  cross_by_split: dict[str, list[dict[str, object]]] = tax["cross_by_split"]  # type: ignore[assignment]
  redirects: dict[str, dict[str, str]] = tax["legacy_l2_redirects"]  # type: ignore[assignment]

  def _redir(key: str) -> dict[str, str] | None:
    return None if (ignore_post_redirects and key in ignore_post_redirects) else redirects.get(key)

  def _reject(
      category: str, sub_lbl: str, ta: str, ts: str, reason: str, *, orig_l2: str,
      rest_segs: Sequence[str], direct_swap: bool = False, residual_sub: str = "",
      extra_l3: str = "", target_l2: str = "", cross_l1_owner: str = "",
  ) -> dict[str, object]:
    out: dict[str, object] = {
        "input": raw_spec, "path": rel_lean, "ok": False, "category": category,
        "area": area, "subarea": sub_lbl,
        "target_l2": target_l2 or (f"{ta}/{ts}/{extra_l3}" if extra_l3 else f"{ta}/{ts}"),
        "suggested_path": _format_suggested_horizon_path(
            repo_root, target_area=ta, target_subarea=ts, orig_l2=orig_l2,
            rest_segs=rest_segs, direct_swap=direct_swap, residual_sub=residual_sub,
            extra_l3=extra_l3, existing_paths=existing_paths,
        ),
        "reason": reason,
    }
    if cross_l1_owner:
      out["cross_l1_owner"] = cross_l1_owner
    return out

  if area not in CANONICAL_AREAS:
    ta, ts = _RETIRED_L1_DEFAULT_AREA.get(area.lower(), ("Algebra", "Group"))
    orig_l2 = parts[1] if len(parts) >= 2 else area
    ts = orig_l2 if orig_l2 in hub_sets.get(ta, set()) else ts
    return _reject(
        "non_canonical_l1", orig_l2, ta, ts,
        f"top-level area `{area}` is retired/non-canonical; route to `{ta}/{ts}/`",
        orig_l2=orig_l2, rest_segs=parts[2:] if len(parts) >= 3 else ["Basic"], direct_swap=(orig_l2 == ts),
    )

  if len(parts) < 3:
    leaf = parts[1] if len(parts) == 2 else "Basic"
    lw = _camel_words(leaf)
    lj = "".join(w.lower() for w in lw)
    best_hub = max(
        hub_sets.get(area, ()),
        key=lambda h: _score_hub_keywords(area, h, lw, lj, tax)[0] + 0.25 * math.log1p(l2_files.get((area, h), 0)),
        default="Basic",
    )
    return _reject(
        "shallow_depth2_leaf", "(root)", area, best_hub,
        f"flat depth-2 leaf is forbidden; place under canonical `PaperLib/{area}/{best_hub}/`",
        orig_l2=best_hub, rest_segs=[leaf], direct_swap=True,
    )

  sub, rest = parts[1], parts[2:]
  l2_key, base_cnt, area_hubs = f"{area}/{sub}", l2_files.get((area, sub), 0), hub_sets.get(area, set())

  if (folded := _FOLDED_L2_TARGETS.get((area, sub))) is not None:
    fa, fs, fl3 = folded
    return _reject(
        "folded_legacy_l2", sub, fa, fs, f"`PaperLib/{l2_key}/` was folded into `PaperLib/{fa}/{fs}/`",
        orig_l2=sub, rest_segs=rest, direct_swap=True, extra_l3=fl3,
    )
  if (redir := _redir(l2_key)) is not None:
    ta, ts = redir["target"].split("/", 1)
    _, rem_aff = _strip_hub_affix(sub, ts) if ta == area else ("", "")
    direct = (
        _canonical_l2_key(sub) == _canonical_l2_key(ts) or base_cnt >= 15
        or any(k in redir["reason"] for k in ("twin of", "campaign", "monograph", "retired"))
        or (ta != area and sub == ts)
    )
    return _reject(
        "legacy_l2_redirect", sub, ta, ts, redir["reason"], orig_l2=sub, rest_segs=rest,
        direct_swap=direct, residual_sub=rem_aff, target_l2=redir["target"],
    )
  if area == "Combinatorics" and _COMBINATORICS_DIVERGENCE_LEAF_RE.search(jtail := "".join(parts[1:]).lower()):
    it_hub = (
        "KullbackLeibler" if any(k in jtail for k in ("kl", "kullback", "pinsker"))
        else ("Renyi" if "renyi" in jtail else "Divergence")
    )
    return _reject(
        "cross_l1_duplicate", sub, "InformationTheory", it_hub,
        f"information-theoretic divergence belongs in `PaperLib/InformationTheory/{it_hub}/` (never `Combinatorics/`)",
        orig_l2=it_hub, rest_segs=rest, direct_swap=True,
    )
  if grandfather_existing and base_cnt > 0:
    return {
        "input": raw_spec, "path": rel_lean, "ok": True, "area": area,
        "subarea": sub, "status": "existing_l2", "existing_files": base_cnt,
    }

  sub_ck = _canonical_l2_key(sub)
  sub_words = _camel_words(sub)
  sub_joined = "".join(w.lower() for w in sub_words)

  if (canon_sp := hub_sing_map.get(area, {}).get(sub_ck)) and canon_sp != sub:
    return _reject(
        "singular_plural_twin", sub, area, canon_sp,
        f"singular/plural or spelling twin of canonical `PaperLib/{area}/{canon_sp}/`",
        orig_l2=sub, rest_segs=rest, direct_swap=True,
    )
  if (base_sp := base_sing_by_area.get(area, {}).get(sub_ck)) is not None and base_sp[0] != sub:
    twin_sub, twin_fc = base_sp
    ta, ts = r["target"].split("/", 1) if (r := _redir(f"{area}/{twin_sub}")) else (area, twin_sub)
    return _reject(
        "singular_plural_twin", sub, ta, ts,
        f"singular/plural or spelling collision with existing `PaperLib/{area}/{twin_sub}/` ({twin_fc} files)",
        orig_l2=sub, rest_segs=rest, direct_swap=True,
    )

  for rule in cross_by_split.get(sub_ck, ()):
    forb = {str(x) for x in rule.get("forbidden_areas", ())}
    cts = [ct for ct in rule.get("canonical_targets", ()) if isinstance(ct, dict)]
    same_area: list[tuple[float, str]] = []
    for ct in cts:
      cp = str(ct.get("path", ""))
      if cp.startswith(f"{area}/") and cp != l2_key:
        cs = cp.split("/", 1)[1].split("/", 1)[0]
        sc = (
            _score_hub_keywords(area, cs, sub_words, sub_joined, tax)[0]
            + (12.0 + 0.5 * len(cs) if _strip_hub_affix(sub, cs)[0] else 0.0)
            + (15.0 if len(sub_joined) >= 6 and sub_joined in re.sub(r"[^a-z0-9]", "", str(ct.get("when", "")).lower()) else 0.0)
        )
        same_area.append((sc, cs))
    same_area.sort(key=lambda x: (-x[0], x[1]))
    if area in forb or (not same_area and rule.get("default_target")):
      ta, ts_raw = str(rule["default_target"]).split("/", 1)
      if (ta, (ts := ts_raw.split("/", 1)[0])) != (area, sub):
        return _reject(
            "cross_l1_duplicate", sub, ta, ts,
            f"cross-L1 routing rule `{rule['id']}` consolidates `{l2_key}` under canonical `PaperLib/{ta}/{ts}/`",
            orig_l2=sub, rest_segs=rest, direct_swap=(sub_ck == _canonical_l2_key(ts)),
        )
    elif same_area:
      ts = same_area[0][1]
      aff_c, rem_c = _strip_hub_affix(sub, ts)
      has_other = any(not str(ct.get("path", "")).startswith(f"{area}/") for ct in cts)
      cat = "prefix_suffix_specialization" if aff_c else ("cross_l1_duplicate" if has_other else "bespoke_narrow_l2")
      why = (
          f"prefix/suffix specialization of canonical `PaperLib/{area}/{ts}/`" if aff_c
          else f"taxonomy routing rule `{rule['id']}` routes `{l2_key}` to canonical `PaperLib/{area}/{ts}/`"
      )
      return _reject(cat, sub, area, ts, why, orig_l2=sub, rest_segs=rest, residual_sub=rem_c)

  other_owners = [
      row for row in base_by_sub_sing.get(sub_ck, ())
      if row[0] != area and (row[2] >= 3 or row[1] in hub_sets.get(row[0], set()))
  ] or [
      (oa, oh, fc_o, l2_fanin.get((oa, oh), 0))
      for oa, oh in all_canon_by_sub.get(sub_ck, ())
      if oa != area and (fc_o := l2_files.get((oa, oh), 0)) >= 2
  ]
  if other_owners and sub_joined not in _GENERIC_L2_TOKENS:
    oa, os_name, ofc, _ = min(
        other_owners, key=lambda x: (x[1] not in hub_sets.get(x[0], set()), -(x[2] + 2 * x[3]), x[0])
    )
    local_sc, local_hub = max(
        (
            (_score_hub_keywords(area, h, sub_words, sub_joined, tax)[0] + (10.0 if _strip_hub_affix(sub, h)[0] else 0.0), h)
            for h in area_hubs
        ),
        default=(0.0, ""),
    )
    if local_sc >= 10.0 and local_hub:
      return _reject(
          "cross_l1_duplicate", sub, area, local_hub,
          f"L2 `{sub}` collides cross-L1 with `PaperLib/{oa}/{os_name}/` ({ofc} files); "
          f"nest `{area}` facet under `PaperLib/{area}/{local_hub}/` (or move to `PaperLib/{oa}/{os_name}/`)",
          orig_l2=sub, rest_segs=rest, residual_sub=_strip_hub_affix(sub, local_hub)[1],
          cross_l1_owner=f"{oa}/{os_name}",
      )
    ta, ts = r["target"].split("/", 1) if (r := redirects.get(f"{oa}/{os_name}")) else (oa, os_name)
    return _reject(
        "cross_l1_duplicate", sub, ta, ts,
        f"cross-L1 duplicate of established `PaperLib/{oa}/{os_name}/` ({ofc} files); route to canonical `PaperLib/{ta}/{ts}/`",
        orig_l2=sub, rest_segs=rest, direct_swap=(sub_ck == _canonical_l2_key(ts)),
        cross_l1_owner=f"{oa}/{os_name}",
    )

  cand_same = set(area_hubs) | {
      s2 for (a2, s2), fc2 in l2_files.items()
      if a2 == area and fc2 >= 4 and not LEGACY_SUBAREA_RE.match(s2) and f"{a2}/{s2}" not in redirects
  }
  affix_cands = [
      (
          len(h) * 3.0 + (8.0 if h in area_hubs else 0.0) + (2.0 if ka == "prefix" else 1.5)
          + math.log1p(h_fc) + 0.5 * math.log1p(l2_fanin.get((area, h), 0)),
          h, ka, rem_a, h_fc,
      )
      for h in cand_same
      for ka, rem_a in (_strip_hub_affix(sub, h),)
      for h_fc in (l2_files.get((area, h), 0),)
      if ka and (h in area_hubs or h_fc >= 5)
  ]
  if affix_cands:
    _, best_h, ka, rem_a, h_fc = min(affix_cands, key=lambda x: (-x[0], x[1]))
    note = f" ({h_fc} files)" if h_fc > 0 else " (canonical hub)"
    return _reject(
        "prefix_suffix_specialization", sub, area, best_h,
        f"{ka} specialization of `PaperLib/{area}/{best_h}/`{note}",
        orig_l2=sub, rest_segs=rest, residual_sub=rem_a,
    )

  sub_dom = {_singularize_token(w.lower()) for w in sub_words if len(w) >= 4 and w.lower() not in _GENERIC_L2_TOKENS}
  fuzzy_cands: list[tuple[float, str, str]] = []
  for h in cand_same:
    h_fc, h_fi, is_ch = l2_files.get((area, h), 0), l2_fanin.get((area, h), 0), h in area_hubs
    leaf_rel = f"PaperLib/{area}/{h}/{sub}.lean"
    if (
        any(tl.rsplit("/", 1)[-1].lower() == sub.lower() for tl in l2_top.get((area, h), ()))
        or (leaf_rel in existing_paths if existing_paths is not None else (repo_root / leaf_rel).is_file())
    ):
      fuzzy_cands.append((30.0 + (6.0 if is_ch else 0.0) + math.log1p(h_fc) + 0.5 * math.log1p(h_fi), h, f"matches existing leaf `{leaf_rel}`"))
      continue
    h_words = _camel_words(h)
    h_dom = {_singularize_token(w.lower()) for w in h_words if len(w) >= 4 and w.lower() not in _GENERIC_L2_TOKENS}
    shared = sub_dom & h_dom
    if shared and (is_ch or h_fc >= 25) and (len(h_words) == 1 or len(shared) >= len(h_dom)):
      longest = max(len(t) for t in shared)
      if longest >= 4:
        sc_t = (
            12.0 + 6.0 * len(shared) / max(1, len(sub_dom | h_dom)) + longest * 0.7
            + (6.0 if is_ch else 0.0) + math.log1p(h_fc) + 0.4 * math.log1p(h_fi)
        )
        fuzzy_cands.append((sc_t, h, f"shares domain token `{', '.join(sorted(shared))}` with `PaperLib/{area}/{h}/`"))
        continue
    if (is_ch or h_fc >= 15) and sub_ck[:2] == (h_ck := _canonical_l2_key(h))[:2]:
      if (ratio := difflib.SequenceMatcher(None, sub_ck, h_ck).ratio()) >= 0.84:
        fuzzy_cands.append((14.0 * ratio + (5.0 if is_ch else 0.0) + math.log1p(h_fc), h, f"high name similarity ({ratio:.2f}) to `PaperLib/{area}/{h}/`"))
  if fuzzy_cands:
    _, best_fh, why_f = min(fuzzy_cands, key=lambda x: (-x[0], x[1]))
    return _reject("fuzzy_token_sibling", sub, area, best_fh, why_f, orig_l2=sub, rest_segs=rest)

  leaf_words = [
      w for w in _camel_words(rest[-1])
      if len(w) >= 4 and w.lower() not in (_GENERIC_LEAF_STEMS | _GENERIC_L2_TOKENS)
  ]
  leaf_joined = "".join(w.lower() for w in leaf_words)
  n_camel = sum(not w.isdigit() for w in sub_words)
  has_digit = any(any(ch.isdigit() for ch in w) for w in sub_words)
  hub_scores: list[tuple[float, str, list[str]]] = []
  for h in area_hubs:
    sc_sub, m_sub = _score_hub_keywords(area, h, sub_words, sub_joined, tax)
    sc_leaf, m_leaf = (
        _score_hub_keywords(area, h, leaf_words, leaf_joined, tax)
        if leaf_words and (sc_sub > 0 or n_camel >= 3) else (0.0, [])
    )
    kw_sc = sc_sub + 0.35 * sc_leaf
    if kw_sc > 0 or n_camel >= 3:
      w_fc, w_fi = (0.45, 0.25) if kw_sc > 0 else (0.25, 0.15)
      tot_sc = kw_sc + w_fc * math.log1p(l2_files.get((area, h), 0)) + w_fi * math.log1p(l2_fanin.get((area, h), 0))
      hub_scores.append((tot_sc, h, list(dict.fromkeys([*m_sub, *m_leaf]))[:4]))
  if hub_scores:
    top_sc, top_h, top_kws = min(hub_scores, key=lambda x: (-x[0], x[1]))
    if (
        n_camel >= 3 or (has_digit and n_camel >= 1 and len(sub_words) + len(leaf_words) >= 2)
        or (n_camel == 2 and top_sc >= 3.5) or (n_camel == 1 and top_sc >= 6.0)
    ):
      kw_note = f" (matched: {', '.join(top_kws)})" if top_kws else ""
      prefix_why = f"bespoke {n_camel}-word L2" if n_camel >= 2 else "narrow subtopic"
      return _reject(
          "bespoke_narrow_l2", sub, area, top_h,
          f"{prefix_why} `{l2_key}` belongs inside canonical Tier-2 `PaperLib/{area}/{top_h}/`{kw_note}",
          orig_l2=sub, rest_segs=rest,
      )

  if n_camel >= 2:
    xl1 = [
        (xsc + 0.3 * math.log1p(l2_files.get((oa, oh), 0)), oa, oh, xkw)
        for oa, oh_set in hub_sets.items() if oa != area
        for oh in oh_set
        for xsc, xkw in (_score_hub_keywords(oa, oh, sub_words, sub_joined, tax),)
        if xsc >= 12.0 and sub_joined in xkw
    ]
    if xl1:
      _, xoa, xoh, xkw = max(xl1, key=lambda x: x[0])
      return _reject(
          "cross_l1_duplicate", sub, xoa, xoh,
          f"topic `{sub}` belongs in canonical `PaperLib/{xoa}/{xoh}/` (matched: {', '.join(xkw[:3])})",
          orig_l2=sub, rest_segs=rest,
      )

  return {
      "input": raw_spec, "path": rel_lean, "ok": True, "area": area,
      "subarea": sub, "status": "allowed_new_l2", "existing_files": 0,
  }


def check_l2_paths(
    repo_root: Path, path_specs: Sequence[str], *, index_path: Path | None = None,
    diff_base: str = "", taxonomy_path: Path | None = None,
    ignore_post_redirects: set[str] | None = None, grandfather_existing: bool = True,
    precomputed_delta: _DeltaState | None = None, shared_mm: mmap.mmap | None = None,
) -> dict[str, object]:
  """Checks `PaperLib/<Area>/<L2>/<Mod>.lean` paths against canonical L2 taxonomy."""
  tax = load_canonical_taxonomy(repo_root, taxonomy_path=taxonomy_path)
  if not (clean_specs := [sp for sp in path_specs if sp.strip()]):
    return {"ok": True, "issue_count": 0, "checked_count": 0, "results": []}

  fast_map = (
      [_try_fast_canonical_l2_path(repo_root, sp, tax=tax, ignore_post_redirects=ignore_post_redirects) for sp in clean_specs]
      if not diff_base else []
  )
  if fast_map and all(r is not None for r in fast_map):
    return {"ok": True, "issue_count": 0, "checked_count": len(fast_map), "results": fast_map}

  norm_cands = (
      {rel for sp in clean_specs for rel, _, ok in (_normalize_horizon_candidate_path(repo_root, sp),) if ok and rel}
      if not diff_base else None
  )
  l2_files, l2_fanin, l2_top, existing_paths = _load_base_l2_inventory(
      repo_root, index_path=index_path, diff_base=diff_base,
      candidate_rels=norm_cands, shared_delta=precomputed_delta, shared_mm=shared_mm,
  )
  base_sing_by_area, base_by_sub_sing = _build_base_sing_maps(l2_files, l2_fanin)

  results: list[dict[str, object]] = []
  for i, sp in enumerate(clean_specs):
    if i < len(fast_map) and (fh := fast_map[i]) is not None:
      if fh.get("status") == "canonical_hub":
        fh["existing_files"] = l2_files.get((str(fh["area"]), str(fh["subarea"])), 0)
      results.append(fh)
    else:
      results.append(_check_single_l2_path(
          repo_root, sp, tax=tax, l2_files=l2_files, l2_fanin=l2_fanin, l2_top=l2_top,
          base_sing_by_area=base_sing_by_area, base_by_sub_sing=base_by_sub_sing,
          existing_paths=existing_paths, ignore_post_redirects=ignore_post_redirects,
          grandfather_existing=grandfather_existing,
      ))
  issues = sum(not r.get("ok", True) for r in results)
  return {"ok": issues == 0, "issue_count": issues, "checked_count": len(results), "results": results}


def _print_check_l2(report: dict[str, object], *, as_json: bool, advisory: bool = True) -> int:
  if as_json:
    _dump_json({**report, "advisory": advisory})
    return 0 if (advisory or report["ok"]) else 1
  for r in report["results"]:  # type: ignore[union-attr]
    if r.get("skipped"):
      print(f"SKIP: {r['input']} ({r['reason']})")
    elif r.get("ok"):
      fc = r.get("existing_files", 0)
      print(f"OK ({r.get('status', 'ok')}{f', {fc} existing file(s)' if fc else ''}): {r['path']}")
    else:
      _emit_l2_finding(r["path"], r, strict=not advisory)
  return 0 if (advisory or report["ok"]) else 1


def _collect_sibling_leaves(
    repo_root: Path, area: str, subarea: str, *, query_words: Sequence[str],
    top_mods_from_index: Sequence[str], carrier_hits: Sequence[dict[str, object]],
) -> list[str]:
  prefix = f"PaperLib.{area}.{subarea}."
  clean_tops = [t for tm in top_mods_from_index if (t := re.sub(r"\(\d+\)$", "", tm.strip()).replace("/", "."))]
  cands = [*clean_tops, *(str(ch.get("module", ""))[len(prefix) :] for ch in carrier_hits if str(ch.get("module", "")).startswith(prefix))]
  if (sub_dir := repo_root / "PaperLib" / area / subarea).is_dir():
    try:
      with os.scandir(sub_dir) as it:
        for scanned, entry in enumerate((e for e in it if not e.name.startswith(".")), 1):
          if scanned > 200:
            break
          if entry.name.endswith(".lean") and entry.is_file(follow_symlinks=False):
            cands.append(entry.name[:-5])
          elif entry.is_dir(follow_symlinks=False) and not LEGACY_SUBAREA_RE.match(entry.name):
            try:
              with os.scandir(entry.path) as sub_it:
                for se in sub_it:
                  if se.name.endswith(".lean") and not se.name.startswith("."):
                    cands.append(f"{entry.name}.{se.name[:-5]}")
                    if len(cands) >= 240:
                      break
            except OSError:
              pass
    except OSError:
      pass
  if not cands:
    return []
  q_toks = {_singularize_token(w.lower()) for w in query_words if len(w) >= 2 and w.lower() not in _QUERY_STOP_TOKENS}
  top_rank = {m: i for i, m in enumerate(clean_tops)}

  def _key(rm: str) -> tuple[float, int, str]:
    rw, rm_l = {_singularize_token(w.lower()) for w in _camel_words(rm)}, rm.lower()
    ov = sum(4.0 if qt in rw else (2.5 if len(qt) >= 4 and qt in rm_l else 0.0) for qt in q_toks)
    tr = top_rank.get(rm, 999)
    ov += (0.8 if rm in ("Basic", "Defs") else 0.0) + (max(0.2, 1.5 - 0.25 * tr) if tr < 999 else 0.0)
    return (-ov, tr, rm)

  return [f"{prefix}{rm}" for rm in sorted(dict.fromkeys(cands), key=_key)[:5]]


def suggest_module(
    repo_root: Path, query_or_path: str, *, index_path: Path | None = None,
    layers: set[str] | None = None, top_homes: int = 3, top_carriers: int = 5,
    precomputed_delta: _DeltaState | None = None,
    shared_mm: mmap.mmap | None = None, preloaded_l2: _L2Inventory | None = None,
) -> dict[str, object]:
  """Suggests top canonical `<Area>/<Subarea>/` homes, sibling leaves & carriers."""
  eff_layers = layers if layers is not None else set(LAYER_ORDER)
  has_idx = index_path is not None and index_path.is_file()
  tax = load_canonical_taxonomy(repo_root)
  hub_sets: dict[str, set[str]] = tax["hub_sets"]  # type: ignore[assignment]
  hub_sing_map: dict[str, dict[str, str]] = tax["hub_sing_map"]  # type: ignore[assignment]
  cross_rules: list[dict[str, object]] = tax["cross_l1_routing"]  # type: ignore[assignment]
  redirects: dict[str, dict[str, str]] = tax["legacy_l2_redirects"]  # type: ignore[assignment]

  eff_delta = (
      _resolve_horizon_delta_state(repo_root, index_path, include_worktree=False)
      if precomputed_delta is None and has_idx and index_path is not None
      else precomputed_delta
  )
  rel_lean, path_parts, is_path = _normalize_horizon_candidate_path(repo_root, query_or_path)
  cand_set = {rel_lean} if is_path and rel_lean else None
  l2_files, l2_fanin, l2_top, existing_paths = (
      preloaded_l2 if preloaded_l2 is not None and not cand_set
      else _load_base_l2_inventory(
          repo_root, index_path=index_path, candidate_rels=cand_set, shared_delta=eff_delta, shared_mm=shared_mm,
      )
  )

  hinted_area = ""
  l2_verdict: dict[str, object] | None = None
  if is_path and path_parts:
    bs_area, bs_sub = _build_base_sing_maps(l2_files, l2_fanin)
    l2_verdict = _check_single_l2_path(
        repo_root, query_or_path, tax=tax, l2_files=l2_files, l2_fanin=l2_fanin,
        l2_top=l2_top, base_sing_by_area=bs_area, base_by_sub_sing=bs_sub,
        existing_paths=existing_paths, grandfather_existing=False,
    )
    if path_parts[0] in CANONICAL_AREAS:
      hinted_area = path_parts[0]
    raw_words = [
        w for seg in path_parts[1:] for w in _camel_words(seg) if w.lower() not in _GENERIC_LEAF_STEMS
    ] or (_camel_words(path_parts[1]) if len(path_parts) >= 2 else [])
  else:
    raw_words = []
    for tok in re.split(r"[\s/,;:()\[\]+-]+", query_or_path.strip()):
      if tok:
        if not hinted_area and tok in CANONICAL_AREAS:
          hinted_area = tok
        raw_words.extend(w for w in _camel_words(tok) if w.lower() not in _QUERY_STOP_TOKENS)

  q_words = [w for w in raw_words if w.lower() not in _QUERY_STOP_TOKENS] or raw_words
  q_lower = [w.lower() for w in q_words]
  q_all = set(q_lower) | {_singularize_token(w) for w in q_lower}
  q_bigrams = {q_lower[i] + q_lower[i + 1] for i in range(len(q_lower) - 1)}
  q_joined = "".join(q_lower)
  q_probes = q_all | q_bigrams | ({q_joined} if q_joined else set())

  def _resolve_hub(ca: str, cs: str) -> tuple[str, str] | None:
    cur_a, cur_s, seen = ca.strip(), cs.split("/", 1)[0].strip(), set()
    for _ in range(6):
      a_hubs = hub_sets.get(cur_a, set())
      if cur_s in a_hubs:
        return (cur_a, cur_s)
      if (rk := f"{cur_a}/{cur_s}") in seen:
        break
      seen.add(rk)
      if (rinfo := redirects.get(rk)) and "/" in (rtgt := str(rinfo.get("target", ""))):
        cur_a, tail_s = rtgt.split("/", 1)
        cur_s = tail_s.split("/", 1)[0]
        continue
      if (sp_hub := hub_sing_map.get(cur_a, {}).get(_canonical_l2_key(cur_s))) and sp_hub in a_hubs:
        return (cur_a, sp_hub)
      return next(((cur_a, ch) for ch in sorted(a_hubs, key=len, reverse=True) if _strip_hub_affix(cur_s, ch)[0]), None)
    return None

  routing_boost: dict[tuple[str, str], tuple[float, str, str]] = {}
  forbidden_areas: set[str] = set()
  matched_rules: list[dict[str, object]] = []
  for rule in cross_rules:
    r_kws = {re.sub(r"[^a-z0-9]", "", str(k).lower()) for k in rule.get("keywords", ())}
    r_splits = {_canonical_l2_key(str(s)) for s in rule.get("split_names", ())}
    if not (hits_kw := q_probes & (r_kws | r_splits)):
      continue
    strength = sum(4.0 if (h in r_splits or h in q_bigrams or len(h) >= 7) else 2.2 for h in hits_kw)
    if len(hits_kw) >= 2 or any(h not in ("pmf", "entropy", "gaussian") for h in hits_kw):
      forbidden_areas.update(str(fa) for fa in rule.get("forbidden_areas", ()))
    def_t = str(rule.get("default_target", ""))
    cts = [c for c in rule.get("canonical_targets", ()) if isinstance(c, dict)]
    matched_rules.append({"id": rule.get("id", ""), "matched": sorted(hits_kw), "strength": strength, "targets": cts})
    for idx_ct, ct in enumerate(cts):
      cp = str(ct.get("path", ""))
      if "/" not in cp or (pair := _resolve_hub(*cp.split("/", 1))) is None:
        continue
      cs = cp.split("/", 1)[1].split("/", 1)[0].lower()
      when_txt = str(ct.get("when", ""))
      when_l = re.sub(r"[^a-z0-9 ]", " ", when_txt.lower())
      b_val = (
          strength * (1.25 if cp == def_t else max(0.65, 1.05 - 0.1 * idx_ct))
          + sum(1.8 for w in q_lower if len(w) >= 3 and w in when_l)
          + sum(3.5 for w in q_lower if len(w) >= 4 and w in cs)
      )
      if (prev := routing_boost.get(pair)) is None or b_val > prev[0]:
        routing_boost[pair] = (b_val, str(rule.get("id", "")), when_txt)

  redirect_boost: dict[tuple[str, str], tuple[float, str, str]] = {}
  proposed_l2_l = f"{path_parts[0]}/{path_parts[1]}".lower() if is_path and len(path_parts) >= 2 else ""
  for src_key, rinfo in redirects.items():
    tgt_raw = str(rinfo.get("target", ""))
    if "/" not in src_key or "/" not in tgt_raw or (canon_t := _resolve_hub(*tgt_raw.split("/", 1))) is None:
      continue
    src_a, src_s = src_key.split("/", 1)
    src_l, src_ck = src_s.lower(), _canonical_l2_key(src_s)
    same_hint = not hinted_area or hinted_area == src_a
    if proposed_l2_l and proposed_l2_l == src_key.lower():
      r_sc = 28.0
    elif q_joined and q_joined in (src_l, src_ck):
      r_sc = 24.0 if same_hint else 18.0
    elif {src_l, src_ck} & (q_bigrams | q_all):
      r_sc = 18.0 if same_hint else 13.0
    elif q_joined and len(src_l) >= 7 and src_l in q_joined:
      r_sc = 15.0
    else:
      continue
    if (prev := redirect_boost.get(canon_t)) is None or r_sc > prev[0]:
      redirect_boost[canon_t] = (r_sc, src_key, str(rinfo.get("reason", "")))

  redirected_top: dict[tuple[str, str], list[str]] = defaultdict(list)
  for (ea, es), fc in l2_files.items():
    if fc > 0 and es not in hub_sets.get(ea, set()) and (canon_e := _resolve_hub(ea, es)) is not None:
      redirected_top[canon_e].extend((es, *l2_top.get((ea, es), ())[:3]))

  verdict_target: tuple[str, str] | None = None
  if l2_verdict is not None:
    if l2_verdict.get("ok") and l2_verdict.get("status") == "canonical_hub" and l2_verdict.get("area") and l2_verdict.get("subarea"):
      verdict_target = _resolve_hub(str(l2_verdict["area"]), str(l2_verdict["subarea"]))
    elif "/" in (vt_raw := str(l2_verdict.get("target_l2") or "")):
      verdict_target = _resolve_hub(*vt_raw.split("/", 1))

  cand_homes = {(a, h) for a, hs in hub_sets.items() for h in hs}

  def _home_row(a: str, h: str, sc: float, kw_m: list[str]) -> tuple[float, str, str, dict[str, object]]:
    return (sc, a, h, {
        "area": a, "subarea": h, "path": f"PaperLib/{a}/{h}/", "canonical_hub": True,
        "files": l2_files.get((a, h), 0), "fanin": l2_fanin.get((a, h), 0),
        "score": round(sc, 2), "matched_keywords": kw_m,
    })

  scored_homes: list[tuple[float, str, str, dict[str, object]]] = []
  for a, h in cand_homes:
    if a in forbidden_areas and verdict_target != (a, h) and (a, h) not in redirect_boost:
      continue
    kw_sc, kw_m = _score_hub_keywords(a, h, q_words, q_joined, tax)
    h_sing = {_singularize_token(w.lower()) for w in _camel_words(h)}
    h_l, h_ck = h.lower(), _canonical_l2_key(h)
    name_sc = (
        (6.0 + 0.45 * len(h_l) if q_joined and len(h_l) >= 5 and h_l in q_joined else 0.0)
        + sum(14.0 for bg in q_bigrams if bg in (h_l, h_ck))
        + sum(
            (9.0 if qws not in _GENERIC_L2_TOKENS else 4.0) if (qws := _singularize_token(qw)) in h_sing
            else (5.5 if len(qw) >= 4 and qw in h_l else 0.0)
            for qw in q_lower
        )
    )
    sib_sc = 0.0
    for tm in (*l2_top.get((a, h), ()), *redirected_top.get((a, h), ())[:8]):
      tml = tm.lower()
      for qw in q_lower:
        if len(qw) >= 4 and qw in tml:
          sib_sc = min(8.0, sib_sc + 2.8)
      for bg in q_bigrams:
        if len(bg) >= 7 and bg in tml:
          sib_sc = min(12.0, sib_sc + 7.5)
    rb, red_b = routing_boost.get((a, h)), redirect_boost.get((a, h))
    semantic = (
        kw_sc + name_sc + sib_sc + (rb[0] if rb else 0.0)
        + (red_b[0] if red_b else 0.0) + (22.0 if verdict_target == (a, h) else 0.0)
    )
    if semantic <= 0.0:
      continue
    fc, fi = l2_files.get((a, h), 0), l2_fanin.get((a, h), 0)
    area_bonus = 3.5 if hinted_area and a == hinted_area and hinted_area not in forbidden_areas else 0.0
    item = _home_row(a, h, semantic + area_bonus + 3.0 + 0.9 * math.log1p(fc) + 0.65 * math.log1p(fi), kw_m)
    if rb is not None:
      item[3]["routing_rule"], item[3]["routing_note"] = rb[1], rb[2]
    if red_b is not None:
      item[3]["redirected_from"], item[3]["redirect_reason"] = red_b[1], red_b[2]
    scored_homes.append(item)

  if not scored_homes and cand_homes:
    allowed = [p for p in cand_homes if p[0] not in forbidden_areas]
    fb_pool = [p for p in allowed if hinted_area and p[0] == hinted_area] or allowed
    scored_homes = [
        _home_row(a, h, 1.0 + 0.9 * math.log1p(l2_files.get((a, h), 0)) + 0.65 * math.log1p(l2_fanin.get((a, h), 0)), [])
        for a, h in fb_pool
    ]

  scored_homes.sort(key=lambda x: (-x[0], -int(x[3]["fanin"]), -int(x[3]["files"]), x[1], x[2]))  # type: ignore[arg-type]
  chosen_homes = [item[3] for item in scored_homes[: max(1, top_homes)]]

  strong_words = [w for w in q_words if len(w) >= 2 and w.lower() not in _QUERY_STOP_TOKENS]
  short_ok = {"lp", "kl", "pmf", "cdf", "sde", "ode", "pde", "gp"}
  carrier_queries = list(dict.fromkeys(q for q in (
      " ".join(strong_words[:3]) if len(strong_words) >= 2 else "",
      f"{strong_words[0]} {strong_words[1]}" if len(strong_words) >= 3 else "",
      *(strong_words[i] + strong_words[i + 1] for i in range(len(strong_words) - 1)),
      *(sw for sw in strong_words[:4] if len(sw) >= 3 or sw.lower() in short_ok),
  ) if q))[:6]

  raw_hits: list[dict[str, Any]] = []
  carriers: list[dict[str, Any]] = []
  if carrier_queries and top_carriers > 0:
    use_idx = has_idx or shared_mm is not None
    raw_hits = _search_decls(
        repo_root, carrier_queries if use_idx else carrier_queries[:3],
        index_path=index_path, layers=eff_layers, kinds=CARRIER_KINDS, carriers_mode=True,
        limit=max(top_carriers * (4 if use_idx else 2), 16 if use_idx else 10),
        max_candidates=1200, tok_only=True, precomputed_delta=eff_delta, shared_mm=shared_mm,
    )
    min_strong = min(2, len(strong_words))

    def _carrier_rank(h: dict[str, Any]) -> tuple[int, int, int, int, int, str]:
      hay = f"{h.get('name', '')} {h.get('module', '')}".lower()
      hits_c = [
          2 if len(wl) >= 4 and wl in hay else 1
          for w in strong_words if (wl := w.lower()) in hay or (len(wl) >= 6 and wl[:3] in hay)
      ]
      tier = 0 if len(hits_c) >= min_strong else (1 if hits_c else 2)
      return (
          tier, LAYER_RANK.get(str(h.get("layer", "")), 9), -int(h.get("fanin", 0)),
          -sum(hits_c), KIND_RANK.get(str(h.get("kind", "")), 9), str(h.get("name", "")),
      )

    seen_c: set[tuple[str, str]] = set()
    for h in sorted(raw_hits, key=_carrier_rank):
      ck_h = (str(h.get("module", "")), str(h.get("name", "")))
      if not LEGACY_PATH_RE.search(ck_h[0]) and ck_h not in seen_c:
        seen_c.add(ck_h)
        carriers.append(h)
        if len(carriers) >= top_carriers:
          break

  for home in chosen_homes:
    ha, hs = str(home["area"]), str(home["subarea"])
    home["sibling_modules"] = _collect_sibling_leaves(
        repo_root, ha, hs, query_words=strong_words,
        top_mods_from_index=l2_top.get((ha, hs), ()), carrier_hits=raw_hits,
    )
    if is_path and len(path_parts) >= 2:
      orig_l2 = path_parts[1]
      _, rem_s = _strip_hub_affix(orig_l2, hs) if ha == path_parts[0] else ("", "")
      home["suggested_file"] = _format_suggested_horizon_path(
          repo_root, target_area=ha, target_subarea=hs, orig_l2=orig_l2,
          rest_segs=path_parts[2:] if len(path_parts) >= 3 else [orig_l2],
          direct_swap=(orig_l2 == hs or _canonical_l2_key(orig_l2) == _canonical_l2_key(hs)),
          residual_sub=rem_s, existing_paths=existing_paths,
      )

  matched_rules.sort(key=lambda r: -float(r["strength"]))  # type: ignore[arg-type]
  payload: dict[str, object] = {
      "query": query_or_path, "is_proposed_path": is_path, "indexed": has_idx,
      "recommended_homes": chosen_homes, "canonical_carriers": carriers,
  }
  if l2_verdict is not None:
    payload["l2_check"] = l2_verdict
  if matched_rules:
    payload["cross_l1_routing"] = [
        {"id": r["id"], "matched": r["matched"], "targets": r["targets"][:4]}  # type: ignore[index]
        for r in matched_rules[:2]
    ]
  return payload


def _print_suggest_modules(reports: Sequence[dict[str, object]], *, as_json: bool) -> int:
  if as_json:
    _dump_json(reports[0] if len(reports) == 1 else {"suggestions": list(reports)})
    return 0
  for idx_r, rep in enumerate(reports):
    if idx_r:
      print()
    print(f"=== Module Placement Suggestion for `{rep['query']}` ===")
    if isinstance(v := rep.get("l2_check"), dict):
      if v.get("ok"):
        print(f"  Path check: OK ({v.get('status', 'ok')}) — `{v['path']}`")
      else:
        print(f"  Suggested path: {v['suggested_path']}  [{v['category']}: {v['reason']}]")
    if not (homes := list(rep.get("recommended_homes") or ())):  # type: ignore[arg-type]
      print("  (no matching canonical `<Area>/<Subarea>/`; try broader math keywords or `--topics <Area>`)")
    else:
      print(f"  Top {len(homes)} Canonical `<Area>/<Subarea>/` Home(s):")
      for rank, h in enumerate(homes, 1):
        tag = "canonical" if h.get("canonical_hub") else "existing"
        sugg_f = f" -> `{h['suggested_file']}`" if h.get("suggested_file") else ""
        print(f"    {rank}. {h['path']}  [{tag}, {h['files']} files, fanin={h['fanin']}]{sugg_f}")
        if h.get("routing_note"):
          print(f"       routing ({h['routing_rule']}): {h['routing_note']}")
        if sibs := h.get("sibling_modules"):
          print(f"       siblings (import/extend): {', '.join(sibs)}")  # type: ignore[arg-type]
    carriers: list[dict[str, object]] = rep.get("canonical_carriers", [])  # type: ignore[assignment]
    print(f"  Top {len(carriers)} Canonical Carrier(s) (`Mathlib > TauCeti > PaperLib` + fan-in):")
    if not carriers:
      print("    (no exact carrier hits; also check `--carriers <Synonym>`)")
    for c in carriers:
      fi = int(c.get("fanin", 0))  # type: ignore[arg-type]
      sig = f" {c['signature']}" if c.get("signature") else ""
      print(f"    [{c['layer']}]{f' [fanin={fi}]' if fi > 0 else ''} {c['kind']} {c['name']}{sig}  (import {c['module']}:{c['line']})")
  return 0


# ---------------------------------------------------------------------------
# Loogle-lite Offline Type-Signature Pattern Engine (`--sig`)
# ---------------------------------------------------------------------------

_LOOGLE_TURNSTILE_RE = re.compile(r"(?:(?<!\S)\|-(?!\S)|⊢)")
_LOOGLE_QUOTED_RE = re.compile(r'^"([^"]+)"$')
_LOOGLE_OP_TO_CANON: dict[str, str] = {
    "→L": "ContinuousLinearMap", "≃L": "ContinuousLinearEquiv",
    "→ₗᵢ": "LinearIsometry", "≃ₗᵢ": "LinearIsometryEquiv",
    "→ₗ": "LinearMap", "≃ₗ": "LinearEquiv", "→ₐ": "AlgHom", "≃ₐ": "AlgEquiv",
}
_LOOGLE_CLM_SYNTAX_RE = re.compile(
    r"(?P<dom>\?[A-Za-z0-9_']+|\b_|\([^()]*\)|[A-Za-z0-9_'.ℝℂℚℤℕ]+)\s*"
    r"(?P<op>→L|≃L|→ₗᵢ|≃ₗᵢ|→ₗ|≃ₗ|→ₐ|≃ₐ)(?:\s*\[(?P<ring>[^\[\]]*)\])?\s*"
    r"(?P<cod>\?[A-Za-z0-9_']+|\b_|\([^()]*\)|[A-Za-z0-9_'.ℝℂℚℤℕ]+)"
)
_LOOGLE_NORM_RE = re.compile(r"‖([^‖]+)‖")
_LOOGLE_INNER_RE = re.compile(r"⟪([^,⟫]+),\s*([^⟫]+)⟫")
_LOOGLE_TOK_RE = re.compile(
    r"\?[A-Za-z_][A-Za-z0-9_']*|ℝ≥0∞|ℝ≥0|→ₗᵢ|≃ₗᵢ|→L|≃L|→ₗ|≃ₗ|→\+\*|≃\+\*|→ₐ|≃ₐ|→\*|≃\*|→\+|≃\+|→ₜ|≃ₜ|≃ᵐ|≃ᵢ"
    r"|∫⁻|∑'|∏'|=ᶠ|≤ᶠ|∀ᶠ|∃ᶠ|⊗ₜ|->|[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*|\d+|[^\s]"
)
_LOOGLE_APP_DELIMS = frozenset({",", "∧", "∨", "=", "≤", "<", "≥", ">", "≠", "↔", "→", ")", ":"})
_LoogleEnv = dict[str, tuple[str, ...]]


def _canonicalize_type_for_loogle(expr: str) -> str:
  """Normalizes Unicode<->Mathlib notation so `?a →L[?k] ?b` matches `ContinuousLinearMap ?k ?a ?b`."""
  if not (s := expr.replace("->", "→").strip()):
    return ""
  for _ in range(3):
    if (ns := _LOOGLE_INNER_RE.sub(r"(inner (\1) (\2))", _LOOGLE_NORM_RE.sub(r"(norm (\1))", s))) == s:
      break
    s = ns

  def _repl_hom(m: re.Match[str]) -> str:
    ring = (m.group("ring") or "_").strip()
    if " " in ring and not (ring.startswith("(") and ring.endswith(")")):
      ring = f"({ring})"
    return f"({_LOOGLE_OP_TO_CANON[m.group('op')]} {ring} {m.group('dom').strip()} {m.group('cod').strip()})"

  for _ in range(3):
    if (ns := _LOOGLE_CLM_SYNTAX_RE.sub(_repl_hom, s)) == s:
      break
    s = ns
  for sym, canon in UNICODE_MATHLIB_SYMBOL_ALIASES:
    if sym not in ("‖", "⟪") and sym in s:
      s = s.replace(sym, f" {canon} ")
  return " ".join(s.split())


def _tokenize_loogle_expr(expr: str) -> list[str]:
  out: list[str] = []
  for rt in _LOOGLE_TOK_RE.findall(_canonicalize_type_for_loogle(expr)):
    if rt == "->":
      out.append("→")
    elif rt == "_" or rt.startswith("?"):
      out.append(rt)
    elif rt in "([{⦃":
      out.append("(")
    elif rt in ")]}⦄":
      out.append(")")
    else:
      low = strip_root_lib_namespace(rt).lower()
      out.append(MATHLIB_TYPE_IDENT_ALIASES.get(low, low))
  return out


def _strip_outer_parens_toks(toks: Sequence[str]) -> list[str]:
  cur = list(toks)
  while len(cur) >= 2 and cur[0] == "(" and cur[-1] == ")":
    depth = 0
    for i, t in enumerate(cur):
      depth += (t == "(") - (t == ")")
      if depth == 0 and i < len(cur) - 1:
        return cur
    if depth != 0:
      break
    cur = cur[1:-1]
  return cur


def _balanced_atom_end(toks: Sequence[str], idx: int) -> int:
  n = len(toks)
  if idx >= n or toks[idx] != "(":
    return min(n, idx + 1)
  depth, j = 1, idx + 1
  while j < n and depth > 0:
    depth += (toks[j] == "(") - (toks[j] == ")")
    j += 1
  return j


def _loogle_tok_atom_eq(pat_tok: str, tgt_tok: str) -> bool:
  return (
      pat_tok == tgt_tok
      or ("." not in pat_tok and tgt_tok.endswith(f".{pat_tok}"))
      or ("." not in tgt_tok and pat_tok.endswith(f".{tgt_tok}"))
  )


def _match_loogle_seq(pat: Sequence[str], pi: int, tgt: Sequence[str], ti: int, env: _LoogleEnv) -> list[_LoogleEnv]:
  """Matches `pat[pi:]` against `tgt[ti:]`, returning consistent `?var` bindings (capped at 8)."""
  pn, tn = len(pat), len(tgt)
  if pi == pn:
    return [env] if ti == tn else []
  if pi == 0 and ti == 0:
    sp, st = _strip_outer_parens_toks(pat), _strip_outer_parens_toks(tgt)
    if len(sp) != pn or len(st) != tn:
      return _match_loogle_seq(sp, 0, st, 0, env)

  pt = pat[pi]
  if pt == "_":
    if pi + 1 == pn:
      return [env] if ti <= tn else []
    results: list[_LoogleEnv] = []
    if ti < tn:
      cur_e = _balanced_atom_end(tgt, ti)
      ends = [cur_e]
      for _ in range(6):
        if cur_e >= tn or tgt[cur_e] == ")":
          break
        cur_e = _balanced_atom_end(tgt, cur_e)
        ends.append(cur_e)
      for end_j in dict.fromkeys(ends):
        results.extend(_match_loogle_seq(pat, pi + 1, tgt, end_j, env))
        if len(results) >= 8:
          return results[:8]
    return results

  if ti >= tn:
    return []
  if pt.startswith("?"):
    atom_end = _balanced_atom_end(tgt, ti)
    if (bound := env.get(pt)) is not None:
      if tuple(_strip_outer_parens_toks(tgt[ti:atom_end])) == bound:
        return _match_loogle_seq(pat, pi + 1, tgt, atom_end, env)
      blen = len(bound)
      if ti + blen <= tn and tuple(_strip_outer_parens_toks(tgt[ti : ti + blen])) == bound:
        return _match_loogle_seq(pat, pi + 1, tgt, ti + blen, env)
      return []
    results = []
    for end_j in (atom_end, *( (tn,) if pi + 1 == pn and atom_end < tn else () )):
      val = tuple(_strip_outer_parens_toks(tgt[ti:end_j]))
      if val and val.count("(") == val.count(")"):
        results.extend(_match_loogle_seq(pat, pi + 1, tgt, end_j, {**env, pt: val}))
        if len(results) >= 8:
          return results[:8]
    return results

  if pt == "(":
    p_end = _balanced_atom_end(pat, pi)
    p_inner = _strip_outer_parens_toks(pat[pi:p_end])
    if tgt[ti] == "(":
      t_end = _balanced_atom_end(tgt, ti)
      results = []
      for ie in _match_loogle_seq(p_inner, 0, _strip_outer_parens_toks(tgt[ti:t_end]), 0, env):
        results.extend(_match_loogle_seq(pat, p_end, tgt, t_end, ie))
        if len(results) >= 8:
          return results[:8]
      return results
    return _match_loogle_seq(p_inner, 0, tgt[ti:], 0, env) if p_end == pn else []

  return _match_loogle_seq(pat, pi + 1, tgt, ti + 1, env) if _loogle_tok_atom_eq(pt, tgt[ti]) else []


def _match_loogle_anywhere(pat_toks: Sequence[str], tgt_toks: Sequence[str], env: _LoogleEnv) -> list[_LoogleEnv]:
  """Matches `pat_toks` against `tgt_toks` or any balanced sub-expression of `tgt_toks`."""
  p_clean = _strip_outer_parens_toks(pat_toks)
  if not p_clean or p_clean == ["_"]:
    return [env]
  if not (t_clean := _strip_outer_parens_toks(tgt_toks)):
    return []
  p0 = p_clean[0]
  if len(p_clean) == 1 and p0 != "_" and not p0.startswith("?"):
    return [env] if any(_loogle_tok_atom_eq(p0, tt) for tt in t_clean) else []
  if out := _match_loogle_seq(p_clean, 0, t_clean, 0, env):
    return out[:8]

  n = len(t_clean)
  for i, tk in enumerate(t_clean):
    if tk == "(":
      inner = _strip_outer_parens_toks(t_clean[i : _balanced_atom_end(t_clean, i)])
      if inner and len(inner) < n:
        out.extend(_match_loogle_seq(p_clean, 0, inner, 0, env))
    elif p0 != "_" and not p0.startswith("?") and _loogle_tok_atom_eq(p0, tk):
      j = i + 1
      arg_ends = [j]
      while j < n and t_clean[j] not in _LOOGLE_APP_DELIMS and len(arg_ends) <= 8:
        j = _balanced_atom_end(t_clean, j)
        arg_ends.append(j)
      for ae in arg_ends:
        out.extend(_match_loogle_seq(p_clean, 0, t_clean[i:ae], 0, env))
        if len(out) >= 8:
          return out[:8]
    if len(out) >= 8:
      return out[:8]
  return out[:8]


def _split_loogle_commas(text: str) -> list[str]:
  """Splits top-level comma filters (preserving parens, quotes, and `∀`/`∃`/`∫`/`∑`/`∏` binders)."""
  items: list[str] = []
  depth, in_quote, in_binder, start = 0, False, False, 0
  for i, ch in enumerate(text):
    if ch == '"':
      in_quote = not in_quote
    elif in_quote:
      continue
    elif ch in "([{⦃⟪":
      depth += 1
    elif ch in ")]}⦄⟫":
      depth = max(0, depth - 1)
    elif depth == 0:
      if ch in "∀∃∫∑∏" or (text.startswith(("forall ", "fun "), i) and (i == 0 or not text[i - 1].isalnum())):
        in_binder = True
      elif ch == ",":
        if in_binder:
          in_binder = False
        else:
          if seg := text[start:i].strip():
            items.append(seg)
          start = i + 1
  if tail := text[start:].strip():
    items.append(tail)
  return items


def parse_loogle_query(pat: str) -> dict[str, object]:
  """Parses a `--sig` query (turnstile, `?var`, `_`, comma/name/negation filters, aliases, or regex)."""
  if not (raw := pat.strip()):
    return {"mode": "empty"}
  tm = _LOOGLE_TURNSTILE_RE.search(raw)
  has_turnstile = tm is not None
  has_metavar = bool(re.search(r"\?[A-Za-z_]", raw))
  if not has_turnstile and not has_metavar and re.search(r"[\\^$]|(?<!\|)\|(?!-)|\.\*|\.\+|\(\?:", raw):
    try:
      return {"mode": "regex", "raw": raw, "regex": re.compile(raw.replace("->", "→"), re.IGNORECASE)}
    except re.error:
      pass

  is_loogle = (
      has_turnstile or has_metavar or raw.startswith(("-", '"'))
      or bool(re.search(r"(?:^|[\s(\[{,‖⟪])_(?:$|[\s)\]},‖⟫])", raw))
      or ("," in raw and not any(ch in raw for ch in "\\^$*+"))
      or any(sym in raw for sym, _ in UNICODE_MATHLIB_SYMBOL_ALIASES)
  )
  hyp_pats: list[tuple[str, list[str], set[str]]] = []
  any_pats: list[tuple[str, list[str], set[str]]] = []
  concl_pat: tuple[str, list[str], set[str]] | None = None
  name_includes: list[str] = []
  neg_pats: list[tuple[str, list[str]]] = []

  def _ingest(item: str, target: str) -> None:
    nonlocal concl_pat
    if not (it := item.strip()) or it == "_":
      return
    if it.startswith("-") and not it.startswith("->") and len(it) >= 2:
      body = it[1:].strip()
      qm = _LOOGLE_QUOTED_RE.match(body)
      neg_pats.append(("name", [qm.group(1).lower()]) if qm else ("type", _tokenize_loogle_expr(body)))
      return
    if qm := _LOOGLE_QUOTED_RE.match(it):
      name_includes.append(qm.group(1).lower())
      return
    if mt := re.match(r"^\?[A-Za-z_][A-Za-z0-9_']*\s*:\s*(.+)$", it):
      it = mt.group(1).strip()
    consts = extract_type_expr_constants(re.sub(r"\?[A-Za-z_][A-Za-z0-9_']*", " _ ", it))
    ptoks = _tokenize_loogle_expr(it)
    if not ptoks or ptoks == ["_"]:
      return
    if target == "concl":
      concl_pat = (it, ptoks, consts)
    else:
      (hyp_pats if target == "hyp" else any_pats).append((it, ptoks, consts))

  if tm is not None:
    for hi in _split_loogle_commas(raw[: tm.start()].strip()):
      _ingest(hi, "hyp")
    if (rhs := raw[tm.end() :].strip()) and rhs != "_" and (rhs_items := _split_loogle_commas(rhs)):
      _ingest(rhs_items[0], "concl")
      for extra in rhs_items[1:]:
        _ingest(extra, "any")
  elif is_loogle:
    for item in _split_loogle_commas(raw):
      _ingest(item, "any")
  elif len(arr := _split_depth0_arrows(raw)) >= 2:
    for hp in arr[:-1]:
      _ingest(hp, "hyp")
    _ingest(arr[-1], "concl")
  else:
    return {
        "mode": "plain_or_loogle", "raw": raw,
        "plain_tokens": [t.lower() for t in raw.replace("->", "→").split() if t],
        "canon_tokens": _tokenize_loogle_expr(raw),
        "consts": extract_type_expr_constants(re.sub(r"\?[A-Za-z_][A-Za-z0-9_']*", " _ ", raw)),
    }
  return {
      "mode": "loogle", "raw": raw, "has_turnstile": has_turnstile, "hyp_pats": hyp_pats,
      "concl_pat": concl_pat, "any_pats": any_pats, "name_includes": name_includes, "neg_pats": neg_pats,
  }


def loogle_score_signature(sig: str, parsed: dict[str, object], *, fqn: str = "") -> float | None:
  """Returns conclusion-first match bonus (`> 0`) if `(fqn, sig)` satisfies `parsed`, else `None`."""
  mode = str(parsed.get("mode", ""))
  if mode == "empty":
    return 1.0
  if mode == "regex":
    rx: re.Pattern[str] = parsed["regex"]  # type: ignore[assignment]
    if rx.search(sig.replace("->", "→")):
      return 100.0
    return 95.0 if rx.search(_canonicalize_type_for_loogle(sig)) else None
  if mode == "plain_or_loogle":
    ptoks: list[str] = parsed["plain_tokens"]  # type: ignore[assignment]
    if ptoks and all(t in sig.replace("->", "→").lower() for t in ptoks):
      concl_l = split_lean_signature(sig)[1].replace("->", "→").lower()
      return 180.0 if concl_l and all(t in concl_l for t in ptoks) else 110.0
    if ctoks := list(parsed["canon_tokens"]):  # type: ignore[arg-type]
      hyps, concl = split_lean_signature(sig)
      c_t, h_ts = _tokenize_loogle_expr(concl), [_tokenize_loogle_expr(h) for h in hyps]
      if c_t and _match_loogle_anywhere(ctoks, c_t, {}):
        return 175.0
      if any(ht and _match_loogle_anywhere(ctoks, ht, {}) for ht in h_ts):
        return 105.0
      all_set = {tk for seq in (c_t, *h_ts) for tk in seq}
      if all(any(_loogle_tok_atom_eq(ct, st) for st in all_set) for ct in ctoks if ct not in ("(", ")", "_")):
        return 95.0
    return None

  fqn_l = fqn.lower()
  if fqn and not all(sub in fqn_l for sub in parsed["name_includes"]):  # type: ignore[union-attr]
    return None
  hyps, concl = split_lean_signature(sig)
  concl_toks = _tokenize_loogle_expr(concl) if concl else []
  hyp_toks = [_tokenize_loogle_expr(h) for h in hyps if h]
  for nkind, ntoks in parsed["neg_pats"]:  # type: ignore[union-attr]
    if nkind == "name":
      if fqn and any(nt in fqn_l for nt in ntoks):
        return None
    elif ntoks and any(seg and _match_loogle_anywhere(ntoks, seg, {}) for seg in (concl_toks, *hyp_toks)):
      return None

  def _thread(
      envs: list[_LoogleEnv], ptoks: Sequence[str], segs: Sequence[tuple[bool, list[str]]]
  ) -> tuple[list[_LoogleEnv], bool]:
    nxt: list[_LoogleEnv] = []
    hit_c = False
    for env in envs:
      for is_c, seg in segs:
        if m_envs := _match_loogle_anywhere(ptoks, seg, env):
          hit_c = hit_c or is_c
          nxt.extend(m_envs)
          if len(nxt) >= 12:
            return (nxt[:12], hit_c)
    return (nxt, hit_c)

  envs: list[_LoogleEnv] = [{}]
  bonus = 100.0
  if (concl_pat := parsed["concl_pat"]) is not None:
    if not concl_toks:
      return None
    _, cptoks, _ = concl_pat  # type: ignore[misc]
    envs, _ = _thread(envs, cptoks, [(True, concl_toks)])
    if not envs:
      return None
    bonus += 120.0 if _match_loogle_seq(_strip_outer_parens_toks(cptoks), 0, _strip_outer_parens_toks(concl_toks), 0, {}) else 85.0
  hyp_pats: list[tuple[str, list[str], set[str]]] = parsed["hyp_pats"]  # type: ignore[assignment]
  hyp_segs = [(False, ht) for ht in hyp_toks]
  for _, hptoks, _ in hyp_pats:
    envs, _ = _thread(envs, hptoks, hyp_segs)
    if not envs:
      return None
    bonus += 45.0
  all_segs = ([((True, concl_toks))] if concl_toks else []) + hyp_segs
  for _, aptoks, _ in parsed["any_pats"]:  # type: ignore[union-attr]
    envs, hit_c = _thread(envs, aptoks, all_segs)
    if not envs:
      return None
    bonus += 75.0 if hit_c else 35.0
  return bonus - min(25.0, 1.5 * max(0, len(hyp_toks) - len(hyp_pats) - 2))


def _sig_matches_pattern(sig: str, pat: str) -> bool:
  return loogle_score_signature(sig, parse_loogle_query(pat)) is not None


def _search_loogle_index_mmap(
    index_path: Path, sig_pat: str, *, repo_root: Path | None = None, layers: set[str],
    kinds: frozenset[str], carriers_mode: bool = False, limit: int = 30,
    precomputed_delta: _DeltaState | None = None, shared_mm: mmap.mmap | None = None,
) -> tuple[list[dict[str, Any]], int]:
  """Offline conclusion-first Loogle-lite search via stratified `#TYPE_TOK` postings."""
  parsed = parse_loogle_query(sig_pat)
  carriers_only = carriers_mode or (kinds <= CARRIER_KINDS)
  delta_files, cached_decls, delta_mods, _, git_exact = (
      (precomputed_delta or _resolve_horizon_delta_state(repo_root, index_path))
      if repo_root is not None and "PaperLib" in layers else ([], [], set(), 0, False)
  )
  exists_cache: dict[str, bool] = {}
  known_fanin: dict[str, int] = {}
  scored: dict[tuple[str, str], _ScoredEntry] = {}

  def _eval_decl(layer: str, kind: str, fqn: str, mod: str, lineno: int, fanin: int, sig: str) -> bool:
    if layer not in layers or kind not in kinds or not sig:
      return False
    if (
        layer == "PaperLib" and not git_exact and repo_root is not None
        and mod not in delta_mods and not _horizon_mod_exists(repo_root, mod, exists_cache)
    ):
      return False
    if (l_bonus := loogle_score_signature(sig, parsed, fqn=fqn)) is None:
      return False
    rk = LAYER_RANK.get(layer, 9)
    total = (
        l_bonus + (45.0 if rk == 0 else (28.0 if rk == 1 else 0.0))
        + _fanin_rank_bonus(fanin, carriers_mode=carriers_mode)
        - (150.0 if LEGACY_PATH_RE.search(mod) else 0.0)
    )
    scored[(mod, fqn)] = _make_scored_entry(layer, kind, fqn, mod, lineno, fanin, sig, total)
    return True

  def _eval_row_bytes(raw_line: bytes, *, record_delta_fanin: bool = False) -> bool:
    parts = raw_line.decode("utf-8", "replace").split("\t", 6)
    if len(parts) < 7:
      return False
    lyr, knd, fqn, mod, ls_s, fi_s, sig = parts
    fi = int(fi_s) if fi_s.isdigit() else 0
    if mod in delta_mods:
      if record_delta_fanin:
        known_fanin.setdefault(mod, fi)
      return False
    return _eval_decl(lyr, knd, fqn, mod, int(ls_s) if ls_s.isdigit() else 1, fi, sig)

  def _run(mm: mmap.mmap) -> None:
    fsize = len(mm)
    _, _, scan_start, carriers_end, tok_start, type_tok_start = _parse_index_offsets(mm)
    scan_end = carriers_end if carriers_only else tok_start
    if scan_start >= scan_end:
      return
    c_cap, cap_each = (carriers_end if carriers_only else 0), 12288

    def _lookup_type(const_l: str, sides: tuple[str, ...]) -> tuple[list[int], bool, int]:
      merged: list[int] = []
      seen: set[int] = set()
      any_tr, tot_av = False, 0
      for sd in sides:
        offs, tr, _, av = _lookup_tok_offsets_ex(
            mm, type_tok_start, fsize, f"{sd}:{const_l}",
            exact_only=True, carriers_end=c_cap, layers=layers, max_offsets=cap_each,
        )
        any_tr, tot_av = any_tr or tr, tot_av + av
        for o in offs:
          if o not in seen:
            seen.add(o)
            merged.append(o)
      return (merged, any_tr, tot_av)

    clauses: list[tuple[bool, int, int, list[int]]] = []
    mode = str(parsed.get("mode", ""))
    if mode == "loogle" and type_tok_start < fsize:
      concl_pat = parsed["concl_pat"]
      const_reqs = [
          *((cc, ("c",)) for cc in (concl_pat[2] if concl_pat is not None else ())),  # type: ignore[index]
          *((hc, ("h",)) for _, _, hcs in parsed["hyp_pats"] for hc in hcs),  # type: ignore[union-attr]
          *((ac, ("c", "h")) for _, _, acs in parsed["any_pats"] for ac in acs),  # type: ignore[union-attr]
      ]
      for c_tok, sides in const_reqs:
        offs, tr, av = _lookup_type(c_tok, sides)
        if not offs and not tr:
          return
        if offs:
          clauses.append((tr, av, len(offs), offs))
      if tok_start < type_tok_start:
        for ni in parsed["name_includes"]:  # type: ignore[union-attr]
          if len(ni_c := re.sub(r"[^a-z0-9_]", "", ni.lower())) >= 2:
            offs, tr, _, av = _lookup_tok_offsets_ex(
                mm, tok_start, type_tok_start, ni_c, carriers_end=c_cap, layers=layers, max_offsets=cap_each,
            )
            if offs:
              clauses.append((tr, av, len(offs), offs))
    elif mode == "plain_or_loogle" and type_tok_start < fsize:
      for ac in parsed.get("consts", ()):  # type: ignore[union-attr]
        offs, tr, av = _lookup_type(str(ac), ("c", "h"))
        if offs:
          clauses.append((tr, av, len(offs), offs))

    if clauses:
      clauses.sort(key=lambda x: (x[0], x[1], x[2]))
      all_trunc, _, _, seed_offs = clauses[0]
      cand = set(seed_offs)
      for tr, _, _, offs in clauses[1:]:
        if not tr:
          cand &= set(offs)
          all_trunc = False
          if not cand:
            break
        elif inter := cand & set(offs):
          cand = inter
      enough = max(limit * 4, 72)
      for off in [o for o in seed_offs if o in cand][: max(limit * 24, 480)]:
        if scan_start <= off < scan_end:
          le = mm.find(b"\n", off, scan_end)
          if _eval_row_bytes(mm[off : scan_end if le < 0 else le], record_delta_fanin=True) and len(scored) >= enough:
            break
      if scored or not all_trunc:
        return

    anchors = [m for m in re.findall(r"[A-Za-z_][A-Za-z0-9_']{2,}", sig_pat) if m.lower() not in _TYPE_STOP_IDENTS]
    rx_a = re.compile(re.escape(max(anchors, key=len)).encode("utf-8"), re.IGNORECASE) if anchors else None
    pos, eval_cnt, max_eval = scan_start, 0, max(limit * 30, 1500)
    hit_cap = limit * (4 if rx_a else 2)
    while pos < scan_end and eval_cnt < max_eval and len(scored) < hit_cap:
      if rx_a is not None:
        if (m := rx_a.search(mm, pos, scan_end)) is None:
          break
        ls = mm.rfind(b"\n", scan_start, m.start())
        ls = scan_start if ls < 0 else ls + 1
        le = mm.find(b"\n", m.end(), scan_end)
      else:
        ls, le = pos, mm.find(b"\n", pos, scan_end)
      le = scan_end if le < 0 else le
      pos = le + 1
      if ls < le and mm[ls : ls + 1] != b"#":
        eval_cnt += 1
        _eval_row_bytes(mm[ls:le])

  _with_mmap(index_path, shared_mm, _run, None)
  for knd, fqn, d_mod, lno, sig in cached_decls:
    _eval_decl("PaperLib", knd, fqn, d_mod, lno, known_fanin.get(d_mod, 0), sig)
  for mod, fpath in delta_files:
    try:
      src = fpath.read_text(encoding="utf-8", errors="replace")
    except OSError:
      continue
    for _, knd, fqn, d_mod, lno, sig in parse_lean_file_text(src, "PaperLib", mod)[1]:
      _eval_decl("PaperLib", knd, fqn, d_mod, lno, known_fanin.get(d_mod, 0), sig)

  ranked = sorted(scored.values(), key=lambda e: (e[0], e[1], e[2], e[3]))[:limit]
  return ([e[4] for e in ranked], len(delta_mods))


# ---------------------------------------------------------------------------
# Scholarly Literature Reference Lookup (`--doi` & `--bib`)
# ---------------------------------------------------------------------------

_LL_EXPOSITION_ROLES = frozenset({"exposition"})
_REF_ROLE_RANK = {"primary": 0, "exposition": 1}
_DOI_BODY_PAT = r"10\.\d{4,9}/(?:[^\s\"'<>\]}(),;]|\([^\s\"'<>\]}()]*\))+"
_REF_DOI_RE = re.compile(rf"(?:https?://(?:dx\.)?doi\.org/|doi\s*[:=]\s*)?({_DOI_BODY_PAT})", re.IGNORECASE)
_REF_OPENALEX_RE = re.compile(r"(?:https?://openalex\.org/)?(W\d{4,15})\b", re.IGNORECASE)
_ARXIV_ID_PAT = r"(\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?"
_REF_ARXIV_RE = re.compile(rf"(?:arxiv\s*[:=/]\s*|https?://arxiv\.org/(?:abs|pdf)/){_ARXIV_ID_PAT}\b", re.IGNORECASE)
_REF_BARE_ARXIV_RE = re.compile(rf"^(?:arxiv:)?{_ARXIV_ID_PAT}$", re.IGNORECASE)
_REF_ISBN_RE = re.compile(r"(?:ISBN(?:-1[03])?\s*[:=]?\s*)?((?:97[89][-\s]?)?(?:\d[-\s]?){9}[\dXx])\b")
_REF_MR_RE = re.compile(r"\bMR\s*0*(\d{4,10})\b")
_REF_ZBL_RE = re.compile(r"\b(?:Zbl|zbMATH)\s*[:.]?\s*(\d{4}\.\d{5}|\d{7,8})\b", re.IGNORECASE)
_REF_YEAR_RE = re.compile(r"\b(1[5-9]\d{2}|20\d{2})\b")
_LATEX_ACCENT_RE = re.compile(r"""\\[`'^"~=.uvHckbdrt]\s*\{?\s*([A-Za-z])\s*\}?""")
_LATEX_SPECIAL_LETTERS: tuple[tuple[str, str], ...] = (
    (r"\ss", "ss"), (r"\ae", "ae"), (r"\AE", "ae"), (r"\oe", "oe"), (r"\OE", "oe"),
    (r"\aa", "a"), (r"\AA", "a"), (r"\o", "o"), (r"\O", "o"), (r"\l", "l"), (r"\L", "l"),
)
_SURNAME_SKIP = frozenset((
    "and van von der den del della des les the for with math thm thms theorem prop proposition "
    "lemma cor corollary chap chapter sec section vol ann amer soc proc trans jour journal invent "
    "acta publ grad stud springer cambridge oxford press univ arxiv doi isbn edition series theory "
    "algebra analysis geometry topology probability combinatorics number spaces groups rings fields "
    "linear introduction source"
).split())
_PROBE_ID_SPECS: tuple[tuple[str, str, int, str], ...] = (
    ("doi", "by_doi", 1000, "doi"), ("openalex_id", "by_oa", 980, "openalex"),
    ("isbn", "by_isbn", 960, "isbn"), ("arxiv_id", "by_arxiv", 940, "arxiv"),
    ("mr", "by_mr", 920, "mr"), ("zbl", "by_zbl", 910, "zbl"),
)


def normalize_doi_id(raw: str) -> str:
  """Canonicalizes a DOI string to lowercase `10.xxxx/...` (preserving balanced parens), else `""`."""
  if not (m := _REF_DOI_RE.search(raw.strip())):
    return ""
  doi = m.group(1)
  while True:
    trimmed = doi.rstrip(".,;:]}>'\"\\")
    if trimmed.endswith(")") and trimmed.count(")") > trimmed.count("("):
      trimmed = trimmed[:-1]
    if trimmed == doi:
      return doi.lower()
    doi = trimmed


def normalize_openalex_id(raw: str) -> str:
  s = raw.strip()
  if re.match(r"^(?:https?://openalex\.org/|openalex:)?W\d{4,15}$", s, re.IGNORECASE):
    return m.group(1).upper() if (m := _REF_OPENALEX_RE.search(s)) else ""
  return ""


def normalize_isbn_id(raw: str) -> str:
  """Canonicalizes ISBN-10 or ISBN-13 to a 13-digit `978`/`979` string, else `""`."""
  cleaned = re.sub(r"^(?:ISBN(?:-1[03])?\s*[:=]?\s*)", "", raw.strip(), flags=re.IGNORECASE)
  digits = re.sub(r"[-\s]", "", cleaned).upper()
  if len(digits) == 13 and digits.isdigit() and digits.startswith(("978", "979")):
    return digits
  if len(digits) == 10 and digits[:9].isdigit() and (digits[9].isdigit() or digits[9] == "X"):
    core = "978" + digits[:9]
    chk = (10 - sum((1 if i % 2 == 0 else 3) * int(d) for i, d in enumerate(core)) % 10) % 10
    return f"{core}{chk}"
  return ""


def normalize_arxiv_ref_id(raw: str) -> str:
  s = raw.strip().rstrip(".,;:)]}>")
  if not (m := _REF_ARXIV_RE.search(s) or _REF_BARE_ARXIV_RE.match(s)):
    return ""
  aid = m.group(1).lower()
  if "/" in aid and "." in (arch := aid.split("/", 1)[0]):
    aid = f"{arch.split('.', 1)[0]}/{aid.split('/', 1)[1]}"
  return aid


def normalize_mr_id(raw: str) -> str:
  return f"MR{m.group(1)}" if (m := _REF_MR_RE.search(raw)) else ""


def normalize_zbl_id(raw: str) -> str:
  s = raw.strip()
  if m := _REF_ZBL_RE.search(s):
    return m.group(1)
  return s if re.match(r"^(?:\d{4}\.\d{5}|\d{7,8})$", s) else ""


def _decode_latex_text(raw: str) -> str:
  s = raw
  for cmd, rep in _LATEX_SPECIAL_LETTERS:
    s = s.replace(cmd, rep)
  s = _LATEX_ACCENT_RE.sub(r"\1", s)
  s = s.replace("{", "").replace("}", "").replace("~", " ").replace("---", "-").replace("--", "-")
  return _fold_ascii_word(" ".join(re.sub(r"\\[A-Za-z]+\b", " ", s).split()))


def _extract_author_surnames(authors: Sequence[str] | str) -> set[str]:
  if isinstance(authors, str):
    norm_s = re.sub(r"\s+and\s+", ";", authors, flags=re.IGNORECASE)
    parts = [p.strip() for p in re.split(r";|(?<=[a-zÀ-ÿ])[–—](?=[A-ZÀ-Ý])", norm_s) if p.strip()]
  else:
    parts = [s for a in authors if (s := str(a).strip())]
  out: set[str] = set()
  for person in parts:
    if "," in person and (not isinstance(authors, str) or person.count(",") == 1):
      out.update(w for w in re.findall(r"[a-z]{3,}", _decode_latex_text(person.split(",", 1)[0])) if w not in _SURNAME_SKIP)
    else:
      dec = _decode_latex_text(person)
      words = [w for w in re.findall(r"[a-z]{3,}", dec) if w not in _SURNAME_SKIP and w not in ("iii",)]
      if words:
        out.add(words[-1])
        if "-" in dec:
          out.update(words)
  return out


def _make_ref_probe(
    key: str, *, doi: str = "", openalex_id: str = "", isbn: str = "", arxiv_id: str = "",
    mr: str = "", zbl: str = "", year: int = 0, surnames: Sequence[str] = (), title: str = "",
    **extra: object,
) -> dict[str, object]:
  return {
      "key": key, "doi": doi, "openalex_id": openalex_id, "isbn": isbn, "arxiv_id": arxiv_id,
      "mr": mr, "zbl": zbl, "year": year, "surnames": list(surnames), "title": title, **extra,
  }


def _extract_ids_from_blob(text: str) -> dict[str, object]:
  om = re.search(r"openalex\.org/(W\d{4,15})\b", text, re.IGNORECASE)
  im = _REF_ISBN_RE.search(text)
  ym = _REF_YEAR_RE.search(text)
  return {
      "doi": normalize_doi_id(text), "openalex_id": om.group(1).upper() if om else "",
      "isbn": normalize_isbn_id(im.group(1)) if im else "", "arxiv_id": normalize_arxiv_ref_id(text),
      "mr": normalize_mr_id(text), "zbl": normalize_zbl_id(text), "year": int(ym.group(1)) if ym else 0,
  }


def _scan_balanced_braces(text: str, pos: int) -> int:
  depth, n = 1, len(text)
  while pos < n and depth > 0:
    depth += (text[pos] == "{") - (text[pos] == "}")
    pos += 1
  return pos


def parse_bib_or_bbl_text(text: str) -> list[dict[str, object]]:
  """Parses `.bib` (BibTeX), `.bbl` (`\\bibitem` / `amsrefs` `\\bib`), or `.tex` citations."""
  clean = "\n".join(re.sub(r"(?<!\\)%.*$", "", ln) for ln in text.splitlines())
  entries: list[dict[str, object]] = []

  for m in re.finditer(r"@([A-Za-z]+)\s*\{\s*([^,\s{}]+)\s*,", clean):
    if m.group(1).lower() in ("string", "preamble", "comment"):
      continue
    ckey = m.group(2).strip()
    end_pos = _scan_balanced_braces(clean, m.end())
    body = clean[m.end() : max(m.end(), end_pos - 1)]
    fields: dict[str, str] = {}
    fi, bn = 0, len(body)
    while fi < bn and (fm := re.search(r"([A-Za-z][A-Za-z0-9_-]*)\s*=\s*", body[fi:])):
      vi = fi + fm.end()
      while vi < bn and body[vi].isspace():
        vi += 1
      if vi >= bn:
        break
      if body[vi] == "{":
        vj = _scan_balanced_braces(body, vi + 1)
        fval, fi = body[vi + 1 : max(vi + 1, vj - 1)], vj
      elif body[vi] == '"':
        vj, bd = vi + 1, 0
        while vj < bn and not (body[vj] == '"' and bd == 0 and body[vj - 1] != "\\"):
          bd = max(0, bd + (body[vj] == "{") - (body[vj] == "}"))
          vj += 1
        fval, fi = body[vi + 1 : vj], vj + 1
      else:
        vj = vi
        while vj < bn and body[vj] not in ",\n\r":
          vj += 1
        fval, fi = body[vi:vj].strip(), vj + 1
      fields[fm.group(1).lower()] = " ".join(fval.split())

    blob = " ".join(fields.values())
    oa = normalize_openalex_id(fields.get("openalex", "") or fields.get("openalex_id", ""))
    if not oa and (om := _REF_OPENALEX_RE.search(f"{fields.get('url', '')} {fields.get('note', '')}")):
      oa = om.group(1).upper()
    eprint = fields.get("eprint", "")
    is_arxiv_ep = eprint and (
        fields.get("archiveprefix", "").lower() == "arxiv"
        or fields.get("eprinttype", "").lower() == "arxiv"
        or bool(_REF_BARE_ARXIV_RE.match(eprint))
    )
    mr_raw = fields.get("mrnumber", "")
    mr = (
        f"MR{mr_raw.split()[0].lstrip('MRmr0')}" if mr_raw and re.match(r"^(?:MR)?\d{4,10}", mr_raw.strip())
        else normalize_mr_id(blob)
    )
    ym = _REF_YEAR_RE.search(fields.get("year", "") or fields.get("date", "") or blob)
    surnames = sorted(_extract_author_surnames(fields.get("author", "") or fields.get("editor", ""))) or [
        kw.lower() for kw in re.findall(r"[A-Za-z]{3,}", ckey) if kw.lower() not in _SURNAME_SKIP
    ]
    entries.append(_make_ref_probe(
        ckey,
        doi=normalize_doi_id(fields.get("doi", "")) or normalize_doi_id(fields.get("url", "")) or normalize_doi_id(blob),
        openalex_id=oa, isbn=normalize_isbn_id(fields.get("isbn", "")),
        arxiv_id=(normalize_arxiv_ref_id(eprint) if is_arxiv_ep else "") or normalize_arxiv_ref_id(blob),
        mr=mr,
        zbl=normalize_zbl_id(fields.get("zbl", "") or fields.get("fjournal_zbl", "") or fields.get("zbmath", "")) or normalize_zbl_id(blob),
        year=int(ym.group(1)) if ym else 0, surnames=surnames,
        title=" ".join(fields.get("title", "").replace("{", "").replace("}", "").split()),
    ))

  if r"\bibitem" in clean:
    splits = list(re.finditer(r"\\bibitem(?:\s*\[[^\]]*\])?\s*\{([^}]+)\}", clean))
    for i, bm in enumerate(splits):
      chunk = clean[bm.end() : splits[i + 1].start() if i + 1 < len(splits) else len(clean)]
      if (end_env := chunk.find(r"\end{thebibliography}")) >= 0:
        chunk = chunk[:end_env]
      flat = " ".join(chunk.split())
      au_head = re.split(r"\\newblock|\\emph|\\textit|\\it\b|\(\s*(?:1[5-9]|20)\d{2}\s*\)", flat, maxsplit=1)[0]
      au_head = re.sub(r"\b[A-Z]\.", " ", au_head).split(".", 1)[0]
      surnames = sorted(w for w in re.findall(r"[a-z]{3,}", _decode_latex_text(au_head)) if w not in _SURNAME_SKIP)[:6]
      entries.append(_make_ref_probe(bm.group(1).strip(), **_extract_ids_from_blob(flat), surnames=surnames, title=flat[:160]))  # type: ignore[arg-type]

  if r"\bib{" in clean and not entries:
    for bm in re.finditer(r"\\bib\s*\{([^}]+)\}\s*\{[^}]+\}\s*\{", clean):
      end_pos = _scan_balanced_braces(clean, bm.end())
      chunk = " ".join(clean[bm.end() : max(bm.end(), end_pos - 1)].split())
      ids = {**_extract_ids_from_blob(chunk), "openalex_id": ""}
      surnames = sorted(_extract_author_surnames([a.split(",", 1)[0] for a in re.findall(r"author\s*=\s*\{([^}]+)\}", chunk)]))
      title = " ".join(re.findall(r"title\s*=\s*\{([^}]+)\}", chunk))[:160]
      entries.append(_make_ref_probe(bm.group(1).strip(), **ids, surnames=surnames, title=title))  # type: ignore[arg-type]

  if not entries:
    seen: set[str] = set()
    for kind, field, rx, norm_fn in (
        ("doi", "doi", _REF_DOI_RE, normalize_doi_id),
        ("arxiv", "arxiv_id", _REF_ARXIV_RE, normalize_arxiv_ref_id),
    ):
      for mm in rx.finditer(clean):
        if (val := norm_fn(mm.group(0))) and (tag := f"{kind}:{val}") not in seen:
          seen.add(tag)
          entries.append(_make_ref_probe(tag, **{field: val}))  # type: ignore[arg-type]
  return entries


def _parse_single_ref_query(raw: str) -> dict[str, object]:
  """Parses a `--doi` argument (DOI/OpenAlex/ISBN/arXiv/MR/Zbl/`mathlib_bib`/author-year/title)."""
  s = raw.strip()
  if bib_m := re.match(r"^mathlib[_-]?bib\s*[:=]\s*(\S+)$", s, re.IGNORECASE):
    return _make_ref_probe(s, mathlib_bib=bib_m.group(1))
  oa = normalize_openalex_id(s)
  doi = "" if oa else normalize_doi_id(s)
  isbn = "" if (oa or doi) else normalize_isbn_id(s)
  arxiv = "" if (oa or doi or isbn) else normalize_arxiv_ref_id(s)
  mr = "" if (oa or doi or isbn or arxiv) else (normalize_mr_id(s) if re.match(r"^MR\s*\d+$", s, re.IGNORECASE) else "")
  zbl = (
      normalize_zbl_id(s)
      if not any((oa, doi, isbn, arxiv, mr))
      and re.match(r"^(?:(?:Zbl|zbMATH)\s*[:.]?\s*)?(?:\d{4}\.\d{5}|\d{7,8})$", s, re.IGNORECASE)
      else ""
  )
  year, surnames, title_words, bibkey = 0, [], [], ""
  if not any((doi, oa, isbn, arxiv, mr, zbl)):
    year = int(ym.group(1)) if (ym := _REF_YEAR_RE.search(s)) else 0
    rem = _decode_latex_text(_REF_YEAR_RE.sub(" ", s))
    surnames = [w for w in re.findall(r"[a-z]{3,}", rem) if w not in _SURNAME_SKIP]
    title_words = list(dict.fromkeys(w for w in re.findall(r"[a-z0-9]{3,}", rem) if w not in _TITLE_QUERY_STOPWORDS))
    bibkey = s if len(s.split()) == 1 else ""
  return _make_ref_probe(
      s, doi=doi, openalex_id=oa, isbn=isbn, arxiv_id=arxiv, mr=mr, zbl=zbl,
      year=year, surnames=surnames, mathlib_bib=bibkey, title_words=title_words,
  )


def _collect_annotation_files(ann_horizon_root: Path) -> list[Path]:
  if not ann_horizon_root.is_dir():
    return []
  out: list[Path] = []
  stack = [str(ann_horizon_root)]
  while stack:
    try:
      with os.scandir(stack.pop()) as it:
        for entry in it:
          if entry.name.startswith("."):
            continue
          if entry.is_dir(follow_symlinks=False):
            stack.append(entry.path)
          elif (
              entry.name != _LL_DEFAULTS_NAME
              and entry.name.endswith(_LL_ANNOTATION_SUFFIXES)
              and entry.is_file(follow_symlinks=False)
          ):
            out.append(Path(entry.path))
    except OSError:
      continue
  return sorted(out)


def _ll_ends(side: object) -> list[dict[str, object]]:
  if isinstance(side, dict):
    return [side]
  return [e for e in side if isinstance(e, dict)] if isinstance(side, list) else []


def _ll_csl_year(citation: dict[str, object], field: str) -> int:
  obj = citation.get(field)
  if isinstance(obj, dict):
    dp = obj.get("date-parts")
    if isinstance(dp, list) and dp and isinstance(dp[0], list) and dp[0]:
      try:
        return int(dp[0][0])
      except (TypeError, ValueError):
        return 0
    obj = obj.get("raw") or obj.get("literal") or ""
  if isinstance(obj, (str, int)) and not isinstance(obj, bool):
    return int(ym.group(1)) if (ym := _REF_YEAR_RE.search(str(obj))) else 0
  return 0


def _ll_csl_names(citation: dict[str, object]) -> tuple[list[str], set[str]]:
  display: list[str] = []
  surnames: set[str] = set()
  for field in ("author", "editor"):
    people = citation.get(field)
    people = [people] if isinstance(people, dict) else (people if isinstance(people, list) else [])
    for person in people:
      if isinstance(person, str):
        family, given = person.strip(), ""
      elif isinstance(person, dict):
        family = str(person.get("family") or person.get("literal") or "").strip()
        given = str(person.get("given") or "").strip()
      else:
        continue
      if family:
        display.append(f"{given} {family}".strip())
        surnames.update(w for w in re.findall(r"[a-z]{3,}", _decode_latex_text(family)) if w not in _SURNAME_SKIP)
    if display:
      break
  return display, surnames


def _ll_companion_module() -> Any:
  _tp_dir = str(Path(__file__).resolve().parent / "third_party")
  if _tp_dir not in sys.path:
    sys.path.insert(0, _tp_dir)
  try:
    from literature_links import companion  # noqa: PLC0415
    return companion
  except Exception:  # noqa: BLE001
    return None


def _ll_folder_defaults(
    folder: Path, ann_root: Path, cache: dict[str, dict[str, object] | None],
) -> dict[str, object] | None:
  key = str(folder)
  if key in cache:
    return cache[key]
  cache[key] = None
  try:
    rel_parts = folder.relative_to(ann_root).parts
  except ValueError:
    return None
  if (companion := _ll_companion_module()) is None:
    return None
  merged: dict[str, object] = {}
  cur = ann_root
  for depth in range(len(rel_parts) + 1):
    cur = cur / rel_parts[depth - 1] if depth else cur
    dpath = cur / _LL_DEFAULTS_NAME
    if not dpath.is_symlink() and dpath.is_file():
      try:
        if isinstance(val := json.loads(dpath.read_text(encoding="utf-8")), dict):
          base = "../" * (len(rel_parts) - depth) + _LL_DEFAULTS_NAME
          merged = companion.merge(merged, companion.rebase(val, base), defaults=True)
      except (OSError, ValueError, RecursionError):
        continue
  if (
      "subject" in merged or "relation" in merged
      or any("location" in end or str(end.get("type") or "lean") != "lean" for end in _ll_ends(merged.get("object")))
  ):
    cache[key] = merged
  return cache[key]


def _ll_subject_reference(s_end: dict[str, object]) -> tuple[str, dict[str, object], set[str]] | None:
  """Extracts `(work_key, fields, surnames)` from one `literature-links` `subject` end."""
  cit = s_end.get("citation") if isinstance(s_end.get("citation"), dict) else {}
  idents = s_end.get("identifiers") if isinstance(s_end.get("identifiers"), dict) else {}
  uri = str(s_end.get("uri") or "").strip()
  uri_l = uri.lower()
  web_uri = uri if uri_l.startswith(("http://", "https://")) else ""
  urn_isbn = uri[9:] if uri_l.startswith("urn:isbn:") else ""
  urn_bib = uri[16:] if uri_l.startswith("urn:mathlib-bib:") else ""

  doi = normalize_doi_id(str(cit.get("DOI") or "")) or normalize_doi_id(str(idents.get("doi") or "")) or normalize_doi_id(web_uri)
  oa = normalize_openalex_id(str(idents.get("openalex") or "")) or normalize_openalex_id(web_uri)
  isbns: list[str] = []
  for raw_i in (cit.get("ISBN"), idents.get("isbn"), urn_isbn):
    if isinstance(raw_i, str) and raw_i.strip():
      for cand in (raw_i, *re.split(r"[;,]\s*|\s+(?=97[89])", raw_i.strip())):
        if (norm_i := normalize_isbn_id(cand)) and norm_i not in isbns:
          isbns.append(norm_i)
  isbn = isbns[0] if isbns else ""
  arxiv = normalize_arxiv_ref_id(str(idents.get("arxiv") or "")) or normalize_arxiv_ref_id(web_uri)
  mr_raw = str(idents.get("mr") or "").strip()
  mr = normalize_mr_id("MR" + mr_raw.lstrip("MRmr")) if mr_raw else ""
  zbl = normalize_zbl_id(str(idents.get("zbmath") or idents.get("zbl") or ""))
  bibkey = str(idents.get("mathlib_bib") or urn_bib or "").strip()
  ref_id = str(cit.get("id") or "").strip()
  title = " ".join(str(cit.get("title") or "").split())
  title_key = " ".join(re.findall(r"[a-z0-9]+", _decode_latex_text(title)))
  work_key = next(
      (
          f"{k}:{v}" for k, v in (
              ("doi", doi), ("openalex", oa), ("isbn", isbn), ("arxiv", arxiv),
              ("mathlib_bib", bibkey.lower()), ("title", title_key), ("id", ref_id),
          ) if v
      ),
      "",
  )
  if not work_key:
    return None
  authors, surnames = _ll_csl_names(cit)
  year, orig_year = _ll_csl_year(cit, "issued"), _ll_csl_year(cit, "original-date")
  venue_raw = cit.get("container-title") or cit.get("publisher") or ""
  if isinstance(venue_raw, list):
    venue_raw = venue_raw[0] if venue_raw else ""
  return work_key, {
      "ref_id": ref_id, "authors": authors, "title": title,
      "year": year or orig_year, "original_year": orig_year if year and orig_year != year else 0,
      "venue": " ".join(str(venue_raw).split()), "doi": doi, "openalex_id": oa, "isbn": isbn,
      "arxiv_id": arxiv, "mr": mr, "zbl": zbl, "mathlib_bib": bibkey, "_isbns": tuple(isbns),
  }, surnames


def _load_annotation_ref_records(repo_root: Path) -> tuple[list[dict[str, object]], int]:
  """Indexes `annotations/PaperLib/**/*.jsonl` (`literature-links`), folded per `(module, work)`."""
  ann_root = repo_root / ANNOTATIONS_ROOT_REL
  horizon_root = repo_root / ANNOTATIONS_HORIZON_REL
  defaults_cache: dict[str, dict[str, object] | None] = {}
  parsed_refs: dict[str, tuple[str, dict[str, object], set[str]] | None] = {}
  agg: dict[tuple[str, str], dict[str, object]] = {}
  files_indexed = 0
  prefix_len = len(str(horizon_root)) + 1
  horizon_name = ANNOTATIONS_HORIZON_REL.rsplit("/", 1)[-1]
  companion: Any = None

  for apath in _collect_annotation_files(horizon_root):
    try:
      text = apath.read_text(encoding="utf-8", errors="replace")
    except OSError:
      continue
    tail = str(apath)[prefix_len:].replace(os.sep, "/")
    rel_p = f"{ANNOTATIONS_HORIZON_REL}/{tail}"
    path_mod = f"{horizon_name}/{tail.rsplit('.', 1)[0]}".replace("/", ".")
    defaults = _ll_folder_defaults(apath.parent, ann_root, defaults_cache)
    rows = (
        list(enumerate(text.replace("\r\n", "\n").replace("\r", "\n").split("\n"), 1))
        if apath.name.endswith(_LL_LINE_SUFFIXES) else [(0, text)]
    )
    contributed = False
    for line_no, row in rows:
      if not row.strip():
        continue
      try:
        ann = json.loads(row)
      except (ValueError, RecursionError):
        continue
      if not isinstance(ann, dict):
        continue
      if defaults is not None:
        companion = companion or _ll_companion_module()
        try:
          ann = companion.merge(defaults, ann)
        except (AttributeError, TypeError, ValueError, RecursionError):
          pass

      mod_decls: dict[str, list[str]] = {}
      object_ends = _ll_ends(ann.get("object"))
      for o_end in object_ends:
        if str(o_end.get("type") or "lean") != "lean":
          continue
        loc = o_end.get("location") if isinstance(o_end.get("location"), dict) else {}
        mod = str(loc.get("module") or "").strip() or path_mod
        dlist = mod_decls.setdefault(mod, [])
        if (decl := str(loc.get("declaration") or "").strip()) and decl not in dlist:
          dlist.append(decl)
      if not mod_decls:
        if object_ends:
          continue
        mod_decls[path_mod] = []
      relation = str(ann.get("relation") or "").strip()

      for s_end in _ll_ends(ann.get("subject")):
        if (ll_role := str(s_end.get("role") or "").strip()) in _LL_PROVENANCE_ROLES:
          continue
        mkey = repr((s_end.get("uri"), s_end.get("citation"), s_end.get("identifiers")))
        if mkey not in parsed_refs:
          parsed_refs[mkey] = _ll_subject_reference(s_end)
        if (pref := parsed_refs[mkey]) is None:
          continue
        work_key, fresh, surnames = pref
        locator = " ".join(str(s_end.get("title") or "").split())
        role = "exposition" if ll_role in _LL_EXPOSITION_ROLES else "primary"

        for mod, decl_list in mod_decls.items():
          if (rec := agg.get((mod, work_key))) is None:
            rec = agg[(mod, work_key)] = {
                "source": "annotations_jsonl", "path": rel_p, "module": mod, "subarea": "",
                "role": role, "roles": [], "locator": "", **fresh,
                "authors": list(fresh["authors"]), "declarations": [], "links": [],  # type: ignore[call-overload]
                "line": line_no, "annotation_count": 0, "_surnames": set(surnames), "_locators": [],
            }
          else:
            for fk, fv in fresh.items():
              if fv and not rec[fk]:
                rec[fk] = fv
            rec["_surnames"] |= surnames  # type: ignore[operator]
            rec["_isbns"] = tuple(dict.fromkeys((*rec["_isbns"], *fresh["_isbns"])))  # type: ignore[misc]
            if role == "primary":
              rec["role"] = "primary"
          rec["annotation_count"] += 1  # type: ignore[operator]
          contributed = True
          if ll_role and ll_role not in rec["roles"]:  # type: ignore[operator]
            rec["roles"].append(ll_role)  # type: ignore[union-attr]
          if locator and locator not in rec["_locators"]:  # type: ignore[operator]
            rec["_locators"].append(locator)  # type: ignore[union-attr]
          for decl in decl_list:
            if decl not in rec["declarations"]:  # type: ignore[operator]
              rec["declarations"].append(decl)  # type: ignore[union-attr]
          link: dict[str, object] = {"role": ll_role or role}
          for lk, lv in (("locator", locator), ("declarations", list(decl_list)), ("relation", relation), ("line", line_no)):
            if lv:
              link[lk] = lv
          rec["links"].append(link)  # type: ignore[union-attr]
    files_indexed += contributed

  records = list(agg.values())
  for rec in records:
    rec["roles"] = sorted(rec["roles"])  # type: ignore[arg-type]
    locs: list[str] = rec.pop("_locators")  # type: ignore[assignment]
    rec["locator"] = locs[0] if len(locs) == 1 else ""
    rec["_hay"] = _decode_latex_text(f"{' '.join(rec['authors'])} {rec['title']} {rec['venue']}")  # type: ignore[arg-type]
  return records, files_indexed


def _load_scholarly_ref_corpus_with_stats(repo_root: Path) -> tuple[list[dict[str, object]], dict[str, int]]:
  records, ann_files = _load_annotation_ref_records(repo_root)
  mega_count = 0
  for mdecl in lean_source.scan_repo_megatheorems(repo_root):
    if not (mdecl.module and mdecl.theorem and mdecl.citation):
      continue
    cit_clean = re.sub(r"\(\s*source/PaperLib/[^)]*\)", "", mdecl.citation).strip()
    folded = _decode_latex_text(cit_clean)
    records.append({
        "source": "megatheorem", "path": mdecl.rel_path, "module": mdecl.module, "subarea": "",
        "role": "primary", "ref_id": "", "authors": [], "title": cit_clean, "citation": mdecl.citation,
        "venue": "", "locator": "", **_extract_ids_from_blob(cit_clean), "mathlib_bib": "",
        "declarations": [mdecl.theorem], "line": mdecl.line,
        "_surnames": {w for w in re.findall(r"[a-z]{3,}", folded) if w not in _SURNAME_SKIP},
        "_hay": folded,
    })
    mega_count += 1
  return records, {"annotation_entries": len(records) - mega_count, "annotation_files": ann_files, "megatheorem_entries": mega_count}


def _build_scholarly_ref_indexes(
    corpus: Sequence[dict[str, object]],
) -> dict[str, dict[Any, list[dict[str, object]]]]:
  idx: dict[str, dict[Any, list[dict[str, object]]]] = {
      name: defaultdict(list)
      for name in ("by_doi", "by_oa", "by_isbn", "by_arxiv", "by_mr", "by_zbl", "by_year", "by_bibkey")
  }
  for r in corpus:
    for field, name, _, _ in _PROBE_ID_SPECS:
      if field != "isbn" and r.get(field):
        idx[name][str(r[field])].append(r)
    for isbn in r.get("_isbns") or ((r["isbn"],) if r.get("isbn") else ()):  # type: ignore[union-attr]
      idx["by_isbn"][str(isbn)].append(r)
    if r.get("mathlib_bib"):
      idx["by_bibkey"][str(r["mathlib_bib"]).lower()].append(r)
    for yr in {r.get("year") or 0, r.get("original_year") or 0}:
      if yr:
        idx["by_year"][int(yr)].append(r)  # type: ignore[arg-type]
  return idx


def _match_ref_probe(
    probe: dict[str, object], corpus: Sequence[dict[str, object]], *,
    indexes: dict[str, dict[Any, list[dict[str, object]]]], limit: int = 30,
) -> list[dict[str, object]]:
  hits: dict[int, tuple[int, str, dict[str, object]]] = {}

  def _add(rec: dict[str, object], score: int, matched_by: str) -> None:
    if (prev := hits.get(rid := id(rec))) is None or score > prev[0]:
      hits[rid] = (score, matched_by, rec)

  p_year = int(probe.get("year") or 0)  # type: ignore[arg-type]
  p_surnames = [s for raw in (probe.get("surnames") or ()) if (s := str(raw))]  # type: ignore[union-attr]
  p_title_toks = {
      w for w in re.findall(r"[a-z]{5,}", _decode_latex_text(str(probe.get("title") or "")))
      if w not in _SURNAME_SKIP and w not in _DOC_STOPWORDS
  }

  for field, idx_name, pts, label in _PROBE_ID_SPECS:
    if val := str(probe.get(field) or ""):
      for r in indexes[idx_name].get(val, ()):
        _add(r, pts, f"{label}:{val}")

  by_bibkey = indexes["by_bibkey"]
  if p_bib := str(probe.get("mathlib_bib") or "").strip().lower():
    for r in by_bibkey.get(p_bib, ()):
      _add(r, 930, f"mathlib_bib:{r['mathlib_bib']}")
  if (p_key := str(probe.get("key") or "").strip().lower()) and p_key != p_bib:
    for r in by_bibkey.get(p_key, ()):
      r_years = {int(r.get(k) or 0) for k in ("year", "original_year")} - {0}  # type: ignore[call-overload]
      r_surn_k: set[str] = r["_surnames"]  # type: ignore[assignment]
      yr_ok = p_year > 0 and p_year in r_years
      au_ok = any(sn in r_surn_k for sn in p_surnames)
      if (yr_ok or au_ok) and not (p_year > 0 and r_years and not yr_ok) and not (p_surnames and r_surn_k and not au_ok):
        _add(r, 925, f"mathlib_bib:{r['mathlib_bib']}")

  pool = indexes["by_year"].get(p_year, ()) if p_year > 0 else corpus
  yr_sfx = f":{p_year}" if p_year else ""
  if not hits and p_surnames:
    for r in pool:
      r_surn: set[str] = r["_surnames"]  # type: ignore[assignment]
      r_hay = str(r["_hay"])
      if not (matched_au := [sn for sn in p_surnames if sn in r_surn]):
        continue
      if p_title_toks:
        t_ov = sum(tw in r_hay for tw in p_title_toks)
        if len(p_surnames) == 1 and t_ov < 1 and r["source"] == "megatheorem":
          continue
        if len(matched_au) < min(2, len(p_surnames)) and t_ov < 2:
          continue
        sc = 700 + 40 * len(matched_au) + 15 * min(4, t_ov)
      else:
        if not all(sn in r_surn or sn in r_hay for sn in p_surnames):
          continue
        sc = (750 if p_year > 0 else 550) + 35 * len(matched_au)
      _add(r, sc + (30 if r["source"] == "annotations_jsonl" else 0), f"author_year:{'+'.join(matched_au)}{yr_sfx}")

  p_words = [s for w in (probe.get("title_words") or ()) if (s := str(w))]  # type: ignore[union-attr]
  if not hits and len(p_words) >= 2:
    for r in pool:
      hay_w = r.get("_hay_words")
      if hay_w is None:
        hay_w = r["_hay_words"] = frozenset(re.findall(r"[a-z0-9]+", str(r["_hay"])))
      if all(w in hay_w for w in p_words):  # type: ignore[operator]
        sc = 500 + 10 * min(5, len(p_words)) + (30 if r["source"] == "annotations_jsonl" else 0)
        _add(r, sc, f"title:{'+'.join(p_words)}{yr_sfx}")

  ranked = sorted(
      hits.values(),
      key=lambda x: (
          -x[0], _REF_ROLE_RANK.get(str(x[2].get("role", "")), 0),
          x[2].get("source") != "annotations_jsonl", str(x[2].get("module", "")), str(x[2].get("ref_id", "")),
      ),
  )[: max(1, limit)]
  return [
      {**{k: v for k, v in r.items() if not k.startswith("_") and v not in ("", [], 0)}, "matched_by": mby, "score": sc}
      for sc, mby, r in ranked
  ]


def search_scholarly_references(
    repo_root: Path, *, queries: Sequence[str] = (), bib_files: Sequence[Path] = (), limit: int = 30,
) -> dict[str, object]:
  """Searches `annotations/PaperLib/**/*.jsonl` and live `PaperLib/` megatheorems."""
  corpus, stats = _load_scholarly_ref_corpus_with_stats(repo_root)
  indexes = _build_scholarly_ref_indexes(corpus)
  probes = [_parse_single_ref_query(q) for q in queries if q.strip()]
  file_errors: list[str] = []
  for bf in bib_files:
    try:
      txt = bf.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
      file_errors.append(f"{bf}: {exc}")
      continue
    for pe in parse_bib_or_bbl_text(txt):
      probes.append({**pe, "bib_file": str(bf)})

  matched: list[dict[str, object]] = []
  unmatched: list[str] = []
  total_hits = 0
  for pr in probes:
    if m_list := _match_ref_probe(pr, corpus, indexes=indexes, limit=limit):
      total_hits += len(m_list)
      entry: dict[str, object] = {"query": pr["key"], "matches": m_list}
      for opt in ("bib_file", "title"):
        if pr.get(opt):
          entry[opt] = pr[opt]
      matched.append(entry)
    else:
      unmatched.append(str(pr["key"]))
  return {
      "corpus_annotation_entries": stats["annotation_entries"],
      "corpus_annotation_files": stats["annotation_files"],
      "corpus_megatheorem_entries": stats["megatheorem_entries"],
      "queries_checked": len(probes), "matched_queries": len(matched),
      "total_matches": total_hits, "results": matched, "unmatched": unmatched,
      **({"errors": file_errors} if file_errors else {}),
  }


def _print_scholarly_references(report: dict[str, object], *, as_json: bool) -> int:
  if as_json:
    _dump_json(report)
    return 1 if report.get("errors") else 0
  for err in report.get("errors", ()):  # type: ignore[union-attr]
    print(f"ERROR: {err}", file=sys.stderr)
  results: list[dict[str, object]] = report.get("results", [])  # type: ignore[assignment]
  print(
      f"=== Scholarly Reference Lookup ({report['matched_queries']}/{report['queries_checked']} matched; "
      f"{report['corpus_annotation_entries']} `{ANNOTATIONS_HORIZON_REL}/**/*.jsonl` refs "
      f"in {report['corpus_annotation_files']} files + {report['corpus_megatheorem_entries']} megatheorems) ==="
  )
  for item in results:
    print(f"  [{item['query']}]")
    for m in item.get("matches", ()):  # type: ignore[union-attr]
      src = str(m.get("source", ""))
      loc = str(m.get("module") or m.get("subarea") or m.get("path", ""))
      decls = list(m.get("declarations") or ())  # type: ignore[arg-type]
      more_d = f", +{len(decls) - 4} more" if len(decls) > 4 else ""
      decl_s = f" -> {', '.join(str(d) for d in decls[:4])}{more_d}" if decls else ""
      tag = "megatheorem" if src == "megatheorem" else str(m.get("role", "ref"))
      ll_roles = [str(x) for x in (m.get("roles") or ())]  # type: ignore[union-attr]
      if src == "annotations_jsonl" and ll_roles and ll_roles != [tag]:
        tag += ": " + "+".join(ll_roles)
      yr_s = f" ({m['year']})" if m.get("year") else ""
      print(f"    [{tag}] {loc}{decl_s}  [{m.get('matched_by', '')}]{yr_s} {str(m.get('title', ''))[:110]}")
  if not results:
    print(
        f"  (no matching `{ANNOTATIONS_HORIZON_REL}/**/*.jsonl` literature-links annotations "
        "or live `PaperLib` megatheorems)"
    )
  return 1 if report.get("errors") else 0


# ---------------------------------------------------------------------------
# Fuzzy Identifier Resolution (`--fuzzy`) & CLI Entrypoint
# ---------------------------------------------------------------------------

def fuzzy_resolve_identifiers(
    repo_root: Path, idents: Sequence[str], *, index_path: Path | None,
    layers: set[str], sig_filter: str = "", limit: int = 10,
) -> dict[str, list[dict[str, object]]]:
  """Suggests closest existing declarations for unknown/renamed Lean identifiers."""
  out: dict[str, list[dict[str, object]]] = {}
  use_idx = index_path is not None and index_path.is_file()
  fetch_cap = max(limit * 8, 80)
  for raw_id in idents:
    if not (q := raw_id.strip()):
      continue
    norm_q = normalize_fqn(q)
    short_q = norm_q.rsplit(".", 1)[-1].lower()
    ns_q = norm_q.rsplit(".", 1)[0].lower() if "." in norm_q else ""
    subtoks = list(dict.fromkeys(
        p.lower() for seg in re.split(r"[._']+", norm_q) if seg
        for p in (re.findall(r"[A-Z]+(?=[A-Z][a-z]|$)|[A-Z]?[a-z]+|\d+", seg) or [seg])
        if len(p) >= 2
    ))
    probes = [norm_q]
    if len(subtoks) >= 2:
      probes.append(" ".join(subtoks[-2:]))
      if ns_q:
        probes.append(f"{ns_q.split('.')[-1]} {subtoks[-1]}")
    probes.extend(st for st in sorted(subtoks, key=len, reverse=True)[:3] if len(st) >= 3 and st not in probes)

    hits = _search_decls(
        repo_root, probes[: 5 if use_idx else 3], index_path=index_path,
        layers=layers, kinds=ALL_KINDS, carriers_mode=False, limit=fetch_cap,
    )
    cands: dict[tuple[str, str], dict[str, object]] = {}
    for h in hits:
      if sig_filter and not _sig_matches_pattern(str(h.get("signature") or ""), sig_filter):
        continue
      if (key := (str(h["name"]), str(h["module"]))) in cands:
        continue
      fqn_l = key[0].lower()
      sh_l = fqn_l.rsplit(".", 1)[-1]
      score = (
          0.50 * difflib.SequenceMatcher(None, short_q, sh_l).ratio()
          + 0.25 * difflib.SequenceMatcher(None, norm_q.lower(), fqn_l).ratio()
          + 0.25 * sum(t in fqn_l for t in subtoks) / max(1, len(subtoks))
          + (0.22 if ns_q and fqn_l.startswith(f"{ns_q}.") else 0.0)
          + (0.45 if sh_l == short_q else 0.0)
      )
      cands[key] = {**h, "fuzzy_score": round(score, 4)}
    out[q] = sorted(
        cands.values(),
        key=lambda r: (-float(r["fuzzy_score"]), -int(r.get("fanin") or 0), str(r["name"])),  # type: ignore[arg-type]
    )[: max(1, limit)]
  return out


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument("queries", nargs="*", help="Search query patterns (tokens AND-matched; args or `A|B` OR-matched).")
  ap.add_argument("-q", dest="query", action="append", nargs="+", default=None, metavar="PATTERN",
                  help="Declaration search pattern(s); combinable with `--topics`/`--carriers`/`--conjectures`.")
  ap.add_argument("--carriers", action="append", nargs="*", default=None, metavar="PATTERN",
                  help="Search canonical carriers (structure/class/inductive/def/abbrev), ranked by layer and fan-in.")
  ap.add_argument("--module", action="extend", nargs="+", default=[], metavar="MODULE_OR_PATH",
                  help="Print compact public-API summary (imports, megatheorems, namespaces, signatures).")
  ap.add_argument("--topics", action="append", nargs="*", default=None, metavar="TOPIC",
                  help="List PaperLib/<Area>/<Subarea>/ or upstream Mathlib/TauCeti/Cslib/CslibFrontier topics.")
  ap.add_argument("--conjectures", action="append", nargs="*", default=None, metavar="PATTERN",
                  help="Search canonical open-conjecture / independent-axiom Prop definitions.")
  ap.add_argument("--suggest-module", action="extend", nargs="+", default=[], metavar="CONCEPT_OR_PATH",
                  help="Suggest top 3 canonical `PaperLib/<Area>/<Subarea>/` homes, sibling leaves, and top 5 carriers.")
  ap.add_argument("--check-l2", action="append", nargs="*", default=None, metavar="HORIZON_PATH",
                  help="Validate `PaperLib/<Area>/<Subarea>/<Module>.lean` paths (advisory exit 0; `--strict-l2` exits 1).")
  ap.add_argument("--check-file", action="append", nargs="*", default=None, metavar="LEAN_FILE",
                  help="Check public declaration FQNs in `.lean` file(s) for cross-layer collisions + advisory L2 placement.")
  ap.add_argument("--strict-l2", action="store_true",
                  help="Exit 1 on non-canonical L2 subarea findings in `--check-l2` / `--check-file`.")
  ap.add_argument("--diff-base", default="", metavar="GIT_REF",
                  help="Optional base git ref for `--check-l2` / `--check-file` new-L2 detection.")
  ap.add_argument("--check-name", action="extend", nargs="+", default=[], metavar="FULL_DECL_NAME",
                  help="Check whether one or more public fully qualified Lean declaration names already exist.")
  ap.add_argument("--revdeps", action="extend", nargs="+", default=[], metavar="MOD_OR_DECL",
                  help="List PaperLib/ and Papers/ modules importing <Module> or referencing <Decl>.")
  ap.add_argument("--build-index", nargs="?", const="__DEFAULT__", default="", metavar="PATH",
                  help=f"Build precomputed TSV declaration index (default: {DEFAULT_INDEX_REL}).")
  ap.add_argument("--doi", action="extend", nargs="+", default=[], metavar="ID_OR_AUTHOR_YEAR",
                  help=f"Search `{ANNOTATIONS_HORIZON_REL}/**/*.jsonl` and PaperLib megatheorems by DOI/OpenAlex/ISBN/arXiv/MR/Zbl/author-year/title.")
  ap.add_argument("--bib", action="extend", nargs="+", default=[], metavar="BIB_OR_BBL_FILE",
                  help=f"Cross-reference `.bib`/`.bbl`/`.tex` entries (or free-text citation) against `{ANNOTATIONS_HORIZON_REL}/` and megatheorems.")
  ap.add_argument("--fuzzy", action="extend", nargs="+", default=[], metavar="MISSING_IDENT",
                  help="Resolve unknown/renamed Lean identifiers with exact `import <Module>`.")
  ap.add_argument("--sig", default="", metavar="TYPE_PAT",
                  help='Filter/search declaration type signatures (e.g. `--sig "Finset -> ENNReal"`).')
  ap.add_argument("--limit", type=int, default=None,
                  help="Max results (default: 30 for search, 160-200 for --module; 0 = unlimited for --module).")
  ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent, help="Repository root directory.")
  ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON output.")
  return ap.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
  if argv is None and hasattr(signal, "SIGPIPE"):
    try:
      signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    except (OSError, ValueError):
      pass
  try:
    return _main_impl(parse_args(argv))
  except BrokenPipeError:
    try:
      devnull = os.open(os.devnull, os.O_WRONLY)
      os.dup2(devnull, sys.stdout.fileno())
      os.close(devnull)
    except OSError:
      pass
    return 0


def _main_impl(args: argparse.Namespace) -> int:
  repo_root = args.repo_root.resolve()
  raw_idx = os.environ.get("FORMAL_PAPERS_DECL_INDEX", "").strip()
  # Keep explicit `$FORMAL_PAPERS_DECL_INDEX` un-resolved so `--build-index` never clobbers a symlink target.
  explicit_index = Path(os.path.abspath(raw_idx)) if raw_idx else None
  index_path = explicit_index or resolve_default_index_path(repo_root)
  layers, layer_set, layers_csv = list(LAYER_ORDER), set(LAYER_ORDER), ",".join(LAYER_ORDER)
  limit = 30 if args.limit is None else max(1, args.limit)

  def _mod_limit(n_specs: int) -> int:
    return max(0, args.limit) if args.limit is not None else (160 if n_specs <= 3 else (60 if n_specs >= 6 else 200))

  if args.build_index:
    out = (
        (explicit_index or Path(os.path.abspath(repo_root / DEFAULT_INDEX_REL)))
        if args.build_index == "__DEFAULT__" else Path(os.path.abspath(args.build_index))
    )
    stats = build_index(repo_root, out, layers=layers)
    if args.json:
      _dump_json({"index": str(out), **stats})
    else:
      print(
          f"Built {out}: {stats['total_decls']} public decls "
          f"({stats['carriers']} carriers, {stats['proofs']} theorems/lemmas; "
          f"{stats['tokens']} #TOK, {stats.get('type_tokens', 0)} #TYPE_TOK) "
          f"across {stats['files']} files and {stats['topics']} PaperLib subareas."
      )
    return 0

  if args.doi or args.bib:
    ref_queries = [*args.doi, *(args.queries if args.doi and not args.bib else ())]
    bib_paths: list[Path] = []
    for bp in (*args.bib, *(args.queries if args.bib and not args.doi else ())):
      if not bp.strip():
        continue
      bib_path = Path(os.path.abspath(bp))
      if os.path.exists(bib_path) or bib_path.suffix.lower() in _BIB_FILE_SUFFIXES:
        bib_paths.append(bib_path)
      else:
        print(f"note: `--bib {bp}` is not a file; looking it up as a free-text reference.", file=sys.stderr)
        ref_queries.append(bp)
    return _print_scholarly_references(
        search_scholarly_references(repo_root, queries=ref_queries, bib_files=bib_paths, limit=limit),
        as_json=args.json,
    )

  active_index = index_path if index_path.is_file() else None
  topics_q, carriers_q, conj_q, decl_q = (
      None if nested is None else [x for sub in nested for x in sub]
      for nested in (args.topics, args.carriers, args.conjectures, args.query)
  )
  pos_q = list(args.queries)

  if args.module and all(x is None for x in (topics_q, carriers_q, conj_q, decl_q)):
    mod_specs = [*args.module, *pos_q]
    return _print_modules(repo_root, mod_specs, max_decls=_mod_limit(len(mod_specs)), as_json=args.json, index_path=active_index)

  if args.suggest_module:
    s_specs = [*args.suggest_module, *pos_q]
    top_c = 5 if args.limit is None else max(0, args.limit)
    s_delta = _resolve_horizon_delta_state(repo_root, active_index, include_worktree=False) if active_index else None

    def _run_suggest(mm: mmap.mmap | None) -> int:
      s_l2 = _load_base_l2_inventory(repo_root, index_path=active_index, shared_delta=s_delta, shared_mm=mm) if mm else None
      return _print_suggest_modules([
          suggest_module(
              repo_root, sp, index_path=active_index, layers=layer_set, top_homes=3,
              top_carriers=top_c, precomputed_delta=s_delta, shared_mm=mm, preloaded_l2=s_l2,
          )
          for sp in s_specs
      ], as_json=args.json)

    res = _with_mmap(active_index, None, _run_suggest, None)
    return res if res is not None else _run_suggest(None)

  if args.check_l2 is not None:
    if not (l2_specs := [*(x for sub in args.check_l2 for x in sub), *pos_q]):
      print("ERROR: `--check-l2` requires at least one path.", file=sys.stderr)
      return 2
    return _print_check_l2(
        check_l2_paths(repo_root, l2_specs, index_path=active_index, diff_base=args.diff_base),
        as_json=args.json, advisory=not args.strict_l2,
    )

  if args.check_file is not None:
    if not (f_specs := [*(x for sub in args.check_file for x in sub), *pos_q]):
      print("ERROR: `--check-file` requires at least one file.", file=sys.stderr)
      return 2
    return _print_check_files(
        check_files_collisions(repo_root, f_specs, index_path=active_index, layers=layer_set, diff_base=args.diff_base),
        layers=layers, as_json=args.json, strict_l2=args.strict_l2,
    )

  if args.revdeps:
    return _print_revdeps(
        find_revdeps(repo_root, [*args.revdeps, *pos_q], index_path=active_index, layers=layer_set),
        limit=60 if args.limit is None else max(0, args.limit), as_json=args.json,
    )

  if args.fuzzy:
    fz_map = fuzzy_resolve_identifiers(
        repo_root, [*args.fuzzy, *pos_q], index_path=active_index, layers=layer_set,
        sig_filter=args.sig, limit=10 if args.limit is None else max(1, args.limit),
    )
    if args.json:
      _dump_json({"fuzzy": fz_map})
      return 0
    for q, ranked in fz_map.items():
      if not ranked:
        print(f"=== Fuzzy `{q}`: 0 candidates in {layers_csv} ===")
        continue
      print(f"=== Fuzzy `{q}` (top {len(ranked)} candidate(s)) ===")
      for h in ranked:
        sig_s = f" {h['signature']}" if h.get("signature") else ""
        print(f"  [{h['layer']}] {h['kind']} {h['name']}{sig_s}  (import {h['module']}, L{h['line']})")
    return 0

  if args.check_name:
    found = check_names(repo_root, [*args.check_name, *pos_q], index_path=active_index, layers=layer_set)
    any_col = any(found.values())
    if args.json:
      _dump_json({"collisions": any_col, "results": found})
      return 1 if any_col else 0
    for fqn, hits in found.items():
      if not hits:
        print(f"OK (unused): `{fqn}` is not declared publicly in {layers_csv}.")
        continue
      print(f"EXISTS ({len(hits)}x): `{fqn}` — DO NOT redeclare; import or rename:")
      for h in hits:
        fi = int(h["fanin"])  # type: ignore[arg-type]
        sig = f" {h['signature']}" if h["signature"] else ""
        print(f"  [{h['layer']}]{f' [fanin={fi}]' if fi > 0 else ''} {h['kind']} {h['name']}{sig}  ({h['module']}:{h['line']})")
    return 1 if any_col else 0

  if pos_q:
    if topics_q == [] and carriers_q is None and conj_q is None and decl_q is None:
      topics_q = pos_q
    elif carriers_q == [] and topics_q is None and conj_q is None and decl_q is None:
      carriers_q = pos_q
    elif conj_q == [] and topics_q is None and decl_q is None and not carriers_q:
      conj_q, carriers_q = pos_q, None
    elif carriers_q == [] and decl_q is None:
      carriers_q = pos_q
    else:
      decl_q = [*(decl_q or ()), *pos_q]
  if carriers_q == []:
    carriers_q, decl_q = (decl_q, None) if (conj_q is None and decl_q is not None and topics_q is None) else (None, decl_q)

  pure_sig = bool(args.sig and not decl_q and not carriers_q and conj_q is None and topics_q is None and not args.module)
  pure_sig_carriers = pure_sig and args.carriers is not None
  if pure_sig:
    decl_q = ["__LOOGLE_SIG_ONLY__"]

  search_tasks: list[tuple[str, bool, bool, list[str]]] = [
      *(("carriers", True, False, carriers_q) for _ in (1,) if carriers_q),
      *(("declarations", False, False, decl_q) for _ in (1,) if decl_q),
      *(("conjectures", False, True, conj_q) for _ in (1,) if conj_q is not None),
  ]
  active_sections = int(topics_q is not None) + len(search_tasks) + int(bool(args.module))
  if active_sections == 0:
    print(
        "search_paper_lib.py: provide a <query>, or pass --carriers / --module / "
        "--topics / --conjectures / --check-file / --check-name / --revdeps / "
        "--build-index (use -h for help).",
        file=sys.stderr,
    )
    return 2

  combined_json: dict[str, object] | None = {} if args.json and active_sections > 1 else None
  bare_upstream_only = bool(topics_q) and all(t.strip().strip("/").lower() in _UPSTREAM_LAYER_MAP for t in topics_q if t.strip())

  def _run_search(
      json_key: str, carriers_mode: bool, conj_mode: bool, q_list: Sequence[str],
      shared_delta: _DeltaState | None, shared_mm: mmap.mmap | None,
  ) -> None:
    loogle_only = bool(args.sig) and list(q_list) == ["__LOOGLE_SIG_ONLY__"]
    eff_carriers = carriers_mode or (loogle_only and pure_sig_carriers)
    kinds = CARRIER_KINDS if (eff_carriers or conj_mode) else ALL_KINDS
    megas: list[dict[str, str]] = []
    zero_hits: list[str] = []
    delta_count = 0
    fetch_limit = max(limit * 8, 160) if args.sig else limit
    if loogle_only and active_index is not None:
      hits, delta_count = _search_loogle_index_mmap(
          active_index, args.sig, repo_root=repo_root, layers=layer_set, kinds=kinds,
          carriers_mode=eff_carriers, limit=limit, precomputed_delta=shared_delta, shared_mm=shared_mm,
      )
    elif loogle_only:
      parsed_lg = parse_loogle_query(args.sig)
      live: list[_ScoredEntry] = []
      for lyr, root_p in layer_roots(repo_root):
        if lyr in layer_set and root_p.is_dir():
          for fstr in _collect_lean_files(root_p, skip_meta=(lyr == "PaperLib")):
            fp = Path(fstr)
            try:
              src_txt = fp.read_text(encoding="utf-8", errors="replace")
            except OSError:
              continue
            for _, knd, fqn_nm, dm, lno, sig_s in parse_lean_file_text(src_txt, lyr, module_name_for_path(lyr, root_p, fp))[1]:
              if knd in kinds and sig_s and (lb := loogle_score_signature(sig_s, parsed_lg, fqn=fqn_nm)) is not None:
                live.append(_make_scored_entry(lyr, knd, fqn_nm, dm, lno, 0, sig_s, lb))
      hits = [x[4] for x in sorted(live, key=lambda x: (x[0], x[1], x[3]))[:limit]]
    elif active_index is not None:
      hits, megas, zero_hits, delta_count = _search_index_mmap(
          active_index, q_list, repo_root=repo_root, layers=layer_set, kinds=kinds,
          carriers_mode=carriers_mode, conjectures_mode=conj_mode, limit=fetch_limit,
          precomputed_delta=shared_delta, shared_mm=shared_mm,
      )
    else:
      mega_gis: set[int] = set()
      if not carriers_mode and not conj_mode:
        megas = search_live_megatheorems(repo_root, q_list, limit=min(10, limit), matched_group_indices=mega_gis)
      hits, zero_hits = _search_live_fallback(
          repo_root, q_list, layers=layer_set, kinds=kinds, carriers_mode=carriers_mode,
          conjectures_mode=conj_mode, limit=fetch_limit, mega_hit_groups=mega_gis,
      )
    if args.sig and not loogle_only:
      parsed_flt = parse_loogle_query(args.sig)
      scored_f = [
          (-(float(h.get("score") or 0.0) + 0.5 * lb), i, h)
          for i, h in enumerate(hits)
          if (lb := loogle_score_signature(str(h.get("signature") or ""), parsed_flt, fqn=str(h.get("name") or ""))) is not None
      ]
      hits = [x[2] for x in sorted(scored_f)[:limit]]

    if args.json:
      payload: dict[str, object] = {
          "indexed": active_index is not None, "count": len(hits), "results": hits, "zero_hits": zero_hits,
      }
      if active_index is not None and delta_count:
        payload["delta_files"] = delta_count
      if megas:
        payload["megatheorems"] = megas
      if combined_json is not None:
        combined_json[json_key] = payload
      else:
        _dump_json(payload)
      return

    mode_lbl = (
        "Open Conjectures & Set-Theoretic Axioms" if conj_mode
        else ("Canonical Carriers" if eff_carriers else "Public Declarations")
    )
    src_lbl = (f"index+{delta_count} delta" if delta_count else "index") if active_index is not None else "live-scan"
    print(f"=== {mode_lbl} ({len(hits)} shown, {src_lbl}) ===")
    for h in hits:
      fi = int(h["fanin"])
      sig = f" {h['signature']}" if h["signature"] else ""
      leg = " [LEGACY-PATH]" if LEGACY_PATH_RE.search(str(h["module"])) else ""
      print(f"  [{h['layer']}]{f' [fanin={fi}]' if fi > 0 else ''} {h['kind']} {h['name']}{sig}  (import {h['module']}:{h['line']}){leg}")
    if not hits:
      print("  (no matches; try shorter stems, synonyms, or `--topics <Area>`)")
    if megas:
      print(f"=== Megatheorems ({len(megas)} shown) ===")
      for mg in megas:
        cit_s = f" — {mg['citation']}" if mg['citation'] else ""
        print(f"  [megatheorem] {mg['theorem']} (import {mg['module']}){cit_s}")
    if zero_hits:
      print(f"0 hits: [{', '.join(zero_hits)}]")

  def _execute(shared_delta: _DeltaState | None, shared_mm: mmap.mmap | None) -> int:
    rc_out = 0
    if topics_q is not None:
      rows = (
          [] if bare_upstream_only and active_index is not None
          else load_topics(repo_root, index_path=active_index, precomputed_delta=shared_delta, shared_mm=shared_mm)
      )
      _print_topics(
          repo_root, rows, topics_q, limit=limit, as_json=args.json,
          index_path=active_index, shared_mm=shared_mm, json_collector=combined_json,
      )
    for jkey, c_mode, conj_mode, q_list in search_tasks:
      _run_search(jkey, c_mode, conj_mode, q_list, shared_delta, shared_mm)
    if args.module:
      eff_ml = _mod_limit(len(args.module))
      if combined_json is not None:
        m_cache: dict[str, object] = {}
        msums = [
            summarize_module_api(
                repo_root, sp, max_decls=eff_ml, include_megatheorems=True,
                mega_cache=m_cache, index_path=active_index, shared_mm=shared_mm,
            )
            for sp in args.module
        ]
        combined_json["modules"] = msums
        rc_out = 1 if any("error" in s for s in msums) else 0
      else:
        rc_out = _print_modules(repo_root, args.module, max_decls=eff_ml, as_json=False, index_path=active_index, shared_mm=shared_mm)
    if combined_json is not None:
      _dump_json(combined_json)
    return rc_out

  need_delta = active_index is not None and ((topics_q is not None and not bare_upstream_only) or bool(search_tasks))
  shared_delta = _resolve_horizon_delta_state(repo_root, active_index) if need_delta and active_index is not None else None
  if active_index is not None and (topics_q is not None or search_tasks):
    res = _with_mmap(active_index, None, lambda mm: _execute(shared_delta, mm), None)
    if res is not None:
      return res
  return _execute(shared_delta, None)


if __name__ == "__main__":
  raise SystemExit(main())
