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

"""Static library source policy: reject option overrides, metaprogramming,
control/bidi/HFS+-ignorable characters, and leftover interactive `#` commands.

Skips `PaperLib/Meta/**` (trusted audit/linter infrastructure) unless passed
directly as a file. Allows `local macro`.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

DEFAULT_MAX_AUTO_FILES = 200

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
  sys.path.insert(0, str(SCRIPT_DIR))

from lean_source import has_balanced_comments_and_strings, strip_comments_and_strings

ID_FIRST = (
    r"A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff\u0100-\u017f"
)
ID_REST = ID_FIRST + r"'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c0-9"
ID_FIRST_PATTERN = re.compile(f"[{ID_FIRST}]")
ID_REST_PATTERN = re.compile(f"[{ID_REST}]")
AFTER_WORD = f"(?![{ID_REST}])"

FORBIDDEN_TOKENS = (
    "set_option", "guard_min_heartbeats", "count_heartbeats", "meta", "unsafe",
    "elab", "elab_rules", "initialize", "builtin_initialize", "run_cmd",
    "run_elab", "run_tac", "run_meta", "by_elab", "deprecated_module",
)
SYMBOL_COMMANDS = ("#eval", "#count_heartbeats")
SYMBOL_PATTERN = re.compile("(?:" + "|".join(map(re.escape, SYMBOL_COMMANDS)) + ")!?")
REGISTRATION_ATTRIBUTES = (
    "command_elab", "term_elab", "doElem_elab", "tactic", "grind_tactic",
    "try_tactic", "macro", "app_unexpander", "delab", "inductive_elab", "init",
    "implemented_by", "extern", "csimp",
)
REGISTRATION_TOKEN_PATTERN = re.compile(
    r"(?:builtin_)?(?:" + "|".join(REGISTRATION_ATTRIBUTES) + ")" + AFTER_WORD
)
TOKEN_PATTERN = re.compile(
    r"(?:(?:(?P<local>local)\s+)?(?P<macro>macro(?:_rules)?)|"
    + "|".join(re.escape(t) + ("!?" if t == "count_heartbeats" else "") for t in FORBIDDEN_TOKENS)
    + ")" + AFTER_WORD
)
ATTRIBUTE_OPENER_PATTERN = re.compile(r"@\s*\[|(?P<command>attribute)\s*\[")
CANDIDATE_WORDS = frozenset((
    *FORBIDDEN_TOKENS, "count_heartbeats!", "macro", "macro_rules",
    *REGISTRATION_ATTRIBUTES, *(f"builtin_{n}" for n in REGISTRATION_ATTRIBUTES),
))
CANDIDATE_FRAGMENTS = tuple(
    w for w in sorted(CANDIDATE_WORDS) if not any(o != w and o in w for o in CANDIDATE_WORDS)
)

_CONTROL_CHAR_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f]")
# Bidi overrides/isolates/marks (Trojan Source) + HFS+-ignorable zero-width/BOM code points.
_BIDI_OR_IGNORABLE_RE = re.compile(r"[\u061c\u200b-\u200f\u202a-\u202e\u2060-\u2064\u2066-\u206f\ufeff]")
_LEFTOVER_HASH_COMMANDS = (
    "#print", "#check_tactic", "#check_failure", "#check_simp", "#check",
    "#reduce", "#whnf", "#synth", "#redundant_imports", "#minimize_imports",
    "#lint", "#guard_msgs", "#guard", "#time", "#where", "#find_home", "#find", "#exit",
)
_LEFTOVER_HASH_CMD_RE = re.compile(
    rf"(?<![#{ID_REST}])(?:{'|'.join(map(re.escape, _LEFTOVER_HASH_COMMANDS))})[!?]?{AFTER_WORD}"
)
_SOUNDNESS_KEYWORDS = (
    "opaque", "native_decide", "bv_decide", "+native", "partial",
    "implemented_by", "extern", "csimp",
    "skipKernelTC", "ofReduceBool", "trustCompiler", "maxHeartbeats",
)
_SOUNDNESS_BYPASS_RE = re.compile(
    r"\b(?:opaque|native_decide|bv_decide|skipKernelTC|ofReduceBool|trustCompiler)\b"
    r"|\bdecide\b(?:\s+(?:[+-][A-Za-z_]\w*|\([^)\n]*\)))*\s+\+native\b"
    r"|(?<![A-Za-z0-9_'.])partial(?=\s+(?:(?:noncomputable|private|protected|public|unsafe|local|scoped|@\[[^\]]*\])\s+)*(?:def|instance|abbrev)\b)"
    r"|\b(?:maxHeartbeats|synthInstance\.maxHeartbeats)\s+0\b"
)
_IMPORT_ALL_RE = re.compile(
    r"^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+all\b",
    re.MULTILINE,
)
_PUBLIC_IMPORT_ALL_RE = re.compile(
    r"^\s*public\s+(?:meta\s+)?import\s+all\b",
    re.MULTILINE,
)
_LOGICAL_SHADOW_NOTATION_RE = re.compile(
    r'\b(?:notation|infixl|infixr|infix|prefix|postfix)\b[^\n]*"\s*'
    r'(?:True|False|Eq|Ne|Not|And|Or|Iff|Exists|Prop|Type|Sort|=|≠|¬|∧|∨|↔|∀|∃)\s*"'
)
_MODULE_HEADER_RE = re.compile(r"^\s*module\b")
_DIRECT_COMPILER_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(?:Lean|Lake|Mathlib\.Lean)(?:\.|\s|$)",
    re.MULTILINE,
)
_PAPERS_MEGATHEOREM_RE = re.compile(
    r"(?:^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+)?megatheorem\b)"
    r"|(?:@\s*\[\s*[^\]]*\bmegatheorem(?:_corollary)?\b)",
    re.MULTILINE,
)
_PAPERS_NS_RE = re.compile(
    r"^\s*namespace\s+(?:_root_\.)?(?:«Papers»|Papers)(?:\.|\s|$)",
    re.MULTILINE,
)
_DECL_KEYWORD_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\b",
    re.MULTILINE,
)


def has_candidate(source: str) -> bool:
  if any(tok in source for tok in SYMBOL_COMMANDS):
    return True
  for tok in CANDIDATE_FRAGMENTS:
    pos = source.find(tok)
    while pos != -1:
      start, end = pos, pos + len(tok)
      while start and source[start - 1] != "'" and ID_REST_PATTERN.fullmatch(source[start - 1]):
        start -= 1
      while end < len(source) and ID_REST_PATTERN.fullmatch(source[end]):
        end += 1
      if source[start:end] in CANDIDATE_WORDS or ID_FIRST_PATTERN.fullmatch(source[start]) is None:
        return True
      pos = source.find(tok, end)
  return False


def inside_identifier(source: str, position: int) -> bool:
  start = position
  while start and ID_REST_PATTERN.fullmatch(source[start - 1]):
    start -= 1
  while (
      start < position
      and ID_FIRST_PATTERN.fullmatch(source[start]) is None
      and source[start] not in "0123456789"
  ):
    start += 1
  return start < position and ID_FIRST_PATTERN.fullmatch(source[start]) is not None


def _find_matching_bracket(source: str, start: int) -> int:
  """Finds the matching `]` for an already-opened `[` starting at `start`."""
  depth = 1
  i = start
  n = len(source)
  while i < n and depth > 0:
    ch = source[i]
    if ch == "[":
      depth += 1
    elif ch == "]":
      depth -= 1
      if depth == 0:
        return i
    i += 1
  return n


def forbidden_tokens(
    source: str,
    *,
    check_headers: bool = False,
    in_papers: bool = False,
    forbid_import_all: bool = True,
) -> dict[int, set[str]]:
  positions: list[tuple[int, str]] = []
  blank: str | None = None
  code: str | None = None

  def _blank() -> str:
    nonlocal blank
    if blank is None:
      blank = strip_comments_and_strings(source)
    return blank

  def _code() -> str:
    nonlocal code
    if code is None:
      code = strip_comments_and_strings(source, mask_strings=False)
    return code

  if has_candidate(source):
    c = _code()
    for m in TOKEN_PATTERN.finditer(c):
      if m.group("local") is not None:
        b = _blank()
        ls = m.start("local")
        before = ls
        while before and b[before - 1] in " \t\r":
          before -= 1
        line_start = source.rfind("\n", 0, ls) + 1
        if (
            b[ls : m.end("local")] == "local"
            and (
                not ls
                or source[ls - 1].isspace()
                or source[ls - 1] == "]"
                or source[max(0, ls - 2) : ls] == "-/"
            )
            and "--" not in source[line_start:ls]
            and (not before or b[before - 1] not in ".`")
        ):
          continue
      grp = "macro" if m.group("macro") is not None else 0
      if inside_identifier(c, m.start(grp)):
        continue
      if grp == 0 and m.group().startswith("count_heartbeats") and m.start() and c[m.start() - 1] == "#":
        continue
      positions.append((m.start(grp), m.group(grp)))
    positions.extend((m.start(), m.group()) for m in SYMBOL_PATTERN.finditer(c))
    b = _blank()
    for opener in ATTRIBUTE_OPENER_PATTERN.finditer(b):
      if opener.group("command") and inside_identifier(b, opener.start()):
        continue
      end = _find_matching_bracket(b, opener.end())
      for m in REGISTRATION_TOKEN_PATTERN.finditer(b, opener.end(), end):
        if not inside_identifier(b, m.start()):
          positions.append((m.start(), m.group()))

  if not has_balanced_comments_and_strings(source):
    positions.append((0, "unbalanced_comment_or_string"))
  positions.extend((m.start(), f"control_char_U+{ord(m.group(0)):04X}") for m in _CONTROL_CHAR_RE.finditer(source))
  if not source.isascii():
    positions.extend(
        (m.start(), f"bidi_or_ignorable_unicode_U+{ord(m.group(0)):04X}")
        for m in _BIDI_OR_IGNORABLE_RE.finditer(source)
    )
  if "#" in source and any(cmd in source for cmd in _LEFTOVER_HASH_COMMANDS):
    positions.extend((m.start(), m.group(0)) for m in _LEFTOVER_HASH_CMD_RE.finditer(_blank()))
  if any(k in source for k in _SOUNDNESS_KEYWORDS):
    positions.extend((m.start(), m.group(0)) for m in _SOUNDNESS_BYPASS_RE.finditer(_blank()))
  if "import" in source and "all" in source:
    imp_re = _IMPORT_ALL_RE if (forbid_import_all or in_papers) else _PUBLIC_IMPORT_ALL_RE
    positions.extend((m.start(), "import_all") for m in imp_re.finditer(_blank()))
  if any(k in source for k in ("notation", "infix", "prefix", "postfix")):
    positions.extend(
        (m.start(), f"{m.group(0).split()[0]}_logical_shadow")
        for m in _LOGICAL_SHADOW_NOTATION_RE.finditer(_code())
    )
  if check_headers:
    b = _blank()
    if not _MODULE_HEADER_RE.match(b):
      positions.append((0, "missing_module_header"))
    positions.extend((m.start(), "direct_compiler_import") for m in _DIRECT_COMPILER_IMPORT_RE.finditer(b))
  if in_papers and "megatheorem" in source:
    positions.extend((m.start(), "megatheorem_in_papers") for m in _PAPERS_MEGATHEOREM_RE.finditer(_blank()))
  if in_papers and check_headers:
    b = _blank()
    if _DECL_KEYWORD_RE.search(b) and not _PAPERS_NS_RE.search(b):
      positions.append((0, "missing_papers_namespace"))

  problems: dict[int, set[str]] = {}
  for pos, tok in sorted(positions):
    problems.setdefault(source.count("\n", 0, pos) + 1, set()).add(tok)
  return problems


def _is_meta_infra(path: Path | str) -> bool:
  s = path if isinstance(path, str) else path.as_posix()
  return (
      s == "PaperLib/Meta.lean"
      or s.endswith("/PaperLib/Meta.lean")
      or s.startswith("PaperLib/Meta/")
      or "/PaperLib/Meta/" in s
  )


def _git_run(repo_root: Path, args: list[str], *, binary: bool = False) -> subprocess.CompletedProcess:
  return subprocess.run(
      ["git", "--no-optional-locks", "-c", "core.quotepath=false", "-C", str(repo_root), *args],
      capture_output=True, text=not binary, check=False,
  )


def _resolve_default_diff_base(repo_root: Path, explicit: str = "") -> str:
  """Resolve diff base via `git merge-base <cand> HEAD` in <= 2 git calls."""
  def _merge_base(rev: str) -> str:
    mb = _git_run(repo_root, ["merge-base", rev, "HEAD"])
    return mb.stdout.strip() if mb.returncode == 0 else ""

  if exp := explicit.strip():
    rv = _git_run(repo_root, ["rev-parse", "--verify", "--quiet", f"{exp}^{{commit}}"])
    sha = rv.stdout.strip() if rv.returncode == 0 else ""
    if not sha:
      raise ValueError(f"invalid --diff-base revision: {exp!r}")
    return _merge_base(sha) or sha
  if mb_origin := _merge_base("origin/main"):
    return mb_origin
  rv = _git_run(repo_root, ["rev-parse", "--verify", "--quiet", "HEAD^{commit}"])
  return rv.stdout.strip() if rv.returncode == 0 else ""


def discover_changed_lean_paths(
    repo_root: Path, *, diff_base: str = "", stop_after: int = 0
) -> list[Path] | None:
  """Return git-changed/untracked `.lean` files under `PaperLib/` & `Papers/`, or `None` outside git."""
  if not any((d / ".git").exists() for d in (repo_root, *repo_root.parents)):
    return None
  try:
    base = _resolve_default_diff_base(repo_root, diff_base)
  except OSError:
    return None

  rels: set[str] = set()
  if base:
    res = _git_run(
        repo_root,
        ["diff", "--name-only", "--diff-filter=ACMR", "-z", base, "--", "PaperLib", "Papers"],
        binary=True,
    )
    if res.returncode == 0 and res.stdout:
      rels.update(
          rel for raw in res.stdout.split(b"\x00")
          if raw and (rel := raw.decode("utf-8", "surrogateescape")).endswith(".lean") and not _is_meta_infra(rel)
      )
    if 0 < stop_after < len(rels):
      return [repo_root / r for r in sorted(rels)]

  st = _git_run(
      repo_root, ["status", "--porcelain=v1", "-z", "-uall", "--", "PaperLib", "Papers"], binary=True
  )
  if st.returncode == 0 and st.stdout:
    entries, idx = st.stdout.split(b"\x00"), 0
    while idx < len(entries):
      ent, idx = entries[idx], idx + 1
      if len(ent) < 4:
        continue
      xy, rel = ent[:2], ent[3:].decode("utf-8", "surrogateescape")
      if b"R" in xy or b"C" in xy:
        idx += 1  # skip old-path token in `-z` rename/copy record
      if not rel.endswith(".lean") or _is_meta_infra(rel):
        continue
      if xy[1:2] == b"D" or xy == b"D ":
        rels.discard(rel)
      else:
        rels.add(rel)

  ordered = sorted(rels)
  if len(ordered) <= 1024 and (stop_after <= 0 or len(ordered) <= stop_after):
    return [p for r in ordered if (p := repo_root / r).is_file()]
  return [repo_root / r for r in ordered]


def _collect_non_git_auto_paths(repo_root: Path) -> list[Path]:
  out: list[Path] = []
  for sub in ("PaperLib", "Papers"):
    root = repo_root / sub
    if not root.is_dir():
      continue
    for path in sorted(root.rglob("*.lean")):
      if not _is_meta_infra(path):
        out.append(path)
        if len(out) > DEFAULT_MAX_AUTO_FILES:
          return out
  return out


def main(argv: list[str] | None = None) -> int:
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("paths", nargs="*", type=Path, help="Paths to scan (default: git-changed `.lean` files under `PaperLib/` & `Papers/`).")
  parser.add_argument("--all", action="store_true", help="Scan every `.lean` file under `PaperLib/` and `Papers/` (CI mode).")
  parser.add_argument("--diff-base", nargs="?", const="", default=None, metavar="REV", help="Scan `.lean` files changed since `git merge-base REV HEAD` (default: `origin/main`).")
  parser.add_argument("--repo-root", type=Path, default=SCRIPT_DIR.parent, help="Repository root for 0-arg / `--all` / `--diff-base` discovery.")
  args = parser.parse_args(argv)

  repo_root = args.repo_root.resolve()
  if args.paths:
    roots = list(args.paths)
  elif args.all:
    roots = [p for p in (repo_root / "PaperLib", repo_root / "Papers") if p.exists()]
  else:
    try:
      changed = discover_changed_lean_paths(
          repo_root, diff_base=(args.diff_base or ""), stop_after=DEFAULT_MAX_AUTO_FILES
      )
    except ValueError as exc:
      print(f"check_source_options.py: error: {exc}", file=sys.stderr)
      return 2
    roots = _collect_non_git_auto_paths(repo_root) if changed is None else changed
    if len(roots) > DEFAULT_MAX_AUTO_FILES:
      prefix = f">={len(roots)}" if changed is None else str(len(roots))
      note = " (not a git worktree)" if changed is None else ""
      print(
          f"Refusing unscoped scan of {prefix} > {DEFAULT_MAX_AUTO_FILES} files{note}; "
          "pass explicit <file.lean>... paths, --diff-base <rev>, or --all.",
          file=sys.stderr,
      )
      return 2

  failed = False
  for root in roots:
    if not root.exists():
      parser.error(f"source path does not exist: {root}")
    is_dir = root.is_dir()
    for path in (sorted(root.rglob("*.lean")) if is_dir else [root]):
      if (is_dir and _is_meta_infra(path)) or not path.is_file():
        continue
      probs = forbidden_tokens(
          path.read_text(encoding="utf-8"),
          check_headers=True,
          in_papers=("Papers" in path.resolve().parts),
          forbid_import_all=not args.all,
      )
      for line, tokens in probs.items():
        print(
            f"{path}:{line}: forbidden library source token(s): {', '.join(sorted(tokens))}; "
            "move tooling to PaperLib/Meta/ or scripts/ (only local macros are allowed)."
        )
        failed = True
  return int(failed)


if __name__ == "__main__":
  raise SystemExit(main())
