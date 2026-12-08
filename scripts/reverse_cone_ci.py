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

"""Reverse-cone dependency resolver & scoped verification for PaperLib."""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import os
from pathlib import Path
import re
import subprocess
import sys

HEADER_KW_RE = re.compile(r"(?:prelude|module)\b")
IMPORT_HDR_RE = re.compile(r"(?:(?:public|private)\s+)?(?:meta\s+)?import(?:\s+all)?\s+")
HEADER_MOD_RE = re.compile(
    r"(?:«[^»\r\n]+»|[^\W\d][\w']*)(?:\.(?:«[^»\r\n]+»|[^\W\d][\w']*))*"
)
SEGMENT_RE = re.compile(r"«([^»\r\n]+)»|([^\W\d][\w']*)")
IDENT_SEG_RE = re.compile(r"^[^\W\d][\w']*$")
BUILD_CONFIG_FILES = frozenset({"lakefile.toml", "lake-manifest.json", "lean-toolchain"})


def module_name_from_rel(rel_path: str) -> str:
  """Converts a repo-relative `.lean` path into a Lake module target."""
  return ".".join(
      seg if IDENT_SEG_RE.match(seg) else f"«{seg}»"
      for seg in rel_path.removesuffix(".lean").split("/")
  )


def module_segments(mod_name: str) -> list[str]:
  return [m.group(1) or m.group(2) for m in SEGMENT_RE.finditer(mod_name)]


def rel_from_module_name(mod_name: str) -> str:
  return "/".join(module_segments(mod_name)) + ".lean"


def is_standalone_paper(repo_root: Path) -> bool:
  """Returns True when `repo_root` is a standalone `Papers/<id>` work package."""
  if (repo_root / "scripts/pre_commit.py").is_file() or (repo_root / "PaperLib.lean").is_file():
    return False
  if (repo_root / "formalization.yaml").is_file():
    return True
  return (repo_root / "Papers").is_dir() and not (repo_root / "PaperLib").is_dir()


def is_project_lean(rel: str, *, standalone: bool = False) -> bool:
  """Returns True when repo-relative `rel` is a project `.lean` source file."""
  if not rel.endswith(".lean"):
    return False
  if standalone:
    return not rel.startswith(".")
  return rel == "PaperLib.lean" or rel.startswith("PaperLib/")


def collect_project_lean_files(repo_root: Path) -> list[str]:
  if is_standalone_paper(repo_root):
    out: list[str] = []
    for child in sorted(repo_root.iterdir()):
      if child.name.startswith("."):
        continue
      if child.is_file() and child.suffix == ".lean":
        out.append(child.name)
      elif child.is_dir():
        out.extend(p.relative_to(repo_root).as_posix() for p in sorted(child.rglob("*.lean")))
    return sorted(set(out))
  out = ["PaperLib.lean"] if (repo_root / "PaperLib.lean").is_file() else []
  if (base := repo_root / "PaperLib").is_dir():
    out.extend(p.relative_to(repo_root).as_posix() for p in sorted(base.rglob("*.lean")))
  return sorted(set(out))


def _scan_header_imports(text: str) -> tuple[list[str], bool]:
  """Returns `(imports, hit_body)` scanning only the Lean 4 module header."""
  i, n, imports = 0, len(text), []
  while i < n:
    while i < n and text[i].isspace():
      i += 1
    if i >= n:
      break
    if text.startswith("--", i):
      nl = text.find("\n", i + 2)
      i = n if nl < 0 else nl + 1
    elif text.startswith("/-", i):
      depth, i = 1, i + 2
      while i < n and depth:
        nxt_open, nxt_close = text.find("/-", i), text.find("-/", i)
        if nxt_close < 0:
          return imports, False
        depth, i = (depth + 1, nxt_open + 2) if 0 <= nxt_open < nxt_close else (depth - 1, nxt_close + 2)
    elif m_kw := HEADER_KW_RE.match(text, i):
      i = m_kw.end()
    elif m_imp := IMPORT_HDR_RE.match(text, i):
      i = m_imp.end()
      nl = text.find("\n", i)
      end = n if nl < 0 else nl
      raw_line = seg = text[i:end]
      for tok in ("--", "/-"):
        if (pos := seg.find(tok)) >= 0:
          seg = seg[:pos]
      imports.extend(m.group(0) for m in HEADER_MOD_RE.finditer(seg))
      blk, line_c = raw_line.find("/-"), raw_line.find("--")
      i = i + blk if blk >= 0 and (line_c < 0 or blk < line_c) else end + 1
    else:
      return imports, (n - i) > 32
  return imports, False


def extract_header_imports(text: str) -> list[str]:
  """Scans only the Lean 4 module header (skipping comments) for imported modules."""
  return _scan_header_imports(text)[0]


def _read_file_header_imports(path: Path, *, prefix_bytes: int = 8192) -> list[str]:
  try:
    with path.open("rb") as fh:
      head = fh.read(prefix_bytes)
      if len(head) < prefix_bytes:
        return extract_header_imports(head.decode("utf-8", errors="replace"))
      imports, hit_body = _scan_header_imports(head.decode("utf-8", errors="replace"))
      if hit_body:
        return imports
      raw = head + fh.read()
  except OSError:
    return []
  return extract_header_imports(raw.decode("utf-8", errors="replace"))


def _sparse_skipped_lean(repo_root: Path, *, standalone: bool = False) -> set[str]:
  if not (repo_root / ".git").exists():
    return set()
  cfg = subprocess.run(
      ["git", "--no-optional-locks", "-C", str(repo_root), "config", "--bool", "core.sparseCheckout"],
      capture_output=True, text=True, check=False,
  )
  if cfg.returncode != 0 or cfg.stdout.strip().lower() != "true":
    return set()
  root_dir = "Papers" if standalone else "PaperLib"
  ls = subprocess.run(
      ["git", "--no-optional-locks", "-C", str(repo_root), "ls-files", "-t", "-z", "--", root_dir],
      capture_output=True, text=True, check=False,
  )
  if ls.returncode != 0:
    return set()
  return {e[2:] for e in ls.stdout.split("\0") if e.startswith("S ") and e.endswith(".lean")}


def _scan_project_imports(
    repo_root: Path,
) -> tuple[set[str], dict[str, list[str]], dict[str, set[str]], list[str]]:
  """Single-pass scan returning `(file_set, fwd_deps, rev_importers, layer_errors)`."""
  standalone = is_standalone_paper(repo_root)
  local_root = "Papers" if standalone else "PaperLib"
  files = collect_project_lean_files(repo_root)
  file_set = set(files)
  skipped = _sparse_skipped_lean(repo_root, standalone=standalone)
  fwd: dict[str, list[str]] = {}
  rev: dict[str, set[str]] = defaultdict(set)
  errors: list[str] = []
  paper_ids: set[str] = set()

  for rel in files:
    if standalone:
      parts = rel.split("/")
      if len(parts) < 3 or parts[0] != "Papers":
        errors.append(f"{rel}: standalone paper module must live under `Papers/<work_id>/`")
      else:
        paper_ids.add(parts[1])
    deps: set[str] = set()
    for target_mod in _read_file_header_imports(repo_root / rel):
      segs = module_segments(target_mod)
      if not segs or segs[0] not in ("PaperLib", "Papers"):
        continue
      if not standalone and segs[0] == "Papers":
        errors.append(f"{rel}: upward layer violation importing lower-layer module `{target_mod}`")
      elif segs[0] != local_root:
        continue
      elif any(not s or "/" in s or "\\" in s or s in (".", "..") for s in segs):
        errors.append(f"{rel}: invalid module path segment in import `{target_mod}`")
      elif (imp_rel := "/".join(segs) + ".lean") == rel:
        errors.append(f"{rel}: self-import `{target_mod}`")
      elif imp_rel in file_set:
        deps.add(imp_rel)
        rev[imp_rel].add(rel)
      elif imp_rel not in skipped:
        errors.append(f"{rel}: missing imported module `{target_mod}` (`{imp_rel}` not found)")
    fwd[rel] = sorted(deps)
  if len(paper_ids) > 1:
    joined = ", ".join(f"Papers/{pid}" for pid in sorted(paper_ids))
    errors.append(f"Papers/: standalone work package spans multiple roots ({joined})")
  return file_set, fwd, rev, errors


def _detect_cycles(fwd: dict[str, list[str]]) -> list[str]:
  color = {f: 0 for f in fwd}
  errors: list[str] = []
  for start in sorted(fwd):
    if color[start]:
      continue
    stack, path, color[start] = [(start, 0)], [start], 1
    while stack:
      node, idx = stack[-1]
      nbrs = fwd.get(node, ())
      if idx >= len(nbrs):
        stack.pop()
        path.pop()
        color[node] = 2
        continue
      stack[-1] = (node, idx + 1)
      nxt = nbrs[idx]
      if color.get(nxt, 0) == 1:
        pos = path.index(nxt) if nxt in path else 0
        errors.append("Import cycle detected: " + " -> ".join([*path[pos:], nxt]))
      elif color.get(nxt, 0) == 0:
        color[nxt] = 1
        path.append(nxt)
        stack.append((nxt, 0))
  return errors


def _validate_hub_file_imports(
    repo_root: Path,
    rel: str,
    raw_imports: list[str],
    *,
    skipped: set[str],
    deleted: set[str] | frozenset[str] = frozenset(),
) -> tuple[list[str], list[str]]:
  """Validates one hub file's `PaperLib`/`Papers` imports and returns `(deps, errors)`."""
  deps: set[str] = set()
  errors: list[str] = []
  for target_mod in raw_imports:
    segs = module_segments(target_mod)
    if not segs or segs[0] not in ("PaperLib", "Papers"):
      continue
    if segs[0] == "Papers":
      errors.append(f"{rel}: upward layer violation importing lower-layer module `{target_mod}`")
    elif any(not s or "/" in s or "\\" in s or s in (".", "..") for s in segs):
      errors.append(f"{rel}: invalid module path segment in import `{target_mod}`")
    elif (imp_rel := "/".join(segs) + ".lean") == rel:
      errors.append(f"{rel}: self-import `{target_mod}`")
    elif imp_rel not in deleted and (repo_root / imp_rel).is_file():
      deps.add(imp_rel)
    elif imp_rel in deleted or imp_rel not in skipped:
      errors.append(f"{rel}: missing imported module `{target_mod}` (`{imp_rel}` not found)")
  return sorted(deps), errors


def _git_grep_importers(repo_root: Path, modules: list[str]) -> list[str] | None:
  """Returns candidate hub `.lean` files mentioning any module in `modules` (`None` on error)."""
  pathspecs = [p for p in ("PaperLib", "PaperLib.lean") if (repo_root / p).exists()]
  if not modules or not pathspecs:
    return []
  patterns = "".join(f"{m}\n" for m in modules)
  res = subprocess.run(
      [
          "git", "--no-optional-locks", "-C", str(repo_root),
          "grep", "-l", "-I", "-F", "--untracked", "-z", "-f", "-", "--", *pathspecs,
      ],
      input=patterns,
      capture_output=True,
      text=True,
      check=False,
  )
  if res.returncode == 1:
    return []
  if res.returncode != 0:
    return None
  return [
      p for p in res.stdout.split("\0")
      if p and p.endswith(".lean") and (repo_root / p).is_file()
  ]


def incremental_hub_dag_and_cone(
    repo_root: Path,
    *,
    present_lean: list[str],
    added_lean: set[str] | frozenset[str],
    deleted_lean: list[str],
) -> tuple[list[str], list[str]] | None:
  """Computes `(dag_errors, sorted_cone_rels)` in O(cone) instead of scanning all `PaperLib/`."""
  present = {p for p in present_lean if (repo_root / p).is_file()}
  deleted = set(deleted_lean)
  deleted_only = deleted - present
  existing_changed = (present - set(added_lean)) | deleted
  header_cache: dict[str, list[str]] = {}

  def headers(rel: str) -> list[str]:
    if rel not in header_cache:
      header_cache[rel] = _read_file_header_imports(repo_root / rel)
    return header_cache[rel]

  cone = set(present)
  if existing_changed:
    if not (repo_root / ".git").exists():
      return None
    visited_targets = set(existing_changed)
    frontier = sorted(existing_changed)
    while frontier:
      frontier_set = set(frontier)
      candidates = _git_grep_importers(
          repo_root, [module_name_from_rel(r) for r in frontier]
      )
      if candidates is None:
        return None
      nxt: list[str] = []
      for cand in candidates:
        if cand in deleted_only:
          continue
        for mod in headers(cand):
          segs = module_segments(mod)
          if segs and segs[0] == "PaperLib" and ("/".join(segs) + ".lean") in frontier_set:
            cone.add(cand)
            if cand not in visited_targets:
              visited_targets.add(cand)
              nxt.append(cand)
            break
      frontier = sorted(nxt)

  skipped = _sparse_skipped_lean(repo_root, standalone=False)
  fwd: dict[str, list[str]] = {}
  errors: list[str] = []
  for rel in sorted(cone):
    deps, file_errs = _validate_hub_file_imports(
        repo_root, rel, headers(rel), skipped=skipped, deleted=deleted_only
    )
    errors.extend(file_errs)
    fwd[rel] = [d for d in deps if d in cone]
  errors.extend(_detect_cycles(fwd))
  if errors:
    return errors, []
  return [], sorted(cone)


def verify_import_dag(repo_root: Path) -> list[str]:
  _, fwd, _, errors = _scan_project_imports(repo_root)
  return [*errors, *_detect_cycles(fwd)]


def _reverse_cone_from_graph(
    file_set: set[str], rev: dict[str, set[str]], seeds: list[str]
) -> list[str]:
  visited = {n for s in seeds if (n := s.replace("\\", "/")) in file_set}
  queue = deque(sorted(visited))
  while queue:
    for dep in sorted(rev.get(queue.popleft(), ())):
      if dep not in visited:
        visited.add(dep)
        queue.append(dep)
  return sorted(visited)


def _is_meta_module(mod: str) -> bool:
  return mod == "PaperLib.Meta" or mod.startswith("PaperLib.Meta.")


def _is_lintable_module(mod: str) -> bool:
  return mod != "PaperLib" and not _is_meta_module(mod)


def _is_hub_content_rel(rel: str) -> bool:
  return (
      rel.startswith("PaperLib/")
      and rel.endswith(".lean")
      and rel != "PaperLib/Meta.lean"
      and not rel.startswith("PaperLib/Meta/")
  )


def _config_smoke_targets(file_set: set[str] | frozenset[str]) -> list[str]:
  """Returns a bounded non-Meta PaperLib content target for build-config smoke checks."""
  if "PaperLib/SmokeTest.lean" in file_set:
    return ["PaperLib.SmokeTest"]
  for rel in sorted(file_set):
    if _is_hub_content_rel(rel):
      return [module_name_from_rel(rel)]
  return []


def compute_targets(
    repo_root: Path,
    file_set: set[str] | frozenset[str],
    rev: dict[str, set[str]],
    seeds: list[str],
    *,
    config_touched: bool = False,
    deleted_lean: list[str] | tuple[str, ...] = (),
) -> tuple[list[str], set[str] | None]:
  """Computes `(targets, seed_mods)` for build, lint, and kernel checks.

  Returns `(targets, seed_mods)` where `seed_mods` restricts `kernel-check`
  (or `None` to check all `lint_targets`).
  """
  standalone = is_standalone_paper(repo_root)
  if config_touched and standalone:
    return [module_name_from_rel(rel) for rel in sorted(file_set)], None

  all_seeds = set(seeds)
  for d in deleted_lean:
    all_seeds.update(rev.get(d, ()))
  cone_rels = _reverse_cone_from_graph(file_set, rev, sorted(all_seeds))
  cone_targets = [
      module_name_from_rel(rel)
      for rel in cone_rels
      if rel != "PaperLib.lean"
  ]
  seed_mods = {
      module_name_from_rel(rel)
      for rel in all_seeds
      if rel in file_set and rel != "PaperLib.lean"
  }

  if not config_touched:
    return cone_targets, seed_mods

  # On hub build-config edits (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`),
  # build `PaperLib` and preserve any reverse-cone targets; ensure at least one
  # bounded non-Meta content module is in `targets` and `seed_mods` so `runLinter`
  # and `kernel-check` are never silently skipped without linting the full library
  # or exploding sequential kernel checks across a Meta reverse cone.
  targets: list[str] = []
  if (repo_root / "PaperLib.lean").is_file():
    targets.append("PaperLib")
  for t in cone_targets:
    if t not in targets:
      targets.append(t)
  content_targets = [t for t in targets if _is_lintable_module(t)]
  smoke_targets = _config_smoke_targets(file_set)
  if not content_targets:
    for smoke in smoke_targets:
      if smoke not in targets:
        targets.append(smoke)
      seed_mods.add(smoke)
  elif not any(_is_lintable_module(m) for m in seed_mods):
    preferred = next((s for s in smoke_targets if s in content_targets), None)
    seed_mods.add(preferred or sorted(content_targets)[0])
  return targets, seed_mods


def changed_files_since(repo_root: Path, diff_base: str) -> tuple[list[str], bool, list[str]]:
  standalone = is_standalone_paper(repo_root)
  res = subprocess.run(
      [
          "git", "--no-optional-locks", "-C", str(repo_root),
          "diff", "--relative", "--name-status", "-z", diff_base, "HEAD",
      ],
      capture_output=True, check=True,
  )
  changed: set[str] = set()
  deleted: set[str] = set()
  config_touched = False
  it = iter(tok.decode("utf-8", "replace") for tok in res.stdout.split(b"\x00") if tok)
  for status in it:
    code = status[0]
    if code in ("R", "C"):
      old_p, new_p = next(it, ""), next(it, "")
      config_touched |= old_p in BUILD_CONFIG_FILES or new_p in BUILD_CONFIG_FILES
      if code == "R" and is_project_lean(old_p, standalone=standalone):
        deleted.add(old_p)
      if is_project_lean(new_p, standalone=standalone) and (repo_root / new_p).is_file():
        changed.add(new_p)
    elif rel := next(it, ""):
      config_touched |= rel in BUILD_CONFIG_FILES
      if is_project_lean(rel, standalone=standalone):
        if code == "D":
          deleted.add(rel)
        elif code != "U" and (repo_root / rel).is_file():
          changed.add(rel)
  deleted -= changed
  return sorted(changed), config_touched, sorted(deleted)


def _chunked(items: list[str], batch_size: int) -> list[list[str]]:
  step = max(1, batch_size)
  return [items[i : i + step] for i in range(0, len(items), step)]


def run_build_and_lint(
    repo_root: Path,
    targets: list[str],
    *,
    dag_already_checked: bool = False,
    seed_targets: set[str] | frozenset[str] | None = None,
) -> None:
  if not dag_already_checked and (dag_errors := verify_import_dag(repo_root)):
    raise SystemExit("\n".join(dag_errors))
  if not targets:
    print("reverse_cone_ci: no PaperLib modules require compilation.")
    return

  standalone = is_standalone_paper(repo_root)
  compile_targets = list(targets)
  meta_root = repo_root / ".lake/packages/PaperLib" if standalone else repo_root
  if (
      (meta_root / "PaperLib/Meta/Linters.lean").is_file()
      and not (meta_root / ".lake/build/lib/lean/PaperLib/Meta/Linters.olean").is_file()
      and "PaperLib.Meta.Linters" not in compile_targets
  ):
    compile_targets.insert(0, "PaperLib.Meta.Linters")
  for wave in _chunked(compile_targets, 16):
    subprocess.run(["lake", "build", "--no-ansi", "-q", *wave], cwd=repo_root, check=True)

  if not (lint_targets := [t for t in targets if _is_lintable_module(t)]):
    print("reverse_cone_ci: no non-Meta content modules in scope to lint.")
    return
  linter_roots = (repo_root, meta_root) if standalone else (repo_root,)
  linter_bin = next(
      (
          cand
          for base in linter_roots
          if (cand := base / ".lake/build/bin/runLinter").is_file() and os.access(cand, os.X_OK)
      ),
      None,
  )
  if linter_bin is not None:
    fast_nw = ["--fast-no-workspace"] if b"--fast-no-workspace" in linter_bin.read_bytes() else []
    base_cmd = ["lake", "env", str(linter_bin), "--no-build", *fast_nw]
  else:
    base_cmd = ["lake", "exe", "runLinter", "--no-build"]
  for wave in _chunked(lint_targets, 16):
    subprocess.run([*base_cmd, *wave], cwd=repo_root, check=True)

  kernel_bin = next(
      (
          cand
          for base in linter_roots
          if (cand := base / ".lake/build/bin/kernel-check").is_file() and os.access(cand, os.X_OK)
      ),
      None,
  )
  kernel_script = (meta_root if standalone else repo_root) / "scripts/KernelCheck.lean"
  if kernel_bin is not None:
    kernel_prefix = ["lake", "env", str(kernel_bin)]
  elif kernel_script.is_file():
    kernel_prefix = ["lake", "env", "lean", "--run", str(kernel_script)]
  else:
    kernel_prefix = None
  if kernel_prefix is not None:
    kernel_mods = lint_targets if seed_targets is None else [m for m in lint_targets if m in seed_targets]
    for mod in kernel_mods:
      subprocess.run([*kernel_prefix, "--module", mod], cwd=repo_root, check=True)


def main() -> None:
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent)
  parser.add_argument("--diff-base", default="", help="Git base ref for modified `.lean` files.")
  parser.add_argument("--check-dag-only", action="store_true")
  parser.add_argument("--dry-run", action="store_true")
  parser.add_argument("--execute", action="store_true")
  parser.add_argument("files", nargs="*", help="Explicit `.lean` seed files.")
  args = parser.parse_args()
  repo_root = args.repo_root.resolve()

  file_set, fwd, rev, dag_errors = _scan_project_imports(repo_root)
  if dag_errors := [*dag_errors, *_detect_cycles(fwd)]:
    print("\n".join(dag_errors), file=sys.stderr)
    sys.exit(1)
  if args.check_dag_only:
    print("reverse_cone_ci: import DAG clean (0 cycles, 0 layer violations).")
    return

  seeds = [
      Path(raw).resolve().relative_to(repo_root).as_posix() if Path(raw).is_absolute() else raw
      for raw in args.files
  ]
  config_touched = False
  deleted_lean: list[str] = []
  if args.diff_base:
    diff_files, config_touched, deleted_lean = changed_files_since(repo_root, args.diff_base)
    seeds.extend(diff_files)

  targets, seed_mods = compute_targets(
      repo_root,
      file_set,
      rev,
      seeds,
      config_touched=config_touched,
      deleted_lean=deleted_lean,
  )
  print(f"Affected modules ({len(targets)}):")
  for t in targets:
    print(f"  {t}")
  if args.execute and not args.dry_run:
    run_build_and_lint(repo_root, targets, dag_already_checked=True, seed_targets=seed_mods)


if __name__ == "__main__":
  main()
