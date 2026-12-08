/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Init.System.IO

/-!
# `cache`: unified FormalPapers cache fetcher (`lake exe cache get`)

Fetches prebuilt Lake caches for `Mathlib`, `TauCeti` (R2), and `PaperLib` (GCS)
via `scripts/lake_cache.py`.
-/

private partial def findRootAndScript? (dir : System.FilePath) :
    IO (Option (System.FilePath × System.FilePath)) := do
  let localScript := dir / "scripts" / "lake_cache.py"
  if ← localScript.pathExists then
    return some (dir, localScript)
  for pkgName in ["PaperLib", "FormalPapers", "formal-papers"] do
    let depScript := dir / ".lake" / "packages" / pkgName / "scripts" / "lake_cache.py"
    if ← depScript.pathExists then
      return some (dir, depScript)
  match dir.parent with
  | some parent =>
    if parent == dir then return none else findRootAndScript? parent
  | none => return none

private def usage : String :=
  "Usage: lake exe cache <get|get!> [--lazy | --strict] [options...]\n\n" ++
  "Fetches prebuilt Lake caches for Mathlib, TauCeti, and PaperLib.\n" ++
  "  --lazy    (default) Download & register cache; unpack required .oleans on demand at build time.\n" ++
  "  --strict  Eagerly bulk-unpack all cache layers upfront via leantar.\n" ++
  "Use `lake exe mathlib/cache <cmd>` for Mathlib-specific cache subcommands."

private def runFetch (extraArgs : List String) : IO UInt32 := do
  let cwd ← IO.currentDir
  let some (rootDir, scriptPath) ← findRootAndScript? cwd
    | IO.eprintln "cache: could not locate `scripts/lake_cache.py` from current directory."
      return 1
  let pyCmd := if System.Platform.isWindows then "python" else "python3"
  let child ← IO.Process.spawn {
    cmd := pyCmd
    args := #[scriptPath.toString, "--root", rootDir.toString] ++ extraArgs.toArray
  }
  child.wait

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["-h"] | ["--help"] | ["help"] =>
    IO.println usage
    return 0
  | "get" :: rest =>
    runFetch rest
  | "get!" :: rest =>
    runFetch ("--force" :: rest)
  | cmd :: _ =>
    IO.eprintln s!"cache: unknown subcommand `{cmd}`"
    IO.eprintln usage
    return 2
