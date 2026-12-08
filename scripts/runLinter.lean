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

-- Adapted from Batteries' `scripts/runLinter.lean` for Formal Papers (`PaperLib` & `Papers`).
-- Stays non-`module` so `importModules` (`importAll := true`) exposes all docstrings to
-- `Lean.findDocString?`, and imports Mathlib/PaperLib linters directly in `runLinterOnGroups`.
import Batteries.Tactic.Lint
import Batteries.Data.Array.Basic
import Lake.CLI.Main

set_option autoImplicit true -- to match Batteries

open Lean Core Meta Elab Command Batteries.Tactic.Lint Lake
open System (FilePath)

/-- Collect all declarations in modules satisfying `includeModule`. -/
def getDeclsFilterModuleName (includeModule : Name → Bool) : CoreM (Array Name) := do
  let env ← getEnv
  let decls ← getDeclsInCurrModule
  let modules := env.header.moduleNames.map includeModule
  return env.constants.map₁.fold (init := decls) fun decls declName _ =>
    if modules[env.const2ModIdx[declName]?.get!]! then decls.push declName else decls

private def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def constructiveZfAllowedAxioms : Array Name := #[`propext, `Quot.sound]

def declOwningMod (env : Environment) (declName : Name) : Name :=
  (env.getModuleIdxFor? declName).bind (env.header.moduleNames[·.toNat]?) |>.getD env.mainModule

/-- True iff `mod` is strictly under `PaperLib.*` (excluding root `PaperLib` and `Meta`). -/
def isAllowedMegatheoremMod (mod : Name) : Bool :=
  (`PaperLib).isPrefixOf mod && mod != `PaperLib && !(`PaperLib.Meta).isPrefixOf mod

/-- Read serialized `TagAttribute` declaration names directly from `.olean` `ModuleData.entries`. -/
unsafe def collectTaggedDecls (env : Environment) (extName : Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  for md in env.header.moduleData do
    for (ename, entries) in md.entries do
      if ename == extName then
        for entry in entries do
          out := out.insert (unsafeCast entry : Name)
  return out

private def isDigitsOnly (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

private def isCompilerEqOrSplitter (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || s == "eq_spec" || s == "congr_simp" || s == "splitter" ||
    (s.startsWith "eq_" && isDigitsOnly (s.drop 3).toString)

private def isCompilerAuxSegment (s : String) : Bool :=
  s.startsWith "_" || isCompilerEqOrSplitter s ||
    (s.startsWith "match_" && isDigitsOnly (s.drop 6).toString) ||
    (s.startsWith "proof_" && isDigitsOnly (s.drop 6).toString)

private def isCompilerAuxDeclName (n : Name) : Bool :=
  n.isInternalDetail || match n with
    | .str _ s => isCompilerEqOrSplitter s
    | _ => false

private partial def stripCompilerAuxParent (n : Name) : Option Name :=
  let rec go (cur : Name) (stripped : Bool) : Option Name :=
    match cur with
    | .str p s =>
      if isCompilerAuxSegment s then go p true
      else if stripped then some cur else none
    | .num p _ => go p true
    | .anonymous => none
  go n false

private def hasMegaAllowance (env : Environment) (megaSet corSet : NameSet) (decl : Name) : Bool :=
  let privEnv := env.setExporting false
  let allowed (d : Name) := megaSet.contains d || corSet.contains d
  let sameModAllowed (p : Name) := privEnv.getModuleIdxFor? p == privEnv.getModuleIdxFor? decl && allowed p
  allowed decl ||
    ((declRangeExt.find? privEnv decl).isNone && isCompilerAuxDeclName decl &&
      (stripCompilerAuxParent decl).any fun parent =>
        sameModAllowed parent || (privateToUserName? parent).any sameModAllowed)

/-- Kernel-environment check that `axName` is a private `<thm>.megatheoremAx` axiom in a
non-`Meta` `PaperLib.*` module paired with an identical `@[megatheorem]` theorem. -/
private def isValidMegatheoremAx (env : Environment) (megaSet : NameSet) (axName : Name) : Bool :=
  (do
    guard (isPrivateName axName)
    let privEnv := env.setExporting false
    let .axiomInfo axVal ← privEnv.find? axName | none
    let axMod := declOwningMod privEnv axName
    guard (isAllowedMegatheoremMod axMod)
    let .str thmName "megatheoremAx" ← privateToUserName? axName | none
    guard (axName == mkPrivateNameCore axMod (.str thmName "megatheoremAx"))
    let .thmInfo thmVal ← privEnv.find? thmName | none
    guard (privEnv.getModuleIdxFor? thmName == privEnv.getModuleIdxFor? axName)
    guard (megaSet.contains thmName && thmVal.levelParams == axVal.levelParams && thmVal.type == axVal.type)
    guard (thmVal.value == mkConst axName (axVal.levelParams.map mkLevelParam))).isSome

def getLakeWorkspace : IO Workspace := do
  let (elanInstall?, leanInstall?, lakeInstall?) ← findInstall?
  let config ← MonadError.runEIO <| mkLoadConfig { elanInstall?, leanInstall?, lakeInstall? }
  let some ws ← loadWorkspace config |>.toBaseIO
    | throw <| IO.userError "failed to load Lake workspace"
  return ws

structure LinterConfig where
  showHelp : Bool := false
  noBuild : Bool := false
  fastNoWorkspace : Bool := false
  inShard : Bool := false

def parseLinterArgs (args : List String) : LinterConfig × List String :=
  args.foldl (init := ({}, [])) fun (cfg, specs) arg =>
    match arg with
    | "-h" | "--help"        => ({ cfg with showHelp := true }, specs)
    | "--no-build"           => ({ cfg with noBuild := true }, specs)
    | "--fast-no-workspace"  => ({ cfg with fastNoWorkspace := true }, specs)
    | "--in-shard"           => ({ cfg with inShard := true }, specs)
    | _                      => (cfg, arg :: specs)
  |>.map id List.reverse

/-- Format a module `Name` for `+Mod` shard arguments, quoting special characters in `«...»`. -/
private def formatFastModuleName : Name → String
  | .anonymous => ""
  | .num p k => let pre := formatFastModuleName p; if pre == "" then toString k else s!"{pre}.{k}"
  | .str p s =>
    let quote := s.isEmpty || s.any fun c => c == '.' || c == '-' || c == ':' || c == '/' || c.isWhitespace
    let seg := if quote then s!"«{s}»" else s
    let pre := formatFastModuleName p
    if pre == "" then seg else s!"{pre}.{seg}"

/-- Read Linux `/proc/meminfo` `(MemTotal, MemAvailable)` in KiB (`(none, none)` off Linux). -/
private def readHostMemInfoKiB : IO (Option Nat × Option Nat) := do
  let raw ← try IO.FS.readFile "/proc/meminfo" catch _ => return (none, none)
  let parseField (line pfx : String) : Option Nat :=
    (line.dropPrefix? pfx).bind fun s =>
      ((s.toString.splitOn " ").filter (· != "")).head?.bind (·.trimAscii.toString.toNat?)
  let mut total? : Option Nat := none
  let mut avail? : Option Nat := none
  for line in raw.splitOn "\n" do
    total? := total?.orElse fun _ => parseField line "MemTotal:"
    avail? := avail?.orElse fun _ => parseField line "MemAvailable:"
    if total?.isSome && avail?.isSome then break
  return (total?, avail?)

/-- True when `modules` span at least 2 distinct non-`Meta` `PaperLib.<Area>` trees. -/
private def spansMultiplePaperLibAreas (modules : Array Name) : Bool := Id.run do
  let mut first? : Option String := none
  for mod in modules do
    if let `PaperLib :: (.str .anonymous area) :: _ := mod.components then
      if area != "Meta" then
        if let some a0 := first? then
          if area != a0 then return true
        else first? := some area
  return false

/-- Per-subprocess module cap from `MemAvailable:` (`<7 GiB -> 1`, `<12 GiB -> 2`), multi-area
`PaperLib` batches (`-> 1`), and `<=28 GiB` worker VMs (`-> 3`); skipped for `--in-shard`. -/
private def effectiveMaxModulesPerProc
    (cfg : LinterConfig) (modules : Array Name := #[]) : IO (Option Nat) := do
  if cfg.inShard then return none
  if spansMultiplePaperLibAreas modules then return some 1
  let gib := 1024 * 1024
  let (total?, avail?) ← readHostMemInfoKiB
  if let some avail := avail? then
    if avail > 0 && avail < 7 * gib then return some 1
    if avail > 0 && avail < 12 * gib then return some 2
  return total?.bind fun kib => if kib > 0 && kib <= 28 * gib then some 3 else none

/-- Initialize Lean's `.olean` search path from `LEAN_PATH`, falling back to `.lake/` build dirs. -/
def initLinterSearchPath : IO Unit := do
  let mut extra : System.SearchPath := []
  if ((← IO.getEnv "LEAN_PATH").getD "").trimAscii.toString == "" then
    let mut dirs : Array FilePath := #[]
    let rootLib : FilePath := ".lake/build/lib/lean"
    if ← rootLib.isDir then dirs := dirs.push rootLib
    let pkgsDir : FilePath := ".lake/packages"
    if ← pkgsDir.isDir then
      for entry in (← pkgsDir.readDir).qsort (·.fileName < ·.fileName) do
        let lib := entry.path / ".lake" / "build" / "lib" / "lean"
        if ← lib.isDir then dirs := dirs.push lib
    extra := dirs.toList
  Lean.initSearchPath (← Lean.findSysroot) extra

/-- True if `olean` exists as a loose `.olean` file or inside a packed `<Root>.leanpkg` archive. -/
def oleanOrLeanpkgExists (mod : Name) (olean : FilePath) : IO Bool := do
  if ← olean.pathExists then return true
  match mod.components.foldl (fun d _ => d.bind (·.parent)) (some olean) with
  | some dir => (dir / s!"{mod.getRoot}.leanpkg").pathExists
  | none => return false

/-- Resolve `mod`'s `.olean` path if present (loose or `.leanpkg`), without throwing. -/
def findExistingOLean? (mod : Name) : IO (Option FilePath) := do
  let p ← try Lean.findOLean mod catch _ => return none
  return if ← oleanOrLeanpkgExists mod p then some p else none

private def hasNumComponent : Name → Bool
  | .anonymous => false
  | .str p _ => hasNumComponent p
  | .num _ _ => true

/-- Deep-copy a `Name` onto the standard heap so its backing `CompactedRegion` can be freed. -/
private def detachRegionName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (detachRegionName p) (String.ofList s.toList)
  | .num p k => .num (detachRegionName p) k

/-- Convert a relative `.lean` path into its Lean module `Name` (preserving dots in segments). -/
private def relPathToModuleName (p : FilePath) : Name :=
  ((p.withExtension "").components.filter fun c => c != "" && c != ".").foldl (init := .anonymous)
    fun acc c =>
      let unq :=
        if c.startsWith "«" && c.endsWith "»" && c.length >= 2 then
          ((c.drop 1).dropEnd 1).toString
        else c
      .str acc unq

/-- Parse a module name (preserving dots inside `«...»` guillemets) or relative `.lean` path. -/
private def parseFastModuleName (raw : String) : Name :=
  let s := raw.trimAscii.toString
  if s == "" then .anonymous
  else if s.endsWith ".lean" then relPathToModuleName s
  else
    let flush (c : List Char) (a : Name) := if c.isEmpty then a else .str a (String.ofList c.reverse)
    let rec go : List Char → Bool → List Char → Name → Name
      | [], _, cur, acc => flush cur acc
      | '«' :: r, q, cur, acc => go r true (if q then '«' :: cur else cur) acc
      | '»' :: r, q, cur, acc => go r false (if q then cur else '»' :: cur) acc
      | '.' :: r, true, cur, acc => go r true ('.' :: cur) acc
      | '.' :: r, false, cur, acc => go r false [] (flush cur acc)
      | ch :: r, q, cur, acc => go r q (ch :: cur) acc
    go s.toList false [] .anonymous

/-- Recursively collect `.lean` modules under a single directory (e.g. `Papers/<slug>/`). -/
private partial def collectSubdirLeanModules (dir : FilePath) : IO (Array Name) := do
  if !(← dir.isDir) then return #[]
  let mut acc : Array Name := #[]
  for entry in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if entry.fileName.startsWith "." then continue
    if ← entry.path.isDir then
      acc := acc ++ (← collectSubdirLeanModules entry.path)
    else if entry.path.extension == some "lean" then
      acc := acc.push (relPathToModuleName entry.path)
  return acc

/-- Extract direct submodule imports under `rootMod` in a `@[noinline]` frame before `region.free`. -/
@[noinline] private def extractPrefixedImports
    (rootMod : Name) (modData : ModuleData) : BaseIO (Array Name) :=
  return modData.imports.foldl (init := #[]) fun out imp =>
    if rootMod.isPrefixOf imp.module && imp.module != rootMod then
      out.push (detachRegionName imp.module)
    else out

/-- Read transitive `rootMod.*` imports from built `.olean` headers (for sparse/`.olean`-only trees). -/
private partial def collectTransitiveSubmoduleImports
    (rootMod : Name) : List Name → NameSet → Array Name → IO (Array Name)
  | [], _, acc => return acc
  | cur :: rest, visited, acc => do
    if visited.contains cur then
      return ← collectTransitiveSubmoduleImports rootMod rest visited acc
    let visited := visited.insert cur
    let acc := acc.push cur
    let mut extra : List Name := []
    if let some oleanPath ← findExistingOLean? cur then
      if ← oleanPath.pathExists then
        let (md, region) ← readModuleData oleanPath
        let children ← extractPrefixedImports rootMod md
        unsafe region.free
        extra := children.toList.filter (!visited.contains ·)
    collectTransitiveSubmoduleImports rootMod (extra ++ rest) visited acc

/-- Expand `Papers.«<slug>»` without loading the Lake workspace (root + `.olean` imports + subdir). -/
private def expandFastPaperRoot (paperRoot : Name) (slug : String) : IO (Array Name) := do
  let rootOLean? ← findExistingOLean? paperRoot
  let initMods ←
    if rootOLean?.isSome then collectTransitiveSubmoduleImports paperRoot [paperRoot] {} #[]
    else if ← (Lean.modToFilePath "." paperRoot "lean").pathExists then pure #[paperRoot]
    else pure #[]
  let dirMods ← collectSubdirLeanModules (("Papers" : FilePath) / slug)
  let mut seen : NameSet := {}
  let mut mods : Array Name := #[]
  for m in initMods ++ dirMods do
    unless seen.contains m do
      seen := seen.insert m
      mods := mods.push m
  return if mods.isEmpty then #[paperRoot] else mods

/-- Resolve explicit module targets without calling `Lake.loadWorkspace`. -/
def tryDetermineModulesToLintFast (targetSpecs : List String) :
    IO (Except String (Array (String × Array Name × (Name → Bool)))) := do
  if targetSpecs.isEmpty then
    return .error "no explicit module targets passed (default package target requires workspace)"
  let mut groups : Array (String × Array Name × (Name → Bool)) := #[]
  for rawSpec in targetSpecs do
    let s0 := rawSpec.trimAscii.toString
    if s0 == "" || s0.startsWith "@" || s0.startsWith "-" then
      return .error s!"target `{s0}` requires Lake workspace resolution"
    let baseSpec ← match s0.splitOn ":" with
      | [b] | [b, _] => pure b
      | _ => return .error s!"target `{s0}` requires Lake workspace resolution"
    let isPlus := baseSpec.startsWith "+"
    let modStr := if isPlus then (baseSpec.drop 1).toString else baseSpec
    if modStr.contains '/' && !modStr.endsWith ".lean" then
      return .error s!"package-qualified or directory target `{s0}` requires Lake workspace resolution"
    let modName := parseFastModuleName modStr
    if modName.isAnonymous || hasNumComponent modName then
      return .error s!"target `{s0}` could not be parsed as a module name"
    if !isPlus && modName.getPrefix.isAnonymous then
      return .error s!"library/package target `{s0}` requires Lake workspace facet discovery"
    let pred : Name → Bool := if isPlus then (· == modName) else (modName.isPrefixOf ·)
    match modName with
    | .str (.str .anonymous "Papers") slug =>
      let mods ← if isPlus then pure #[modName] else expandFastPaperRoot modName slug
      groups := groups.push (modName.toString, mods, pred)
    | _ =>
      let srcPath := Lean.modToFilePath "." modName "lean"
      if (← findExistingOLean? modName).isNone && !(← srcPath.pathExists) &&
          (← (srcPath.withExtension "").isDir) then
        return .error s!"directory-prefix target `{s0}` has no root module and requires Lake workspace discovery"
      groups := groups.push (modName.toString, #[modName], pred)
  return .ok groups

set_option linter.deprecated false in
def getModulesOfKey (ws : Workspace) : BuildKey → IO (Option (Array Name × (Name → Bool)))
  | .module modName | .packageModule _ modName => return some (#[modName], (modName.isPrefixOf ·))
  | .packageTarget _ targetName => do
    if let some lib := ws.findLeanLib? targetName then
      return some ((← lib.getModuleArray).map (·.name),
        fun m => (`PaperLib).isPrefixOf m || (`Papers).isPrefixOf m || lib.isLocalModule m)
    return (ws.findLeanExe? targetName).map fun exe => (#[exe.config.root], (· == exe.config.root))
  | .package pkgName => do
    let some pkg := ws.findPackageByName? pkgName | return none
    let mut modules := #[]
    for lib in pkg.leanLibs do
      modules := modules ++ (← lib.getModuleArray).map (·.name)
    return some (modules ++ pkg.leanExes.map (·.config.root), pkg.isLocalModule)
  | .facet target _ => getModulesOfKey ws target

def determineModulesToLint (targetSpecs : List String) :
    IO (Array (String × Array Name × (Name → Bool))) := do
  let ws ← getLakeWorkspace
  let specs ← match ← parseTargetSpecs ws targetSpecs |>.toBaseIO with
    | .ok specs => pure specs
    | .error err => throw <| IO.userError (toString err)
  let mut groups := #[]
  for spec in specs do
    if let some modules ← getModulesOfKey ws spec.info.key then
      groups := groups.push (toString spec.info, modules)
  if groups.isEmpty then throw <| IO.userError "no targets found to lint"
  return groups

/-- True iff `n` is a range-less compiler-generated equation lemma (`f.eq_<k>`, `f.eq_def`, ...). -/
def isGeneratedEqnLemma (env : Environment) (n : Name) : Bool := Id.run do
  let some (decl, suffix) := Meta.declFromEqLikeName env n | return false
  let some mod := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) | return false
  let lem := Name.str decl suffix
  unless n == lem || n == mkPrivateNameCore mod (privateToUserName lem) do return false
  return (declRangeExt.find? (level := .exported) env n <|>
    declRangeExt.find? (level := .server) env n).isNone

def skipGeneratedEqns (linter : NamedLinter) : NamedLinter :=
  if linter.name != `checkType then linter else
  { linter with test := fun n => do
      if isGeneratedEqnLemma (← getEnv) n then return none else linter.test n }

/-- True when `n` lives under `Papers.<mod_id>.<rest>` and `<rest>` contains no `_`,
so Mathlib's `defsWithUnderscore` would only flag the underscored `<mod_id>` namespace segment. -/
def isPaperNamespaceOnlyUnderscore (n : Name) : Bool :=
  match n.components with
  | `Papers :: _modId :: rest => !rest.isEmpty && !rest.any (·.toString.contains '_')
  | _ => false

def skipPaperNamespaceUnderscore (linter : NamedLinter) : NamedLinter :=
  let isDefsWithUnderscore := match linter.name with
    | .str _ "defsWithUnderscore" => true
    | _ => false
  if !isDefsWithUnderscore then linter else
  { linter with test := fun n => do
      if isPaperNamespaceOnlyUnderscore n then return none else linter.test n }

/-- `docBlame`-parity declaration kind classification for direct `DOCSCAN`. -/
def docscanKind? (megaSet : NameSet) (declName : Name) : MetaM (Option String) := do
  let env ← getEnv
  if env.isPrivateOrAutoDecl declName || isGeneratedEqnLemma env declName || (← isInstance declName) then
    return none
  if let .str p s := declName then
    if (← isInstance p) || #["parenthesizer", "formatter", "delaborator", "quot"].contains s then
      return none
  match ← getConstInfo declName with
  | .axiomInfo .. => return if isValidMegatheoremAx env megaSet declName then none else some "axiom"
  | .opaqueInfo .. => return some "constant"
  | .defnInfo info =>
    return if (← isProjectionFn declName) && (← isProp info.type) then none else some "definition"
  | .inductInfo .. => return some "inductive"
  | _ => return none

/-- Module-system-safe direct docstring audit via `Lean.findDocString?`. -/
unsafe def runDirectDocscan (groupName : String) (decls : Array Name) : CoreM Bool := do
  let env ← getEnv
  let megaSet := collectTaggedDecls env `megatheorem
  let undoc ← MetaM.run' do
    let mut missing : Array String := #[]
    for decl in decls do
      if (nolintAttr.getParam? env decl).any (·.contains `docBlame) then
        continue
      if let some kind ← docscanKind? megaSet decl then
        if (← findDocString? env decl).isNone then
          missing := missing.push s!"DOCSCAN {decl} /- {kind} missing documentation string -/"
    return missing
  unless undoc.isEmpty do
    for msg in undoc.qsort (· < ·) do IO.println msg
    IO.println s!"[{groupName}] error: DOCSCAN found {undoc.size} undocumented public declaration(s)"
  return !undoc.isEmpty

/-- Axiom audit enforcing `allowedAxioms`, `@[constructive_zf]`, kernel `megatheorem` validation,
and the `@[megatheorem_corollary]` anti-contagion boundary inside `PaperLib.*`. -/
unsafe def auditAxioms (groupName : String) (decls : Array Name) : CoreM Bool := do
  let env ← getEnv
  let privEnv := env.setExporting false
  let megaSet := collectTaggedDecls env `megatheorem
  let corSet := collectTaggedDecls env `megatheorem_corollary
  let zfSet := collectTaggedDecls env `constructive_zf
  let mut used : NameSet := {}
  let mut errors : Array String := #[]
  for decl in decls do
    let declMod := declOwningMod env decl
    if !isAllowedMegatheoremMod declMod && (megaSet.contains decl || corSet.contains decl) then
      errors := errors.push
        s!"[{groupName}] error: `{decl}` in `{declMod}` carries `@[megatheorem]` or `@[megatheorem_corollary]` (forbidden outside non-`Meta` `PaperLib.*`)"
      continue
    let axs ← collectAxioms decl
    used := axs.foldl (·.insert ·) used
    if zfSet.contains decl then
      let bad := axs.filter (!constructiveZfAllowedAxioms.contains ·)
      unless bad.isEmpty do
        errors := errors.push
          s!"[{groupName}] error: `@[constructive_zf]` declaration `{decl}` depends on forbidden axioms: {bad}"
    else
      let extra := axs.filter (!allowedAxioms.contains ·)
      unless extra.isEmpty do
        let invalid := extra.filter (!isValidMegatheoremAx env megaSet ·)
        if !invalid.isEmpty then
          errors := errors.push s!"[{groupName}] error: `{decl}` depends on forbidden axioms: {invalid}"
        else
          let inPaperLib := declMod == `PaperLib || (`PaperLib).isPrefixOf declMod
          let isSelf := (privEnv.find? decl matches some (.axiomInfo _)) && isValidMegatheoremAx env megaSet decl
          if inPaperLib && !isSelf && !hasMegaAllowance privEnv megaSet corSet decl then
            errors := errors.push
              s!"[{groupName}] error: `{decl}` in `{declMod}` depends on megatheorem axioms {extra} without `@[megatheorem_corollary]`"
  IO.println s!"[{groupName}] Axiom audit: {decls.size} declarations checked; axioms used: {used.toList.map toString}"
  for msg in errors do IO.println msg
  return !errors.isEmpty

/-- Run Batteries + Mathlib + PaperLib linters on target groups in one persistent `Environment`. -/
unsafe def runLinterOnGroups
    (cfg : LinterConfig)
    (groups : Array (String × Array Name × (Name → Bool)))
    (searchPathReady : Bool := false) : IO Bool := do
  unless searchPathReady do initLinterSearchPath

  let missingOLeanMsg? (module : Name) : IO (Option (Option FilePath × String)) := do
    try
      let p ← Lean.findOLean module
      if ← oleanOrLeanpkgExists module p then return none
      return some (some p, s!"Could not find olean for module `{module}` at given path:\n  {p}")
    catch err =>
      return some (none, s!"Could not find olean for module `{module}` in search path:\n  {err}")

  let buildIfNeeded (target : String) (mods : Array Name) : IO Unit := do
    if cfg.noBuild then
      for module in mods do
        if let some (_, msg) ← missingOLeanMsg? module then
          IO.eprintln s!"[{target}] {msg}\n  (--no-build is set; run `lake build {target}` first.)"
          IO.Process.exit 1
    else if (← mods.anyM fun m => return (← missingOLeanMsg? m).isSome) then
      let rc ← (← IO.Process.spawn {
        cmd := (← IO.getEnv "LAKE").getD "lake", args := #["build", target], stdin := .null
      }).wait
      if rc != 0 then
        IO.eprintln s!"[{target}] `lake build {target}` failed with exit code {rc}."
        IO.Process.exit 1
      for m in mods do
        if (← findExistingOLean? m).isNone then
          IO.eprintln s!"[{target}] `lake build {target}` did not produce `.olean` for `{m}`."
          IO.Process.exit 1

  let mut seenMods : NameSet := {}
  let mut modules : Array Name := #[]
  for (targetName, mods, _) in groups do
    buildIfNeeded targetName mods
    for m in mods do
      unless seenMods.contains m do
        seenMods := seenMods.insert m
        modules := modules.push m

  let groupName :=
    if groups.size == 1 then groups[0]!.1
    else if groups.size <= 4 then ", ".intercalate (groups.toList.map (·.1))
    else s!"{groups[0]!.1} (+{groups.size - 1} more)"

  let lintModule := `Batteries.Tactic.Lint
  buildIfNeeded s!"+{lintModule}" #[lintModule]
  let mathlibLintMods ← #[
    `Mathlib.Init, `Mathlib.Tactic.Linter.Lint, `Mathlib.Tactic.Linter.Style,
    `Mathlib.Tactic.Linter.TacticDocumentation, `Mathlib.Tactic.SetNotationForOrder
  ].filterM fun m => return (← findExistingOLean? m).isSome
  let metaLintersMod := `PaperLib.Meta.Linters
  if !cfg.noBuild && (← ("PaperLib/Meta/Linters.lean" : FilePath).pathExists) then
    buildIfNeeded s!"+{metaLintersMod}" #[metaLintersMod]
  let hasMetaLinters := (← findExistingOLean? metaLintersMod).isSome

  if let some maxPerProc ← effectiveMaxModulesPerProc cfg modules then
    if modules.size > maxPerProc then
      let selfExe := (← IO.appPath).toString
      let baseArgs := #["--no-build", "--fast-no-workspace", "--in-shard"]
      let mut anyFailed := false
      let mut start := 0
      while start < modules.size do
        let stop := Nat.min (start + maxPerProc) modules.size
        let args := baseArgs ++ (modules.extract start stop).map (s!"+{formatFastModuleName ·}")
        if (← (← IO.Process.spawn { cmd := selfExe, args, stdin := .null }).wait) != 0 then
          anyFailed := true
        start := stop
      unless anyFailed do IO.println s!"-- Linting passed for {groupName}."
      (← IO.getStdout).flush; (← IO.getStderr).flush
      return anyFailed

  unsafe Lean.enableInitializersExecution
  let importSpecs :=
    modules.map (·, true) ++ #[(lintModule, false)] ++ mathlibLintMods.map (·, false) ++
      (if hasMetaLinters then #[(metaLintersMod, true)] else #[])
  let mut imported : NameSet := {}
  let mut imports : Array Import := #[]
  for (m, importAll) in importSpecs do
    unless imported.contains m do
      imported := imported.insert m
      imports := imports.push { module := m, importAll }
  let env ← Runtime.markPersistent <|
    ← importModules imports {} (trustLevel := 1024) (loadExts := true) (leakEnv := true)
  Prod.fst <$> (CoreM.toIO · { fileName := "", fileMap := default } { env }) do
    let decls ← getDeclsFilterModuleName fun m => groups.any fun (_, _, pred) => pred m
    let linters := (← getChecks (slow := true) (runAlways := none) (runOnly := none))
      |>.map skipGeneratedEqns |>.map skipPaperNamespaceUnderscore
    let results ← lintCore decls linters (inIO := true)
    let axiomFailed ← auditAxioms groupName decls
    let docscanFailed ← runDirectDocscan groupName decls
    let envLintFailed := results.any (!·.2.isEmpty)
    if envLintFailed then
      IO.print <|← (← formatLinterResults results decls (groupByFilename := true)
        (useErrorFormat := true) s!"in {groupName}" (runSlowLinters := true) .medium linters.size).toString
    let failed := envLintFailed || axiomFailed || docscanFailed
    unless failed do IO.println s!"-- Linting passed for {groupName}."
    (← IO.getStdout).flush; (← IO.getStderr).flush
    return failed

unsafe def main (args : List String) : IO Unit := do
  let (cfg, mods) := parseLinterArgs args
  if cfg.showHelp then
    IO.println "Usage: runLinter [--no-build] [--fast-no-workspace] [PaperLib]..."
    IO.Process.exit 0

  let (groups, searchPathReady) ←
    if cfg.fastNoWorkspace || !mods.isEmpty then
      initLinterSearchPath
      match ← tryDetermineModulesToLintFast mods with
      | .ok gs => pure (gs, true)
      | .error reason =>
        IO.eprintln s!"[runLinter] --fast-no-workspace: {reason}; falling back to Lake.loadWorkspace."
        pure (← determineModulesToLint mods, true)
    else
      pure (← determineModulesToLint mods, false)

  let failed ← runLinterOnGroups cfg groups searchPathReady
  IO.Process.exit (if failed then 1 else 0)
