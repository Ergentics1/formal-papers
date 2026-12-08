module

public meta import Lean

/-!
# `PaperLib.Meta.Megatheorem` — Canonical Missing-Pillar Megatheorem Command

Provides the `megatheorem` declaration command and `@[megatheorem]` /
`@[megatheorem_corollary]` tag attributes for canonical proved-but-out-of-scope
external theorems in **PaperLib**.

`megatheorem foo <sig>` elaborates:
1. A monomorphic `private axiom foo.megatheoremAx <sig>` capturing the exact
   section variables, universe levels, and binders (never a polymorphic
   `∀ P : Prop, P` escape hatch); and
2. A `@[megatheorem]` theorem `foo <sig>` whose proof term is `foo.megatheoremAx`.

Every `.megatheoremAx` constant is verified purely in the kernel environment by
`megatheoremTheoremOfAxiom?` / `isValidMegatheoremAxiom` (with zero external JSON
allowlist I/O), and `#print axioms` natively tracks exact per-megatheorem provenance
across `.olean` `module` boundaries.
-/

public meta section

open Lean Elab Command Meta

/-- Marks a canonical unproved missing-pillar theorem elaborated by `megatheorem` in `PaperLib`. -/
public initialize megatheoremAttr : TagAttribute ←
  registerTagAttribute `megatheorem
    "Canonical unproved missing-pillar megatheorem backed by a private `.megatheoremAx` kernel axiom."
    (validate := fun _ =>
      throwError "`@[megatheorem]` cannot be applied directly; use the `megatheorem` command.")
    (ref := `megatheorem)

/-- Marks a `PaperLib` corollary or instance permitted to depend on `@[megatheorem]` axioms. -/
public initialize megatheoremCorollaryAttr : TagAttribute ←
  registerTagAttribute `megatheorem_corollary
    "Proved PaperLib corollary or instance intentionally depending on megatheorems."
    (ref := `megatheorem_corollary)

/-- Returns `true` when `declName` carries `@[megatheorem]` in `env`. -/
public def hasMegatheoremTag (env : Environment) (declName : Name) : Bool :=
  megatheoremAttr.hasTag env declName

/-- Returns `true` when `declName` carries `@[megatheorem_corollary]` in `env`. -/
public def hasMegatheoremCorollaryTag (env : Environment) (declName : Name) : Bool :=
  megatheoremCorollaryAttr.hasTag env declName

/-- Attributes forbidden on `megatheorem` declarations to prevent silent megatheorem contagion
via global automation (`simp`, `sr_*`, `grind`, `aesop`, `ext`, `fun_prop`, `measurability`,
`continuity`, `positivity`, `gcongr`, `norm_cast`, `push_cast`, `csimp`, `mono`, instances). -/
public def forbiddenMegatheoremAttrs : List Name :=
  [ `simp, `grind, `aesop, `instance,
    `ext, `fun_prop, `measurability, `continuity, `positivity,
    `gcongr, `norm_cast, `push_cast, `csimp, `mono,
    `sr_algebra, `sr_number_theory, `sr_analysis, `sr_combinatorics,
    `sr_geometry, `sr_probability, `sr_logic, `sr_tcs, `sr_special_fn ]

/-- Returns `true` when attribute `attrName` is forbidden on `megatheorem` declarations. -/
public def isForbiddenMegatheoremAttr (attrName : Name) : Bool :=
  forbiddenMegatheoremAttrs.contains attrName ||
    attrName.getRoot == `grind ||
    attrName.getRoot == `aesop ||
    attrName.toString.startsWith "sr_"

/-- Returns the owning module `Name` for `declName` in `env`. -/
public def declOwningModule (env : Environment) (declName : Name) : Name :=
  match env.getModuleIdxFor? declName with
  | some idx => env.header.moduleNames[idx.toNat]?.getD env.mainModule
  | none => env.mainModule

/-- Returns `true` when `mod` is a non-`Meta` submodule strictly under `PaperLib.*`. -/
public def isAllowedMegatheoremModule (mod : Name) : Bool :=
  (`PaperLib).isPrefixOf mod &&
    mod != `PaperLib &&
    !(`PaperLib.Meta).isPrefixOf mod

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
      if isCompilerAuxSegment s then
        go p true
      else if stripped then
        some cur
      else
        none
    | .num p _ => go p true
    | .anonymous => none
  go n false

/-- Returns `true` when `declName` (or its same-module parent declaration if
`declName` is a compiler-synthesized proof/match/equational auxiliary without explicit
source ranges) carries `@[megatheorem]` or `@[megatheorem_corollary]`. -/
public def hasMegatheoremAllowance (env : Environment) (declName : Name) : Bool :=
  let privEnv := env.setExporting false
  let allowed (d : Name) : Bool := hasMegatheoremTag privEnv d || hasMegatheoremCorollaryTag privEnv d
  let sameModAllowed (p : Name) : Bool :=
    privEnv.getModuleIdxFor? p == privEnv.getModuleIdxFor? declName && allowed p
  if allowed declName then
    true
  else if (declRangeExt.find? privEnv declName).isSome || !isCompilerAuxDeclName declName then
    false
  else
    match stripCompilerAuxParent declName with
    | some parent => sameModAllowed parent || (privateToUserName? parent).any sameModAllowed
    | none => false

/-- Pure kernel-environment check resolving a private `<thm>.megatheoremAx` axiom
in a non-`Meta` `PaperLib.*` module to its paired `@[megatheorem]` theorem `Name`. -/
public def megatheoremTheoremOfAxiom? (env : Environment) (axName : Name) : Option Name := do
  guard (isPrivateName axName)
  let privEnv := env.setExporting false
  let .axiomInfo axVal ← privEnv.find? axName
    | none
  let axMod := declOwningModule privEnv axName
  guard (isAllowedMegatheoremModule axMod)
  let .str thmName "megatheoremAx" ← privateToUserName? axName
    | none
  guard (axName == mkPrivateNameCore axMod (.str thmName "megatheoremAx"))
  let .thmInfo thmVal ← privEnv.find? thmName
    | none
  guard (privEnv.getModuleIdxFor? thmName == privEnv.getModuleIdxFor? axName)
  guard (hasMegatheoremTag privEnv thmName)
  guard (thmVal.levelParams == axVal.levelParams && thmVal.type == axVal.type)
  guard (thmVal.value == mkConst axName (axVal.levelParams.map mkLevelParam))
  return thmName

/-- Returns `true` iff `axName` is a valid `megatheorem`-elaborated kernel axiom in `env`. -/
public def isValidMegatheoremAxiom (env : Environment) (axName : Name) : Bool :=
  (megatheoremTheoremOfAxiom? env axName).isSome

/-- Elaborates `megatheorem foo <sig>` into a monomorphic `private axiom foo.megatheoremAx <sig>`
plus `@[megatheorem] theorem foo <sig>` backed by that private axiom. -/
elab doc?:(docComment)? attrs?:(Parser.Term.attributes)? ("public ")?
    "megatheorem " id:declId sig:declSig : command => do
  let env0 ← getEnv
  let mainMod := env0.mainModule
  if mainMod == `Papers || (`Papers).isPrefixOf mainMod then
    throwError "`megatheorem` is forbidden in `Papers.*`; declare canonical missing pillars in `PaperLib.*`."
  unless isAllowedMegatheoremModule mainMod do
    throwError m!"`megatheorem` is forbidden in `{mainMod}`; declare canonical missing pillars in a non-`Meta` `PaperLib.*` module."
  let (rawId, _) := expandDeclIdCore id
  let axShort := rawId ++ `megatheoremAx
  let axIdent := mkIdentFrom id axShort
  let axDeclId ← match id with
    | `(Parser.Command.declId| $_:ident $[.{$us,*}]?) =>
      `(Parser.Command.declId| $axIdent $[.{$us,*}]?)
    | _ => throwUnsupportedSyntax
  let numErrors0 := (← get).messages.toList.countP (·.severity == .error)
  try
    elabCommand (← `(command| $[$doc?]? private axiom $axDeclId $sig))
    if (← get).messages.toList.countP (·.severity == .error) > numErrors0 then
      setEnv env0
      return
    let currNs ← getCurrNamespace
    let env ← getEnv
    let privAxName := mkPrivateName env (currNs ++ axShort)
    let some (.axiomInfo axVal) := env.find? privAxName
      | throwError m!"internal error: failed to locate private axiom `{privAxName}`"
    let thmName := currNs ++ rawId
    liftCoreM do
      let propOk ← MetaM.run' (isProp axVal.type)
      unless propOk do
        throwErrorAt sig
          m!"megatheorem `{thmName}` must have a `Prop` target type, got `{axVal.type}`"
      addDecl <| .thmDecl {
        name := thmName
        levelParams := axVal.levelParams
        type := axVal.type
        value := mkConst privAxName (axVal.levelParams.map mkLevelParam)
      }
      megatheoremAttr.setTag thmName
    addDeclarationRangesFromSyntax thmName (← getRef) id
    liftTermElabM do
      addDocString' thmName id doc?
      if let some attrs := attrs? then
        let attrInsts ← elabDeclAttrs attrs
        for inst in attrInsts do
          if isForbiddenMegatheoremAttr inst.name then
            throwErrorAt attrs
              m!"`@[{inst.name}]` is forbidden on `megatheorem {thmName}` to prevent \
                silent megatheorem contagion."
        Term.applyAttributes thmName attrInsts
    if (← get).messages.toList.countP (·.severity == .error) > numErrors0 then
      setEnv env0
      return
  catch e =>
    setEnv env0
    throw e

end
