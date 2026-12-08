module

public meta import Batteries.Tactic.Lint.Basic
public meta import Lean.Util.CollectAxioms
public meta import PaperLib.Meta.Megatheorem

/-!
# `PaperLib.Meta.Linter.ForbidAxioms`

Environment linter forbidding raw `axiom` declarations, `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, and silent megatheorem contagion:
- Foundational axioms permitted everywhere: `{propext, Classical.choice, Quot.sound}`
  (or `{propext, Quot.sound}` for `@[constructive_zf]`).
- Valid `.megatheoremAx` axioms (elaborated by `megatheorem` in non-`Meta`
  `PaperLib.*` modules and verified directly in the kernel `Environment`):
  - Inside `PaperLib.*`, ONLY declarations carrying `@[megatheorem]` or
    `@[megatheorem_corollary]` may transitively reach a `.megatheoremAx`, keeping
    all unmarked `PaperLib` modules under standard Lean axioms.
  - Outside non-`Meta` `PaperLib.*` (including `Papers.*` and `PaperLib.Meta.*`),
    `@[megatheorem]` and `@[megatheorem_corollary]` are forbidden, while `Papers.*`
    theorems may freely use `PaperLib` megatheorems and corollaries (tracked
    automatically via `collectAxioms`).
-/

public meta section

open Lean

/-- Foundational axioms permitted across `PaperLib` and `Papers`.
`sorryAx` is deliberately excluded so any `sorry` fails `lake exe runLinter`
and `lake exe axioms`. -/
@[simp] public def allowedAxioms : Array Name :=
  #[`propext,
    `Classical.choice,
    `Quot.sound]

/-- Restricted axiom set permitted on declarations tagged `@[constructive_zf]`
(forbidding `Classical.choice` and all megatheorems). -/
@[simp] public def constructiveZfAllowedAxioms : Array Name :=
  #[`propext,
    `Quot.sound]

/-- Tag attribute marking constructive ZF declarations whose transitive axiom
cone must exclude `Classical.choice` (`axs ⊆ #[propext, Quot.sound]`). -/
public initialize constructiveZfAttr : TagAttribute ←
  registerTagAttribute `constructive_zf
    "Forbid Classical.choice in this declaration's transitive axiom cone."

/-- Returns `true` when `declName` carries the `@[constructive_zf]` attribute in `env`. -/
public def hasConstructiveZfTag (env : Environment) (declName : Name) : Bool :=
  constructiveZfAttr.hasTag env declName

/-- Returns forbidden global automation attributes (`simp`, `sr_*`, `push_cast` and other
forbidden `SimpExtension`s, `norm_cast`, `ext`, `csimp`, `grind`, `instance`) attached to
`declName` in `env`. -/
private def forbiddenAutomationAttrsOn (env : Environment) (declName : Name) : CoreM (Array Name) := do
  let mut bad : Array Name := #[]
  if (Meta.simpExtension.getState env).isLemma (.decl declName) then
    bad := bad.push `simp
  let simpMap ← Meta.simpExtensionMapRef.get
  for (attrName, ext) in simpMap.toList do
    if isForbiddenMegatheoremAttr attrName && !bad.contains attrName &&
        (ext.getState env).isLemma (.decl declName) then
      bad := bad.push attrName
  if (Meta.NormCast.normCastExt.up.getState env).isLemma (.decl declName) ||
      (Meta.NormCast.normCastExt.down.getState env).isLemma (.decl declName) ||
      (Meta.NormCast.normCastExt.squash.getState env).isLemma (.decl declName) then
    bad := bad.push `norm_cast
  if (Meta.Ext.extExtension.getState env).contains declName then
    bad := bad.push `ext
  if Compiler.hasCSimpAttribute env declName then
    bad := bad.push `csimp
  let gs := Meta.Grind.grindExt.getState env
  if gs.ematch.contains (.decl declName) || gs.inj.contains (.decl declName)
      || gs.extThms.contains declName then
    bad := bad.push `grind
  if Meta.isInstanceCore env declName then
    bad := bad.push `instance
  return bad

open Batteries.Tactic.Lint in
/-- Checks the transitive axioms of every declaration against `allowedAxioms`,
`constructiveZfAllowedAxioms`, and the `PaperLib` megatheorem anti-contagion rules. -/
@[env_linter, simp] public def forbidExtraAxioms : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No constants with extra axioms"
  errorsFound := "FOUND constants with extra axioms"
  test declName := withoutExporting do
    let env ← getEnv
    let declMod := declOwningModule env declName
    if !isAllowedMegatheoremModule declMod &&
        (hasMegatheoremTag env declName || hasMegatheoremCorollaryTag env declName) then
      return m!"`{declName}` in `{declMod}` carries `@[megatheorem]` or \
        `@[megatheorem_corollary]`; canonical megatheorems and corollaries must live in \
        non-`Meta` `PaperLib.*` modules, never `{declMod}`"
    if isAllowedMegatheoremModule declMod && hasMegatheoremTag env declName then
      let badAttrs ← forbiddenAutomationAttrsOn env declName
      unless badAttrs.isEmpty do
        return m!"`{declName}` in `{declMod}` carries `@[megatheorem]` together with \
          forbidden automation attribute(s) `{badAttrs.toList}`; remove them to prevent \
          silent megatheorem contagion"
    let c ← getConstInfo declName
    match c with
    | .axiomInfo _ =>
      if allowedAxioms.contains declName || isValidMegatheoremAxiom env declName then
        return none
      return m!"`{declName}` is a forbidden raw `axiom`! Only foundational Lean axioms and \
        `megatheorem` declarations in non-`Meta` `PaperLib.*` modules are permitted"
    | .thmInfo _
    | .defnInfo _
    | .opaqueInfo _
    | .inductInfo _
    | .ctorInfo _
    | .recInfo _ =>
      let axs ← Lean.collectAxioms declName
      if hasConstructiveZfTag env declName then
        unless !axs.all (constructiveZfAllowedAxioms.contains ·) do return none
        return m!"`{declName}` is tagged `@[constructive_zf]` but uses axioms `{axs}` \
          (only `{constructiveZfAllowedAxioms}` allowed)"
      let extra := axs.filter (!allowedAxioms.contains ·)
      if extra.isEmpty then
        return none
      let invalid := extra.filter (!isValidMegatheoremAxiom env ·)
      unless invalid.isEmpty do
        return m!"`{declName}` uses forbidden axiom(s) `{invalid}` \
          (full axiom cone: `{axs}`)"
      let inHorizon := declMod == `PaperLib || (`PaperLib).isPrefixOf declMod
      if inHorizon && !hasMegatheoremAllowance env declName then
        return m!"`{declName}` in `{declMod}` depends on megatheorem axiom(s) `{extra}` \
          without `@[megatheorem_corollary]`! Unmarked `PaperLib` declarations must \
          stay under standard Lean axioms; either prove `{declName}` unconditionally or \
          mark intentional megatheorem consequences `@[megatheorem_corollary]`"
      return none
    | _ => return none

end
