module

public meta import Batteries.Tactic.Lint.Basic
public meta import PaperLib.Meta.Linter.Common
public meta import Lean.Linter.Basic
public meta import Lean.Meta.Match.MatcherInfo

/-!
# `PaperLib.Meta.Linter.SorryStatement`

Warns on non-`Prop` `sorry` terms or tactics affecting declaration data or
statements. Drops the unused `public import Mathlib.Tactic.Lemma` dependency and
registers `@[env_linter] public def sorryStatement` so `lake exe runLinter`
checks every compiled declaration with zero library-header `Meta` imports.
-/

public meta section

open Lean Elab Meta Command Linter
open Term PrettyPrinter Delaborator SubExpr

/-- The `sorryStatement` linter option. -/
register_option linter.sorryStatement : Bool := {
  defValue := true
  descr :=
    "if true, adds a warning message whenever a non-Prop sorry appears in the data of a declaration"
}

open Batteries.Tactic.Lint in
/-- Post-build environment linter flagging any declaration whose type signature
contains `sorryAx`, or any non-`Prop` definition whose value contains `sorryAx`. -/
@[env_linter] public def sorryStatement : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No declarations with sorryAx in types or non-Prop data"
  errorsFound := "FOUND declarations with sorryAx in types or non-Prop data"
  test declName := withoutExporting do
    let env ← getEnv
    let userName := privateToUserName declName
    if userName.isInternalDetail || env.isAutoDecl declName ||
        Lean.isAuxRecursor env declName || Lean.isNoConfusion env declName ||
        Lean.isRecCore env declName || Lean.Meta.isMatcherCore env declName then
      return none
    let some cinfo := env.find? declName | return none
    if cinfo.type.hasSorry then
      return m!"declaration type signature contains `sorry`"
    if let some val := cinfo.value? (allowOpaque := true) then
      if val.hasSorry then
        let tyIsProp ← isProp cinfo.type
        if !tyIsProp then
          return m!"non-Prop declaration value contains `sorry`"
    return none

/-- Accumulated non-`Prop` `sorry` syntax nodes found during traversal. -/
structure SorryStatement.State where
  /-- Collected `sorry` syntax nodes located outside `Prop` terms. -/
  results : Array Syntax
deriving Inhabited

/-- Local traversal state tracking whether an enclosing node is inside a `Prop`. -/
structure SorryStatement.Context where
  /-- Whether traversal is currently underneath a `Prop`-typed expression. -/
  inProp : Bool := false
deriving Inhabited

/-- Monad used by the `sorryStatement` linter. -/
abbrev SorryStatementM := StateT SorryStatement.State CommandElabM

/-- Collects syntax nodes for non-`Prop` `sorry` occurrences inside `info`. -/
partial def getSorries (info : InfoTree) : SorryStatementM Unit :=
  StateT.run' (Lean.Elab.InfoTree.visitStateOf SorryStatement.Context visit info) default
where
  handleSorry (stx : Syntax) :
      StateT SorryStatement.Context SorryStatementM Unit := do
    modifyThe SorryStatement.State fun s =>
      { results := s.results.push stx }
  visit (ctx : ContextInfo) (info : Info) (_ : PersistentArray InfoTree) :
      StateT SorryStatement.Context SorryStatementM Unit := do
    if (← get).inProp then return
    match info with
    | .ofTacticInfo tacInfo =>
      let goalIsNonProp ← tacInfo.goalsBefore.mapM fun mvarId => do
        let some metaCtx := tacInfo.mctxBefore.decls.find? mvarId
          | throwError "No local context!"
        let isNonProp ← ctx.runMetaMInCommandElabM metaCtx.lctx
          <| notM <| Lean.Meta.isProp metaCtx.type
        return (mvarId, isNonProp)
      let notAllProps := goalIsNonProp.any Prod.snd
      let goalIsNonProp := Std.HashMap.ofList goalIsNonProp
      if !notAllProps then
        modify fun state ↦ { state with inProp := true }
        return
      match tacInfo.stx with
      | `(tactic| sorry) => do
        for mvarId in tacInfo.goalsBefore do
          if tacInfo.goalsAfter.contains mvarId then
            continue
          if goalIsNonProp[mvarId]! then
            handleSorry tacInfo.stx
            return
      | _ => pure ()
    | .ofTermInfo termInfo =>
      match termInfo.stx with
      | `(term| sorry) =>
        let isProp ← ctx.runMetaMInCommandElabM termInfo.lctx do
          let some expr := termInfo.expectedType? |
            return false
          Lean.Meta.isProp expr
        if !isProp then
          handleSorry termInfo.stx
      | _ =>
        let isProp ← ctx.runMetaMInCommandElabM termInfo.lctx do
          let some expr := termInfo.expectedType? |
            return false
          Lean.Meta.isProp expr
        if isProp then
          modify fun state ↦ { state with inProp := true }
    | _ => pure ()

/-- Finds non-`Prop` sorries that affect declaration data or statements. -/
def sorryStatementLinter : Linter where
  run := withSetOptionIn fun _stx ↦ do
    unless getLinterValue linter.sorryStatement (← getLinterOptions) do return
    let trees := (← getInfoState).substituteLazy.get.trees
    for t in trees do
      let (_, srs) ← (getSorries t).run default
      for sorryStx in srs.results do
        Linter.logLintIf linter.sorryStatement sorryStx "Non-Prop sorry in statement"

initialize addLinter sorryStatementLinter

end
