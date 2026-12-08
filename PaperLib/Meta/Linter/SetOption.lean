module

public meta import PaperLib.Meta.Linter.Common

/-!
# `PaperLib.Meta.Linter.SetOption`

Syntax linter rejecting `set_option` usage across commands, terms, and tactics
unless the option is in `allowedOptions`. Prevents bypassing linters or raising
resource limits in formalization modules.
-/

public meta section

open Lean Elab Meta Command Linter

/-- Warns when `set_option` is used anywhere in a command, term, or tactic. -/
partial def setOptionLinter : Linter where
  run stx := checkStx stx
where
  -- Agents are not allowed to add to this list. Only human maintainers.
  allowedOptions : List Name := [`linter.checkUnivs]

  isTrueVal : Option Syntax → Bool
    | some (.atom _ "true") => true
    | some stx => stx.getNumArgs == 1 && (stx[0]! matches .atom _ "true")
    | none => false

  checkOpt (opt : Syntax) (val? : Option Syntax) : CommandElabM Unit := do
    let optName := opt.getId.eraseMacroScopes
    if !allowedOptions.contains optName then
      logWarningAt opt m!"Usage of `set_option` with '{optName}' is forbidden."
    else if optName == `linter.checkUnivs && !isTrueVal val? then
      logWarningAt (val?.getD opt)
        m!"Usage of `set_option linter.checkUnivs` is only allowed with `true`."

  checkStx (s : Syntax) : CommandElabM Unit := do
    match s with
    | `(command| set_option $opt:ident $val)
    | `(term| set_option $opt:ident $val in $_)
    | `(tactic| set_option $opt:ident $val in $_) =>
      checkOpt opt (some val)
    | `(command| set_option $opt:ident $val in $cmd) =>
      checkOpt opt (some val)
      checkStx cmd
      return
    | _ =>
      if s.getKind.toString.endsWith "set_option" && s[1]?.any (·.isIdent) then
        checkOpt s[1]! s[2]?
    for arg in s.getArgs do
      checkStx arg

initialize addLinter setOptionLinter
