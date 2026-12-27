/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

public meta import CslibFrontierCheck.Witness
public meta import Lean.Elab.Command
public meta import Lean.Meta.Eval
public meta import Lean.Meta.Tactic.TryThis

/-!
# Interactive `#check_spec` and `#ablate_spec` commands

Runs `CslibFrontierCheck.checkSpec` and `CslibFrontierCheck.runAblation` inside Lean's
interpreter for interactive exploration, `TryThis` counterexample-witness export, and
single-flag ablation sweeps.

This module is strictly outside the audited `CslibFrontier` library (it uses `unsafe`
`Lean.Meta.evalExpr`) and is intentionally **not** imported by `CslibFrontierCheck.Main`.
All `Lean.*` imports are `meta` imports so `libLean` is never pulled into the runtime
closure of `cslib-frontier-check`. In `module`-system callers, import this file with
`import CslibFrontierCheck.Commands` (or `meta import`) and `meta import` the module
defining the specification being evaluated, because `Lean.Meta.evalExpr` runs at the
`meta` phase.

## Main definitions

* `#check_spec`: run `checkSpec` interactively, optionally suppressing the diff-trace
  (`no_trace`) or emitting a `TryThis` witness declaration (`export <name>`).
* `#ablate_spec`: sweep single-field `Bool` flips over a base configuration record and
  log a Markdown verdict table.
-/

public section

namespace CslibFrontierCheck.Commands

/-- Run `checkSpec` interactively on an `ExecSpec` and optional `CheckConfig`, logging
exact statistics and (on violation) a diff-trace. Passing `export <ident>` additionally
emits a `TryThis` suggestion defining the counterexample action trace or `(stem, loop)`
lasso pair (requires `Repr Act`). -/
syntax (name := checkSpecCmd)
  "#check_spec " str ppSpace term:max (" with " term:max)?
    (ppSpace &"no_trace")? (ppSpace &"export" ppSpace ident)? : command

/-- Run an ablation sweep over a base configuration record and a list of `Bool` fields to
flip one at a time, logging a Markdown verdict table. -/
syntax (name := ablateSpecCmd)
  "#ablate_spec " term:max ppSpace &"config" ppSpace term:max
    ppSpace &"base" ppSpace term:max ppSpace &"flip" " [" ident,* "]" : command

end CslibFrontierCheck.Commands

end

public meta section

namespace CslibFrontierCheck.Commands

open Lean Elab Command Term Meta

/-- Elaborator for `#check_spec`. -/
@[command_elab checkSpecCmd]
unsafe def elabCheckSpec : CommandElab := fun stx => do
  match stx with
  | `(#check_spec $lbl:str $spec:term $[with $cfg:term]?
        $[no_trace%$nt]? $[export $expId:ident]?) =>
    let showTr : Term := if nt.isSome then mkIdent ``false else mkIdent ``true
    let cfgTerm : Term ← match cfg with
      | some c => pure c
      | none => `({})
    match expId with
    | none =>
      let runTerm : Term ←
        `(CslibFrontierCheck.evalCheck $lbl $spec $cfgTerm $showTr)
      let act ← liftTermElabM do
        let ioStr ← mkAppM ``IO #[mkConst ``String]
        let e ← elabTermEnsuringType runTerm ioStr
        synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        evalExpr (IO String) ioStr e
      logInfo (← liftIO act)
    | some id =>
      let declLit := Syntax.mkStrLit id.getId.toString
      let actTyStr ← liftTermElabM do
        let se ← elabTerm spec none
        synthesizeSyntheticMVarsNoPostponing
        let sty ← whnf (← instantiateMVars (← inferType se))
        match sty.app2? ``CslibFrontierCheck.ExecSpec with
        | some (_, actTy) =>
          let fmt ← withOptions (fun o => pp.fullNames.set o true) (ppExpr actTy)
          let s := fmt.pretty
          pure (if s.any Char.isWhitespace then s!"({s})" else s)
        | none => pure "_"
      let actTyLit := Syntax.mkStrLit actTyStr
      let runTerm : Term ←
        `(CslibFrontierCheck.evalCheckWitness $lbl $declLit $actTyLit $spec $cfgTerm $showTr)
      let act ← liftTermElabM do
        let optStr ← mkAppM ``Option #[mkConst ``String]
        let pairTy ← mkAppM ``Prod #[mkConst ``String, optStr]
        let ioTy ← mkAppM ``IO #[pairTy]
        let e ← elabTermEnsuringType runTerm ioTy
        synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        evalExpr (IO (String × Option String)) ioTy e
      let (report, snippet?) ← liftIO act
      logInfo report
      if let some snippet := snippet? then
        liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion stx
          { suggestion := .string snippet }
          (header := "Try this (counterexample witness):")
  | _ => throwUnsupportedSyntax

/-- Elaborator for `#ablate_spec`. -/
@[command_elab ablateSpecCmd]
unsafe def elabAblateSpec : CommandElab := fun stx => do
  match stx with
  | `(#ablate_spec $mkSpec:term config $mkCfg:term base $base:term flip [$fs:ident,*]) =>
    let mut elems : Array Term := #[← `(("base", $base))]
    for f in fs.getElems do
      let lbl := Syntax.mkStrLit s!"flip_{f.getId}"
      let entry ← `(($lbl, { $base with $f:ident := !($base).$f }))
      elems := elems.push entry
    let runTerm : Term ← `(CslibFrontierCheck.runAblation $mkSpec $mkCfg #[$elems,*])
    let act ← liftTermElabM do
      let ioStr ← mkAppM ``IO #[mkConst ``String]
      let e ← elabTermEnsuringType runTerm ioStr
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      evalExpr (IO String) ioStr e
    logInfo (← liftIO act)
  | _ => throwUnsupportedSyntax

end CslibFrontierCheck.Commands

end
