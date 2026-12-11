/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Lean.Elab.Tactic

/-!
# Option matches as eliminators

`fun_prop` cannot see through a `match`: its auxiliary matcher is a constant of the defining
function, and it does not reduce on a stuck discriminant. Rules are therefore stated for
`Option.elim`. The tactic `option_match_to_elim` rewrites non-dependent option `match` expressions
and option combinators in the goal, under binders and nested, to `Option.elim`, so that a definition
written with `match` or `do` notation needs no separate statement in terms of tests and defaults.

Supported forms:

* non-dependent `match` expressions on one or more `Option` discriminants (with alternatives in any
  order), including irrefutable tuple or structure patterns (`some (a, b)`, `some ⟨a, b⟩`), whose
  bindings reduce to projections on the `Option.elim` payload;
* `Option.bind`, monadic `Bind.bind` on `Option` (`do let x ← o; …`), `Option.any`, `Option.isNone`,
  `Option.filter`, and `Option.toList`;
* `Option.map` unfolds to a supported `match` via `unfold Option.map` while preserving direct
  `Option.map` applications for `optionMapWithInput`.

Dependent matches and alternatives that match refutable payload constructors (such as `some true`
or `some (.inl x)`) are left unchanged.

This module also provides shared metaprogramming helpers reused by `SumMatch` (`eqByDiscrCases`,
`isDependentMotive`, `runMatchToElim`) and speculative tactic probing (`runCleanProbe?`).
-/

public meta section

namespace Cslib.Tactic

open Lean Meta Elab Tactic

/-- Run a speculative `TacticM` probe `act`, rolling back both `Tactic.SavedState` and
`Core.State.messages` whenever `act` throws, logs an error message, or fails `check` (e.g. when
`elabByTactic` logs an error and synthesizes `sorryAx` without throwing). When `restoreOnSuccess`
is `true`, restores both state and messages even after returning `some res`. -/
protected def runCleanProbe? {α : Type} (check : α → MetaM Bool) (act : TacticM α)
    (restoreOnSuccess : Bool := false) : TacticM (Option α) := do
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let res ← Term.withoutErrToSorry act
    let probeMsgs ← Core.getMessageLog
    if probeMsgs.hasErrors || !(← check res) then
      saved.restore
      Core.setMessageLog savedMsgs
      return none
    if restoreOnSuccess then
      saved.restore
      Core.setMessageLog savedMsgs
    else
      Core.setMessageLog (savedMsgs ++ probeMsgs)
    return some res
  catch _ =>
    saved.restore
    Core.setMessageLog savedMsgs
    return none

/-- Close `lhs = rhs` by `rfl` after splitting generalized discriminants, optionally enqueueing
extra sub-fields per case up to an optional depth bound. -/
private partial def closeByDiscrCases (extraFields : CasesSubgoal → MetaM (List FVarId))
    (depth? : Option Nat) (goal : MVarId) : List FVarId → MetaM Unit
  | [] => goal.refl
  | fv :: rest => do
    try
      goal.refl
    catch _ =>
      if depth? == some 0 then goal.refl
      else
        let nextDepth? := depth?.map (· - 1)
        for sub in ← goal.cases fv do
          let rest' := rest.filterMap fun id =>
            match sub.subst.get id with
            | .fvar id' => some id'
            | _ => none
          let extra ← extraFields sub
          closeByDiscrCases extraFields nextDepth? sub.mvarId (extra ++ rest')

/-- Prove `lhs = rhs` by case analysis on discriminants matching `isTargetDiscr`. Runs at default
transparency because `simp`'s reducible transparency does not unfold `Option.elim`/`Sum.elim`. -/
protected def eqByDiscrCases (isTargetDiscr : Expr → MetaM Bool)
    (lhs rhs : Expr) (discrs : Array Expr)
    (extraFields : CasesSubgoal → MetaM (List FVarId) := fun _ => pure [])
    (depth? : Option Nat := none) : MetaM Expr := withDefault do
  let targetDiscrs ← discrs.filterM isTargetDiscr
  let goal ← mkFreshExprMVar (← mkEq lhs rhs)
  let (fvars, generalized) ← goal.mvarId!.generalize (targetDiscrs.map fun d => { expr := d })
  closeByDiscrCases extraFields depth? generalized fvars.toList
  instantiateMVars goal

/-- Check whether a matcher motive depends on any of its abstracted discriminant binders. -/
protected def isDependentMotive (motive : Expr) : MetaM Bool :=
  lambdaTelescope motive fun xs body =>
    xs.anyM fun x => do
      return body.containsFVar x.fvarId! ||
        (← xs.anyM fun y => return (← inferType y).containsFVar x.fvarId!)

/-- Rewrite every subterm matched by `rewrite?` in the main goal using `Simp.main`, throwing
`noMatchMsg` when no subterm rewrites. -/
protected def runMatchToElim (rewrite? : Expr → MetaM (Option Simp.Result))
    (noMatchMsg : MessageData) (zeta : Bool := false) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let didRewrite ← IO.mkRef false
    let methods : Simp.Methods := {
      pre := fun e => do
        match ← rewrite? e with
        | some r =>
          didRewrite.set true
          return .visit r
        | none => return .continue }
    let cfg : Simp.Config := if zeta then {} else
      { Simp.neutralConfig with dsimp := false, zetaHave := false, letToHave := true }
    let (result, _) ← Simp.main target (← Simp.mkContext (config := cfg)) (methods := methods)
    if !(← didRewrite.get) then
      throwError noMatchMsg
    replaceMainGoal [← applySimpResultToTarget goal target result]

/-- Prove `lhs = rhs` by case analysis on the `Option` discriminants. -/
private def eqByOptionCases (lhs rhs : Expr) (discrs : Array Expr) : MetaM Expr :=
  Cslib.Tactic.eqByDiscrCases
    (fun d => return (← whnfR (← inferType d)).isAppOfArity ``Option 1)
    lhs rhs discrs

/-- Convert a non-dependent `MatcherApp` on `Option` discriminants into nested `Option.elim`
applications, using `reduceMatcher?` so structure and tuple patterns reduce to projections while
expressions inside branch bodies remain intact. -/
private partial def evalOptionMatcher? (m : MatcherApp) (idx : Nat)
    (fixedDiscrs : Array Expr) : MetaM (Option Expr) := do
  if idx > 0 then
    let candidate := fixedDiscrs ++ m.discrs.extract idx m.discrs.size
    if let .reduced res ← reduceMatcher? { m with discrs := candidate }.toExpr then
      return some res.headBeta
  if idx ≥ m.discrs.size then return none
  let discr := m.discrs[idx]!
  let .app (.const ``Option _) α ← whnfR (← inferType discr) | return none
  let some noneBr ← evalOptionMatcher? m (idx + 1) (fixedDiscrs.push (← mkNone α))
    | return none
  let some someFn ← withLocalDeclD `x α fun p => do
    let someTerm ← mkAppOptM ``Option.some #[α, p]
    if let some sb ← evalOptionMatcher? m (idx + 1) (fixedDiscrs.push someTerm) then
      return some (← mkLambdaFVars #[p] sb)
    return none
    | return none
  return some (← mkAppOptM ``Option.elim #[α, ← inferType noneBr, discr, noneBr, someFn])

/-- The `Option.elim` form of `Option.bind`, monadic `Bind.bind` on `Option`, `Option.any`,
`Option.isNone`, `Option.filter`, `Option.toList`, or a non-dependent `match` on `Option`
discriminants, with its proof. -/
private def optionMatch? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Option.bind 4 then
    let #[α, β, discr, f] := e.getAppArgs | return none
    try
      let rhs ← mkAppOptM ``Option.elim #[α, ← inferType e, discr, ← mkNone β, f]
      return some { expr := rhs, proof? := some (← eqByOptionCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Bind.bind 6 then
    let #[monad, _, α, β, discr, f] := e.getAppArgs | return none
    unless (← whnfR monad).isConstOf ``Option do return none
    try
      let rhs ← mkAppOptM ``Option.elim #[α, ← inferType e, discr, ← mkNone β, f]
      return some { expr := rhs, proof? := some (← eqByOptionCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Option.any 3 then
    let #[α, p, discr] := e.getAppArgs | return none
    try
      let rhs ← mkAppOptM ``Option.elim #[α, mkConst ``Bool, discr, mkConst ``Bool.false, p]
      return some { expr := rhs, proof? := some (← eqByOptionCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Option.isNone 2 then
    let #[α, discr] := e.getAppArgs | return none
    try
      let falseFn ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (mkConst ``Bool.false)
      let rhs ← mkAppOptM ``Option.elim #[α, mkConst ``Bool, discr, mkConst ``Bool.true, falseFn]
      return some { expr := rhs, proof? := some (← eqByOptionCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Option.filter 3 then
    let #[α, p, discr] := e.getAppArgs | return none
    try
      let optα ← inferType e
      let noneVal ← mkNone α
      let filtFn ← withLocalDeclD `x α fun x => do
        let someX ← mkAppOptM ``Option.some #[α, x]
        let cond ← mkEq (mkApp p x) (mkConst ``Bool.true)
        let iteExpr ← mkAppM ``ite #[cond, someX, noneVal]
        mkLambdaFVars #[x] iteExpr
      let rhs ← mkAppOptM ``Option.elim #[α, optα, discr, noneVal, filtFn]
      return some { expr := rhs, proof? := some (← eqByOptionCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Option.toList 2 then
    let #[α, discr] := e.getAppArgs | return none
    try
      let nil ← mkAppOptM ``List.nil #[α]
      let consFn ← withLocalDeclD `x α fun x => do
        mkLambdaFVars #[x] (← mkAppOptM ``List.cons #[α, x, nil])
      let rhs ← mkAppOptM ``Option.elim #[α, ← inferType e, discr, nil, consFn]
      return some { expr := rhs, proof? := some (← eqByOptionCases e rhs #[discr]) }
    catch _ => return none
  let some m ← matchMatcherApp? e | return none
  unless m.discrs.size ≥ 1 && m.alts.size ≥ 2 && m.remaining.isEmpty do return none
  unless (← whnfR (← inferType m.discrs[0]!)).isAppOfArity ``Option 1 do return none
  if ← Cslib.Tactic.isDependentMotive m.motive then return none
  try
    let some rhs ← withDefault (evalOptionMatcher? m 0 #[]) | return none
    return some { expr := rhs, proof? := some (← eqByOptionCases e rhs m.discrs) }
  catch _ => return none

/-- Rewrite every supported non-dependent `Option` match, `Option.bind`, monadic `Bind.bind` on
`Option`, `Option.any`, `Option.isNone`, `Option.filter`, and `Option.toList` in the goal to
`Option.elim`, optionally preserving literal `let` bindings when `zeta` is `false`. -/
meta def runOptionMatchToElim (zeta : Bool := true) : TacticM Unit :=
  Cslib.Tactic.runMatchToElim optionMatch? m!"option_match_to_elim: no option match in the goal"
    (zeta := zeta)

/-- Rewrite every supported non-dependent `Option` match, `Option.bind`, monadic `Bind.bind` on
`Option`, `Option.any`, `Option.isNone`, `Option.filter`, and `Option.toList` in the goal to
`Option.elim`. -/
syntax (name := optionMatchToElim) "option_match_to_elim" : tactic

@[inherit_doc optionMatchToElim]
elab_rules : tactic | `(tactic| option_match_to_elim) => runOptionMatchToElim

end Cslib.Tactic
