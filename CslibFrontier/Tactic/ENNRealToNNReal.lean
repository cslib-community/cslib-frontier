/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Finiteness
public meta import Lean.Elab.Tactic.Location

/-!
# Reading a finite `ℝ≥0∞` statement in `ℝ≥0`

`ennreal_to_nnreal` transfers `ℝ≥0∞` goals and hypotheses (`≤`, `=`) into `ℝ≥0`, proving
finiteness side conditions with `finiteness` and pushing `ENNReal.toNNReal` through `+`, `*`, `∑`,
`^`, `⁻¹`, `/`, numerals and casts. Optional `[defs…]` lemmas are forwarded to the `simp` step
(for instance `ennreal_to_nnreal [Game.succProbability] using hle`).

## Main definitions

* `ennreal_to_nnreal`, `ennreal_to_nnreal [defs…] at h₁ h₂ ⊢`, `ennreal_to_nnreal [defs…] using e`
-/

public section

attribute [aesop (rule_sets := [finiteness]) unsafe 50% apply] NeZero.natCast_ne

namespace Cslib.Tactic.ENNRealToNNReal

/-- An indicator of a finite value is finite, as a `finiteness` rule. -/
@[aesop (rule_sets := [finiteness]) unsafe 75% apply]
theorem indicator_ne_top {α : Type*} {s : Set α} {f : α → ENNReal} {a : α} (hf : f a ≠ ⊤) :
    s.indicator f a ≠ ⊤ :=
  ne_top_of_le_ne_top hf (Set.indicator_le_self' (fun _ _ => zero_le) a)

end Cslib.Tactic.ENNRealToNNReal

end

public meta section

namespace Cslib.Tactic.ENNRealToNNReal

open Lean Meta Elab Tactic

/-- Discharges `x ≠ ∞` side conditions (including under binders) for `ennreal_to_nnreal` via
`finiteness`, turning failures into ordinary errors so `simp` never admits an unproved goal. -/
syntax (name := ennrealNNRealSide) "ennreal_to_nnreal_side" : tactic

elab_rules : tactic
  | `(tactic| ennreal_to_nnreal_side) => do
    let (_, goal) ← (← getMainGoal).intros
    let proof ← goal.withContext do
      let type ← instantiateMVars (← goal.getType)
      withNewMCtxDepth do
        let inner ← mkFreshExprSyntheticOpaqueMVar type
        let rest ← try
          Tactic.run inner.mvarId! (withoutRecover (evalTactic (← `(tactic| finiteness))))
        catch _ => throwError "ennreal_to_nnreal: side condition not found"
        unless rest.isEmpty do
          throwError "ennreal_to_nnreal: side condition not found"
        instantiateMVars inner
    goal.assign proof
    replaceMainGoal []

private inductive Rel where | le | eq

private def matchRel? (e : Expr) : MetaM (Option (Rel × Expr × Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  let ifENNReal (α : Expr) (r : Rel × Expr × Expr) : MetaM (Option (Rel × Expr × Expr)) :=
    return if (← whnfR α).isConstOf ``ENNReal then some r else none
  match_expr e with
  | LE.le α _ a b => ifENNReal α (.le, a, b)
  | Eq α a b => ifENNReal α (.eq, a, b)
  | _ => return none

/-- Prove `e ≠ ∞` with `finiteness` inside `withNewMCtxDepth` and `withoutRecover`. On failure,
reports the remaining `finiteness_nonterminal` goals under `tacticName`. -/
protected def proveNeTop (tacticName : String) (e : Expr) : TacticM Expr := do
  let top ← mkAppOptM ``Top.top #[some (mkConst ``ENNReal), none]
  let type ← mkAppM ``Ne #[e, top]
  let saved ← saveState
  try
    withNewMCtxDepth do
      let goal ← mkFreshExprSyntheticOpaqueMVar type
      let rest ← Tactic.run goal.mvarId! (withoutRecover (evalTactic (← `(tactic| finiteness))))
      unless rest.isEmpty do throwError "unsolved goals"
      instantiateMVars goal
  catch _ =>
    saved.restore
    let left ← withNewMCtxDepth do
      let goal ← mkFreshExprSyntheticOpaqueMVar type
      let rest ← try
        Tactic.run goal.mvarId! (withoutRecover (evalTactic (← `(tactic| finiteness_nonterminal))))
      catch _ => pure [goal.mvarId!]
      rest.mapM fun g => g.withContext do
        addMessageContext m!"{indentExpr (← instantiateMVars (← g.getType))}"
    saved.restore
    throwError "{tacticName}: could not show that{indentExpr e}\nis finite. \
      `finiteness` is left with{MessageData.joinSep left ""}\n\
      Add the missing fact as a hypothesis, or register it as a `finiteness` rule."

private def transferGoal : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (rel, a, b) ← matchRel? (← goal.getType) | return false
  let lem := match rel with
    | .le => ``ENNReal.toNNReal_le_toNNReal
    | .eq => ``ENNReal.toNNReal_eq_toNNReal_iff'
  let iff ← mkAppM lem #[← ENNRealToNNReal.proveNeTop "ennreal_to_nnreal" a,
    ← ENNRealToNNReal.proveNeTop "ennreal_to_nnreal" b]
  let some (target, _) := (← inferType iff).iff? | throwError "ennreal_to_nnreal: internal error"
  let new ← mkFreshExprSyntheticOpaqueMVar target (← goal.getTag)
  goal.assign (← mkAppM ``Iff.mp #[iff, new])
  replaceMainGoal [new.mvarId!]
  return true

private def transferHyp (fvarId : FVarId) : TacticM Bool := withMainContext do
  let h := mkFVar fvarId
  let some (rel, _, b) ← matchRel? (← fvarId.getType) | return false
  let proof ← match rel with
    | .le => mkAppM ``ENNReal.toNNReal_mono #[← ENNRealToNNReal.proveNeTop "ennreal_to_nnreal" b, h]
    | .eq => mkCongrArg (mkConst ``ENNReal.toNNReal) h
  replaceMainGoal [(← (← getMainGoal).replace fvarId proof none).mvarId]
  return true

private def run (extra : Array (TSyntax ``Parser.Tactic.simpLemma))
    (loc : Option (TSyntax ``Parser.Tactic.location)) (failIfUnchanged : Bool) :
    TacticM Unit := withMainContext do
  let mut changed := false
  let (hyps, type) ← match expandOptLocation (mkOptionalNode loc) with
    | .wildcard => throwError "ennreal_to_nnreal: `at *` is not supported; name the hypotheses"
    | .targets hyps type => pure (hyps, type)
  for hyp in hyps do
    if ← transferHyp (← getFVarId hyp) then changed := true
  if type then
    if ← transferGoal then changed := true
  let before ← getUnsolvedGoals
  evalTactic (← `(tactic|
    simp -failIfUnchanged (disch := ennreal_to_nnreal_side) only
      [ENNReal.toNNReal_add, ENNReal.toNNReal_mul, ENNReal.toNNReal_sum,
       ENNReal.toNNReal_pow, ENNReal.toNNReal_inv, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
       ENNReal.toNNReal_ofNat, ENNReal.toNNReal_one, ENNReal.toNNReal_zero, ENNReal.toNNReal_coe,
       $extra,*] $[$loc]?))
  if failIfUnchanged && !changed && before == (← getUnsolvedGoals) then
    throwError "ennreal_to_nnreal made no progress: no `ℝ≥0∞` relation to transfer and no \
      `toNNReal` to push (check that every summand under `toNNReal` is known finite)."

/-- Transfer `ℝ≥0∞` relations (`≤`, `=`) to `ℝ≥0` via `finiteness` and push `ENNReal.toNNReal`
through `+`, `*`, `∑`, `^`, `⁻¹`, `/`, numerals and casts; optional `[defs…]` lemmas are forwarded
to `simp`, and `using e` transfers and closes the goal with `e`. -/
syntax (name := ennrealToNNReal) "ennreal_to_nnreal"
  (" [" Parser.Tactic.simpLemma,* "]")? (Parser.Tactic.location)? : tactic

@[tactic_alt ennrealToNNReal]
syntax (name := ennrealToNNRealUsing) "ennreal_to_nnreal"
  (" [" Parser.Tactic.simpLemma,* "]")? " using " term : tactic

elab_rules : tactic
  | `(tactic| ennreal_to_nnreal $[ [ $extra,* ] ]? $[$loc]?) =>
    run (extra.map (·.getElems) |>.getD #[]) loc true

elab_rules : tactic
  | `(tactic| ennreal_to_nnreal $[ [ $extra,* ] ]? using $e) => do
    let h := mkIdent (← mkFreshUserName `h)
    evalTactic (← `(tactic| have $h:ident := $e))
    run (extra.map (·.getElems) |>.getD #[]) (← `(Parser.Tactic.location| at $h:ident ⊢)) false
    evalTactic (← `(tactic| exact $h))

end Cslib.Tactic.ENNRealToNNReal

end
