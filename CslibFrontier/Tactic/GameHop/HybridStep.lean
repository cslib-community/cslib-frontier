/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Tactic.GameHop

/-!
# Tactic for hybrid telescoping game hops

Many cryptographic reductions replace `q` instances one at a time along a hybrid family
`H : ℕ → Game` (or `H : Fin (q + 1) → Game`), bounding `Game.advantage (H 0) (H q)` by the sum of
adjacent advantages `∑ i : Fin q, Game.advantage (H i.val) (H (i.val + 1))`, a per-step sum
`∑ i : Fin q, f i`, a uniform loss `q * ε`, or a uniformly sampled hybrid average
(`Game.advantage_hybrid_average`).

This module provides `hybrid_step` together with canonical `Fin q`, `Finset.range q`, `ℝ`-coerced,
`Fin (q + 1)`, and `CloseTo` telescope bridges built on `CslibFrontier/Crypto/Game/Hybrid.lean`:

* `hybrid_step`: infer the hybrid family `H` and step count `q` from the goal (including reversed
  `H q` / `H 0` endpoints, `ℝ≥0` / `ℝ` coercions, `Fin q` and `Finset.range q` sums, `q * ε`, and
  `advantage_hybrid_average`), closing exact telescope goals immediately or leaving a clean per-step
  subgoal.
* `hybrid_step H` / `hybrid_step H, q`: supply an explicit hybrid family `H` (and optional step
  count `q`), matching `H 0 = G₀` and `H q = G₁` (automatically simplifying `Game.hybridFamily_zero`
  and `Game.hybridFamily_self` or leaving clean endpoint equality subgoals when non-definitional).
* `hybrid_step [H [, q]] using h`: discharge the per-step subgoal using `h`, handling `Fin q` ↔
  `∀ i < q` conversion, `Game.advantage_comm` / `CloseTo.symm` symmetry, and `ℝ≥0 → ℝ` coercion.

## Main definitions

* `hybrid_step`: construct and discharge `q`-step hybrid telescoping bounds on `Game.advantage`,
  `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`,
  and `CloseTo` goals.

## Main results

* `Cslib.Crypto.Game.advantage_hybrid_le_fin_sum`,
  `Cslib.Crypto.Game.coe_advantage_hybrid_le_fin_sum`: `Fin q` and `ℝ`-coerced hybrid sum
  telescopes.
* `Cslib.Crypto.Game.advantage_hybrid_le_fin_sum_of_step`,
  `Cslib.Crypto.Game.coe_advantage_hybrid_le_fin_sum_of_step`,
  `Cslib.Crypto.Game.advantage_hybrid_le_range_sum_of_step`,
  `Cslib.Crypto.Game.coe_advantage_hybrid_le_range_sum_of_step`: per-step sum-bounded hybrid
  telescopes over `Fin q` and `Finset.range q`.
* `Cslib.Crypto.Game.advantage_hybrid_le_of_fin`,
  `Cslib.Crypto.Game.coe_advantage_hybrid_le_of_fin`: uniform `q * ε` hybrid bounds in `ℝ≥0` and
  `ℝ`.
* `Cslib.Crypto.Game.advantage_hybrid_fin_le_sum`,
  `Cslib.Crypto.Game.coe_advantage_hybrid_fin_le_sum`: `Fin (q + 1)`-indexed hybrid telescopes.
* `Cslib.Crypto.Game.closeTo_hybrid_le_range_sum`,
  `Cslib.Crypto.Game.closeTo_hybrid_le_fin_sum`,
  `Cslib.Crypto.Game.closeTo_hybrid_le_of_fin`: `CloseTo` hybrid telescopes.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- `Fin q`-indexed hybrid telescope: the advantage between `H 0` and `H q` is at most the sum of
adjacent advantages over `i : Fin q`. -/
theorem advantage_hybrid_le_fin_sum (H : ℕ → Game) (q : ℕ) :
    advantage (H 0) (H q) ≤ ∑ i : Fin q, advantage (H i.val) (H (i.val + 1)) :=
  (advantage_hybrid_le_sum H q).trans_eq
    (Fin.sum_univ_eq_sum_range (fun i => advantage (H i) (H (i + 1))) q).symm

/-- Real-valued `Finset.range q` hybrid telescope. -/
private theorem coe_advantage_hybrid_le_sum (H : ℕ → Game) (q : ℕ) :
    (advantage (H 0) (H q) : ℝ) ≤
      ∑ i ∈ Finset.range q, (advantage (H i) (H (i + 1)) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (advantage_hybrid_le_sum H q)
  simpa only [NNReal.coe_sum] using h

/-- Real-valued `Fin q`-indexed hybrid telescope. -/
theorem coe_advantage_hybrid_le_fin_sum (H : ℕ → Game) (q : ℕ) :
    (advantage (H 0) (H q) : ℝ) ≤ ∑ i : Fin q, (advantage (H i.val) (H (i.val + 1)) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (advantage_hybrid_le_fin_sum H q)
  simpa only [NNReal.coe_sum] using h

/-- Per-step `Fin q`-indexed hybrid telescope in `ℝ≥0`. -/
theorem advantage_hybrid_le_fin_sum_of_step (H : ℕ → Game) (q : ℕ) (f : Fin q → ℝ≥0)
    (hstep : ∀ i : Fin q, advantage (H i.val) (H (i.val + 1)) ≤ f i) :
    advantage (H 0) (H q) ≤ ∑ i : Fin q, f i :=
  (advantage_hybrid_le_fin_sum H q).trans (Finset.sum_le_sum fun i _ => hstep i)

/-- Per-step `Fin q`-indexed hybrid telescope in `ℝ`. -/
theorem coe_advantage_hybrid_le_fin_sum_of_step (H : ℕ → Game) (q : ℕ) (f : Fin q → ℝ)
    (hstep : ∀ i : Fin q, (advantage (H i.val) (H (i.val + 1)) : ℝ) ≤ f i) :
    (advantage (H 0) (H q) : ℝ) ≤ ∑ i : Fin q, f i :=
  (coe_advantage_hybrid_le_fin_sum H q).trans (Finset.sum_le_sum fun i _ => hstep i)

/-- Per-step `Finset.range q`-indexed hybrid telescope in `ℝ≥0`. -/
theorem advantage_hybrid_le_range_sum_of_step (H : ℕ → Game) (q : ℕ) (f : ℕ → ℝ≥0)
    (hstep : ∀ i < q, advantage (H i) (H (i + 1)) ≤ f i) :
    advantage (H 0) (H q) ≤ ∑ i ∈ Finset.range q, f i :=
  (advantage_hybrid_le_sum H q).trans
    (Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi))

/-- Per-step `Finset.range q`-indexed hybrid telescope in `ℝ`. -/
theorem coe_advantage_hybrid_le_range_sum_of_step (H : ℕ → Game) (q : ℕ) (f : ℕ → ℝ)
    (hstep : ∀ i < q, (advantage (H i) (H (i + 1)) : ℝ) ≤ f i) :
    (advantage (H 0) (H q) : ℝ) ≤ ∑ i ∈ Finset.range q, f i :=
  (coe_advantage_hybrid_le_sum H q).trans
    (Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi))

/-- Uniform `q * ε` hybrid bound in `ℝ≥0` from a `Fin q`-indexed per-step bound. -/
theorem advantage_hybrid_le_of_fin (H : ℕ → Game) (q : ℕ) (ε : ℝ≥0)
    (hstep : ∀ i : Fin q, advantage (H i.val) (H (i.val + 1)) ≤ ε) :
    advantage (H 0) (H q) ≤ (q : ℝ≥0) * ε :=
  advantage_hybrid_le H q ε fun i hi => hstep ⟨i, hi⟩

/-- Real-valued `q * ε` hybrid bound from a `Fin q`-indexed per-step bound. -/
theorem coe_advantage_hybrid_le_of_fin (H : ℕ → Game) (q : ℕ) (ε : ℝ)
    (hstep : ∀ i : Fin q, (advantage (H i.val) (H (i.val + 1)) : ℝ) ≤ ε) :
    (advantage (H 0) (H q) : ℝ) ≤ (q : ℝ) * ε := by
  refine (coe_advantage_hybrid_le_fin_sum_of_step H q (fun _ => ε) hstep).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Hybrid telescope for a `Fin (q + 1)`-indexed family of games in `ℝ≥0`. -/
theorem advantage_hybrid_fin_le_sum {q : ℕ} (H : Fin (q + 1) → Game) :
    advantage (H 0) (H (Fin.last q)) ≤ ∑ i : Fin q, advantage (H i.castSucc) (H i.succ) := by
  let G : ℕ → Game := fun k =>
    if hk : k ≤ q then H ⟨k, Nat.lt_succ_of_le hk⟩ else H (Fin.last q)
  have h0 : G 0 = H 0 := by simp only [G, Nat.zero_le, ↓reduceDIte]; rfl
  have hq : G q = H (Fin.last q) := by simp only [G, le_refl, ↓reduceDIte]; rfl
  rw [← h0, ← hq]
  refine (advantage_hybrid_le_fin_sum G q).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi1 : i.val ≤ q := Nat.le_of_lt i.isLt
  have hi2 : i.val + 1 ≤ q := i.isLt
  simp only [G, hi1, hi2, ↓reduceDIte]
  rfl

/-- Real-valued hybrid telescope for a `Fin (q + 1)`-indexed family of games. -/
theorem coe_advantage_hybrid_fin_le_sum {q : ℕ} (H : Fin (q + 1) → Game) :
    (advantage (H 0) (H (Fin.last q)) : ℝ) ≤
      ∑ i : Fin q, (advantage (H i.castSucc) (H i.succ) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (advantage_hybrid_fin_le_sum H)
  simpa only [NNReal.coe_sum] using h

/-- `Finset.range q`-indexed `CloseTo` hybrid telescope. -/
theorem closeTo_hybrid_le_range_sum {α : Type*} (H : ℕ → PMF α) (q : ℕ) (f : ℕ → ℝ≥0∞)
    (hstep : ∀ i < q, CloseTo (H i) (H (i + 1)) (f i)) :
    CloseTo (H 0) (H q) (∑ i ∈ Finset.range q, f i) := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)).trans (hstep k (Nat.lt_succ_self k))

/-- `Fin q`-indexed `CloseTo` hybrid telescope. -/
theorem closeTo_hybrid_le_fin_sum {α : Type*} (H : ℕ → PMF α) (q : ℕ) (f : Fin q → ℝ≥0∞)
    (hstep : ∀ i : Fin q, CloseTo (H i.val) (H (i.val + 1)) (f i)) :
    CloseTo (H 0) (H q) (∑ i : Fin q, f i) := by
  classical
  let f' : ℕ → ℝ≥0∞ := fun i => if h : i < q then f ⟨i, h⟩ else 0
  have h := closeTo_hybrid_le_range_sum H q f' fun i hi => by
    simpa only [f', hi, ↓reduceDIte] using hstep ⟨i, hi⟩
  refine h.mono (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f', i.isLt, ↓reduceDIte]

/-- Uniform `q * ε` `CloseTo` hybrid bound from a `Fin q`-indexed per-step bound. -/
theorem closeTo_hybrid_le_of_fin {α : Type*} (H : ℕ → PMF α) (q : ℕ) (ε : ℝ≥0∞)
    (hstep : ∀ i : Fin q, CloseTo (H i.val) (H (i.val + 1)) ε) :
    CloseTo (H 0) (H q) ((q : ℝ≥0∞) * ε) := by
  refine (closeTo_hybrid_le_fin_sum H q (fun _ => ε) hstep).mono (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Cslib.Crypto.Game

namespace Cslib.Tactic.GameHop.HybridStep

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability

private inductive GoalMode where
  | advNNReal
  | advReal
  | closeTo (α : Expr)

private structure ParsedGoal where
  mode : GoalMode
  lhs : Expr
  rhs : Expr
  bound : Expr

private meta def expandGameAbbrevs (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``Cslib.Crypto.Encryption.advantage ||
    n == ``Cslib.Crypto.Experiment.advantage ||
    n == ``Cslib.Crypto.Experiment.succProbability

private meta def defEqInst (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances <| isDefEq a b

private meta def parseGoal? (prop : Expr) : MetaM (Option ParsedGoal) := do
  let p0 ← expandGameAbbrevs prop
  let p := p0.cleanupAnnotations
  if p.isAppOfArity ``CloseTo 4 then
    let args := p.getAppArgs
    return some { mode := .closeTo args[0]!, lhs := args[1]!, rhs := args[2]!, bound := args[3]! }
  if p.isAppOfArity ``LE.le 4 then
    let args := p.getAppArgs
    let lhsLe := args[2]!.cleanupAnnotations
    let rhsLe := args[3]!.cleanupAnnotations
    if lhsLe.isAppOfArity ``Game.advantage 2 then
      let aargs := lhsLe.getAppArgs
      return some { mode := .advNNReal, lhs := aargs[0]!, rhs := aargs[1]!, bound := rhsLe }
    if lhsLe.isAppOfArity ``NNReal.toReal 1 then
      let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
      if inner.isAppOfArity ``Game.advantage 2 then
        let aargs := inner.getAppArgs
        return some { mode := .advReal, lhs := aargs[0]!, rhs := aargs[1]!, bound := rhsLe }
  return none

private meta def prepareGoal (goal : MVarId) : MetaM (MVarId × ParsedGoal) :=
  goal.withContext do
    let orig ← instantiateMVars (← goal.getType)
    let unfolded ← expandGameAbbrevs orig
    let mut curGoal := goal
    if unfolded != orig then
      curGoal ← curGoal.replaceTargetDefEq unfolded
    if let some info ← parseGoal? unfolded then
      return (curGoal, info)
    let p := unfolded.cleanupAnnotations
    if p.isAppOfArity ``LE.le 4 then
      let args := p.getAppArgs
      let lhsLe := args[2]!.cleanupAnnotations
      let rhsLe := args[3]!.cleanupAnnotations
      if lhsLe.isAppOfArity ``Game.succProbability 1 && rhsLe.isAppOfArity ``HAdd.hAdd 6 then
        let g₀ := lhsLe.getAppArgs[0]!
        let hargs := rhsLe.getAppArgs
        let s1 := hargs[4]!.cleanupAnnotations
        let s2 := hargs[5]!.cleanupAnnotations
        if s1.isAppOfArity ``Game.succProbability 1 then
          let g₁ := s1.getAppArgs[0]!
          let [g'] ← curGoal.apply (← mkAppOptM ``Game.succProbability_le_add_of_advantage_le
            #[some g₀, some g₁, some s2])
            | throwError "hybrid_step: unexpected subgoals reducing `Game.succProbability`"
          return (g', { mode := .advNNReal, lhs := g₀, rhs := g₁, bound := s2 })
        if s2.isAppOfArity ``Game.succProbability 1 then
          let g₁ := s2.getAppArgs[0]!
          let B := hargs[4]!
          let hComm ← mkAppM ``add_comm #[s2, B]
          let newRhs := (← inferType hComm).getAppArgs[1]!
          let hEq ← mkCongrArg (mkApp3 p.getAppFn args[0]! args[1]! lhsLe) (← mkEqSymm hComm)
          let gSwap ← curGoal.replaceTargetEq
            (mkApp4 p.getAppFn args[0]! args[1]! lhsLe newRhs) hEq
          let [g'] ← gSwap.apply (← mkAppOptM ``Game.succProbability_le_add_of_advantage_le
            #[some g₀, some g₁, some B])
            | throwError "hybrid_step: unexpected subgoals reducing `Game.succProbability`"
          return (g', { mode := .advNNReal, lhs := g₀, rhs := g₁, bound := B })
      if lhsLe.isAppOfArity ``NNReal.toReal 1 && rhsLe.isAppOfArity ``HAdd.hAdd 6 then
        let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
        if inner.isAppOfArity ``Game.succProbability 1 then
          let g₀ := inner.getAppArgs[0]!
          let hargs := rhsLe.getAppArgs
          let s1 := hargs[4]!.cleanupAnnotations
          let s2 := hargs[5]!.cleanupAnnotations
          if s1.isAppOfArity ``NNReal.toReal 1 &&
              s1.getAppArgs[0]!.cleanupAnnotations.isAppOfArity ``Game.succProbability 1 then
            let g₁ := s1.getAppArgs[0]!.cleanupAnnotations.getAppArgs[0]!
            let [g'] ← curGoal.apply (← mkAppOptM ``Game.coe_succProbability_le_add_of_advantage_le
              #[some g₀, some g₁, some s2])
              | throwError "hybrid_step: unexpected subgoals reducing `(succProbability : ℝ)`"
            return (g', { mode := .advReal, lhs := g₀, rhs := g₁, bound := s2 })
          if s2.isAppOfArity ``NNReal.toReal 1 &&
              s2.getAppArgs[0]!.cleanupAnnotations.isAppOfArity ``Game.succProbability 1 then
            let g₁ := s2.getAppArgs[0]!.cleanupAnnotations.getAppArgs[0]!
            let B := hargs[4]!
            let hComm ← mkAppM ``add_comm #[s2, B]
            let newRhs := (← inferType hComm).getAppArgs[1]!
            let hEq ← mkCongrArg (mkApp3 p.getAppFn args[0]! args[1]! lhsLe) (← mkEqSymm hComm)
            let gSwap ← curGoal.replaceTargetEq
              (mkApp4 p.getAppFn args[0]! args[1]! lhsLe newRhs) hEq
            let [g'] ← gSwap.apply (← mkAppOptM ``Game.coe_succProbability_le_add_of_advantage_le
              #[some g₀, some g₁, some B])
              | throwError "hybrid_step: unexpected subgoals reducing `(succProbability : ℝ)`"
            return (g', { mode := .advReal, lhs := g₀, rhs := g₁, bound := B })
    throwError "hybrid_step: expected a `Game.advantage`, `(Game.advantage : ℝ)`, \
      `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal\
      {indentExpr orig}"

private meta def GoalMode.itemType (m : GoalMode) : MetaM Expr :=
  match m with
  | .advNNReal | .advReal => return mkConst ``Game
  | .closeTo α => mkAppM ``PMF #[α]

private meta def rebuildGoalProp (mode : GoalMode) (L R B : Expr) : MetaM Expr :=
  match mode with
  | .advNNReal => do
    let adv ← mkAppM ``Game.advantage #[L, R]
    mkAppM ``LE.le #[adv, B]
  | .advReal => do
    let adv ← mkAppM ``Game.advantage #[L, R]
    let coeAdv := mkApp (mkConst ``NNReal.toReal) adv
    mkAppM ``LE.le #[coeAdv, B]
  | .closeTo α =>
    mkAppOptM ``CloseTo #[some α, some L, some R, some B]

private meta def flipGoal (goal : MVarId) (info : ParsedGoal) : MetaM (MVarId × ParsedGoal) :=
  goal.withContext do
    let newProp ← rebuildGoalProp info.mode info.rhs info.lhs info.bound
    let g' ← mkFreshExprSyntheticOpaqueMVar newProp (← goal.getTag)
    let prf ← match info.mode with
      | .advNNReal =>
        let hComm ← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs]
        mkAppM ``Eq.trans_le #[hComm, g']
      | .advReal =>
        let hComm ← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs]
        let hCoeComm ← mkCongrArg (mkConst ``NNReal.toReal) hComm
        mkAppM ``Eq.trans_le #[hCoeComm, g']
      | .closeTo _ =>
        mkAppM ``CloseTo.symm #[g']
    goal.assign prf
    return (g'.mvarId!, { info with lhs := info.rhs, rhs := info.lhs })

private meta def runCleanProbe? {α : Type} (check : α → MetaM Bool) (act : TacticM α) :
    TacticM (Option α) := do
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
    Core.setMessageLog (savedMsgs ++ probeMsgs)
    return some res
  catch _ =>
    saved.restore
    Core.setMessageLog savedMsgs
    return none

private meta def tryElabStandalone? (stx : Syntax) : TacticM (Option (Expr × Expr)) :=
  runCleanProbe?
    (fun (e, ty) => pure (!e.hasSorry && !ty.hasSorry && !e.hasExprMVar && !ty.hasExprMVar))
    do
      let v ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars v
      let ty ← instantiateMVars (← inferType e)
      return (e, ty)

/-! ### Recognizing bound shapes (`Fin q` sum, `Finset.range q` sum, `q * ε`) -/

private inductive BoundShape where
  | finSum (q f : Expr)
  | rangeSum (q f : Expr)
  | mulConst (q ε : Expr) (swapped : Bool)
  | other

/-- Extract `n : ℕ` from a natural-number cast `(n : ℝ≥0)`, `(n : ℝ)`, `(n : ℝ≥0∞)`, or literal. -/
private meta partial def extractNatCast? (e : Expr) : MetaM (Option Expr) := do
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Nat.cast 3 then
    return some c.getAppArgs[2]!
  if c.isAppOfArity ``NNReal.toReal 1 then
    return ← extractNatCast? c.getAppArgs[0]!
  if c.isAppOfArity ``ENNReal.ofNNReal 1 then
    return ← extractNatCast? c.getAppArgs[0]!
  if c.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := c.getAppArgs[1]!.rawNatLit? then
      return some (mkNatLit n)
  return none

/-- Classify a bound expression `B` into `∑ i : Fin q, f i`, `∑ i ∈ Finset.range q, f i`,
`(q : _) * ε` (or `ε * (q : _)`), or `.other`. -/
private meta def classifyBound (B : Expr) : MetaM BoundShape := do
  let c := B.cleanupAnnotations
  if c.isAppOfArity ``Finset.sum 5 then
    let args := c.getAppArgs
    let idxTy := (← whnfR args[0]!).cleanupAnnotations
    let s := args[3]!.cleanupAnnotations
    let f := args[4]!
    if idxTy.isAppOfArity ``Fin 1 && s.isAppOfArity ``Finset.univ 2 then
      return .finSum idxTy.getAppArgs[0]! f
    if s.isAppOfArity ``Finset.range 1 then
      return .rangeSum s.getAppArgs[0]! f
  if c.isAppOfArity ``HMul.hMul 6 then
    let args := c.getAppArgs
    let a := args[4]!; let b := args[5]!
    if let some q ← extractNatCast? a then
      return .mulConst q b false
    if let some q ← extractNatCast? b then
      return .mulConst q a true
  return .other

/-- Check whether `e` is a canonical `0 : ℕ`. -/
private meta def isNatZero (e : Expr) : MetaM Bool := do
  let c := e.cleanupAnnotations
  if c.isConstOf ``Nat.zero then return true
  if c.isAppOfArity ``OfNat.ofNat 3 && c.getAppArgs[1]!.rawNatLit? == some 0 then
    return (← whnfR c.getAppArgs[0]!).isConstOf ``Nat
  return false

/-- Check whether `L` and `R` are `H 0` and `H q` (or `H q` and `H 0`) for a common head `H`. -/
private meta def inferFamilyFromEndpoints? (lhs rhs : Expr) :
    MetaM (Option (Expr × Expr × Bool)) := do
  let l := lhs.cleanupAnnotations
  let r := rhs.cleanupAnnotations
  if l.isApp && r.isApp then
    let lFn := l.appFn!; let lArg := l.appArg!
    let rFn := r.appFn!; let rArg := r.appArg!
    if ← defEqInst lFn rFn then
      let argTy ← whnfR (← inferType lArg)
      if argTy.isConstOf ``Nat then
        if ← isNatZero lArg then return some (lFn, rArg, false)
        if ← isNatZero rArg then return some (lFn, lArg, true)
  return none

/-- Extract `(H, q)` from a `using` hypothesis `∀ i : Fin q, adv (H i.val) (H (i.val + 1)) ≤ _`
or `∀ i < q, adv (H i) (H (i + 1)) ≤ _`. -/
private meta def inferFamilyFromUsing? (uTy : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut ty := (← whnfR uTy).cleanupAnnotations
  if let .forallE n dom body bi := ty then
    let domW := (← whnfR dom).cleanupAnnotations
    if domW.isAppOfArity ``Fin 1 then
      let q := domW.getAppArgs[0]!
      return ← withLocalDecl n bi dom fun i => do
        let b := body.instantiate1 i
        if let some info ← parseGoal? b then
          let iVal ← mkAppM ``Fin.val #[i]
          let l := info.lhs.cleanupAnnotations
          if l.isApp && (← defEqInst l.appArg! iVal) && !l.appFn!.containsFVar i.fvarId! then
            return some (l.appFn!, q)
          let r := info.rhs.cleanupAnnotations
          if r.isApp && (← defEqInst r.appArg! iVal) && !r.appFn!.containsFVar i.fvarId! then
            return some (r.appFn!, q)
        return none
    if domW.isConstOf ``Nat then
      return ← withLocalDecl n bi dom fun i => do
        let b1 := (← whnfR (body.instantiate1 i)).cleanupAnnotations
        if let .forallE _ hltTy b2 _ := b1 then
          let hltW := hltTy.cleanupAnnotations
          if hltW.isAppOfArity ``LT.lt 4 && (← defEqInst hltW.getAppArgs[2]! i) then
            let q := hltW.getAppArgs[3]!
            if !q.containsFVar i.fvarId! then
              if let some info ← parseGoal? b2 then
                let l := info.lhs.cleanupAnnotations
                if l.isApp && (← defEqInst l.appArg! i) && !l.appFn!.containsFVar i.fvarId! then
                  return some (l.appFn!, q)
                let r := info.rhs.cleanupAnnotations
                if r.isApp && (← defEqInst r.appArg! i) && !r.appFn!.containsFVar i.fvarId! then
                  return some (r.appFn!, q)
        return none
  return none

/-- Extract `(H, q)` from a `Fin q` or `Finset.range q` sum of adjacent advantages in `B`. -/
private meta def inferFamilyFromBound? (B : Expr) : MetaM (Option (Expr × Expr)) := do
  match ← classifyBound B with
  | .finSum q f =>
    let .lam n dom body bi := f.cleanupAnnotations | return none
    withLocalDecl n bi dom fun i => do
      let b := (body.instantiate1 i).cleanupAnnotations
      let adv := if b.isAppOfArity ``NNReal.toReal 1 then b.getAppArgs[0]!.cleanupAnnotations else b
      if adv.isAppOfArity ``Game.advantage 2 then
        let iVal ← mkAppM ``Fin.val #[i]
        let a0 := adv.getAppArgs[0]!.cleanupAnnotations
        let a1 := adv.getAppArgs[1]!.cleanupAnnotations
        if a0.isApp && (← defEqInst a0.appArg! iVal) && !a0.appFn!.containsFVar i.fvarId! then
          return some (a0.appFn!, q)
        if a1.isApp && (← defEqInst a1.appArg! iVal) && !a1.appFn!.containsFVar i.fvarId! then
          return some (a1.appFn!, q)
      return none
  | .rangeSum q f =>
    let .lam n dom body bi := f.cleanupAnnotations | return none
    withLocalDecl n bi dom fun i => do
      let b := (body.instantiate1 i).cleanupAnnotations
      let adv := if b.isAppOfArity ``NNReal.toReal 1 then b.getAppArgs[0]!.cleanupAnnotations else b
      if adv.isAppOfArity ``Game.advantage 2 then
        let a0 := adv.getAppArgs[0]!.cleanupAnnotations
        let a1 := adv.getAppArgs[1]!.cleanupAnnotations
        if a0.isApp && (← defEqInst a0.appArg! i) && !a0.appFn!.containsFVar i.fvarId! then
          return some (a0.appFn!, q)
        if a1.isApp && (← defEqInst a1.appArg! i) && !a1.appFn!.containsFVar i.fvarId! then
          return some (a1.appFn!, q)
      return none
  | _ => return none

/-- Try closing an endpoint equality `lhs = rhs` automatically via `rfl` or
`simp only [Game.hybridFamily_zero, Game.hybridFamily_self]`. -/
private meta def tryAutoCloseEndpointEq (eqGoal : MVarId) : TacticM Bool :=
  eqGoal.withContext do
    let ty ← instantiateMVars (← eqGoal.getType)
    let some (_, l, r) := ty.cleanupAnnotations.eq? | return false
    if ← defEqInst l r then
      eqGoal.assign (← mkEqRefl l)
      return true
    let saved ← saveState
    try
      Term.withoutErrToSorry do
        setGoals [eqGoal]
        evalTactic (← `(tactic|
          simp only [Game.hybridFamily_zero, Game.hybridFamily_self]))
        unless (← getUnsolvedGoals).isEmpty do failure
      return true
    catch _ =>
      saved.restore
      return false

/-- Rewrite `(L, R)` in `goal` to `(H0, Hq)` via two endpoint equality proofs (auto-closed when
definitional or `hybridFamily_zero`/`hybridFamily_self`, otherwise left as clean subgoals). -/
private meta def alignEndpoints (goal : MVarId) (info : ParsedGoal) (H0 Hq : Expr) :
    TacticM (MVarId × ParsedGoal × List MVarId) := goal.withContext do
  let mut extraGoals : List MVarId := []
  let mut curGoal := goal
  let mut curL := info.lhs
  let mut curR := info.rhs
  if !(← defEqInst curL H0) then
    let eqTy ← mkEq curL H0
    let hM ← mkFreshExprSyntheticOpaqueMVar eqTy `endpoint_start
    let closed ← tryAutoCloseEndpointEq hM.mvarId!
    if !closed then extraGoals := extraGoals ++ [hM.mvarId!]
    let uL ← getLevel (← inferType curL)
    let ctxL ← withLocalDeclD `_L (← inferType curL) fun xL => do
      mkLambdaFVars #[xL] (← rebuildGoalProp info.mode xL curR info.bound)
    let newProp ← rebuildGoalProp info.mode H0 curR info.bound
    let hProp := mkApp6 (mkConst ``congrArg [uL, .succ .zero])
      (← inferType curL) (mkSort .zero) curL H0 ctxL hM
    curGoal ← curGoal.replaceTargetEq newProp hProp
    curL := H0
  if !(← defEqInst curR Hq) then
    let eqTy ← mkEq curR Hq
    let hM ← mkFreshExprSyntheticOpaqueMVar eqTy `endpoint_end
    let closed ← tryAutoCloseEndpointEq hM.mvarId!
    if !closed then extraGoals := extraGoals ++ [hM.mvarId!]
    let uR ← getLevel (← inferType curR)
    let ctxR ← withLocalDeclD `_R (← inferType curR) fun xR => do
      mkLambdaFVars #[xR] (← rebuildGoalProp info.mode curL xR info.bound)
    let newProp ← rebuildGoalProp info.mode curL Hq info.bound
    let hProp := mkApp6 (mkConst ``congrArg [uR, .succ .zero])
      (← inferType curR) (mkSort .zero) curR Hq ctxR hM
    curGoal ← curGoal.replaceTargetEq newProp hProp
    curR := Hq
  return (curGoal, { info with lhs := curL, rhs := curR }, extraGoals)

/-- Try closing a single per-step subgoal `∀ i : Fin q, ...` or `∀ i < q, ...` using `uStx`,
automatically handling `Fin q` ↔ `∀ i < q`, `Game.advantage_comm` / `CloseTo.symm`, and
`ℝ≥0 → ℝ` coercion. -/
private meta def tryCloseStepGoalWith (stepGoal : MVarId) (uStx : Syntax) : TacticM Bool :=
  stepGoal.withContext do
    let saved ← saveState
    let savedMsgs ← Core.getMessageLog
    Core.resetMessageLog
    try
      Term.withoutErrToSorry do
        let gTy ← instantiateMVars (← stepGoal.getType)
        -- Fast direct elaboration
        let direct? ← runCleanProbe?
          (fun e => pure (!e.hasSorry && !e.hasExprMVar))
          do
            let v ← Term.elabTermEnsuringType uStx (some gTy)
            Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars v
        if let some prf := direct? then
          stepGoal.assign prf
          return ()
        -- Structural bridge: intro `i` (and `hi` if `∀ i < q`) and adapt `uStx` via symmetry /
        -- `Fin.mk` / `i.val, i.isLt` / `NNReal.coe_le_coe`.
        let some (uExpr, uTy) ← tryElabStandalone? uStx | failure
        let (fvars, innerGoal) ← stepGoal.intros
        innerGoal.withContext do
          let innerTy ← instantiateMVars (← innerGoal.getType)
          let some innerInfo ← parseGoal? innerTy | failure
          -- Build `hInst` from `uExpr` applied to `i` (and `hi` or `⟨i, hi⟩`).
          let hInst? : Option Expr ← do
            let uTyW := (← whnfR uTy).cleanupAnnotations
            if let .forallE _ dom _ _ := uTyW then
              let domW := (← whnfR dom).cleanupAnnotations
              if fvars.size == 1 then
                let iExpr := mkFVar fvars[0]!
                if domW.isAppOfArity ``Fin 1 then
                  pure (some (mkApp uExpr iExpr))
                else if domW.isConstOf ``Nat then
                  let iVal ← mkAppM ``Fin.val #[iExpr]
                  let iLt ← mkAppM ``Fin.isLt #[iExpr]
                  pure (some (mkApp2 uExpr iVal iLt))
                else pure none
              else if fvars.size == 2 then
                let iExpr := mkFVar fvars[0]!
                let hiExpr := mkFVar fvars[1]!
                if domW.isConstOf ``Nat then
                  pure (some (mkApp2 uExpr iExpr hiExpr))
                else if domW.isAppOfArity ``Fin 1 then
                  let finMk ← mkAppM ``Fin.mk #[iExpr, hiExpr]
                  pure (some (mkApp uExpr finMk))
                else pure none
              else pure none
            else pure none
          let some hInst := hInst? | failure
          let hTy ← instantiateMVars (← inferType hInst)
          let some hInfo ← parseGoal? hTy | failure
          let directMatch ← (defEqInst hInfo.lhs innerInfo.lhs) <&&>
            (defEqInst hInfo.rhs innerInfo.rhs)
          let revMatch ← if directMatch then pure false
            else (defEqInst hInfo.lhs innerInfo.rhs) <&&> (defEqInst hInfo.rhs innerInfo.lhs)
          unless directMatch || revMatch do failure
          -- Align orientation and mode (`ℝ≥0` → `ℝ` if needed).
          let mut aligned := hInst
          let mut alignedBound := hInfo.bound
          if revMatch then
            aligned ← match hInfo.mode with
              | .advNNReal =>
                let hc ← mkAppM ``Game.advantage_comm #[innerInfo.lhs, innerInfo.rhs]
                mkAppM ``Eq.trans_le #[hc, aligned]
              | .advReal =>
                let hc ← mkCongrArg (mkConst ``NNReal.toReal)
                  (← mkAppM ``Game.advantage_comm #[innerInfo.lhs, innerInfo.rhs])
                mkAppM ``Eq.trans_le #[hc, aligned]
              | .closeTo _ =>
                mkAppM ``CloseTo.symm #[aligned]
          match hInfo.mode, innerInfo.mode with
          | .advNNReal, .advReal =>
            let adv ← mkAppM ``Game.advantage #[innerInfo.lhs, innerInfo.rhs]
            let hIff ← mkAppOptM ``NNReal.coe_le_coe #[some adv, some alignedBound]
            aligned ← mkAppM ``Iff.mpr #[hIff, aligned]
            alignedBound := mkApp (mkConst ``NNReal.toReal) alignedBound
          | .advNNReal, .advNNReal | .advReal, .advReal | .closeTo _, .closeTo _ => pure ()
          | _, _ => failure
          if innerInfo.bound.isMVar then
            unless ← isDefEq innerInfo.bound alignedBound do failure
            innerGoal.assign aligned
          else if ← defEqInst alignedBound innerInfo.bound then
            innerGoal.assign aligned
          else
            failure
      Core.setMessageLog (savedMsgs ++ (← Core.getMessageLog))
      return true
    catch _ =>
      saved.restore
      Core.setMessageLog savedMsgs
      return false

/-- Try closing a per-step goal `∀ i : Fin q, adv (H i) (H (i+1)) ≤ adv (H i) (H (i+1))`
(or `∀ i < q, ...`, up to `Game.advantage_comm` / `CloseTo.symm`) directly in `MetaM`. -/
private meta def tryCloseExactStepGoal (stepGoal : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let (_, inner) ← stepGoal.intros
    let ok ← inner.withContext do
      let ty ← instantiateMVars (← inner.getType)
      let p := ty.cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 then
        let lhs := p.getAppArgs[2]!
        let rhs := p.getAppArgs[3]!
        if ← defEqInst lhs rhs then
          inner.assign (← mkAppM ``le_refl #[lhs])
          return true
        if lhs.isAppOfArity ``Game.advantage 2 && rhs.isAppOfArity ``Game.advantage 2 then
          let la := lhs.getAppArgs; let ra := rhs.getAppArgs
          if (← defEqInst la[0]! ra[1]!) && (← defEqInst la[1]! ra[0]!) then
            inner.assign (← mkAppM ``le_of_eq #[← mkAppM ``Game.advantage_comm #[la[0]!, la[1]!]])
            return true
        if lhs.isAppOfArity ``NNReal.toReal 1 && rhs.isAppOfArity ``NNReal.toReal 1 then
          let li := lhs.getAppArgs[0]!.cleanupAnnotations
          let ri := rhs.getAppArgs[0]!.cleanupAnnotations
          if li.isAppOfArity ``Game.advantage 2 && ri.isAppOfArity ``Game.advantage 2 then
            let la := li.getAppArgs; let ra := ri.getAppArgs
            if (← defEqInst la[0]! ra[1]!) && (← defEqInst la[1]! ra[0]!) then
              let hc ← mkCongrArg (mkConst ``NNReal.toReal)
                (← mkAppM ``Game.advantage_comm #[la[0]!, la[1]!])
              inner.assign (← mkAppM ``le_of_eq #[hc])
              return true
      return false
    if ok then return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- Try auto-closing a `≤` bound goal (e.g. exact sum of advantages with possibly reversed
summands, or `q * ε ≤ ε * q` via `ring1` / `push_cast; ring1` / `mul_comm`). -/
private meta def tryAutoCloseTrailingBound (boundGoal : MVarId) (mode : GoalMode) :
    TacticM Bool := boundGoal.withContext do
  let ty ← instantiateMVars (← boundGoal.getType)
  let p := ty.cleanupAnnotations
  if !p.isAppOfArity ``LE.le 4 then return false
  let lhs := p.getAppArgs[2]!
  let rhs := p.getAppArgs[3]!
  if rhs.isMVar then
    if ← withReducibleAndInstances (isDefEq rhs lhs) then
      boundGoal.assign (← mkAppM ``le_refl #[lhs])
      return true
  if ← defEqInst lhs rhs then
    boundGoal.assign (← mkAppM ``le_refl #[lhs])
    return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [boundGoal]
      match mode with
      | .advNNReal =>
        evalTactic (← `(tactic|
          first
          | exact le_rfl
          | (apply le_of_eq; ring1)
          | (apply Finset.sum_le_sum; intro _ _; first | exact le_rfl |
              (rw [Game.advantage_comm]; exact le_rfl))))
      | .advReal =>
        evalTactic (← `(tactic|
          first
          | exact le_rfl
          | (apply le_of_eq; first | ring1 | (push_cast; ring1))
          | (apply Finset.sum_le_sum; intro _ _; first | exact le_rfl |
              (rw [Game.advantage_comm]; exact le_rfl))))
      | .closeTo _ =>
        evalTactic (← `(tactic|
          first
          | exact le_rfl
          | (apply le_of_eq; exact mul_comm _ _)
          | (apply Finset.sum_le_sum; intro _ _; exact le_rfl)))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ =>
    saved.restore
    return false

/-- Try closing the goal directly via `Game.advantage_hybrid_average` when `B` is
`(capacity : _) * Game.advantage (uniform.bind ...) (uniform.bind ...)`. -/
private meta def tryHybridAverage? (goal : MVarId) (info : ParsedGoal)
    (H? q? : Option Expr) (usingStxs : Array Syntax) : TacticM (Option (List MVarId)) :=
  goal.withContext do
    if let .closeTo _ := info.mode then return none
    let saved ← saveState
    try
      let .mulConst cap advExpr swapped ← classifyBound info.bound | return none
      if swapped then return none
      let advInner := if advExpr.isAppOfArity ``NNReal.toReal 1 then
          advExpr.getAppArgs[0]!.cleanupAnnotations
        else advExpr.cleanupAnnotations
      if !advInner.isAppOfArity ``Game.advantage 2 then return none
      let (H, q, reversed) ← match H?, q? with
        | some H, some q => pure (H, q, false)
        | _, _ =>
          match ← inferFamilyFromEndpoints? info.lhs info.rhs with
          | some (H, q, rev) => pure (H, q, rev)
          | none => return none
      let (curGoal, curInfo) ← if reversed then flipGoal goal info else pure (goal, info)
      curGoal.withContext do
        let hleTy ← mkAppM ``LE.le #[q, cap]
        let hleM ← mkFreshExprSyntheticOpaqueMVar hleTy `hle
        let mut openGoals : List MVarId := []
        let mut hleClosed := false
        if ← defEqInst q cap then
          hleM.mvarId!.assign (← mkAppM ``le_refl #[q])
          hleClosed := true
        else
          for uStx in usingStxs do
            if let some prf ← runCleanProbe? (fun e => pure (!e.hasSorry && !e.hasExprMVar)) do
                let v ← Term.elabTermEnsuringType uStx (some hleTy)
                Term.synthesizeSyntheticMVarsNoPostponing
                instantiateMVars v then
              hleM.mvarId!.assign prf
              hleClosed := true
              break
        unless hleClosed do openGoals := openGoals ++ [hleM.mvarId!]
        let hAvg ← mkAppM ``Game.advantage_hybrid_average #[H, q, cap, hleM]
        let hGoal ← match curInfo.mode with
          | .advNNReal => mkAppM ``le_of_eq #[hAvg]
          | .advReal =>
            let hCoe ← mkCongrArg (mkConst ``NNReal.toReal) hAvg
            mkAppM ``le_of_eq #[hCoe]
          | .closeTo _ => failure
        let hGoalTy ← instantiateMVars (← inferType hGoal)
        if ← withNewMCtxDepth (isDefEq hGoalTy (← curGoal.getType)) then
          if ← isDefEq hGoalTy (← curGoal.getType) then
            curGoal.assign hGoal
            return some openGoals
        -- Try pushing casts in `ℝ` (`NNReal.coe_mul`, `NNReal.coe_natCast`)
        if let .advReal := curInfo.mode then
          let avgRhs := mkApp (mkConst ``NNReal.toReal) (← inferType hAvg).getAppArgs[2]!
          let eqM ← mkFreshExprSyntheticOpaqueMVar (← mkEq avgRhs curInfo.bound)
          let savedEq ← saveState
          let ok ← try
            Term.withoutErrToSorry do
              setGoals [eqM.mvarId!]
              evalTactic (← `(tactic|
                simp only [NNReal.coe_mul, NNReal.coe_natCast, Fin.isLt, ↓reduceIte]))
              unless (← getUnsolvedGoals).isEmpty do failure
            pure true
          catch _ =>
            savedEq.restore
            pure false
          if ok then
            let hCoe ← mkCongrArg (mkConst ``NNReal.toReal) hAvg
            curGoal.assign (← mkAppM ``le_of_eq #[← mkEqTrans hCoe eqM])
            return some openGoals
        saved.restore
        return none
    catch _ =>
      saved.restore
      return none

/-- Bracketed list or single witness term for `hybrid_step ... using ...`. -/
syntax hybridStepUsingArg := ("[" term,* "]") <|> term

/-- Optional hybrid family `H` and optional step count `q` (written `H` or `H, q`). -/
syntax hybridStepSpec := term ("," term)?

/-- Construct and discharge a `q`-step hybrid telescoping bound on a `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or
`CloseTo` goal ([AroraBarak09], Section 9.3).

* `hybrid_step`: infer the hybrid family `H` and step count `q` from the goal (handling `Fin q`
  and `Finset.range q` sums, uniform `q * ε`, `Game.advantage_hybrid_average`, reversed endpoints,
  and `ℝ≥0` / `ℝ` coercions), closing exact telescope goals directly or leaving a clean per-step
  subgoal.
* `hybrid_step H` / `hybrid_step H, q`: supply an explicit hybrid family `H : ℕ → Game` (or
  `H : Fin (q + 1) → Game`, or `H : ℕ → PMF α` for `CloseTo`) and optional step count `q`,
  automatically discharging `H 0 = G₀` and `H q = G₁` when definitional or by
  `Game.hybridFamily_zero` / `Game.hybridFamily_self`.
* `hybrid_step [H [, q]] using h`: discharge the per-step subgoal using `h` (handling `Fin q` ↔
  `∀ i < q`, `Game.advantage_comm` / `CloseTo.symm`, and `ℝ≥0 → ℝ` coercion). -/
syntax (name := hybridStep) "hybrid_step" (ppSpace colGt hybridStepSpec)? : tactic

@[tactic_alt hybridStep]
syntax (name := hybridStepUsing) "hybrid_step" (ppSpace colGt hybridStepSpec)?
  " using " hybridStepUsingArg : tactic

private meta def extractSpec (spec? : Option (TSyntax ``hybridStepSpec)) :
    TacticM (Option Syntax × Option Syntax) := do
  let some stx := spec? | return (none, none)
  match stx with
  | `(hybridStepSpec| $h:term , $q:term) => return (some h.raw, some q.raw)
  | `(hybridStepSpec| $h:term) => return (some h.raw, none)
  | _ => throwUnsupportedSyntax

private meta def extractUsing (stx? : Option (TSyntax ``hybridStepUsingArg)) :
    TacticM (Array Syntax) := do
  let some stx := stx? | return #[]
  match stx with
  | `(hybridStepUsingArg| [$ts,*]) => return ts.getElems.map (·.raw)
  | `(hybridStepUsingArg| $t:term) => return #[t.raw]
  | _ => throwUnsupportedSyntax

private meta def runHybridStep (spec? : Option (TSyntax ``hybridStepSpec))
    (usingStx? : Option (TSyntax ``hybridStepUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals
  let mainGoal ← getMainGoal
  let siblingGoals := origGoals.drop 1
  let (hStx?, qStx?) ← extractSpec spec?
  let usingStxs ← extractUsing usingStx?
  let (curGoal0, info0) ← prepareGoal mainGoal
  curGoal0.withContext do
    let itemTy ← info0.mode.itemType
    -- Elaborate explicit `H` and `q` if supplied.
    let mut H? : Option Expr := none
    let mut isFinFamily := false
    let mut q? : Option Expr := none
    if let some qStx := qStx? then
      let qE ← Term.elabTermEnsuringType qStx (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      q? := some (← instantiateMVars qE)
    if let some hStx := hStx? then
      let natFnTy ← mkArrow (mkConst ``Nat) itemTy
      let hNat? ← runCleanProbe? (fun e => pure (!e.hasSorry && !e.hasExprMVar)) do
        let v ← Term.elabTermEnsuringType hStx (some natFnTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars v
      if let some hNat := hNat? then
        H? := some hNat
      else
        let hRaw ← Term.elabTerm hStx none
        Term.synthesizeSyntheticMVarsNoPostponing
        let hRaw ← instantiateMVars hRaw
        let hTy ← whnfR (← inferType hRaw)
        if let .forallE _ dom _ _ := hTy then
          let domW := (← whnfR dom).cleanupAnnotations
          if domW.isAppOfArity ``Fin 1 then
            let nExpr := domW.getAppArgs[0]!.cleanupAnnotations
            if nExpr.isAppOfArity ``HAdd.hAdd 6 then
              let qFin := nExpr.getAppArgs[4]!
              let rhsAdd := nExpr.getAppArgs[5]!
              if ← defEqInst rhsAdd (mkNatLit 1) then
                H? := some hRaw
                isFinFamily := true
                if q?.isNone then q? := some qFin
              else
                throwErrorAt hStx
                  "hybrid_step: expected a `Fin (q + 1) → ...` family, got{indentExpr hTy}"
            else if nExpr.isAppOfArity ``Nat.succ 1 then
              H? := some hRaw
              isFinFamily := true
              if q?.isNone then q? := some nExpr.getAppArgs[0]!
            else
              throwErrorAt hStx
                "hybrid_step: expected a `Fin (q + 1) → ...` family, got{indentExpr hTy}"
          else
            throwErrorAt hStx
              "hybrid_step: expected a hybrid family `ℕ → ...` or `Fin (q + 1) → ...`, \
              got{indentExpr hTy}"
        else
          throwErrorAt hStx "hybrid_step: expected a hybrid family `ℕ → ...`, got{indentExpr hTy}"
    -- Try `advantage_hybrid_average` directly if applicable.
    if !isFinFamily then
      if let some avgGoals ← tryHybridAverage? curGoal0 info0 H? q? usingStxs then
        setGoals (avgGoals ++ siblingGoals)
        return
    -- Handle `Fin (q + 1) → Game` hybrid family directly.
    if isFinFamily then
      let some H := H? | throwError "hybrid_step: internal error"
      let some q := q? | throwError "hybrid_step: internal error"
      let H0 ← mkAppM' H #[← mkNumeral (← mkAppM ``Fin #[← mkAppM ``HAdd.hAdd #[q, mkNatLit 1]]) 0]
      let Hq ← mkAppM' H #[← mkAppM ``Fin.last #[q]]
      let rev := !(← defEqInst info0.lhs H0) && (← defEqInst info0.rhs H0)
      let (curGoal1, info1) ← if rev then flipGoal curGoal0 info0 else pure (curGoal0, info0)
      let (curGoal2, info2, epGoals) ← alignEndpoints curGoal1 info1 H0 Hq
      curGoal2.withContext do
        let hTele ← match info2.mode with
          | .advNNReal => mkAppM ``Game.advantage_hybrid_fin_le_sum #[H]
          | .advReal => mkAppM ``Game.coe_advantage_hybrid_fin_le_sum #[H]
          | .closeTo _ =>
            throwError
              "hybrid_step: `Fin (q + 1)` families are supported for `Game.advantage` goals"
        let sumExpr := (← inferType hTele).getAppArgs[3]!
        let boundProp ← mkAppM ``LE.le #[sumExpr, info2.bound]
        let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
        curGoal2.assign (← mkAppM ``le_trans #[hTele, bM])
        let mut remGoals := epGoals
        let mut closed ← tryAutoCloseTrailingBound bM.mvarId! info2.mode
        if !closed then
          for uStx in usingStxs do
            if let some prf ← runCleanProbe? (fun e => pure (!e.hasSorry && !e.hasExprMVar)) do
                let bTy ← instantiateMVars (← bM.mvarId!.getType)
                let v ← Term.elabTermEnsuringType uStx (some bTy)
                Term.synthesizeSyntheticMVarsNoPostponing
                instantiateMVars v then
              bM.mvarId!.assign prf
              closed := true
              break
        if !closed then
          let tyInst ← instantiateMVars (← bM.mvarId!.getType)
          remGoals := remGoals ++ [← bM.mvarId!.replaceTargetDefEq tyInst]
        setGoals (remGoals ++ siblingGoals)
      return
    -- Infer missing `H` and/or `q` from endpoints, bound, or `using`.
    let mut wantFlip := false
    if let some (eH, eq, eRev) ← inferFamilyFromEndpoints? info0.lhs info0.rhs then
      if H?.isNone then
        H? := some eH
        wantFlip := eRev
      if q?.isNone then q? := some eq
    if H?.isNone || q?.isNone then
      if let some (bH, bq) ← inferFamilyFromBound? info0.bound then
        if H?.isNone then H? := some bH
        if q?.isNone then q? := some bq
    if H?.isNone || q?.isNone then
      for uStx in usingStxs do
        if let some (_, uTy) ← tryElabStandalone? uStx then
          if let some (uH, uq) ← inferFamilyFromUsing? uTy then
            if H?.isNone then H? := some uH
            if q?.isNone then q? := some uq
    if q?.isNone then
      match ← classifyBound info0.bound with
      | .finSum q _ | .rangeSum q _ | .mulConst q _ _ => q? := some q
      | .other => pure ()
    -- Last attempt to infer `q` when `H` is explicit: unify `H ?q` with `rhs` (or `lhs`).
    if let (some H, none) := (H?, q?) then
      let qMVar ← mkFreshExprMVar (mkConst ``Nat)
      let HqCand := (mkApp H qMVar).headBeta
      if ← withReducibleAndInstances (isDefEq HqCand info0.rhs) then
        let qInst ← instantiateMVars qMVar
        if !qInst.hasExprMVar then q? := some qInst
      else
        let qMVar2 ← mkFreshExprMVar (mkConst ``Nat)
        let HqCand2 := (mkApp H qMVar2).headBeta
        if ← withReducibleAndInstances (isDefEq HqCand2 info0.lhs) then
          let qInst ← instantiateMVars qMVar2
          if !qInst.hasExprMVar then
            q? := some qInst
            wantFlip := true
    let some H := H?
      | throwError "hybrid_step: could not infer hybrid family `H`; supply it via `hybrid_step H`"
    let some q := q?
      | throwError "hybrid_step: could not infer step count `q`; supply it via `hybrid_step H, q`"
    let H0 := (mkApp H (mkNatLit 0)).headBeta
    let Hq := (mkApp H q).headBeta
    if !wantFlip && !(← defEqInst info0.lhs H0) && (← defEqInst info0.rhs H0) then
      wantFlip := true
    let (curGoal1, info1) ← if wantFlip then flipGoal curGoal0 info0 else pure (curGoal0, info0)
    let (curGoal2, info2, epGoals) ← alignEndpoints curGoal1 info1 H0 Hq
    curGoal2.withContext do
      let bShape ← classifyBound info2.bound
      let mut stepGoals : List MVarId := []
      let mut trailingBoundGoal? : Option MVarId := none
      match bShape with
      | .finSum qB fB =>
        if ← defEqInst qB q then
          let lemName := match info2.mode with
            | .advNNReal => ``Game.advantage_hybrid_le_fin_sum_of_step
            | .advReal => ``Game.coe_advantage_hybrid_le_fin_sum_of_step
            | .closeTo _ => ``Game.closeTo_hybrid_le_fin_sum
          let appBase ← mkAppM lemName #[H, q, fB]
          let (mvars, _, concl) ← forallMetaTelescope (← inferType appBase)
          if ← isDefEq concl (← curGoal2.getType) then
            curGoal2.assign (mkAppN appBase mvars)
            let stepG := mvars[mvars.size - 1]!.mvarId!
            let closedExact ← tryCloseExactStepGoal stepG
            unless closedExact do stepGoals := [stepG]
          else
            throwError "hybrid_step: failed to apply `{lemName}` to goal"
        else
          throwError "hybrid_step: sum upper bound index `{qB}` does not match step count `{q}`"
      | .rangeSum qB fB =>
        if ← defEqInst qB q then
          let lemName := match info2.mode with
            | .advNNReal => ``Game.advantage_hybrid_le_range_sum_of_step
            | .advReal => ``Game.coe_advantage_hybrid_le_range_sum_of_step
            | .closeTo _ => ``Game.closeTo_hybrid_le_range_sum
          let appBase ← mkAppM lemName #[H, q, fB]
          let (mvars, _, concl) ← forallMetaTelescope (← inferType appBase)
          if ← isDefEq concl (← curGoal2.getType) then
            curGoal2.assign (mkAppN appBase mvars)
            let stepG := mvars[mvars.size - 1]!.mvarId!
            let closedExact ← tryCloseExactStepGoal stepG
            unless closedExact do stepGoals := [stepG]
          else
            throwError "hybrid_step: failed to apply `{lemName}` to goal"
        else
          throwError "hybrid_step: range upper bound `{qB}` does not match step count `{q}`"
      | .mulConst qB εB swapped =>
        if ← defEqInst qB q then
          let lemName := match info2.mode with
            | .advNNReal => ``Game.advantage_hybrid_le_of_fin
            | .advReal => ``Game.coe_advantage_hybrid_le_of_fin
            | .closeTo _ => ``Game.closeTo_hybrid_le_of_fin
          let appBase ← mkAppM lemName #[H, q, εB]
          let (mvars, _, concl) ← forallMetaTelescope (← inferType appBase)
          let stepG := mvars[mvars.size - 1]!.mvarId!
          let prf := mkAppN appBase mvars
          if !swapped && (← withNewMCtxDepth (isDefEq concl (← curGoal2.getType))) &&
              (← isDefEq concl (← curGoal2.getType)) then
            curGoal2.assign prf
            stepGoals := [stepG]
          else
            let prodExpr := match info2.mode with
              | .advNNReal | .advReal => concl.getAppArgs[3]!
              | .closeTo _ => concl.getAppArgs[3]!
            let boundProp ← mkAppM ``LE.le #[prodExpr, info2.bound]
            let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
            let fullPrf ← match info2.mode with
              | .advNNReal | .advReal => mkAppM ``le_trans #[prf, bM]
              | .closeTo _ => mkAppM ``CloseTo.mono #[prf, bM]
            curGoal2.assign fullPrf
            stepGoals := [stepG]
            trailingBoundGoal? := some bM.mvarId!
        else
          -- Bound is `c * ε` where `c ≠ q`: fall through to general telescope + trailing bound.
          let hTele ← match info2.mode with
            | .advNNReal => mkAppM ``Game.advantage_hybrid_le_fin_sum #[H, q]
            | .advReal => mkAppM ``Game.coe_advantage_hybrid_le_fin_sum #[H, q]
            | .closeTo _ =>
              throwError "hybrid_step: bound multiplier `{qB}` does not match step count `{q}`"
          let sumExpr := (← inferType hTele).getAppArgs[3]!
          let boundProp ← mkAppM ``LE.le #[sumExpr, info2.bound]
          let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
          curGoal2.assign (← mkAppM ``le_trans #[hTele, bM])
          trailingBoundGoal? := some bM.mvarId!
      | .other =>
        -- If `using` supplies a uniform or per-step bound, use it; otherwise apply the exact
        -- `Fin q` telescope (unifying `?ε` if `info2.bound` is a metavariable!).
        let mut usedUsing := false
        if !usingStxs.isEmpty then
          -- First try elaborating `usingStxs[0]!` with expected type `∀ i : Fin q, step i ≤ ?f i`
          -- (forward or reversed), so lambdas like `fun i => ...` infer `i : Fin q` and `?f`.
          let finQTy ← mkAppM ``Fin #[q]
          let scalarTy := match info2.mode with
            | .advNNReal => mkConst ``NNReal
            | .advReal => mkConst ``Real
            | .closeTo _ => mkConst ``ENNReal
          let fTy ← mkArrow finQTy scalarTy
          for revStep in [false, true] do
            if usedUsing then break
            let probe? ← runCleanProbe?
              (fun (prf, fVal) => pure (!prf.hasSorry && !fVal.hasSorry && !fVal.hasExprMVar))
              do
                let fM ← mkFreshExprMVar fTy
                let stepExpTy ← withLocalDeclD `i finQTy fun iVar => do
                  let iVal ← mkAppM ``Fin.val #[iVar]
                  let iSucc ← mkAppM ``HAdd.hAdd #[iVal, mkNatLit 1]
                  let hi := (mkApp H iVal).headBeta
                  let hi1 := (mkApp H iSucc).headBeta
                  let (a, b) := if revStep then (hi1, hi) else (hi, hi1)
                  let body ← rebuildGoalProp info2.mode a b (mkApp fM iVar)
                  mkForallFVars #[iVar] body
                let v ← Term.elabTermEnsuringType usingStxs[0]! (some stepExpTy)
                Term.synthesizeSyntheticMVarsNoPostponing
                let prf ← instantiateMVars v
                let fVal ← instantiateMVars fM
                return (prf, fVal)
            if let some (stepPrf0, fVal) := probe? then
              let stepPrf ← if !revStep then pure stepPrf0 else
                withLocalDeclD `i finQTy fun iVar => do
                  let iVal ← mkAppM ``Fin.val #[iVar]
                  let iSucc ← mkAppM ``HAdd.hAdd #[iVal, mkNatLit 1]
                  let hi := (mkApp H iVal).headBeta
                  let hi1 := (mkApp H iSucc).headBeta
                  let instPrf := mkApp stepPrf0 iVar
                  let flipped ← match info2.mode with
                    | .advNNReal =>
                      let hc ← mkAppM ``Game.advantage_comm #[hi, hi1]
                      mkAppM ``Eq.trans_le #[hc, instPrf]
                    | .advReal =>
                      let hc ← mkCongrArg (mkConst ``NNReal.toReal)
                        (← mkAppM ``Game.advantage_comm #[hi, hi1])
                      mkAppM ``Eq.trans_le #[hc, instPrf]
                    | .closeTo _ =>
                      mkAppM ``CloseTo.symm #[instPrf]
                  mkLambdaFVars #[iVar] flipped
              let constBound? : Option Expr := match fVal.cleanupAnnotations with
                | .lam _ _ body _ => if !body.hasLooseBVars then some body else none
                | _ => none
              let prf ← match constBound? with
                | some εE =>
                  let lemName := match info2.mode with
                    | .advNNReal => ``Game.advantage_hybrid_le_of_fin
                    | .advReal => ``Game.coe_advantage_hybrid_le_of_fin
                    | .closeTo _ => ``Game.closeTo_hybrid_le_of_fin
                  mkAppM lemName #[H, q, εE, stepPrf]
                | none =>
                  let lemName := match info2.mode with
                    | .advNNReal => ``Game.advantage_hybrid_le_fin_sum_of_step
                    | .advReal => ``Game.coe_advantage_hybrid_le_fin_sum_of_step
                    | .closeTo _ => ``Game.closeTo_hybrid_le_fin_sum
                  mkAppM lemName #[H, q, fVal, stepPrf]
              let lhsBound := (← inferType prf).getAppArgs[3]!
              let boundProp ← mkAppM ``LE.le #[lhsBound, info2.bound]
              let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
              let fullPrf ← match info2.mode with
                | .advNNReal | .advReal => mkAppM ``le_trans #[prf, bM]
                | .closeTo _ => mkAppM ``CloseTo.mono #[prf, bM]
              curGoal2.assign fullPrf
              trailingBoundGoal? := some bM.mvarId!
              usedUsing := true
        if !usedUsing && !usingStxs.isEmpty then
          if let some (_, uTy) ← tryElabStandalone? usingStxs[0]! then
            let uniformBound? : Option (GoalMode × Expr) ← forallTelescope uTy fun xs uBody => do
              if let some uInfo ← parseGoal? uBody then
                let boundHasI := xs.any fun x => uInfo.bound.containsFVar x.fvarId!
                if !boundHasI then return some (uInfo.mode, uInfo.bound)
              return none
            if let some (uMode, uBound) := uniformBound? then
              let lemName := match info2.mode with
                | .advNNReal => ``Game.advantage_hybrid_le_of_fin
                | .advReal => ``Game.coe_advantage_hybrid_le_of_fin
                | .closeTo _ => ``Game.closeTo_hybrid_le_of_fin
              let εE ← match uMode, info2.mode with
                | .advNNReal, .advReal => pure (mkApp (mkConst ``NNReal.toReal) uBound)
                | _, _ => pure uBound
              let appBase ← mkAppM lemName #[H, q, εE]
              let (mvars, _, concl) ← forallMetaTelescope (← inferType appBase)
              let stepG := mvars[mvars.size - 1]!.mvarId!
              let prf := mkAppN appBase mvars
              let prodExpr := concl.getAppArgs[3]!
              let boundProp ← mkAppM ``LE.le #[prodExpr, info2.bound]
              let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
              let fullPrf ← match info2.mode with
                | .advNNReal | .advReal => mkAppM ``le_trans #[prf, bM]
                | .closeTo _ => mkAppM ``CloseTo.mono #[prf, bM]
              curGoal2.assign fullPrf
              stepGoals := [stepG]
              trailingBoundGoal? := some bM.mvarId!
              usedUsing := true
        unless usedUsing do
          match info2.mode with
          | .advNNReal =>
            let hTele ← mkAppM ``Game.advantage_hybrid_le_fin_sum #[H, q]
            let sumExpr := (← inferType hTele).getAppArgs[3]!
            let boundProp ← mkAppM ``LE.le #[sumExpr, info2.bound]
            let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
            curGoal2.assign (← mkAppM ``le_trans #[hTele, bM])
            trailingBoundGoal? := some bM.mvarId!
          | .advReal =>
            let hTele ← mkAppM ``Game.coe_advantage_hybrid_le_fin_sum #[H, q]
            let sumExpr := (← inferType hTele).getAppArgs[3]!
            let boundProp ← mkAppM ``LE.le #[sumExpr, info2.bound]
            let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
            curGoal2.assign (← mkAppM ``le_trans #[hTele, bM])
            trailingBoundGoal? := some bM.mvarId!
          | .closeTo _ =>
            let fTy ← mkArrow (← mkAppM ``Fin #[q]) (mkConst ``ENNReal)
            let fM ← mkFreshExprMVar fTy
            let appBase ← mkAppM ``Game.closeTo_hybrid_le_fin_sum #[H, q, fM]
            let (mvars, _, concl) ← forallMetaTelescope (← inferType appBase)
            let stepG := mvars[mvars.size - 1]!.mvarId!
            let sumExpr := concl.getAppArgs[3]!
            let boundProp ← mkAppM ``LE.le #[sumExpr, info2.bound]
            let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
            curGoal2.assign (← mkAppM ``CloseTo.mono #[mkAppN appBase mvars, bM])
            stepGoals := [stepG]
            trailingBoundGoal? := some bM.mvarId!
      -- Discharge open step goals with `using` terms if supplied.
      let mut remStepGoals : List MVarId := []
      for sg in stepGoals do
        let mut closed := false
        for uStx in usingStxs do
          if ← tryCloseStepGoalWith sg uStx then
            closed := true
            break
        if !closed then
          let tyInst ← instantiateMVars (← sg.getType)
          remStepGoals := remStepGoals ++ [← sg.replaceTargetDefEq tyInst]
      -- Auto-close trailing bound goal if possible (or try `using` terms).
      let mut finalGoals := epGoals ++ remStepGoals
      if let some bG := trailingBoundGoal? then
        let mut bClosed ← tryAutoCloseTrailingBound bG info2.mode
        if !bClosed then
          for uStx in usingStxs do
            if let some prf ← runCleanProbe? (fun e => pure (!e.hasSorry && !e.hasExprMVar)) do
                let v ← Term.elabTermEnsuringType uStx (some (← instantiateMVars (← bG.getType)))
                Term.synthesizeSyntheticMVarsNoPostponing
                instantiateMVars v then
              bG.assign prf
              bClosed := true
              break
        if !bClosed then
          let tyInst ← instantiateMVars (← bG.getType)
          finalGoals := finalGoals ++ [← bG.replaceTargetDefEq tyInst]
      setGoals (finalGoals ++ siblingGoals)

elab_rules : tactic
  | `(tactic| hybrid_step $[$spec?]?) =>
    runHybridStep spec? none
  | `(tactic| hybrid_step $[$spec?]? using $uStx) =>
    runHybridStep spec? (some uStx)

end Cslib.Tactic.GameHop.HybridStep

end
