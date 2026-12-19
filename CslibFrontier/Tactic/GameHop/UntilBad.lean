/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Tactic.GameHop
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Probability.PMF.Event

/-!
# Tactic for identical-until-bad cryptographic game hops

Two cryptographic games that run the same program against stateful oracle handlers agreeing until a
bad state (or couple a shared first-stage distribution outside a bad event) have distinguishing
advantage bounded by the probability of the bad event ([BonehShoup2023], Theorem 4.7).

This module provides `until_bad` together with canonical `Game.advantage` (`ℝ≥0` / `ℝ`),
`Pr[μ, bad]` (`ℝ`), and `CloseTo` bridge lemmas that keep `ℝ≥0∞` masses out of `Game.advantage`
statements:

* `until_bad`, `until_bad bad`, `until_bad using h`, `until_bad bad using h`: aligns shared leading
  `PMF.bind` / `Game.runStatelessOracle` prefixes, handles `Game.advantage_comm` / `CloseTo.symm`
  symmetry and `ℝ≥0` / `ℝ` coercions, and reduces stateful (`OracleComp.interpret` and
  `ProbOracleComp.runWith`), stateless-oracle (`Game.runStatelessOracle`), and mixture
  (`CloseTo.bind_of_eq_on`) hops to minimal `IdenticalUntilBad` and bad-event probability subgoals.

## Main definitions

* `until_bad`: discharge or reduce identical-until-bad game hops on `Game.advantage`,
  `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`,
  and `CloseTo` goals.

## Main results

* `Cslib.Crypto.Game.coe_advantage_interpret_le_of_identicalUntilBad`,
  `Cslib.Crypto.Game.advantage_interpret_le_of_identicalUntilBad`: real and `ℝ≥0` difference-lemma
  bridges for `OracleComp.interpret` using `Pr[μ, {x | bad x.2}]`.
* `Cslib.Crypto.Game.coe_advantage_runWith_le_of_identicalUntilBad`,
  `Cslib.Crypto.Game.advantage_runWith_le_of_identicalUntilBad`: real and `ℝ≥0` difference-lemma
  bridges for `ProbOracleComp.runWith` using `Pr[μ, {x | bad x.2}]`.
* `Cslib.Crypto.Game.closeTo_interpret_of_identicalUntilBad`,
  `Cslib.Crypto.Game.closeTo_interpret_bind_of_identicalUntilBad`,
  `Cslib.Crypto.Game.closeTo_runWith_of_identicalUntilBad`,
  `Cslib.Crypto.Game.closeTo_runWith_bind_of_identicalUntilBad`: `CloseTo` monotonicity bridges for
  stateful identical-until-bad runs.
* `Cslib.Crypto.Game.coe_advantage_bind_le_of_eq_on`,
  `Cslib.Crypto.Game.advantage_bind_le_of_eq_on`,
  `Cslib.Crypto.Game.closeTo_bind_of_eq_on_le`: mixture until-bad bridges from
  `Cslib.Interactive.CloseTo.bind_of_eq_on`.
* `Cslib.Crypto.Game.advantage_runStatelessOracle_bind_le_mul`,
  `Cslib.Crypto.Game.coe_advantage_runStatelessOracle_bind_le_mul`: `Pr[...]`-stated stateless
  oracle until-bad bridges.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Real-valued difference lemma for `OracleComp.interpret` with a trailing bad-event bound in
`Pr[...]` notation ([BonehShoup2023], Theorem 4.7). -/
theorem coe_advantage_interpret_le_of_identicalUntilBad {ι σ α : Type} {spec : ι → Type}
    {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (h : OracleComp.IdenticalUntilBad first second bad) (program : OracleComp spec α)
    (s : σ) (next : α × σ → Game) {B : ℝ}
    (hB : Pr[(OracleComp.interpret first program).run s, {x | bad x.2}] ≤ B) :
    (advantage (((OracleComp.interpret first program).run s).bind next)
      (((OracleComp.interpret second program).run s).bind next) : ℝ) ≤ B :=
  (h.advantage_le program s next).trans hB

/-- Nonnegative-real difference lemma for `OracleComp.interpret` with a bad-event bound in
`Pr[...]` notation ([BonehShoup2023], Theorem 4.7). -/
theorem advantage_interpret_le_of_identicalUntilBad {ι σ α : Type} {spec : ι → Type}
    {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (h : OracleComp.IdenticalUntilBad first second bad) (program : OracleComp spec α)
    (s : σ) (next : α × σ → Game) {B : ℝ≥0}
    (hB : Pr[(OracleComp.interpret first program).run s, {x | bad x.2}] ≤ (B : ℝ)) :
    advantage (((OracleComp.interpret first program).run s).bind next)
      (((OracleComp.interpret second program).run s).bind next) ≤ B :=
  NNReal.coe_le_coe.mp ((h.advantage_le program s next).trans hB)

/-- Real-valued difference lemma for `ProbOracleComp.runWith` with a trailing bad-event bound in
`Pr[...]` notation ([BonehShoup2023], Theorem 4.7). -/
theorem coe_advantage_runWith_le_of_identicalUntilBad {Query State α : Type}
    {spec : Query → Type} {first second : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → Game) {B : ℝ}
    (hB : Pr[ProbOracleComp.runWith first program s, {x | bad x.2}] ≤ B) :
    (advantage ((ProbOracleComp.runWith first program s).bind next)
      ((ProbOracleComp.runWith second program s).bind next) : ℝ) ≤ B :=
  (h.advantage_le program s next).trans hB

/-- Nonnegative-real difference lemma for `ProbOracleComp.runWith` with a bad-event bound in
`Pr[...]` notation ([BonehShoup2023], Theorem 4.7). -/
theorem advantage_runWith_le_of_identicalUntilBad {Query State α : Type}
    {spec : Query → Type} {first second : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → Game) {B : ℝ≥0}
    (hB : Pr[ProbOracleComp.runWith first program s, {x | bad x.2}] ≤ (B : ℝ)) :
    advantage ((ProbOracleComp.runWith first program s).bind next)
      ((ProbOracleComp.runWith second program s).bind next) ≤ B :=
  NNReal.coe_le_coe.mp ((h.advantage_le program s next).trans hB)

/-- All-events `CloseTo` difference lemma for `OracleComp.interpret` with monotone error bound. -/
theorem closeTo_interpret_of_identicalUntilBad {ι σ α : Type} {spec : ι → Type}
    {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (h : OracleComp.IdenticalUntilBad first second bad) (program : OracleComp spec α)
    (s : σ) {B : ℝ≥0∞}
    (hB : ((OracleComp.interpret first program).run s).toOuterMeasure {x | bad x.2} ≤ B) :
    CloseTo ((OracleComp.interpret first program).run s)
      ((OracleComp.interpret second program).run s) B :=
  (h.closeTo_run program s).mono hB

/-- All-events `CloseTo` difference lemma for `OracleComp.interpret` across a continuation `next`
with monotone error bound. -/
theorem closeTo_interpret_bind_of_identicalUntilBad {ι σ α β : Type} {spec : ι → Type}
    {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (h : OracleComp.IdenticalUntilBad first second bad) (program : OracleComp spec α)
    (s : σ) (next : α × σ → PMF β) {B : ℝ≥0∞}
    (hB : ((OracleComp.interpret first program).run s).toOuterMeasure {x | bad x.2} ≤ B) :
    CloseTo (((OracleComp.interpret first program).run s).bind next)
      (((OracleComp.interpret second program).run s).bind next) B :=
  (h.closeTo_bind program s next).mono hB

/-- All-events `CloseTo` difference lemma for `ProbOracleComp.runWith` with monotone error bound. -/
theorem closeTo_runWith_of_identicalUntilBad {Query State α : Type} {spec : Query → Type}
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) {B : ℝ≥0∞}
    (hB : (ProbOracleComp.runWith first program s).toOuterMeasure {x | bad x.2} ≤ B) :
    CloseTo (ProbOracleComp.runWith first program s) (ProbOracleComp.runWith second program s) B :=
  (h.closeTo_run program s).mono hB

/-- All-events `CloseTo` difference lemma for `ProbOracleComp.runWith` across a continuation `next`
with monotone error bound. -/
theorem closeTo_runWith_bind_of_identicalUntilBad {Query State α β : Type} {spec : Query → Type}
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → PMF β) {B : ℝ≥0∞}
    (hB : (ProbOracleComp.runWith first program s).toOuterMeasure {x | bad x.2} ≤ B) :
    CloseTo ((ProbOracleComp.runWith first program s).bind next)
      ((ProbOracleComp.runWith second program s).bind next) B :=
  (h.closeTo_bind program s next).mono hB

/-- Real-valued mixture until-bad bound: two game families agreeing on `μ.support` outside `bad`
have distinguishing advantage at most `Pr[μ, bad]`. -/
theorem coe_advantage_bind_le_of_eq_on {α : Type} (μ : PMF α) (f g : α → Game) (bad : Set α)
    {B : ℝ} (hagree : ∀ a ∈ μ.support, a ∉ bad → f a = g a) (hB : Pr[μ, bad] ≤ B) :
    (advantage (μ.bind f) (μ.bind g) : ℝ) ≤ B := by
  have hadv : (advantage (μ.bind f) (μ.bind g) : ℝ≥0∞) ≤ μ.toOuterMeasure bad :=
    closeTo_iff_coe_advantage_le.mp (Interactive.CloseTo.bind_of_eq_on μ f g bad hagree)
  have htoReal := ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top μ bad) hadv
  rw [ENNReal.coe_toReal] at htoReal
  exact htoReal.trans hB

/-- Nonnegative-real mixture until-bad bound: two game families agreeing on `μ.support` outside
`bad` have distinguishing advantage at most `B` whenever `Pr[μ, bad] ≤ B`. -/
theorem advantage_bind_le_of_eq_on {α : Type} (μ : PMF α) (f g : α → Game) (bad : Set α)
    {B : ℝ≥0} (hagree : ∀ a ∈ μ.support, a ∉ bad → f a = g a) (hB : Pr[μ, bad] ≤ (B : ℝ)) :
    advantage (μ.bind f) (μ.bind g) ≤ B :=
  NNReal.coe_le_coe.mp (coe_advantage_bind_le_of_eq_on μ f g bad hagree hB)

/-- Monotone `CloseTo` mixture until-bad bound from `CloseTo.bind_of_eq_on`. -/
theorem closeTo_bind_of_eq_on_le {α β : Type} (μ : PMF α) (f g : α → PMF β) (bad : Set α)
    {B : ℝ≥0∞} (hagree : ∀ a ∈ μ.support, a ∉ bad → f a = g a)
    (hB : μ.toOuterMeasure bad ≤ B) :
    CloseTo (μ.bind f) (μ.bind g) B :=
  (Interactive.CloseTo.bind_of_eq_on μ f g bad hagree).mono hB

private theorem tsum_mul_ite_eq_map_true {T : Type} (μ : PMF T) (p : T → Bool) :
    (∑' τ, μ τ * if p τ then (1 : ℝ≥0∞) else 0) = (μ.map p) true := by
  rw [PMF.map_apply]
  refine tsum_congr fun τ => ?_
  cases p τ <;> simp

/-- Real-valued stateless-oracle until-bad bound stated in `Pr[...]` notation: if `prog` makes at
most `Q` queries, `o₁ τ` agrees with `o₂` when `isBad τ req = false`, and each query triggers
`isBad` with probability at most `δ`, then replacing `o₁ τ` by `o₂` costs advantage at most
`Q * δ`. -/
theorem coe_advantage_runStatelessOracle_bind_le_mul {T α : Type} (μ : PMF T)
    (o₁ : T → List Bool → List Bool) (o₂ : List Bool → List Bool)
    (isBad : T → List Bool → Bool) (next : T → α → Game)
    {Q : ℕ} {δ B : ℝ}
    {prog : FunctionOracleComp Unit α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, Pr[μ.map fun τ => isBad τ req] ≤ δ)
    (hB : (Q : ℝ) * δ ≤ B) :
    (advantage
      (μ.bind fun τ => runStatelessOracle (o₁ τ) prog (next τ))
      (μ.bind fun τ => runStatelessOracle o₂ prog (next τ)) : ℝ) ≤ B := by
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg.trans (hbad [])
  have hbad' : ∀ req, (∑' τ, μ τ * if isBad τ req then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal δ := by
    intro req
    rw [tsum_mul_ite_eq_map_true]
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hbad req))
  have h := runStatelessOracle_bind_le μ o₁ o₂ isBad next hq hagree hbad' true
  have hne : (Q : ℝ≥0∞) * ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q) ENNReal.ofReal_ne_top
  have hadv := advantage_le_of_apply_le hne h.1 h.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ0] at hadv
  exact hadv.trans hB

/-- Nonnegative-real stateless-oracle until-bad bound stated in `Pr[...]` notation. -/
theorem advantage_runStatelessOracle_bind_le_mul {T α : Type} (μ : PMF T)
    (o₁ : T → List Bool → List Bool) (o₂ : List Bool → List Bool)
    (isBad : T → List Bool → Bool) (next : T → α → Game)
    {Q : ℕ} {δ B : ℝ≥0}
    {prog : FunctionOracleComp Unit α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, Pr[μ.map fun τ => isBad τ req] ≤ (δ : ℝ))
    (hB : (Q : ℝ≥0) * δ ≤ B) :
    advantage
      (μ.bind fun τ => runStatelessOracle (o₁ τ) prog (next τ))
      (μ.bind fun τ => runStatelessOracle o₂ prog (next τ)) ≤ B := by
  refine NNReal.coe_le_coe.mp (coe_advantage_runStatelessOracle_bind_le_mul μ o₁ o₂ isBad next hq
    hagree hbad ?_)
  exact_mod_cast hB

end Cslib.Crypto.Game

namespace Cslib.Tactic.GameHop.UntilBad

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open Cslib.Tactic.BindChain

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

/-- Reduce `Game.succProbability G₀ ≤ Game.succProbability G₁ + B` (and its `ℝ` coercion) or
unfold `Encryption.advantage` / `Experiment.advantage` into a `ParsedGoal`. -/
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
            | throwError "until_bad: unexpected subgoals reducing `Game.succProbability`"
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
            | throwError "until_bad: unexpected subgoals reducing `Game.succProbability`"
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
              | throwError "until_bad: unexpected subgoals reducing `(succProbability : ℝ)`"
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
              | throwError "until_bad: unexpected subgoals reducing `(succProbability : ℝ)`"
            return (g', { mode := .advReal, lhs := g₀, rhs := g₁, bound := B })
    throwError "until_bad: expected a `Game.advantage`, `(Game.advantage : ℝ)`, \
      `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal\
      {indentExpr orig}"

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

/-- Flip `L` and `R` in `goal` via `Game.advantage_comm` or `CloseTo.symm`. -/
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

/-- Normalize `lhs` and `rhs` heads via `BindChain.normalizeBindHead`, updating `goal`. -/
private meta def normalizeGoalHeads (goal : MVarId) (info : ParsedGoal) :
    MetaM (MVarId × ParsedGoal) := goal.withContext do
  let (lNorm, hl?) ← normalizeBindHead info.lhs
  let (rNorm, hr?) ← normalizeBindHead info.rhs
  if hl?.isNone && hr?.isNone then
    return (goal, info)
  let origProp ← instantiateMVars (← goal.getType)
  let newProp ← rebuildGoalProp info.mode lNorm rNorm info.bound
  let uL ← getLevel (← inferType info.lhs)
  let uR ← getLevel (← inferType info.rhs)
  let mut curProp ← rebuildGoalProp info.mode info.lhs info.rhs info.bound
  let mut hAcc? : Option Expr := none
  if origProp != curProp then
    hAcc? := some (← castEqProof origProp curProp (← mkEqRefl curProp))
  if let some hL := hl? then
    let ctxL ← withLocalDeclD `_L (← inferType info.lhs) fun xL => do
      mkLambdaFVars #[xL] (← rebuildGoalProp info.mode xL info.rhs info.bound)
    let midProp ← rebuildGoalProp info.mode lNorm info.rhs info.bound
    let hStep := mkApp6 (mkConst ``congrArg [uL, .succ .zero])
      (← inferType info.lhs) (mkSort .zero) info.lhs lNorm ctxL (← castEqProof info.lhs lNorm hL)
    hAcc? ← chainEqOpt origProp midProp hAcc? (some hStep)
    curProp := midProp
  if let some hR := hr? then
    let ctxR ← withLocalDeclD `_R (← inferType info.rhs) fun xR => do
      mkLambdaFVars #[xR] (← rebuildGoalProp info.mode lNorm xR info.bound)
    let hStep := mkApp6 (mkConst ``congrArg [uR, .succ .zero])
      (← inferType info.rhs) (mkSort .zero) info.rhs rNorm ctxR (← castEqProof info.rhs rNorm hR)
    hAcc? ← chainEqOpt origProp newProp hAcc? (some hStep)
  let hFinal := hAcc?.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) newProp)
  let g' ← goal.replaceTargetEq newProp (← castEqProof origProp newProp hFinal)
  return (g', { info with lhs := lNorm, rhs := rNorm })

private meta def defEqInst (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances <| isDefEq a b

/-- Run a speculative `TacticM` action, restoring state and messages on failure or logged error. -/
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

private meta def tryElabExpected? (stx : Syntax) (ty : Expr) : TacticM (Option Expr) :=
  runCleanProbe?
    (fun e => do
      let tyInst ← instantiateMVars ty
      return !e.hasSorry && !tyInst.hasSorry && !e.hasExprMVar && !tyInst.hasExprMVar)
    do
      let v ← Term.elabTermEnsuringType stx (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v

private meta def tryElabStandalone? (stx : Syntax) : TacticM (Option (Expr × Expr)) :=
  runCleanProbe?
    (fun (e, ty) => pure (!e.hasSorry && !ty.hasSorry && !e.hasExprMVar && !ty.hasExprMVar))
    do
      let v ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars v
      let ty ← instantiateMVars (← inferType e)
      return (e, ty)

/-! ### Recognizing stateful runs, stateless oracles, and bad events -/

private structure RunInterpretParts where
  ι : Expr
  σ : Expr
  α : Expr
  spec : Expr
  handler : Expr
  program : Expr
  init : Expr

/-- Match `(OracleComp.interpret handler program).run s` (with `StateT σ PMF`). -/
private meta def matchRunInterpret? (e : Expr) : MetaM (Option RunInterpretParts) := do
  let e ← stripSpineLetsM e
  if e.isAppOfArity ``StateT.run 5 then
    let args := e.getAppArgs
    let σ := args[0]!
    let m := args[1]!.cleanupAnnotations
    let α := args[2]!
    let act := (← stripSpineLetsM args[3]!).cleanupAnnotations
    let init := args[4]!
    if m.isConstOf ``PMF && act.isAppOfArity ``OracleComp.interpret 7 then
      let iargs := act.getAppArgs
      return some {
        ι := iargs[0]!
        σ := σ
        α := α
        spec := iargs[1]!
        handler := iargs[5]!
        program := iargs[6]!
        init := init
      }
  return none

private structure RunWithParts where
  queryTy : Expr
  stateTy : Expr
  α : Expr
  spec : Expr
  handler : Expr
  program : Expr
  init : Expr

/-- Match `ProbOracleComp.runWith handler program s`. -/
private meta def matchRunWith? (e : Expr) : MetaM (Option RunWithParts) := do
  let e ← stripSpineLetsM e
  if e.isAppOfArity ``ProbOracleComp.runWith 7 then
    let args := e.getAppArgs
    return some {
      queryTy := args[0]!
      spec := args[1]!
      stateTy := args[2]!
      α := args[3]!
      handler := args[4]!
      program := args[5]!
      init := args[6]!
    }
  return none

/-- Match `μ.toOuterMeasure S` or `Pr[μ, S]` (i.e. `(μ.toOuterMeasure S).toReal`), returning
`(μ, S)`. -/
private meta def matchMeasureEvent? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e0 := e.cleanupAnnotations
  let mass :=
    if e0.isAppOfArity ``ENNReal.toReal 1 then e0.getAppArgs[0]!.cleanupAnnotations
    else e0
  if mass.isAppOfArity ``DFunLike.coe 6 then
    let args := mass.getAppArgs
    let om := args[4]!.cleanupAnnotations
    if om.isAppOfArity ``PMF.toOuterMeasure 2 then
      return some (om.getAppArgs[1]!, args[5]!)
  return none

/-- Extract a state predicate `bad : σ → Prop` from a set `{x : α × σ | bad x.2}`. -/
private meta def extractStatePred? (σ : Expr) (setExpr : Expr) : MetaM (Option Expr) := do
  let s := setExpr.cleanupAnnotations
  let .lam xName xTy body _ := s | return none
  let xTyW ← whnfR xTy
  if !xTyW.isAppOfArity ``Prod 2 then return none
  let α := xTyW.getAppArgs[0]!
  let σ' := xTyW.getAppArgs[1]!
  unless ← defEqInst σ' σ do return none
  let pred? ← withLocalDeclD xName xTy fun x => do
    let b := body.instantiate1 x
    let sndX ← mkAppM ``Prod.snd #[x]
    withLocalDeclD `s σ fun sVar => do
      let b' ← Meta.kabstract b sndX
      let replaced := b'.instantiate1 sVar
      if replaced.containsFVar x.fvarId! then
        return none
      return some (← mkLambdaFVars #[sVar] replaced)
  if pred?.isSome then return pred?
  -- Fallback: check if `b` destructures `x` with `Prod.casesOn` / matcher `(a, s) => P s`.
  let _ := α
  return none

/-- Extract a `Set α` (or `σ → Prop`) predicate from a `Pr[(fun x => decide ...) <$> μ]` or
`Game.succProbability (μ.map fun x => decide ...)` bound expression. -/
private meta def matchDecideBound? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e0 := e.cleanupAnnotations
  -- Unwrap `(Game.succProbability g : ℝ)` or `Game.succProbability g` or `(g true).toReal`.
  let g? : Option Expr :=
    if e0.isAppOfArity ``Game.succProbability 1 then
      some e0.getAppArgs[0]!
    else if e0.isAppOfArity ``NNReal.toReal 1 then
      let inner := e0.getAppArgs[0]!.cleanupAnnotations
      if inner.isAppOfArity ``Game.succProbability 1 then some inner.getAppArgs[0]! else none
    else if e0.isAppOfArity ``ENNReal.toReal 1 then
      let inner := e0.getAppArgs[0]!.cleanupAnnotations
      if inner.isAppOfArity ``DFunLike.coe 6 && inner.getAppArgs[5]!.isConstOf ``Bool.true then
        some inner.getAppArgs[4]!
      else none
    else none
  let some g := g? | return none
  let g ← stripSpineLetsM g
  let fnMu? : Option (Expr × Expr) :=
    if g.isAppOfArity ``PMF.map 4 then
      some (g.getAppArgs[2]!, g.getAppArgs[3]!)
    else if g.isAppOfArity ``Functor.map 6 then
      some (g.getAppArgs[4]!, g.getAppArgs[5]!)
    else none
  let some (fn, μ) := fnMu? | return none
  let .lam xName xTy body _ := fn.cleanupAnnotations | return none
  let pred? ← withLocalDeclD xName xTy fun x => do
    let b := (body.instantiate1 x).cleanupAnnotations
    if b.isAppOfArity ``decide 2 then
      return some (← mkLambdaFVars #[x] b.getAppArgs[0]!)
    return none
  return pred?.map (μ, ·)

/-- Check if `using` proof `uExpr : uTy` proves `OracleComp.IdenticalUntilBad` or
`ProbOracleComp.IdenticalUntilBad` for `(h₁, h₂)` (or `(h₂, h₁)`), returning
`(badPred, flipped, alignedProof)`. -/
private meta def matchIdenticalUntilBadProof? (isProb : Bool) (h₁ h₂ : Expr)
    (uExpr uTy : Expr) : MetaM (Option (Expr × Bool × Expr)) := do
  let tc := (← whnfR uTy).cleanupAnnotations
  if tc.isAppOfArity ``OracleComp.IdenticalUntilBad 6 then
    let args := tc.getAppArgs
    let f1 := args[3]!; let f2 := args[4]!; let bad := args[5]!
    if (← defEqInst f1 h₁) && (← defEqInst f2 h₂) then
      let prf ← if isProb then mkAppM ``OracleComp.IdenticalUntilBad.probOracleComp #[uExpr]
        else pure uExpr
      return some (bad, false, prf)
    if (← defEqInst f1 h₂) && (← defEqInst f2 h₁) then
      let prf ← if isProb then mkAppM ``OracleComp.IdenticalUntilBad.probOracleComp #[uExpr]
        else pure uExpr
      return some (bad, true, prf)
  if tc.isAppOfArity ``ProbOracleComp.IdenticalUntilBad 6 then
    let args := tc.getAppArgs
    let f1 := args[3]!; let f2 := args[4]!; let bad := args[5]!
    if (← defEqInst f1 h₁) && (← defEqInst f2 h₂) then
      let prf ← if isProb then pure uExpr
        else mkAppM ``ProbOracleComp.IdenticalUntilBad.toOracleComp #[uExpr]
      return some (bad, false, prf)
    if (← defEqInst f1 h₂) && (← defEqInst f2 h₁) then
      let prf ← if isProb then pure uExpr
        else mkAppM ``ProbOracleComp.IdenticalUntilBad.toOracleComp #[uExpr]
      return some (bad, true, prf)
  return none

/-- Try auto-closing a trailing bad-event bound goal `lhs ≤ B` (handling mvar `B`, `le_rfl`,
`Pr[(fun x => decide ...) <$> μ]` / `Game.succProbability` normalization, and `ring1`). -/
private meta def tryAutoCloseBadBound (boundGoal : MVarId) : TacticM Bool :=
  boundGoal.withContext do
    let ty ← instantiateMVars (← boundGoal.getType)
    let p := ty.cleanupAnnotations
    if !p.isAppOfArity ``LE.le 4 then return false
    let lhs := p.getAppArgs[2]!
    let rhs := p.getAppArgs[3]!
    -- Case 1: RHS is an uninstantiated metavariable (e.g. `?ε_i` from `game_trans`)
    let rhsUnwrapped :=
      if rhs.isAppOfArity ``NNReal.toReal 1 then rhs.getAppArgs[0]! else rhs
    if rhs.isMVar then
      if ← withReducibleAndInstances (isDefEq rhs lhs) then
        boundGoal.assign (← mkAppM ``le_refl #[lhs])
        return true
    if rhsUnwrapped.isMVar && rhs != rhsUnwrapped then
      -- Cannot unify `(B : ℝ)` directly with arbitrary `Pr[...]` unless `B` is already concrete;
      -- leave the goal open for the caller.
      return false
    -- Case 2: Direct reducible/instances defeq `lhs ≡ rhs`
    if ← defEqInst lhs rhs then
      boundGoal.assign (← mkAppM ``le_refl #[lhs])
      return true
    -- Case 3: `Pr[μ, s] ≤ Pr[(fun x => decide (x ∈ s)) <$> μ]` or `Game.succProbability` form
    let saved ← saveState
    try
      Term.withoutErrToSorry do
        setGoals [boundGoal]
        evalTactic (← `(tactic|
          (try simp only [Game.coe_succProbability, ← PMF.monad_map_eq_map,
             Cslib.Probability.PMF.probability_map_decide_mem, Set.mem_ofPred_eq]);
          first | exact le_rfl | ring1 | (push_cast; ring1)))
        unless (← getUnsolvedGoals).isEmpty do failure
      return true
    catch _ =>
      saved.restore
      return false

/-- Try closing any of `goals` using the terms in `usingStxs` (order-independent, also checking
instantiation of peeled binder variables `peeledVars`). Returns the remaining unsolved goals. -/
private meta def dischargeWithUsing (goals : List MVarId) (usingStxs : Array Syntax)
    (peeledVars : Array Expr) : TacticM (List MVarId) := do
  if usingStxs.isEmpty then return goals
  let mut rem := goals
  for uStx in usingStxs do
    let mut matched := false
    let mut nextRem : List MVarId := []
    for g in rem do
      if matched then
        nextRem := nextRem ++ [g]
        continue
      let ok ← g.withContext do
        let gTy ← instantiateMVars (← g.getType)
        if let some prf ← tryElabExpected? uStx gTy then
          g.assign prf
          return true
        if !peeledVars.isEmpty then
          if let some (uExpr, _) ← tryElabStandalone? uStx then
            -- Try applying `uExpr` to the peeled variables in sequence.
            let applied? ← runCleanProbe?
              (fun pf => do
                let pf ← instantiateMVars pf
                return !pf.hasSorry && !pf.hasExprMVar)
              do
                let mut cur := uExpr
                for v in peeledVars do
                  let curTy ← whnf (← inferType cur)
                  if curTy.isForall then
                    let vTy ← inferType v
                    if ← withNewMCtxDepth (isDefEq curTy.bindingDomain! vTy) then
                      cur := mkApp cur v
                unless ← isDefEq (← inferType cur) gTy do failure
                instantiateMVars cur
            if let some pf := applied? then
              g.assign pf
              return true
        return false
      if ok then
        matched := true
      else
        nextRem := nextRem ++ [g]
    rem := nextRem
  return rem

/-! ### Pattern 1 & 2: Stateful `OracleComp.interpret` and `ProbOracleComp.runWith` -/

private meta def tryStatefulUntilBad? (goal : MVarId) (info : ParsedGoal)
    (badStx? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := goal.withContext do
  -- Extract `(isProb, runL, runR, next?)` from `(info.lhs, info.rhs)`.
  let (isProb, h₁, h₂, prog, init, next?, σ) ← do
    if info.lhs.isAppOfArity ``PMF.bind 4 && info.rhs.isAppOfArity ``PMF.bind 4 then
      let lArgs := info.lhs.getAppArgs
      let rArgs := info.rhs.getAppArgs
      let pL := lArgs[2]!; let kL := lArgs[3]!
      let pR := rArgs[2]!; let kR := rArgs[3]!
      if ← defEqInst kL kR then
        if let (some rL, some rR) := (← matchRunInterpret? pL, ← matchRunInterpret? pR) then
          if (← defEqInst rL.program rR.program) && (← defEqInst rL.init rR.init) then
            pure (false, rL.handler, rR.handler, rL.program, rL.init, some kL, rL.σ)
          else return none
        else if let (some rL, some rR) := (← matchRunWith? pL, ← matchRunWith? pR) then
          if (← defEqInst rL.program rR.program) && (← defEqInst rL.init rR.init) then
            pure (true, rL.handler, rR.handler, rL.program, rL.init, some kL, rL.stateTy)
          else return none
        else return none
      else return none
    else if let .closeTo _ := info.mode then
      if let (some rL, some rR) :=
          (← matchRunInterpret? info.lhs, ← matchRunInterpret? info.rhs) then
        if (← defEqInst rL.program rR.program) && (← defEqInst rL.init rR.init) then
          pure (false, rL.handler, rR.handler, rL.program, rL.init, none, rL.σ)
        else return none
      else if let (some rL, some rR) := (← matchRunWith? info.lhs, ← matchRunWith? info.rhs) then
        if (← defEqInst rL.program rR.program) && (← defEqInst rL.init rR.init) then
          pure (true, rL.handler, rR.handler, rL.program, rL.init, none, rL.stateTy)
        else return none
      else return none
    else return none
  -- Check if any `using` term supplies an `IdenticalUntilBad` proof (possibly instantiated by
  -- peeled variables).
  let mut iubProof? : Option (Expr × Bool × Expr × Nat) := none
  for idx in [0:usingStxs.size] do
    if iubProof?.isSome then break
    let uStx := usingStxs[idx]!
    if let some (uExpr, uTy) ← tryElabStandalone? uStx then
      if let some (badE, flipped, pf) ← matchIdenticalUntilBadProof? isProb h₁ h₂ uExpr uTy then
        iubProof? := some (badE, flipped, pf, idx)
      else if !peeledVars.isEmpty then
        -- Try applying `uExpr` to peeled variables first.
        let mut cur := uExpr
        for v in peeledVars do
          let curTy ← whnf (← inferType cur)
          if curTy.isForall then
            let vTy ← inferType v
            if ← withNewMCtxDepth (isDefEq curTy.bindingDomain! vTy) then
              cur := mkApp cur v
        let curTy ← instantiateMVars (← inferType cur)
        if let some (badE, flipped, pf) ← matchIdenticalUntilBadProof? isProb h₁ h₂ cur curTy then
          iubProof? := some (badE, flipped, pf, idx)
  -- Check if `info.bound` refers to `h₂` (indicating symmetric orientation) or exposes `bad`.
  let mut boundBad? : Option (Expr × Bool) := none
  if let some (μB, setB) ← matchMeasureEvent? info.bound then
    if let some badPred ← extractStatePred? σ setB then
      if isProb then
        if let some rB ← matchRunWith? μB then
          if ← defEqInst rB.handler h₂ then boundBad? := some (badPred, true)
          else if ← defEqInst rB.handler h₁ then boundBad? := some (badPred, false)
      else
        if let some rB ← matchRunInterpret? μB then
          if ← defEqInst rB.handler h₂ then boundBad? := some (badPred, true)
          else if ← defEqInst rB.handler h₁ then boundBad? := some (badPred, false)
  if boundBad?.isNone then
    if let some (μB, setB) ← matchDecideBound? info.bound then
      if let some badPred ← extractStatePred? σ setB then
        if isProb then
          if let some rB ← matchRunWith? μB then
            if ← defEqInst rB.handler h₂ then boundBad? := some (badPred, true)
            else if ← defEqInst rB.handler h₁ then boundBad? := some (badPred, false)
        else
          if let some rB ← matchRunInterpret? μB then
            if ← defEqInst rB.handler h₂ then boundBad? := some (badPred, true)
            else if ← defEqInst rB.handler h₁ then boundBad? := some (badPred, false)
  -- Determine `bad : σ → Prop` and whether to flip the goal to evaluate `bad` on `h₂`.
  let badPredTy ← mkArrow σ (mkSort .zero)
  let explicitBad? ← match badStx? with
    | some stx => tryElabExpected? stx badPredTy
    | none => pure none
  let (badPred, wantFlip, iubPrf?, usedIdx?) ← match explicitBad?, iubProof?, boundBad? with
    | some bE, some (bU, fl, pf, idx), some (_, bFl) =>
      if ← defEqInst bE bU then
        -- If `bFl ≠ fl`, symmetrize `pf` so the bad-event probability matches `info.bound`.
        let pf' ← if bFl == fl then pure pf
          else if isProb then mkAppM ``ProbOracleComp.IdenticalUntilBad.symm #[pf]
          else mkAppM ``OracleComp.IdenticalUntilBad.symm #[pf]
        pure (bE, bFl, some pf', some idx)
      else
        pure (bE, bFl, none, none)
    | some bE, some (bU, fl, pf, idx), none =>
      if ← defEqInst bE bU then pure (bE, fl, some pf, some idx)
      else pure (bE, false, none, none)
    | some bE, none, some (_, bFl) => pure (bE, bFl, none, none)
    | some bE, none, none => pure (bE, false, none, none)
    | none, some (bE, fl, pf, idx), some (_, bFl) =>
      let pf' ← if bFl == fl then pure pf
        else if isProb then mkAppM ``ProbOracleComp.IdenticalUntilBad.symm #[pf]
        else mkAppM ``OracleComp.IdenticalUntilBad.symm #[pf]
      pure (bE, bFl, some pf', some idx)
    | none, some (bE, fl, pf, idx), none => pure (bE, fl, some pf, some idx)
    | none, none, some (bE, bFl) => pure (bE, bFl, none, none)
    | none, none, none =>
      throwError "until_bad: could not infer the bad-state predicate `bad : {σ} → Prop`; \
        supply it via `until_bad bad` or pass an `IdenticalUntilBad` proof via `until_bad using h`"
  -- Flip goal if needed (saving state so any unification mismatch rolls back cleanly).
  let saved ← saveState
  let (curGoal, curInfo) ← if wantFlip then flipGoal goal info else pure (goal, info)
  let (fFirst, fSecond) := if wantFlip then (h₂, h₁) else (h₁, h₂)
  curGoal.withContext do
    -- Construct the `IdenticalUntilBad` premise (or open subgoal).
    -- For interactive `ProbOracleComp` goals without `using`, ask for the cleaner
    -- `OracleComp.IdenticalUntilBad` and lift via `.probOracleComp` so callers never see `Sum.inl`.
    let mut openGoals : List MVarId := []
    let iubTerm : Expr ← match iubPrf? with
      | some pf => pure pf
      | none =>
        let ocIubTy ← mkAppM ``OracleComp.IdenticalUntilBad #[fFirst, fSecond, badPred]
        let m ← mkFreshExprSyntheticOpaqueMVar ocIubTy `until_bad
        openGoals := openGoals ++ [m.mvarId!]
        if isProb then mkAppM ``OracleComp.IdenticalUntilBad.probOracleComp #[m]
        else pure m
    -- Apply the appropriate bridge theorem.
    let appPrf ← match curInfo.mode, isProb, next? with
      | .advReal, false, some next =>
        mkAppM ``Game.coe_advantage_interpret_le_of_identicalUntilBad #[iubTerm, prog, init, next]
      | .advNNReal, false, some next =>
        mkAppM ``Game.advantage_interpret_le_of_identicalUntilBad #[iubTerm, prog, init, next]
      | .advReal, true, some next =>
        mkAppM ``Game.coe_advantage_runWith_le_of_identicalUntilBad #[iubTerm, prog, init, next]
      | .advNNReal, true, some next =>
        mkAppM ``Game.advantage_runWith_le_of_identicalUntilBad #[iubTerm, prog, init, next]
      | .closeTo _, false, none =>
        mkAppM ``Game.closeTo_interpret_of_identicalUntilBad #[iubTerm, prog, init]
      | .closeTo _, false, some next =>
        mkAppM ``Game.closeTo_interpret_bind_of_identicalUntilBad #[iubTerm, prog, init, next]
      | .closeTo _, true, none =>
        mkAppM ``Game.closeTo_runWith_of_identicalUntilBad #[iubTerm, prog, init]
      | .closeTo _, true, some next =>
        mkAppM ``Game.closeTo_runWith_bind_of_identicalUntilBad #[iubTerm, prog, init, next]
      | _, _, _ =>
        saved.restore
        return none
    let appTy ← inferType appPrf
    -- Instantiate trailing implicit `{B}` and create the `hB` subgoal without unfolding `CloseTo`.
    let (mvars, _, concl) ← forallMetaTelescope appTy
    unless ← isDefEq concl (← curGoal.getType) do
      saved.restore
      return none
    let fullApp := mkAppN appPrf mvars
    curGoal.assign fullApp
    -- The last mvar is `hB` (the bad-event probability bound).
    let mut remUsing : Array Syntax := #[]
    for idx in [0:usingStxs.size] do
      if usedIdx? != some idx then
        remUsing := remUsing.push usingStxs[idx]!
    let hBMVar := mvars[mvars.size - 1]!.mvarId!
    let hBClosed ← tryAutoCloseBadBound hBMVar
    if !hBClosed then
      let tyInst ← instantiateMVars (← hBMVar.getType)
      openGoals := openGoals ++ [← hBMVar.replaceTargetDefEq tyInst]
    let finalGoals ← dischargeWithUsing openGoals remUsing peeledVars
    return some finalGoals

/-! ### Pattern 4: Stateless oracle until-bad (`Game.runStatelessOracle`) -/

private structure StatelessOracleParts where
  T : Expr
  α : Expr
  μ : Expr
  o₁ : Expr
  o₂ : Expr
  prog : Expr
  next : Expr
  flipped : Bool

/-- Match `μ.bind fun τ => runStatelessOracle (o₁ τ) prog (next τ)` vs
`μ.bind fun τ => runStatelessOracle o₂ prog (next τ)` (in either orientation). -/
private meta def matchStatelessOraclePair? (lhs rhs : Expr) :
    MetaM (Option StatelessOracleParts) := do
  if !lhs.isAppOfArity ``PMF.bind 4 || !rhs.isAppOfArity ``PMF.bind 4 then return none
  let lArgs := lhs.getAppArgs
  let rArgs := rhs.getAppArgs
  let T := lArgs[0]!; let μL := lArgs[2]!; let kL := lArgs[3]!
  let μR := rArgs[2]!; let kR := rArgs[3]!
  unless ← defEqInst μL μR do return none
  withBody kL fun τ bodyL => do
    let bL ← stripSpineLetsM bodyL
    let bR ← stripSpineLetsM (kR.beta #[τ])
    if !bL.isAppOfArity ``Game.runStatelessOracle 4 ||
        !bR.isAppOfArity ``Game.runStatelessOracle 4 then
      return none
    let aL := bL.getAppArgs
    let aR := bR.getAppArgs
    let αL := aL[0]!; let oL := aL[1]!; let progL := aL[2]!; let nextL := aL[3]!
    let αR := aR[0]!; let oR := aR[1]!; let progR := aR[2]!; let nextR := aR[3]!
    unless (← defEqInst αL αR) && (← defEqInst progL progR) && (← defEqInst nextL nextR) do
      return none
    if progL.containsFVar τ.fvarId! then return none
    let nextFn ← mkLambdaFVars #[τ] nextL
    if !oR.containsFVar τ.fvarId! then
      let o₁Fn ← mkLambdaFVars #[τ] oL
      return some {
        T := T, α := αL, μ := μL, o₁ := o₁Fn, o₂ := oR, prog := progL, next := nextFn,
        flipped := false
      }
    if !oL.containsFVar τ.fvarId! then
      let o₁Fn ← mkLambdaFVars #[τ] oR
      return some {
        T := T, α := αL, μ := μL, o₁ := o₁Fn, o₂ := oL, prog := progL, next := nextFn,
        flipped := true
      }
    return none

private meta def tryStatelessUntilBad? (goal : MVarId) (info : ParsedGoal)
    (badStx? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := goal.withContext do
  if let .closeTo _ := info.mode then return none
  let some parts ← matchStatelessOraclePair? info.lhs info.rhs | return none
  let listBool ← mkAppM ``List #[mkConst ``Bool]
  let isBadTy ← mkArrow parts.T (← mkArrow listBool (mkConst ``Bool))
  let some stx := badStx? | return none
  let some isBad ← tryElabExpected? stx isBadTy | return none
  let saved ← saveState
  let (curGoal, curInfo) ← if parts.flipped then flipGoal goal info else pure (goal, info)
  curGoal.withContext do
    let lemName := match curInfo.mode with
      | .advNNReal => ``Game.advantage_runStatelessOracle_bind_le_mul
      | .advReal => ``Game.coe_advantage_runStatelessOracle_bind_le_mul
      | .closeTo _ => ``Game.advantage_runStatelessOracle_bind_le_mul
    let lemConst ← mkConstWithFreshMVarLevels lemName
    let (mvars, _, concl) ← forallMetaTelescope (← inferType lemConst)
    let ok ← (isDefEq mvars[0]! parts.T) <&&>
      (isDefEq mvars[1]! parts.α) <&&>
      (isDefEq mvars[2]! parts.μ) <&&>
      (isDefEq mvars[3]! parts.o₁) <&&>
      (isDefEq mvars[4]! parts.o₂) <&&>
      (isDefEq mvars[5]! isBad) <&&>
      (isDefEq mvars[6]! parts.next) <&&>
      (isDefEq mvars[9]! curInfo.bound) <&&>
      (isDefEq mvars[10]! parts.prog) <&&>
      (isDefEq concl (← curGoal.getType))
    unless ok do
      saved.restore
      return none
    curGoal.assign (mkAppN lemConst mvars)
    -- Trailing 4 mvars are `[hq, hagree, hbad, hB]`.
    let n := mvars.size
    let hqG := mvars[n - 4]!.mvarId!
    let hagreeG := mvars[n - 3]!.mvarId!
    let hbadG := mvars[n - 2]!.mvarId!
    let hBG := mvars[n - 1]!.mvarId!
    let preGoals ← dischargeWithUsing [hqG, hagreeG, hbadG] usingStxs peeledVars
    let hBClosed ← tryAutoCloseBadBound hBG
    let mut allGoals : List MVarId := []
    for g in preGoals do
      let tyInst ← instantiateMVars (← g.getType)
      allGoals := allGoals ++ [← g.replaceTargetDefEq tyInst]
    if !hBClosed then
      let tyInst ← instantiateMVars (← hBG.getType)
      allGoals := allGoals ++ [← hBG.replaceTargetDefEq tyInst]
    return some allGoals

/-! ### Pattern 3: Mixture agreeing off a bad set (`CloseTo.bind_of_eq_on`) -/

private meta def tryMixtureUntilBad? (goal : MVarId) (info : ParsedGoal)
    (badStx? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := goal.withContext do
  if !info.lhs.isAppOfArity ``PMF.bind 4 || !info.rhs.isAppOfArity ``PMF.bind 4 then return none
  let lArgs := info.lhs.getAppArgs
  let rArgs := info.rhs.getAppArgs
  let α := lArgs[0]!; let β := lArgs[1]!; let μL := lArgs[2]!; let f := lArgs[3]!
  let μR := rArgs[2]!; let g := rArgs[3]!
  unless ← defEqInst μL μR do return none
  -- Resolve `bad : Set α`: from explicit `badStx?` (coercing `α → Bool` to `{a | p a = true}`),
  -- or from `info.bound` (`Pr[μ, bad]` / `μ.toOuterMeasure bad` / `decide` bound),
  -- or from a `using` proof of `∀ a ∈ μ.support, a ∉ bad → f a = g a`.
  let setTy ← mkAppM ``Set #[α]
  let explicitBad? ← match badStx? with
    | some stx =>
      match ← tryElabExpected? stx setTy with
      | some b => pure (some b)
      | none =>
        let boolPredTy ← mkArrow α (mkConst ``Bool)
        match ← tryElabExpected? stx boolPredTy with
        | some bp =>
          let pred ← withLocalDeclD `a α fun a => do
            mkLambdaFVars #[a] (← mkEq (mkApp bp a) (mkConst ``Bool.true))
          let s ← mkAppM ``Set.ofPred #[pred]
          pure (some s)
        | none => pure none
    | none => pure none
  let boundBad? ← do
    if let some (μB, setB) ← matchMeasureEvent? info.bound then
      if ← defEqInst μB μL then pure (some setB) else pure none
    else if let some (μB, setB) ← matchDecideBound? info.bound then
      if ← defEqInst μB μL then pure (some setB) else pure none
    else pure none
  let mut usingAgree? : Option (Expr × Bool × Expr × Nat) := none
  for idx in [0:usingStxs.size] do
    if usingAgree?.isSome then break
    let uStx := usingStxs[idx]!
    if let some (uExpr, uTy) ← tryElabStandalone? uStx then
      -- Match `∀ a ∈ μ.support, a ∉ bad → f a = g a` (or `g a = f a`).
      let found? ← withNewMCtxDepth do
        let (xs, _, body) ← forallMetaTelescopeReducing uTy
        if xs.size == 3 then
          let hNotMemTy ← inferType xs[2]!
          if let some notInner := hNotMemTy.not? then
            if notInner.isAppOfArity ``Membership.mem 5 then
              let badCand := notInner.getAppArgs[3]!
              if ← defEqInst (← inferType badCand) setTy then
                if let some (_, eqL, eqR) := body.cleanupAnnotations.eq? then
                  let a := xs[0]!
                  if (← defEqInst eqL (f.beta #[a])) && (← defEqInst eqR (g.beta #[a])) then
                    return some (← instantiateMVars badCand, false)
                  if (← defEqInst eqL (g.beta #[a])) && (← defEqInst eqR (f.beta #[a])) then
                    return some (← instantiateMVars badCand, true)
        return none
      if let some (bCand, fl) := found? then
        usingAgree? := some (bCand, fl, uExpr, idx)
  -- Require at least one signal (`badStx?`, `boundBad?`, or `usingAgree?`) so we don't mistakenly
  -- swallow an outer shared prefix `μ.bind` before peeling down to a stateful oracle run!
  let (badSet, wantFlip, agreePrf?, usedIdx?) ← match explicitBad?, usingAgree?, boundBad? with
    | some b, some (bU, fl, pf, idx), _ =>
      if ← defEqInst b bU then pure (b, fl, some pf, some idx)
      else pure (b, false, none, none)
    | some b, none, _ => pure (b, false, none, none)
    | none, some (b, fl, pf, idx), _ => pure (b, fl, some pf, some idx)
    | none, none, some b => pure (b, false, none, none)
    | none, none, none => return none
  let saved ← saveState
  let (curGoal, curInfo) ← if wantFlip then flipGoal goal info else pure (goal, info)
  let (f', g') := if wantFlip then (g, f) else (f, g)
  curGoal.withContext do
    let lemmaBase := match curInfo.mode with
      | .advReal =>
        mkAppN (mkConst ``Game.coe_advantage_bind_le_of_eq_on)
          #[α, μL, f', g', badSet, curInfo.bound]
      | .advNNReal =>
        mkAppN (mkConst ``Game.advantage_bind_le_of_eq_on)
          #[α, μL, f', g', badSet, curInfo.bound]
      | .closeTo _ =>
        mkAppN (mkConst ``Game.closeTo_bind_of_eq_on_le)
          #[α, β, μL, f', g', badSet, curInfo.bound]
    let (mvars, _, concl) ← forallMetaTelescope (← inferType lemmaBase)
    unless ← isDefEq concl (← curGoal.getType) do
      saved.restore
      return none
    curGoal.assign (mkAppN lemmaBase mvars)
    let agreeG := mvars[0]!.mvarId!
    let hBG := mvars[1]!.mvarId!
    let mut openGoals : List MVarId := []
    match agreePrf? with
    | some pf =>
      if ← withNewMCtxDepth (isDefEq (← inferType pf) (← agreeG.getType)) then
        agreeG.assign pf
      else
        openGoals := openGoals ++ [agreeG]
    | none =>
      openGoals := openGoals ++ [agreeG]
    let mut remUsing : Array Syntax := #[]
    for idx in [0:usingStxs.size] do
      if usedIdx? != some idx then
        remUsing := remUsing.push usingStxs[idx]!
    let hBClosed ← tryAutoCloseBadBound hBG
    if !hBClosed then
      let tyInst ← instantiateMVars (← hBG.getType)
      openGoals := openGoals ++ [← hBG.replaceTargetDefEq tyInst]
    let finalGoals ← dischargeWithUsing openGoals remUsing peeledVars
    return some finalGoals

/-! ### Prefix alignment / peeling for shared leading `PMF.bind` stages -/

private meta def peelOneSharedBind? (goal : MVarId) (info : ParsedGoal) :
    MetaM (Option (MVarId × ParsedGoal × Expr × Expr)) := goal.withContext do
  if !info.lhs.isAppOfArity ``PMF.bind 4 || !info.rhs.isAppOfArity ``PMF.bind 4 then return none
  let lArgs := info.lhs.getAppArgs
  let rArgs := info.rhs.getAppArgs
  let αL := lArgs[0]!; let βL := lArgs[1]!; let μL := lArgs[2]!; let kL := lArgs[3]!
  let αR := rArgs[0]!; let μR := rArgs[2]!; let kR := rArgs[3]!
  unless (← defEqInst αL αR) && (← defEqInst μL μR) do return none
  let chosenName : Name := match kL.cleanupAnnotations with
    | .lam n _ _ _ => if !n.isAnonymous && !n.isInternal then n else `x
    | _ => match kR.cleanupAnnotations with
      | .lam n _ _ _ => if !n.isAnonymous && !n.isInternal then n else `x
      | _ => `x
  let memName := Name.appendAfter chosenName "_mem"
  let lemmaApp ← match info.mode with
    | .advNNReal => do
      let u ← getDecLevel αL
      pure (mkAppN (mkConst ``Game.advantage_bind_le_of_support [u]) #[αL, μL, kL, kR, info.bound])
    | .advReal => do
      let u ← getDecLevel αL
      pure (mkAppN (mkConst ``Game.coe_advantage_bind_le_of_support [u])
        #[αL, μL, kL, kR, info.bound])
    | .closeTo _ => do
      let u ← getDecLevel αL
      let v ← getDecLevel βL
      pure (mkAppN (mkConst ``CloseTo.bind_right [u, v]) #[αL, βL, μL, kL, kR, info.bound])
  let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp) | return none
  let g1MVar ← mkFreshExprSyntheticOpaqueMVar premiseTy (← goal.getTag)
  goal.assign (mkApp lemmaApp g1MVar)
  let (xFVar, g2) ← g1MVar.mvarId!.intro chosenName
  let (memFVar, g3) ← g2.intro memName
  g3.withContext do
    let t3 ← instantiateMVars (← g3.getType)
    let some info3 ← parseGoal? t3 | return none
    let L3 := info3.lhs.headBeta
    let R3 := info3.rhs.headBeta
    let g4 ← if L3 != info3.lhs || R3 != info3.rhs then
        g3.replaceTargetDefEq (← rebuildGoalProp info3.mode L3 R3 info3.bound)
      else pure g3
    return some (g4, { info3 with lhs := L3, rhs := R3 }, mkFVar xFVar, mkFVar memFVar)

/-- Bracketed list or single witness term for `until_bad ... using ...`. -/
syntax untilBadUsingArg := ("[" term,* "]") <|> term

/-- Reduce or discharge an identical-until-bad cryptographic game hop on a `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or
`CloseTo` goal ([BonehShoup2023], Theorem 4.7).

* `until_bad` / `until_bad bad`: aligns shared leading `PMF.bind` prefixes, handles
  `Game.advantage_comm` / `CloseTo.symm` symmetry and `ℝ≥0` / `ℝ` coercions, and reduces
  stateful (`OracleComp.interpret` and `ProbOracleComp.runWith`), stateless-oracle
  (`Game.runStatelessOracle`), or mixture (`CloseTo.bind_of_eq_on`) hops to minimal
  `IdenticalUntilBad` / agreement and bad-event probability subgoals.
* `until_bad [bad] using h` / `until_bad [bad] using [h₁, h₂]`: supplies an
  `IdenticalUntilBad` proof (automatically lifting `OracleComp.IdenticalUntilBad` to
  `ProbOracleComp.IdenticalUntilBad` and symmetrizing as needed) and/or a bad-event bound proof,
  closing any matching subgoals automatically. -/
syntax (name := untilBad) "until_bad" (ppSpace colGt term)? : tactic

@[tactic_alt untilBad]
syntax (name := untilBadUsing) "until_bad" (ppSpace colGt term)?
  " using " untilBadUsingArg : tactic

private meta def extractUsingArray (stx? : Option (TSyntax ``untilBadUsingArg)) :
    TacticM (Array Syntax) := do
  let some stx := stx? | return #[]
  match stx with
  | `(untilBadUsingArg| [$ts,*]) => return ts.getElems.map (·.raw)
  | `(untilBadUsingArg| $t:term) => return #[t.raw]
  | _ => throwUnsupportedSyntax

private meta def runUntilBad (badStx? : Option Syntax)
    (usingStx? : Option (TSyntax ``untilBadUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals
  let mainGoal ← getMainGoal
  let siblingGoals := origGoals.drop 1
  let usingStxs ← extractUsingArray usingStx?
  let saved ← saveState
  let (curGoal0, curInfo0) ← prepareGoal mainGoal
  let mut curGoal := curGoal0
  let mut curInfo := curInfo0
  let mut peeledVars : Array Expr := #[]
  let mut matched? : Option (List MVarId) := none
  for _ in [0:16] do
    if let some res ← tryStatefulUntilBad? curGoal curInfo badStx? usingStxs peeledVars then
      matched? := some res
      break
    if let some res ← tryStatelessUntilBad? curGoal curInfo badStx? usingStxs peeledVars then
      matched? := some res
      break
    if let some res ← tryMixtureUntilBad? curGoal curInfo badStx? usingStxs peeledVars then
      matched? := some res
      break
    let (gNorm, infoNorm) ← normalizeGoalHeads curGoal curInfo
    if gNorm != curGoal then
      curGoal := gNorm
      curInfo := infoNorm
      if let some res ← tryStatefulUntilBad? curGoal curInfo badStx? usingStxs peeledVars then
        matched? := some res
        break
      if let some res ← tryStatelessUntilBad? curGoal curInfo badStx? usingStxs peeledVars then
        matched? := some res
        break
      if let some res ← tryMixtureUntilBad? curGoal curInfo badStx? usingStxs peeledVars then
        matched? := some res
        break
    match ← peelOneSharedBind? curGoal curInfo with
    | some (gNext, infoNext, xVar, memVar) =>
      curGoal := gNext
      curInfo := infoNext
      peeledVars := peeledVars.push xVar |>.push memVar
    | none => break
  match matched? with
  | some newGoals => setGoals (newGoals ++ siblingGoals)
  | none =>
    saved.restore
    let origTy ← instantiateMVars (← mainGoal.getType)
    throwError "until_bad: could not align an identical-until-bad hop in goal{indentExpr origTy}\n\
      Expected stateful `OracleComp.interpret` / `ProbOracleComp.runWith` runs, a \
      `Game.runStatelessOracle` mixture, or a `PMF.bind` mixture with a bad event `bad`."

elab_rules : tactic
  | `(tactic| until_bad $[$badStx?]?) =>
    runUntilBad (badStx?.map (·.raw)) none
  | `(tactic| until_bad $[$badStx?]? using $uStx) =>
    runUntilBad (badStx?.map (·.raw)) (some uStx)

end Cslib.Tactic.GameHop.UntilBad

end
