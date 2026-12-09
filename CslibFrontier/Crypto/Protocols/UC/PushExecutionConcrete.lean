/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PushExecution
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Step Budgets, Statistical Closeness, and Sharpness for UC Push Execution

This module develops pointwise concrete step, external-query, and per-node call budgets, multi-step
log/halting support invariants, statistical closeness accumulation across scheduler steps, concrete
`Game.IndistinguishableWithin` / `Game.SuccWithin` execution games, and minimal-step / per-step
error sharpness witnesses directly on top of `CslibFrontier.Crypto.Protocols.UC.PushExecution`.

## Model and scope

All statements live in the statistical, unbounded-local-computation single-token push runtime
(`UC.Push.PushSystem`, `UC.Push.step`, `UC.Push.pushRun`, `UC.Push.pushExec`, #11047), tracking
explicit concrete scheduler steps `fuel`, per-node initialization/activation call counts, and
`CloseTo` statistical distance:

* **Tight per-node call budgets (`isQueryBounded_pushRun_het`, `isQueryBounded_pushRun_tight`)**:
  because each scheduler step activates at most one reactive node, a `fuel`-step run of `m` nodes
  with initialization budgets `tInit j` and per-activation budget `tStep` makes at most
  `(∑ j, tInit j) + fuel * tStep` coin draws (uniformly `m * t + fuel * t`), tightening
  `Push.isQueryBounded_pushRun`'s `m * t + fuel * (m * t + 1)`.
* **Multi-step operational invariants (`mem_support_closeEval_runFrom_iterate_step`)**: every
  supported `f`-step run appends at most `f` envelopes to `log`, preserves `log` as a prefix,
  never shrinks `halted`, and halts at most `f` additional nodes; consequently two control
  functions agreeing on logs of length `< fuel` induce identical `pushRun` and `pushExec`
  programs (`pushRun_eq_of_control_agree`).
* **Step-by-step statistical closeness (`closeTo_eval_pushRun`, `closeTo_eval_pushExec`)**:
  replacing `m` reactive nodes along state maps `rep j` with initial errors `δ j` and
  per-activation error `ε` moves `pushRun` and `pushExec` by at most `(∑ j, δ j) + fuel * ε`
  (and `δ + fuel * ε` for single-node replacement).
* **Sharpness separations**: `stepCountSystem k` vs `neverHaltSystem` gives `0` advantage below
  `k` steps (with exact `log.length = f`) and exact `advantage = 1` at `k` steps;
  `bernoulliHaltSystem d` vs `neverHaltSystem` has per-step closeness `1 / (d + 1)` and exact
  `f`-step advantage `1 - (d / (d + 1)) ^ f`, attaining `1 * ε` with equality at `f = 1` and
  growing strictly with `f`.

All definitions and theorems here are original library infrastructure building on
`UC.PushExecution`, `UC.MachineClosenessConcrete`, `Game.CloseTo`, and `Game.Concrete`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Push.constStepDriver`: deterministic auxiliary-input and step-budget
  driver for concrete push-execution games.
* `Cslib.Crypto.Protocols.UC.Push.pushExecGame`: concrete two-sided `Game` adapter running
  `pushExec S` on a randomized `(z, fuel)` driver.
* `Cslib.Crypto.Protocols.UC.Push.pushRunWinGame`: concrete one-sided `Game` adapter evaluating a
  winning predicate `win κ z fuel out` on the `Option Bool` output of `pushRun S`.
* `Cslib.Crypto.Protocols.UC.Push.pushWithinSteps`: step-budget admissibility predicate requiring
  every sampled step count of a driver to be at most `k`.
* `Cslib.Crypto.Protocols.UC.Push.neverHaltNode`,
  `Cslib.Crypto.Protocols.UC.Push.neverHaltSystem`: baseline non-halting `1`-node push system.
* `Cslib.Crypto.Protocols.UC.Push.stepCountNode`,
  `Cslib.Crypto.Protocols.UC.Push.stepCountSystem`: `1`-node push system performing `k - 1`
  allowed writes before halting with `true` on step `k`.
* `Cslib.Crypto.Protocols.UC.Push.bernoulliHaltNode`,
  `Cslib.Crypto.Protocols.UC.Push.bernoulliHaltSystem`: `1`-node push system halting with `true`
  with exact probability `1 / (d + 1)` on each activation.

## Main results

* `Cslib.Crypto.Protocols.UC.Push.isExtQueryBounded_step`,
  `Cslib.Crypto.Protocols.UC.Push.isExtQueryBounded_iterate_step`,
  `Cslib.Crypto.Protocols.UC.Push.runFrom_iterate_step_add`,
  `Cslib.Crypto.Protocols.UC.Push.isQueryBounded_runFrom_iterate_step`,
  `Cslib.Crypto.Protocols.UC.Push.isQueryBounded_pushRun_het`,
  `Cslib.Crypto.Protocols.UC.Push.isQueryBounded_pushRun_tight`,
  `Cslib.Crypto.Protocols.UC.Push.isQueryBounded_pushExec_tight`: exact step sequencing,
  external-query budgets, and tight per-node call budgets for `pushRun` and `pushExec`.
* `Cslib.Crypto.Protocols.UC.Push.mem_support_closeEval_runFrom_iterate_step`,
  `Cslib.Crypto.Protocols.UC.Push.pushRun_eq_of_control_agree`,
  `Cslib.Crypto.Protocols.UC.Push.pushExec_eq_of_control_agree`: multi-step log-length and
  halted-set support invariants and bounded-log control-function invariance.
* `Cslib.Crypto.Protocols.UC.Push.closeTo_eval_parFin_init`,
  `Cslib.Crypto.Protocols.UC.Push.closeTo_closeEval_parFin_handle`,
  `Cslib.Crypto.Protocols.UC.Push.closeTo_closeEval_runFrom_iterate_step`,
  `Cslib.Crypto.Protocols.UC.Push.closeTo_eval_pushRun`,
  `Cslib.Crypto.Protocols.UC.Push.closeTo_eval_pushExec`,
  `Cslib.Crypto.Protocols.UC.Push.closeTo_eval_pushExec_replaceNode`,
  `Cslib.Crypto.Protocols.UC.Push.eval_pushRun_eq_of_represent`,
  `Cslib.Crypto.Protocols.UC.Push.eval_pushExec_eq_of_represent`: per-node and single-node
  statistical closeness accumulation and exact state simulation for push systems.
* `Cslib.Crypto.Protocols.UC.Push.pushExecGame_indistinguishableWithin_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.Push.pushExecGame_indistinguishableWithin_replaceNode`,
  `Cslib.Crypto.Protocols.UC.Push.pushExecGame_indistinguishableWithin_zero_of_represent`,
  `Cslib.Crypto.Protocols.UC.Push.pushExecGame_indistinguishableWithin_of_control_agree`,
  `Cslib.Crypto.Protocols.UC.Push.pushRunWinGame_succWithin_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.Push.pushRunWinGame_succWithin_zero_of_represent`: concrete
  `Game.IndistinguishableWithin` and `Game.SuccWithin` push-execution bounds and transfers.
* `Cslib.Crypto.Protocols.UC.Push.indistinguishableWithin_stepCount_neverHalt`,
  `Cslib.Crypto.Protocols.UC.Push.advantage_stepCount_neverHalt_eq_one`,
  `Cslib.Crypto.Protocols.UC.Push.indistinguishableWithin_bernoulliHalt_neverHalt`,
  `Cslib.Crypto.Protocols.UC.Push.eval_pushRun_bernoulliHalt_none`,
  `Cslib.Crypto.Protocols.UC.Push.advantage_bernoulliHalt_neverHalt_eq`: minimal-step `k` vs
  `k - 1` threshold separation and exact `1 - (d / (d + 1)) ^ f` per-step error sharpness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (JACM pp. 28:23–28:24)
  and §3.3.2, "Deleting ITIs" (JACM p. 28:33).
-/

public section

namespace Cslib.Crypto.Protocols.UC.Push

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### External-query budgets, step sequencing, and tight per-node call budgets -/

section StepBudgets

variable {m : ℕ} {Msg : Type}

/-- One scheduler step performs at most one external network query (ignoring private coins). -/
theorem isExtQueryBounded_step (S : PushSystem m Msg) (ts : TokenState m Msg) :
    ProbOracleComp.IsQueryBounded (step S ts) 1 := by
  unfold step
  cases ts.output with
  | some _ => exact OracleComp.IsCostBounded.pure _ 1
  | none =>
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ 1
    · rw [bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query (ts.target, ts.delivery))

/-- Iterating `step S` for `fuel` steps performs at most `fuel` external network queries. -/
theorem isExtQueryBounded_iterate_step (S : PushSystem m Msg) (fuel : ℕ) (ts : TokenState m Msg) :
    ProbOracleComp.IsQueryBounded (OracleComp.iterate fuel (step S) ts) fuel := by
  simpa only [mul_one] using OracleComp.IsCostBounded.iterate (isExtQueryBounded_step S) fuel ts

/-- **Step sequencing**: running `f₁ + f₂` scheduler steps against `SSP.parFin (S.node κ)` runs
`f₁` steps and feeds the resulting scheduler and joint node state into `f₂` additional steps. -/
theorem runFrom_iterate_step_add (S : PushSystem m Msg) (κ f₁ f₂ : ℕ)
    (ts : TokenState m Msg) (s : (SSP.parFin (S.node κ)).State) :
    (SSP.parFin (S.node κ)).runFrom (OracleComp.iterate (f₁ + f₂) (step S) ts) s =
      ((SSP.parFin (S.node κ)).runFrom (OracleComp.iterate f₁ (step S) ts) s) >>= fun x =>
        (SSP.parFin (S.node κ)).runFrom (OracleComp.iterate f₂ (step S) x.1) x.2 := by
  induction f₂ with
  | zero =>
    simp only [Nat.add_zero, OracleComp.iterate_zero, Machine.runFrom_pure, Prod.mk.eta, bind_pure]
  | succ f₂ ih =>
    rw [← Nat.add_assoc, OracleComp.iterate_succ, Machine.runFrom_bind, ih, bind_assoc]
    refine congrArg _ (funext fun x => ?_)
    rw [OracleComp.iterate_succ, Machine.runFrom_bind]

/-- Running a single scheduler step against `SSP.parFin (S.node κ)` activates at most one node and
therefore makes at most `tStep` coin draws (not `m * tStep + 1`). -/
theorem isQueryBounded_runFrom_step (S : PushSystem m Msg) (κ : ℕ) {tStep : ℕ}
    (hstep : ∀ j d st, OracleComp.IsQueryBounded (((S.node κ j).handle d).run st) tStep)
    (ts : TokenState m Msg) (s : (SSP.parFin (S.node κ)).State) :
    OracleComp.IsQueryBounded ((SSP.parFin (S.node κ)).runFrom (step S ts) s) tStep := by
  cases ho : ts.output with
  | some b =>
    rw [step_of_output_isSome S (by simp [ho]), Machine.runFrom_pure]
    exact OracleComp.IsCostBounded.pure _ tStep
  | none =>
    by_cases hh : ts.target ∈ ts.halted
    · rw [step_of_mem_halted S ho hh, Machine.runFrom_pure]
      exact OracleComp.IsCostBounded.pure _ tStep
    · rw [step_of_not_mem_halted S ho hh, bind_pure_comp, Machine.runFrom_map,
        Machine.runFrom_query, SSP.parFin_handle]
      simp only [Functor.map_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hstep ts.target ts.delivery (s ts.target))

/-- Running `fuel` scheduler steps against `SSP.parFin (S.node κ)` from any joint state makes at
most `fuel * tStep` coin draws. -/
theorem isQueryBounded_runFrom_iterate_step (S : PushSystem m Msg) (κ fuel : ℕ) {tStep : ℕ}
    (hstep : ∀ j d st, OracleComp.IsQueryBounded (((S.node κ j).handle d).run st) tStep)
    (ts : TokenState m Msg) (s : (SSP.parFin (S.node κ)).State) :
    OracleComp.IsQueryBounded
      ((SSP.parFin (S.node κ)).runFrom (OracleComp.iterate fuel (step S) ts) s)
      (fuel * tStep) := by
  induction fuel generalizing ts s with
  | zero =>
    rw [OracleComp.iterate_zero, Machine.runFrom_pure, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ fuel ih =>
    rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Nat.succ_mul, Nat.add_comm]
    exact (isQueryBounded_runFrom_step S κ hstep ts s).bind fun x => ih x.1 x.2

private theorem isQueryBounded_pi_sum {α : Fin m → Type}
    {progs : (j : Fin m) → ProbComp (α j)} {tInit : Fin m → ℕ}
    (h : ∀ j, OracleComp.IsQueryBounded (progs j) (tInit j)) :
    OracleComp.IsQueryBounded (OracleComp.pi progs) (∑ j, tInit j) := by
  induction m with
  | zero =>
    simp only [OracleComp.pi_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ m ih =>
    rw [OracleComp.pi_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ih fun j => h j.succ)

/-- **Tight heterogeneous call budget for `pushRun`**: when node `j` uses at most `tInit j` coin
draws during initialization and every node activation uses at most `tStep` coin draws, a
`fuel`-step `pushRun` uses at most `(∑ j, tInit j) + fuel * tStep` coin draws. -/
theorem isQueryBounded_pushRun_het (S : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    {tInit : Fin m → ℕ} {tStep : ℕ}
    (hinit : ∀ j, OracleComp.IsQueryBounded (S.node κ j).init (tInit j))
    (hstep : ∀ j d st, OracleComp.IsQueryBounded (((S.node κ j).handle d).run st) tStep) :
    OracleComp.IsQueryBounded (pushRun S κ z fuel) ((∑ j, tInit j) + fuel * tStep) := by
  unfold pushRun Machine.run Machine.link
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isQueryBounded_closeProgram ?_)
  exact (Machine.isQueryBounded_sample (isQueryBounded_pi_sum hinit)).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_runFrom_iterate_step S κ fuel hstep _ s)

/-- **Tight uniform call budget for `pushRun`**: when every node has call budget `t`, a `fuel`-step
`pushRun` makes at most `m * t + fuel * t` coin draws (eliminating the `m *` factor on `fuel` and
the `+ fuel` overhead in `Push.isQueryBounded_pushRun`). -/
theorem isQueryBounded_pushRun_tight (S : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel t : ℕ)
    (h : ∀ j : Fin m, (S.node κ j).IsBounded t) :
    OracleComp.IsQueryBounded (pushRun S κ z fuel) (m * t + fuel * t) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    isQueryBounded_pushRun_het S κ z fuel (tInit := fun _ => t) (tStep := t)
      (fun j => (h j).1) (fun j d st => (h j).2 d st)

/-- **Tight heterogeneous call budget for `pushExec`**: a `fuel`-step `pushExec` inherits the exact
`(∑ j, tInit j) + fuel * tStep` coin-draw bound of `pushRun`. -/
theorem isQueryBounded_pushExec_het (S : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    {tInit : Fin m → ℕ} {tStep : ℕ}
    (hinit : ∀ j, OracleComp.IsQueryBounded (S.node κ j).init (tInit j))
    (hstep : ∀ j d st, OracleComp.IsQueryBounded (((S.node κ j).handle d).run st) tStep) :
    OracleComp.IsQueryBounded (pushExec S κ z fuel) ((∑ j, tInit j) + fuel * tStep) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_pushRun_het S κ z fuel hinit hstep)

/-- **Tight uniform call budget for `pushExec`**: when every node has call budget `t`, a
`fuel`-step `pushExec` makes at most `m * t + fuel * t` coin draws. -/
theorem isQueryBounded_pushExec_tight (S : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel t : ℕ)
    (h : ∀ j : Fin m, (S.node κ j).IsBounded t) :
    OracleComp.IsQueryBounded (pushExec S κ z fuel) (m * t + fuel * t) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_pushRun_tight S κ z fuel t h)

/-- A zero-fuel `pushExec` evaluates to `PMF.pure false`. -/
theorem eval_pushExec_zero (S : PushSystem m Msg) (κ : ℕ) (z : List Bool) :
    (pushExec S κ z 0).eval = PMF.pure false := by
  rw [pushExec, ProbComp.eval_map, eval_pushRun_zero, PMF.pure_map]
  rfl

end StepBudgets

/-! ### Multi-step log/halting support invariants and control-function agreement -/

section SupportInvariants

variable {m : ℕ} {Msg : Type}

private theorem next_log_length_le (S : PushSystem m Msg) (ts : TokenState m Msg)
    (a : Outcome m Msg) : (ts.next S a).log.length ≤ ts.log.length + 1 := by
  cases a with
  | write r t p =>
    dsimp only [TokenState.next]
    split_ifs <;> simp
  | yield => simp
  | halt b =>
    dsimp only [TokenState.next]
    split_ifs <;> simp

private theorem next_halted_card_le (S : PushSystem m Msg) (ts : TokenState m Msg)
    (a : Outcome m Msg) : (ts.next S a).halted.card ≤ ts.halted.card + 1 := by
  cases a with
  | write r t p =>
    dsimp only [TokenState.next]
    split_ifs <;> simp
  | yield => simp
  | halt b =>
    dsimp only [TokenState.next]
    split_ifs
    · simp
    · exact Finset.card_insert_le ts.target ts.halted

private theorem mem_support_closeEval_runFrom_step (S : PushSystem m Msg) (κ : ℕ)
    {ts ts' : TokenState m Msg} {s s' : (SSP.parFin (S.node κ)).State}
    (hmem : (ts', s') ∈
      (Machine.closeEval ((SSP.parFin (S.node κ)).runFrom (step S ts) s)).support) :
    ts.log <+: ts'.log ∧ ts'.log.length ≤ ts.log.length + 1 ∧
      ts.halted ⊆ ts'.halted ∧ ts'.halted.card ≤ ts.halted.card + 1 := by
  cases ho : ts.output with
  | some b =>
    rw [step_of_output_isSome S (by simp [ho]), Machine.runFrom_pure, Machine.closeEval_pure]
      at hmem
    supp_cases hmem with ⟨rfl, rfl⟩
    exact ⟨List.prefix_rfl, Nat.le_succ _, Finset.Subset.refl _, Nat.le_succ _⟩
  | none =>
    by_cases hh : ts.target ∈ ts.halted
    · rw [step_of_mem_halted S ho hh, Machine.runFrom_pure, Machine.closeEval_pure] at hmem
      supp_cases hmem with ⟨rfl, rfl⟩
      exact ⟨List.prefix_rfl, Nat.le_succ _, Finset.Subset.refl _, Nat.le_succ _⟩
    · rw [step_of_not_mem_halted S ho hh, bind_pure_comp, Machine.runFrom_map,
        Machine.runFrom_query, SSP.parFin_handle, Functor.map_map, Machine.closeEval_map] at hmem
      supp_cases hmem with ⟨x, _, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨ts.log_prefix_next S x.1, next_log_length_le S ts x.1,
        ts.halted_subset_next S x.1, next_halted_card_le S ts x.1⟩

/-- **Multi-step operational invariant**: every supported state `(ts', s')` after `f` scheduler
steps extends `ts.log` by at most `f` envelopes and grows `ts.halted` by at most `f` nodes. -/
theorem mem_support_closeEval_runFrom_iterate_step (S : PushSystem m Msg) (κ f : ℕ)
    {ts ts' : TokenState m Msg} {s s' : (SSP.parFin (S.node κ)).State}
    (hmem : (ts', s') ∈
      (Machine.closeEval
        ((SSP.parFin (S.node κ)).runFrom (OracleComp.iterate f (step S) ts) s)).support) :
    ts.log <+: ts'.log ∧ ts'.log.length ≤ ts.log.length + f ∧
      ts.halted ⊆ ts'.halted ∧ ts'.halted.card ≤ ts.halted.card + f := by
  induction f generalizing ts' s' with
  | zero =>
    rw [OracleComp.iterate_zero, Machine.runFrom_pure, Machine.closeEval_pure] at hmem
    supp_cases hmem with ⟨rfl, rfl⟩
    exact ⟨List.prefix_rfl, le_rfl, Finset.Subset.refl _, le_rfl⟩
  | succ f ih =>
    rw [OracleComp.iterate_succ, Machine.runFrom_bind, Machine.closeEval_bind] at hmem
    supp_cases hmem with ⟨⟨ts₁, s₁⟩, h₁, h₂⟩
    obtain ⟨hp₁, hl₁, hs₁, hc₁⟩ := ih h₁
    obtain ⟨hp₂, hl₂, hs₂, hc₂⟩ := mem_support_closeEval_runFrom_step S κ h₂
    exact ⟨hp₁.trans hp₂, hl₂.trans (Nat.add_le_add_right hl₁ 1),
      hs₁.trans hs₂, hc₂.trans (Nat.add_le_add_right hc₁ 1)⟩

/-- The scheduler transition `step S` depends on `S` only through `S.initial` and `S.control`. -/
theorem step_eq_of_initial_control {S₁ S₂ : PushSystem m Msg}
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control) :
    step S₁ = step S₂ := by
  funext ts
  have hnext : ∀ a, ts.next S₁ a = ts.next S₂ a := fun a => by
    cases a <;> simp only [TokenState.next, hinit, hctrl]
  simp only [step, hinit, hnext]

private theorem iterate_step_eq_of_control_agree {S₁ S₂ : PushSystem m Msg} (f : ℕ)
    (ts : TokenState m Msg) (hinit : S₁.initial = S₂.initial)
    (hctrl : ∀ log e, log.length < ts.log.length + f → S₁.control log e = S₂.control log e) :
    OracleComp.iterate f (step S₁) ts = OracleComp.iterate f (step S₂) ts := by
  induction f generalizing ts with
  | zero => rfl
  | succ f ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind]
    cases ho : ts.output with
    | some b =>
      have his : ts.output.isSome := by simp [ho]
      rw [step_of_output_isSome S₁ his, step_of_output_isSome S₂ his, pure_bind, pure_bind]
      exact ih ts fun log e hl => hctrl log e (by omega)
    | none =>
      by_cases hh : ts.target ∈ ts.halted
      · rw [step_of_mem_halted S₁ ho hh, step_of_mem_halted S₂ ho hh, hinit, pure_bind, pure_bind]
        exact ih _ fun log e hl => hctrl log e (by dsimp only at hl; omega)
      · rw [step_of_not_mem_halted S₁ ho hh, step_of_not_mem_halted S₂ ho hh,
          bind_assoc, bind_assoc]
        refine congrArg _ (funext fun a => ?_)
        rw [pure_bind, pure_bind]
        have hnext : ts.next S₁ a = ts.next S₂ a := by
          cases a with
          | write r t p =>
            simp only [TokenState.next, hctrl ts.log ⟨ts.target, r, t, p⟩ (by omega), hinit]
          | yield => simp only [TokenState.next, hinit]
          | halt b => simp only [TokenState.next, hinit]
        rw [hnext]
        have hlen := next_log_length_le S₂ ts a
        exact ih (ts.next S₂ a) fun log e hl => hctrl log e (by omega)

/-- **Bounded-log control invariance for `pushRun`**: if two push systems share the same initial
node and node family at `κ` and their control functions agree on all logs of length `< fuel`, then
their `fuel`-step `pushRun` computations are identical. -/
theorem pushRun_eq_of_control_agree (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (hinit : S₁.initial = S₂.initial) (hnode : S₁.node κ = S₂.node κ)
    (hctrl : ∀ log e, log.length < fuel → S₁.control log e = S₂.control log e) :
    pushRun S₁ κ z fuel = pushRun S₂ κ z fuel := by
  have hit : OracleComp.iterate fuel (step S₁) (TokenState.initialFor S₁.initial z) =
      OracleComp.iterate fuel (step S₂) (TokenState.initialFor S₂.initial z) := by
    rw [hinit]
    exact iterate_step_eq_of_control_agree fuel _ hinit fun log e hl =>
      hctrl log e (by simpa [TokenState.initialFor] using hl)
  simp only [pushRun, hnode, hit]

/-- **Bounded-log control invariance for `pushExec`**: control functions agreeing on all logs of
length `< fuel` produce identical `fuel`-step `pushExec` computations. -/
theorem pushExec_eq_of_control_agree (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (hinit : S₁.initial = S₂.initial) (hnode : S₁.node κ = S₂.node κ)
    (hctrl : ∀ log e, log.length < fuel → S₁.control log e = S₂.control log e) :
    pushExec S₁ κ z fuel = pushExec S₂ κ z fuel := by
  rw [pushExec, pushExec, pushRun_eq_of_control_agree S₁ S₂ κ z fuel hinit hnode hctrl]

end SupportInvariants

/-! ### Statistical closeness and exact state simulation across `PushSystem`s -/

section Closeness

variable {m : ℕ} {Msg : Type}

private theorem closeTo_eval_pi {α β : Fin m → Type}
    {p : (j : Fin m) → ProbComp (α j)} {q : (j : Fin m) → ProbComp (β j)}
    (f : ∀ j, α j → β j) {δ : Fin m → ℝ≥0∞}
    (h : ∀ j, CloseTo ((p j).eval.map (f j)) (q j).eval (δ j)) :
    CloseTo ((ProbComp.eval (OracleComp.pi p)).map fun s j => f j (s j))
      (ProbComp.eval (OracleComp.pi q)) (∑ j, δ j) := by
  induction m with
  | zero =>
    simp only [OracleComp.pi_zero, ProbComp.eval_pure, PMF.pure_map, Finset.univ_eq_empty,
      Finset.sum_empty]
    have heq : (fun j : Fin 0 => f j j.elim0) = fun j => j.elim0 := funext fun j => j.elim0
    rw [heq]
    exact CloseTo.refl _
  | succ m ih =>
    rw [← ProbComp.eval_pi_map, OracleComp.pi_succ, OracleComp.pi_succ, ProbComp.eval_bind,
      ProbComp.eval_bind, Fin.sum_univ_succ]
    have h0 : CloseTo (f 0 <$> p 0).eval (q 0).eval (δ 0) := by
      simpa only [ProbComp.eval_map] using h 0
    refine h0.bind fun a _ => ?_
    have hrest := (ih (fun j => f j.succ) (fun j => h j.succ)).map (Fin.cons (α := β) a)
    simpa only [ProbComp.eval_map, ← ProbComp.eval_pi_map, PMF.map_comp, Function.comp_def]
      using hrest

/-- Initialization statistical distance adds coordinatewise across `SSP.parFin` for arbitrary
(possibly infinite, heterogeneous) node state types. -/
theorem closeTo_eval_parFin_init {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : Fin m → Machine OracleSpec.empty E)
    (rep : ∀ j, (M₁ j).State → (M₂ j).State) {δ : Fin m → ℝ≥0∞}
    (hinit : ∀ j, CloseTo ((M₁ j).init.eval.map (rep j)) (M₂ j).init.eval (δ j)) :
    CloseTo ((SSP.parFin M₁).init.eval.map fun s j => rep j (s j))
      (SSP.parFin M₂).init.eval (∑ j, δ j) :=
  closeTo_eval_pi rep hinit

/-- Per-activation `ε`-closeness of each node preserves `ε`-closeness of `SSP.parFin`
activations. -/
theorem closeTo_closeEval_parFin_handle {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : Fin m → Machine OracleSpec.empty E)
    (rep : ∀ j, (M₁ j).State → (M₂ j).State) {ε : ℝ≥0∞}
    (hstep : ∀ j e s, CloseTo
      ((Machine.closeEval (((M₁ j).handle e).run s)).map (Prod.map _root_.id (rep j)))
      (Machine.closeEval (((M₂ j).handle e).run (rep j s))) ε)
    (q : Fin m × ιE) (s : (SSP.parFin M₁).State) :
    CloseTo
      ((Machine.closeEval (((SSP.parFin M₁).handle q).run s)).map
        (Prod.map _root_.id fun st j => rep j (st j)))
      (Machine.closeEval (((SSP.parFin M₂).handle q).run fun j => rep j (s j))) ε := by
  rcases q with ⟨j, e⟩
  have hL := SSP.parFin_handle M₁ j e s
  have hR := SSP.parFin_handle M₂ j e (fun i => rep i (s i))
  erw [hL, hR]
  erw [Machine.closeEval_map, Machine.closeEval_map, PMF.map_comp]
  have hfun :
      (Prod.map _root_.id (fun st i => rep i (st i)) ∘
        fun x : E e × (M₁ j).State => (x.1, Function.update s j x.2)) =
      (fun y : E e × (M₂ j).State =>
        (y.1, Function.update (fun i => rep i (s i)) j y.2)) ∘
        Prod.map _root_.id (rep j) := by
    funext ⟨a, st⟩
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i = j
    · subst hi; simp [Function.update]
    · simp [Function.update, hi]
  erw [hfun, ← PMF.map_comp]
  exact (hstep j e (s j)).map _

/-- **Step-by-step statistical closeness for `runFrom (iterate f (step S))`**: `f` scheduler steps
of two push systems with matching initial node, matching control function, and `ε`-close node
activations are `f * ε`-close jointly with the final scheduler and node states. -/
theorem closeTo_closeEval_runFrom_iterate_step (S₁ S₂ : PushSystem m Msg) (κ f : ℕ)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ j, (S₁.node κ j).State → (S₂.node κ j).State) {ε : ℝ≥0∞}
    (hstep : ∀ j d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep j)))
      (Machine.closeEval (((S₂.node κ j).handle d).run (rep j s))) ε)
    (ts : TokenState m Msg) (s : (SSP.parFin (S₁.node κ)).State) :
    CloseTo
      ((Machine.closeEval
        ((SSP.parFin (S₁.node κ)).runFrom (OracleComp.iterate f (step S₁) ts) s)).map
          (Prod.map _root_.id fun st j => rep j (st j)))
      (Machine.closeEval
        ((SSP.parFin (S₂.node κ)).runFrom (OracleComp.iterate f (step S₂) ts)
          fun j => rep j (s j)))
      (f * ε) := by
  rw [step_eq_of_initial_control hinit hctrl]
  exact Machine.closeTo_closeEval_runFrom_of_isQueryBounded
    (SSP.parFin (S₁.node κ)) (SSP.parFin (S₂.node κ))
    (fun st j => rep j (st j))
    (closeTo_closeEval_parFin_handle (S₁.node κ) (S₂.node κ) rep hstep)
    (isExtQueryBounded_iterate_step S₂ f ts) s

/-- **Statistical closeness for `pushRun`**: replacing all `m` nodes with initialization errors
`δ j` and per-activation error `ε` moves `pushRun` by at most `(∑ j, δ j) + fuel * ε`. -/
theorem closeTo_eval_pushRun (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ j, (S₁.node κ j).State → (S₂.node κ j).State)
    {δ : Fin m → ℝ≥0∞} {ε : ℝ≥0∞}
    (hnodeInit : ∀ j, CloseTo ((S₁.node κ j).init.eval.map (rep j)) (S₂.node κ j).init.eval (δ j))
    (hstep : ∀ j d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep j)))
      (Machine.closeEval (((S₂.node κ j).handle d).run (rep j s))) ε) :
    CloseTo (pushRun S₁ κ z fuel).eval (pushRun S₂ κ z fuel).eval ((∑ j, δ j) + fuel * ε) := by
  simp only [pushRun, ProbComp.eval_map, hinit, step_eq_of_initial_control hinit hctrl]
  exact (Machine.closeTo_eval_run_of_isQueryBounded
    (SSP.parFin (S₁.node κ)) (SSP.parFin (S₂.node κ))
    (fun st j => rep j (st j))
    (closeTo_eval_parFin_init (S₁.node κ) (S₂.node κ) rep hnodeInit)
    (closeTo_closeEval_parFin_handle (S₁.node κ) (S₂.node κ) rep hstep)
    (isExtQueryBounded_iterate_step S₂ fuel (TokenState.initialFor S₂.initial z))).map
      TokenState.output

/-- **Statistical closeness for `pushExec`**: `pushExec` inherits the exact
`(∑ j, δ j) + fuel * ε` closeness bound of `pushRun`. -/
theorem closeTo_eval_pushExec (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ j, (S₁.node κ j).State → (S₂.node κ j).State)
    {δ : Fin m → ℝ≥0∞} {ε : ℝ≥0∞}
    (hnodeInit : ∀ j, CloseTo ((S₁.node κ j).init.eval.map (rep j)) (S₂.node κ j).init.eval (δ j))
    (hstep : ∀ j d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep j)))
      (Machine.closeEval (((S₂.node κ j).handle d).run (rep j s))) ε) :
    CloseTo (pushExec S₁ κ z fuel).eval (pushExec S₂ κ z fuel).eval ((∑ j, δ j) + fuel * ε) := by
  simp only [pushExec, ProbComp.eval_map]
  exact (closeTo_eval_pushRun S₁ S₂ κ z fuel hinit hctrl rep hnodeInit hstep).map
    fun r => r.getD false

private theorem closeTo_init_eq_node {M₁ M₂ : ReactiveNode m Msg} (h : M₁ = M₂) :
    CloseTo (M₁.init.eval.map (cast (congrArg Machine.State h))) M₂.init.eval 0 := by
  subst h
  change CloseTo (M₁.init.eval.map _root_.id) M₁.init.eval 0
  simpa only [PMF.map_id] using CloseTo.refl _

private theorem closeTo_handle_eq_node {M₁ M₂ : ReactiveNode m Msg} (h : M₁ = M₂) {ε : ℝ≥0∞}
    (d : Delivery m Msg) (s : M₁.State) :
    CloseTo
      ((Machine.closeEval ((M₁.handle d).run s)).map
        (Prod.map _root_.id (cast (congrArg Machine.State h))))
      (Machine.closeEval ((M₂.handle d).run (cast (congrArg Machine.State h) s))) ε := by
  subst h
  change CloseTo
    ((Machine.closeEval ((M₁.handle d).run s)).map (Prod.map _root_.id _root_.id))
    (Machine.closeEval ((M₁.handle d).run s)) ε
  simpa only [Prod.map_id, PMF.map_id] using (CloseTo.refl _).mono zero_le

/-- **Single-node replacement closeness for `pushRun`**: replacing only node `j₀` along a state map
`rep₀` with initialization error `δ` and per-activation error `ε` moves `pushRun` by at most
`δ + fuel * ε` (with no factor of `m`). -/
theorem closeTo_eval_pushRun_replaceNode (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    (fuel : ℕ) (j₀ : Fin m)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (hother : ∀ j, j ≠ j₀ → S₁.node κ j = S₂.node κ j)
    (rep₀ : (S₁.node κ j₀).State → (S₂.node κ j₀).State) {δ ε : ℝ≥0∞}
    (hnodeInit : CloseTo ((S₁.node κ j₀).init.eval.map rep₀) (S₂.node κ j₀).init.eval δ)
    (hstep : ∀ d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j₀).handle d).run s)).map (Prod.map _root_.id rep₀))
      (Machine.closeEval (((S₂.node κ j₀).handle d).run (rep₀ s))) ε) :
    CloseTo (pushRun S₁ κ z fuel).eval (pushRun S₂ κ z fuel).eval (δ + fuel * ε) := by
  let rep : ∀ j, (S₁.node κ j).State → (S₂.node κ j).State := fun j =>
    if hj : j = j₀ then hj ▸ rep₀ else cast (congrArg Machine.State (hother j hj))
  let δv : Fin m → ℝ≥0∞ := fun j => if j = j₀ then δ else 0
  have hsum : ∑ j, δv j = δ := by simp [δv]
  rw [← hsum]
  refine closeTo_eval_pushRun S₁ S₂ κ z fuel hinit hctrl rep (fun j => ?_) (fun j d s => ?_)
  · by_cases hj : j = j₀
    · subst hj; simpa [rep, δv] using hnodeInit
    · simp only [rep, δv, hj, ↓reduceDIte, ↓reduceIte]
      exact closeTo_init_eq_node (hother j hj)
  · by_cases hj : j = j₀
    · subst hj; simpa [rep] using hstep d s
    · simp only [rep, hj, ↓reduceDIte]
      exact closeTo_handle_eq_node (hother j hj) d s

/-- **Single-node replacement closeness for `pushExec`**: replacing only node `j₀` moves `pushExec`
by at most `δ + fuel * ε`. -/
theorem closeTo_eval_pushExec_replaceNode (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    (fuel : ℕ) (j₀ : Fin m)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (hother : ∀ j, j ≠ j₀ → S₁.node κ j = S₂.node κ j)
    (rep₀ : (S₁.node κ j₀).State → (S₂.node κ j₀).State) {δ ε : ℝ≥0∞}
    (hnodeInit : CloseTo ((S₁.node κ j₀).init.eval.map rep₀) (S₂.node κ j₀).init.eval δ)
    (hstep : ∀ d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j₀).handle d).run s)).map (Prod.map _root_.id rep₀))
      (Machine.closeEval (((S₂.node κ j₀).handle d).run (rep₀ s))) ε) :
    CloseTo (pushExec S₁ κ z fuel).eval (pushExec S₂ κ z fuel).eval (δ + fuel * ε) := by
  simp only [pushExec, ProbComp.eval_map]
  exact (closeTo_eval_pushRun_replaceNode S₁ S₂ κ z fuel j₀ hinit hctrl hother rep₀
    hnodeInit hstep).map fun r => r.getD false

/-- **Exact state simulation for `pushRun`**: if coordinatewise state maps `rep j` intertwine
initialization and every node activation exactly, then `pushRun` agrees identically for every
step budget `fuel`. -/
theorem eval_pushRun_eq_of_represent (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ j, (S₁.node κ j).State → (S₂.node κ j).State)
    (hnodeInit : ∀ j, (S₁.node κ j).init.eval.map (rep j) = (S₂.node κ j).init.eval)
    (hstep : ∀ j d s,
      (Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep j)) =
        Machine.closeEval (((S₂.node κ j).handle d).run (rep j s))) :
    (pushRun S₁ κ z fuel).eval = (pushRun S₂ κ z fuel).eval := by
  simp only [pushRun, ProbComp.eval_map, hinit, step_eq_of_initial_control hinit hctrl]
  refine congrArg (PMF.map TokenState.output)
    (SSP.eval_run_eq_of_represent (SSP.parFin (S₁.node κ)) (SSP.parFin (S₂.node κ))
      (fun s j => rep j (s j)) ?_ ?_ _)
  · change (ProbComp.eval (OracleComp.pi fun j => (S₁.node κ j).init)).map
        (fun s j => rep j (s j)) =
      ProbComp.eval (OracleComp.pi fun j => (S₂.node κ j).init)
    rw [← ProbComp.eval_pi_map]
    exact ProbComp.eval_pi_congr fun j => by rw [ProbComp.eval_map, hnodeInit j]
  · rintro ⟨j, d⟩ s
    have hL := SSP.parFin_handle (S₁.node κ) j d s
    have hR := SSP.parFin_handle (S₂.node κ) j d (fun i => rep i (s i))
    change (Machine.closeEval (((SSP.parFin (S₁.node κ)).handle (j, d)).run s)).map
        (Prod.map _root_.id fun st i => rep i (st i)) =
      Machine.closeEval (((SSP.parFin (S₂.node κ)).handle (j, d)).run fun i => rep i (s i))
    erw [hL, hR]
    erw [Machine.closeEval_map, Machine.closeEval_map, PMF.map_comp]
    have hfun :
        (Prod.map _root_.id (fun st i => rep i (st i)) ∘
          fun x : Outcome m Msg × (S₁.node κ j).State => (x.1, Function.update s j x.2)) =
        (fun y : Outcome m Msg × (S₂.node κ j).State =>
          (y.1, Function.update (fun i => rep i (s i)) j y.2)) ∘
          Prod.map _root_.id (rep j) := by
      funext ⟨a, st⟩
      refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : i = j
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    erw [hfun, ← PMF.map_comp, hstep j d (s j)]
    rfl

/-- **Exact state simulation for `pushExec`**: exact coordinatewise node simulation preserves the
`pushExec` output distribution for every step budget `fuel`. -/
theorem eval_pushExec_eq_of_represent (S₁ S₂ : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ j, (S₁.node κ j).State → (S₂.node κ j).State)
    (hnodeInit : ∀ j, (S₁.node κ j).init.eval.map (rep j) = (S₂.node κ j).init.eval)
    (hstep : ∀ j d s,
      (Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep j)) =
        Machine.closeEval (((S₂.node κ j).handle d).run (rep j s))) :
    (pushExec S₁ κ z fuel).eval = (pushExec S₂ κ z fuel).eval := by
  simp only [pushExec, ProbComp.eval_map,
    eval_pushRun_eq_of_represent S₁ S₂ κ z fuel hinit hctrl rep hnodeInit hstep]

end Closeness

/-! ### Concrete push-execution games and `Game.IndistinguishableWithin` / `SuccWithin` bounds -/

section ConcreteGames

variable {m : ℕ} {Msg : Type}

/-- Deterministic driver passing fixed auxiliary input `z` and step budget `fuel`. -/
@[expose] def constStepDriver (z : List Bool) (fuel : ℕ) : ℕ → ProbComp (List Bool × ℕ) :=
  fun _ => pure (z, fuel)

/-- Concrete two-sided Boolean game running `pushExec S` on a randomized `(z, fuel)` driver. -/
@[expose] noncomputable def pushExecGame (S : PushSystem m Msg)
    (D : ℕ → ProbComp (List Bool × ℕ)) (κ : ℕ) : Game :=
  ((D κ) >>= fun p => pushExec S κ p.1 p.2).eval

/-- Concrete one-sided Boolean winning game running `pushRun S` on a randomized `(z, fuel)` driver
and applying winning predicate `win κ z fuel` to the `Option Bool` outcome. -/
@[expose] noncomputable def pushRunWinGame (S : PushSystem m Msg)
    (win : ℕ → List Bool → ℕ → Option Bool → Bool)
    (D : ℕ → ProbComp (List Bool × ℕ)) (κ : ℕ) : Game :=
  ((D κ) >>= fun p => win κ p.1 p.2 <$> pushRun S κ p.1 p.2).eval

/-- Step-budget admissibility: every `(z, fuel)` pair sampled by `D κ` uses at most `k` steps. -/
@[expose] def pushWithinSteps (κ k : ℕ) (D : ℕ → ProbComp (List Bool × ℕ)) : Prop :=
  ∀ p ∈ (D κ).eval.support, p.2 ≤ k

/-- On `constStepDriver z fuel`, `pushExecGame` evaluates directly to `(pushExec S κ z fuel).eval`.
-/
@[simp] theorem pushExecGame_constStepDriver (S : PushSystem m Msg)
    (z : List Bool) (fuel κ : ℕ) :
    pushExecGame S (constStepDriver z fuel) κ = (pushExec S κ z fuel).eval := by
  simp only [pushExecGame, constStepDriver, pure_bind]

/-- On `constStepDriver z fuel`, `pushRunWinGame` maps `win κ z fuel` over `pushRun`. -/
@[simp] theorem pushRunWinGame_constStepDriver (S : PushSystem m Msg)
    (win : ℕ → List Bool → ℕ → Option Bool → Bool) (z : List Bool) (fuel κ : ℕ) :
    pushRunWinGame S win (constStepDriver z fuel) κ =
      (pushRun S κ z fuel).eval.map (win κ z fuel) := by
  simp only [pushRunWinGame, constStepDriver, pure_bind, ProbComp.eval_map]

/-- `constStepDriver z fuel` satisfies `pushWithinSteps κ k` whenever `fuel ≤ k`. -/
theorem constStepDriver_withinSteps (z : List Bool) {fuel k : ℕ} (h : fuel ≤ k) (κ : ℕ) :
    pushWithinSteps κ k (constStepDriver z fuel) := by
  intro p hp
  rw [constStepDriver, ProbComp.eval_pure] at hp
  supp_cases hp with rfl
  exact h

/-- Step-budget admissibility is monotone in the step limit `k`. -/
theorem pushWithinSteps_mono {κ k₁ k₂ : ℕ} {D : ℕ → ProbComp (List Bool × ℕ)}
    (hle : k₁ ≤ k₂) (hD : pushWithinSteps κ k₁ D) : pushWithinSteps κ k₂ D :=
  fun p hp => (hD p hp).trans hle

/-- **Concrete step-bounded indistinguishability from per-node closeness**: replacing all `m` nodes
with initial errors `δ κ j` and per-activation error `ε κ` gives concrete error
`(∑ j, δ κ j) + k * ε κ` against every `k`-step driver. -/
theorem pushExecGame_indistinguishableWithin_of_closeTo (S₁ S₂ : PushSystem m Msg)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ κ j, (S₁.node κ j).State → (S₂.node κ j).State)
    {δ : ℕ → Fin m → ℝ≥0} {ε : ℕ → ℝ≥0}
    (hnodeInit : ∀ κ j,
      CloseTo ((S₁.node κ j).init.eval.map (rep κ j)) (S₂.node κ j).init.eval (δ κ j))
    (hstep : ∀ κ j d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep κ j)))
      (Machine.closeEval (((S₂.node κ j).handle d).run (rep κ j s))) (ε κ)) :
    Game.IndistinguishableWithin (pushExecGame S₁) (pushExecGame S₂) pushWithinSteps
      (fun κ k => (∑ j, δ κ j) + k * ε κ) := by
  intro κ k D hD
  refine Game.closeTo_iff_advantage_le.mp ?_
  rw [pushExecGame, pushExecGame, ProbComp.eval_bind, ProbComp.eval_bind]
  refine CloseTo.bind_right (D κ).eval fun p hp => ?_
  have hcl := closeTo_eval_pushExec S₁ S₂ κ p.1 p.2 hinit hctrl (rep κ)
    (hnodeInit κ) (hstep κ)
  refine hcl.mono ?_
  have hpk : (p.2 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := Nat.cast_le.mpr (hD p hp)
  have hcast : ((∑ j, δ κ j : ℝ≥0) : ℝ≥0∞) = ∑ j, (δ κ j : ℝ≥0∞) := by simp
  rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, hcast]
  exact add_le_add le_rfl (mul_le_mul_left hpk _)

/-- **Concrete single-node replacement indistinguishability**: replacing only node `j₀` gives
concrete error `δ κ + k * ε κ` against every `k`-step driver. -/
theorem pushExecGame_indistinguishableWithin_replaceNode (S₁ S₂ : PushSystem m Msg) (j₀ : Fin m)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (hother : ∀ κ j, j ≠ j₀ → S₁.node κ j = S₂.node κ j)
    (rep₀ : ∀ κ, (S₁.node κ j₀).State → (S₂.node κ j₀).State)
    {δ ε : ℕ → ℝ≥0}
    (hnodeInit : ∀ κ,
      CloseTo ((S₁.node κ j₀).init.eval.map (rep₀ κ)) (S₂.node κ j₀).init.eval (δ κ))
    (hstep : ∀ κ d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j₀).handle d).run s)).map (Prod.map _root_.id (rep₀ κ)))
      (Machine.closeEval (((S₂.node κ j₀).handle d).run (rep₀ κ s))) (ε κ)) :
    Game.IndistinguishableWithin (pushExecGame S₁) (pushExecGame S₂) pushWithinSteps
      (fun κ k => δ κ + k * ε κ) := by
  intro κ k D hD
  refine Game.closeTo_iff_advantage_le.mp ?_
  rw [pushExecGame, pushExecGame, ProbComp.eval_bind, ProbComp.eval_bind]
  refine CloseTo.bind_right (D κ).eval fun p hp => ?_
  have hcl := closeTo_eval_pushExec_replaceNode S₁ S₂ κ p.1 p.2 j₀ hinit hctrl
    (hother κ) (rep₀ κ) (hnodeInit κ) (hstep κ)
  refine hcl.mono ?_
  rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast]
  exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.mpr (hD p hp)) _)

/-- **Concrete `0`-error state simulation over arbitrary resources**: exact coordinatewise node
simulation gives `0`-error indistinguishability for every resource type and admissibility class. -/
theorem pushExecGame_indistinguishableWithin_zero_of_represent {Resource : Type*}
    (S₁ S₂ : PushSystem m Msg)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ κ j, (S₁.node κ j).State → (S₂.node κ j).State)
    (hnodeInit : ∀ κ j, (S₁.node κ j).init.eval.map (rep κ j) = (S₂.node κ j).init.eval)
    (hstep : ∀ κ j d s,
      (Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep κ j)) =
        Machine.closeEval (((S₂.node κ j).handle d).run (rep κ j s)))
    (Within : ℕ → Resource → (ℕ → ProbComp (List Bool × ℕ)) → Prop) :
    Game.IndistinguishableWithin (pushExecGame S₁) (pushExecGame S₂) Within (fun _ _ => 0) := by
  intro κ r D _
  have heq : pushExecGame S₁ D κ = pushExecGame S₂ D κ := by
    rw [pushExecGame, pushExecGame, ProbComp.eval_bind, ProbComp.eval_bind]
    exact congrArg _ (funext fun p =>
      eval_pushExec_eq_of_represent S₁ S₂ κ p.1 p.2 hinit hctrl (rep κ) (hnodeInit κ) (hstep κ))
  rw [heq, Game.advantage_self]

/-- **Concrete `0`-error control-agreement indistinguishability**: two push systems whose control
functions agree on all logs of length `< K` are `0`-error indistinguishable to every `K`-step
driver. -/
theorem pushExecGame_indistinguishableWithin_of_control_agree (S₁ S₂ : PushSystem m Msg) (K : ℕ)
    (hinit : S₁.initial = S₂.initial) (hnode : ∀ κ, S₁.node κ = S₂.node κ)
    (hctrl : ∀ log e, log.length < K → S₁.control log e = S₂.control log e) :
    Game.IndistinguishableWithin (pushExecGame S₁) (pushExecGame S₂)
      (fun κ (_ : Unit) D => pushWithinSteps κ K D) (fun _ _ => 0) := by
  intro κ _ D hD
  have heq : pushExecGame S₁ D κ = pushExecGame S₂ D κ := by
    rw [pushExecGame, pushExecGame, ProbComp.eval_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support (D κ).eval _ _ fun p hp => ?_
    rw [pushExec_eq_of_control_agree S₁ S₂ κ p.1 p.2 hinit (hnode κ)
      fun log e hl => hctrl log e (lt_of_lt_of_le hl (hD p hp))]
  rw [heq, Game.advantage_self]

/-- **Concrete one-sided `Game.SuccWithin` transfer from per-node closeness**: if `S₂` bounds
winning predicate `win` by `η κ k` for `k`-step drivers, then `S₁` bounds `win` by
`η κ k + (∑ j, δ κ j) + k * ε κ`. -/
theorem pushRunWinGame_succWithin_of_closeTo (S₁ S₂ : PushSystem m Msg)
    (win : ℕ → List Bool → ℕ → Option Bool → Bool)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ κ j, (S₁.node κ j).State → (S₂.node κ j).State)
    {δ : ℕ → Fin m → ℝ≥0} {ε : ℕ → ℝ≥0}
    (hnodeInit : ∀ κ j,
      CloseTo ((S₁.node κ j).init.eval.map (rep κ j)) (S₂.node κ j).init.eval (δ κ j))
    (hstep : ∀ κ j d s, CloseTo
      ((Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep κ j)))
      (Machine.closeEval (((S₂.node κ j).handle d).run (rep κ j s))) (ε κ))
    {η : ℕ → ℕ → ℝ≥0}
    (hη : Game.SuccWithin (pushRunWinGame S₂ win) pushWithinSteps η) :
    Game.SuccWithin (pushRunWinGame S₁ win) pushWithinSteps
      (fun κ k => η κ k + (∑ j, δ κ j) + k * ε κ) := by
  intro κ k D hD
  have hcl : CloseTo (pushRunWinGame S₁ win D κ) (pushRunWinGame S₂ win D κ)
      (((∑ j, δ κ j) + k * ε κ : ℝ≥0) : ℝ≥0∞) := by
    rw [pushRunWinGame, pushRunWinGame, ProbComp.eval_bind, ProbComp.eval_bind]
    refine CloseTo.bind_right (D κ).eval fun p hp => ?_
    rw [ProbComp.eval_map, ProbComp.eval_map]
    refine ((closeTo_eval_pushRun S₁ S₂ κ p.1 p.2 hinit hctrl (rep κ)
      (hnodeInit κ) (hstep κ)).map (win κ p.1 p.2)).mono ?_
    have hcast : ((∑ j, δ κ j : ℝ≥0) : ℝ≥0∞) = ∑ j, (δ κ j : ℝ≥0∞) := by simp
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, hcast]
    exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.mpr (hD p hp)) _)
  have h1 := hcl {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    ← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal, ← ENNReal.coe_add,
    ENNReal.coe_le_coe] at h1
  have hsum := h1.trans (add_le_add (hη κ k D hD) le_rfl)
  simpa only [add_assoc] using hsum

/-- **Concrete `Game.SuccWithin` equivalence under exact state simulation** over arbitrary
resources. -/
theorem pushRunWinGame_succWithin_zero_of_represent {Resource : Type*}
    (S₁ S₂ : PushSystem m Msg) (win : ℕ → List Bool → ℕ → Option Bool → Bool)
    (hinit : S₁.initial = S₂.initial) (hctrl : S₁.control = S₂.control)
    (rep : ∀ κ j, (S₁.node κ j).State → (S₂.node κ j).State)
    (hnodeInit : ∀ κ j, (S₁.node κ j).init.eval.map (rep κ j) = (S₂.node κ j).init.eval)
    (hstep : ∀ κ j d s,
      (Machine.closeEval (((S₁.node κ j).handle d).run s)).map (Prod.map _root_.id (rep κ j)) =
        Machine.closeEval (((S₂.node κ j).handle d).run (rep κ j s)))
    (Within : ℕ → Resource → (ℕ → ProbComp (List Bool × ℕ)) → Prop) (η : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (pushRunWinGame S₁ win) Within η ↔
      Game.SuccWithin (pushRunWinGame S₂ win) Within η := by
  have heq : pushRunWinGame S₁ win = pushRunWinGame S₂ win := by
    funext D κ
    rw [pushRunWinGame, pushRunWinGame, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun p => ?_)
    rw [ProbComp.eval_map, ProbComp.eval_map,
      eval_pushRun_eq_of_represent S₁ S₂ κ p.1 p.2 hinit hctrl (rep κ) (hnodeInit κ) (hstep κ)]
  rw [heq]

end ConcreteGames

/-! ### Minimal-step and per-step error sharpness separations -/

section Sharpness

/-- Baseline `1`-node reactive machine that always yields without halting. -/
@[expose] def neverHaltNode : ReactiveNode 1 Unit where
  State := Unit
  init := pure ()
  handle _ _ := pure (.yield, ())

/-- Baseline `1`-node push system that never halts for any step budget. -/
@[expose] def neverHaltSystem : PushSystem 1 Unit where
  node _ _ := neverHaltNode
  initial := 0
  control _ _ := true

private theorem runFrom_neverHalt (κ f : ℕ) (ts : TokenState 1 Unit)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (s : (SSP.parFin (neverHaltSystem.node κ)).State) :
    (TokenState.output ∘ Prod.fst) <$>
      (SSP.parFin (neverHaltSystem.node κ)).runFrom
        (OracleComp.iterate f (step neverHaltSystem) ts) s = pure none := by
  induction f generalizing ts with
  | zero =>
    simp only [OracleComp.iterate_zero, Machine.runFrom_pure, map_pure, Function.comp_apply, ho]
  | succ f ih =>
    have hnot : ts.target ∉ ts.halted := by simp [hh]
    rw [runFrom_iterate_step_succ_of_handle_eq_pure neverHaltSystem κ f ho hnot
      (out := .yield) (v := ()) (s' := s) rfl (funext fun j => by fin_cases j; rfl)]
    exact ih (ts.next neverHaltSystem .yield) ho hh

/-- `neverHaltSystem` never halts: `pushRun` evaluates to `PMF.pure none` for every `fuel`. -/
theorem eval_pushRun_neverHalt (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (pushRun neverHaltSystem κ z fuel).eval = PMF.pure none := by
  rw [eval_pushRun_of_init_pure neverHaltSystem κ z fuel (fun _ => ()) (fun _ => rfl)]
  have h := congrArg (fun p => (Machine.closeProgram p).eval)
    (runFrom_neverHalt κ fuel (TokenState.initialFor 0 z) rfl rfl (fun _ => ()))
  rw [Machine.closeProgram_map, Machine.closeProgram_pure, ProbComp.eval_pure] at h
  exact h

/-- `neverHaltSystem` always outputs `false` under `pushExec`. -/
theorem eval_pushExec_neverHalt (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (pushExec neverHaltSystem κ z fuel).eval = PMF.pure false := by
  rw [pushExec, ProbComp.eval_map, eval_pushRun_neverHalt, PMF.pure_map]
  rfl

/-- `1`-node reactive machine that performs `k - 1` allowed writes to itself and halts with `true`
on activation `k`. -/
@[expose] def stepCountNode (k : ℕ) : ReactiveNode 1 Unit where
  State := ℕ
  init := pure 0
  handle _ n :=
    if n + 1 < k then
      pure (.write 0 .input (), n + 1)
    else
      pure (.halt true, n + 1)

/-- `1`-node push system that produces `f` allowed writes during the first `f < k` steps and halts
with `true` at step `k`. -/
@[expose] def stepCountSystem (k : ℕ) : PushSystem 1 Unit where
  node _ _ := stepCountNode k
  initial := 0
  control _ _ := true

private def stepCountState (k κ n : ℕ) : (SSP.parFin ((stepCountSystem k).node κ)).State :=
  fun _ => (n : ℕ)

private theorem runFrom_stepCount_of_lt (k κ f n : ℕ) (ts : TokenState 1 Unit)
    (ho : ts.output = none) (hh : ts.halted = ∅) (hfn : n + f < k) :
    ∃ ts' : TokenState 1 Unit,
      ts'.output = none ∧ ts'.halted = ∅ ∧ ts'.log.length = ts.log.length + f ∧
      (SSP.parFin ((stepCountSystem k).node κ)).runFrom
        (OracleComp.iterate f (step (stepCountSystem k)) ts) (stepCountState k κ n) =
        pure (ts', stepCountState k κ (n + f)) := by
  induction f generalizing ts n with
  | zero =>
    refine ⟨ts, ho, hh, by simp, ?_⟩
    rw [OracleComp.iterate_zero, Machine.runFrom_pure, Nat.add_zero]
  | succ f ih =>
    have hnot : ts.target ∉ ts.halted := by simp [hh]
    have hlt : n + 1 < k := by omega
    have hstep : (((stepCountSystem k).node κ ts.target).handle ts.delivery).run
        (stepCountState k κ n ts.target) =
        pure (.write 0 .input (), n + 1) := by
      simp [stepCountSystem, stepCountNode, stepCountState, hlt, StateT.run]
    have hupd : Function.update (stepCountState k κ n) ts.target (n + 1) =
        stepCountState k κ (n + 1) := by
      funext j
      have hj : j = 0 := Fin.eq_zero j
      have ht : ts.target = 0 := Fin.eq_zero ts.target
      subst hj
      change (Function.update (stepCountState k κ n) ts.target (n + 1) 0 : ℕ) = n + 1
      rw [ht]
      simp [Function.update]
    rw [runFrom_iterate_step_succ_of_handle_eq_pure (stepCountSystem k) κ f ho hnot hstep hupd]
    have hnext := TokenState.next_write_of_control_eq_true (stepCountSystem k) ts 0 .input () rfl
    rw [hnext]
    let ts₁ : TokenState 1 Unit :=
      { ts with
        target := 0
        delivery := .deliver ⟨ts.target, 0, .input, ()⟩
        log := ts.log ++ [⟨ts.target, 0, .input, ()⟩] }
    obtain ⟨ts', ho', hh', hlen', hrun'⟩ := ih (n + 1) ts₁ ho hh (by omega)
    refine ⟨ts', ho', hh', ?_, ?_⟩
    · simp only [ts₁, List.length_append, List.length_singleton] at hlen'
      omega
    · simpa only [Nat.add_assoc, Nat.add_comm 1 f] using hrun'

/-- Exact log-length sharpness: for `f < k`, the unique reachable state after `f` steps of
`stepCountSystem k` has `log.length = f`, attaining the upper bound in
`mem_support_closeEval_runFrom_iterate_step` with equality. -/
theorem exists_mem_support_stepCount_log_length (k κ : ℕ) (z : List Bool) {f : ℕ} (hf : f < k) :
    ∃ (ts' : TokenState 1 Unit) (s' : (SSP.parFin ((stepCountSystem k).node κ)).State),
      ts'.output = none ∧ ts'.log.length = f ∧
      (ts', s') ∈
        (Machine.closeEval
          ((SSP.parFin ((stepCountSystem k).node κ)).runFrom
            (OracleComp.iterate f (step (stepCountSystem k)) (TokenState.initialFor 0 z))
            (fun _ => (0 : ℕ)))).support := by
  obtain ⟨ts', ho', _, hlen', hrun'⟩ :=
    runFrom_stepCount_of_lt k κ f 0 (TokenState.initialFor 0 z) rfl rfl (by omega)
  refine ⟨ts', stepCountState k κ f, ho', by simpa [TokenState.initialFor] using hlen', ?_⟩
  change (ts', stepCountState k κ f) ∈
    (Machine.closeEval
      ((SSP.parFin ((stepCountSystem k).node κ)).runFrom
        (OracleComp.iterate f (step (stepCountSystem k)) (TokenState.initialFor 0 z))
        (stepCountState k κ 0))).support
  rw [hrun', Nat.zero_add, Machine.closeEval_pure]
  simp

/-- Below `k` steps, `stepCountSystem k` has not halted (`pushRun = PMF.pure none`). -/
theorem eval_pushRun_stepCount_of_lt (k κ : ℕ) (z : List Bool) {f : ℕ} (hf : f < k) :
    (pushRun (stepCountSystem k) κ z f).eval = PMF.pure none := by
  rw [eval_pushRun_of_init_pure (stepCountSystem k) κ z f (stepCountState k κ 0) (fun _ => rfl)]
  obtain ⟨ts', ho', _, _, hrun'⟩ :=
    runFrom_stepCount_of_lt k κ f 0 (TokenState.initialFor 0 z) rfl rfl (by omega)
  change ((TokenState.output ∘ Prod.fst) <$>
    Machine.closeProgram
      ((SSP.parFin ((stepCountSystem k).node κ)).runFrom
        (OracleComp.iterate f (step (stepCountSystem k)) (TokenState.initialFor 0 z))
        (stepCountState k κ 0))).eval = _
  rw [hrun', Machine.closeProgram_pure, map_pure, Function.comp_apply, ho', ProbComp.eval_pure]

/-- Below `k` steps, `stepCountSystem k` evaluates to `PMF.pure false` under `pushExec`. -/
theorem eval_pushExec_stepCount_of_lt (k κ : ℕ) (z : List Bool) {f : ℕ} (hf : f < k) :
    (pushExec (stepCountSystem k) κ z f).eval = PMF.pure false := by
  rw [pushExec, ProbComp.eval_map, eval_pushRun_stepCount_of_lt k κ z hf, PMF.pure_map]
  rfl

/-- At or above `k` steps (`1 ≤ k`), `stepCountSystem k` halts with `some true`. -/
theorem eval_pushRun_stepCount_of_ge {k : ℕ} (hk : 1 ≤ k) (κ : ℕ) (z : List Bool) {f : ℕ}
    (hf : k ≤ f) :
    (pushRun (stepCountSystem k) κ z f).eval = PMF.pure (some true) := by
  rw [eval_pushRun_of_init_pure (stepCountSystem k) κ z f (stepCountState k κ 0) (fun _ => rfl)]
  have hsplit : f = (k - 1) + ((f - k) + 1) := by omega
  change ((TokenState.output ∘ Prod.fst) <$>
    Machine.closeProgram
      ((SSP.parFin ((stepCountSystem k).node κ)).runFrom
        (OracleComp.iterate f (step (stepCountSystem k)) (TokenState.initialFor 0 z))
        (stepCountState k κ 0))).eval = _
  rw [hsplit, runFrom_iterate_step_add]
  obtain ⟨ts₁, ho₁, hh₁, _, hrun₁⟩ :=
    runFrom_stepCount_of_lt k κ (k - 1) 0 (TokenState.initialFor 0 z) rfl rfl (by omega)
  rw [hrun₁, pure_bind]
  have hnot : ts₁.target ∉ ts₁.halted := by simp [hh₁]
  have hge : ¬ (0 + (k - 1) + 1 < k) := by omega
  have hstep : (((stepCountSystem k).node κ ts₁.target).handle ts₁.delivery).run
      (stepCountState k κ (0 + (k - 1)) ts₁.target) =
      pure (.halt true, 0 + (k - 1) + 1) := by
    simp only [stepCountSystem, stepCountNode, stepCountState, StateT.run, hge, ↓reduceIte]
  have hupd : Function.update (stepCountState k κ (0 + (k - 1))) ts₁.target (0 + (k - 1) + 1) =
      stepCountState k κ (0 + (k - 1) + 1) := by
    funext j
    have hj : j = 0 := Fin.eq_zero j
    have ht : ts₁.target = 0 := Fin.eq_zero ts₁.target
    subst hj
    change (Function.update (stepCountState k κ (0 + (k - 1))) ts₁.target
      (0 + (k - 1) + 1) 0 : ℕ) = 0 + (k - 1) + 1
    rw [ht]
    simp [Function.update]
  rw [runFrom_iterate_step_succ_of_handle_eq_pure (stepCountSystem k) κ (f - k) ho₁ hnot
    hstep hupd]
  have hnext : ts₁.next (stepCountSystem k) (.halt true) = { ts₁ with output := some true } :=
    TokenState.next_halt_of_target_eq (stepCountSystem k) ts₁ true (Fin.eq_zero ts₁.target)
  rw [hnext]
  erw [runFrom_iterate_step_of_output_isSome (stepCountSystem k) κ (f - k) (by simp)]
  rw [Machine.closeProgram_pure, map_pure, Function.comp_apply, ProbComp.eval_pure]

/-- At or above `k` steps (`1 ≤ k`), `stepCountSystem k` outputs `true` under `pushExec`. -/
theorem eval_pushExec_stepCount_of_ge {k : ℕ} (hk : 1 ≤ k) (κ : ℕ) (z : List Bool) {f : ℕ}
    (hf : k ≤ f) :
    (pushExec (stepCountSystem k) κ z f).eval = PMF.pure true := by
  rw [pushExec, ProbComp.eval_map, eval_pushRun_stepCount_of_ge hk κ z hf, PMF.pure_map]
  rfl

/-- **Minimal-step indistinguishability**: every `(k - 1)`-step driver has `0` advantage in
distinguishing `stepCountSystem k` from `neverHaltSystem`. -/
theorem indistinguishableWithin_stepCount_neverHalt (k : ℕ) :
    Game.IndistinguishableWithin (pushExecGame (stepCountSystem k))
      (pushExecGame neverHaltSystem)
      (fun κ (_ : Unit) D => pushWithinSteps κ (k - 1) D) (fun _ _ => 0) := by
  intro κ _ D hD
  have heq : pushExecGame (stepCountSystem k) D κ = pushExecGame neverHaltSystem D κ := by
    rw [pushExecGame, pushExecGame, ProbComp.eval_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support (D κ).eval _ _ fun p hp => ?_
    by_cases hk : k = 0
    · have hp0 : p.2 = 0 := Nat.eq_zero_of_le_zero (by simpa [hk] using hD p hp)
      rw [hp0, eval_pushExec_zero, eval_pushExec_zero]
    · rw [eval_pushExec_stepCount_of_lt k κ p.1 (by have := hD p hp; omega),
        eval_pushExec_neverHalt]
  rw [heq, Game.advantage_self]

/-- **Minimal-step sharpness**: at `k` steps (`1 ≤ k`), `constStepDriver z k` achieves exact
`Game.advantage = 1` between `stepCountSystem k` and `neverHaltSystem`, refuting any `< 1` bound
via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_stepCount_neverHalt_eq_one {k : ℕ} (hk : 1 ≤ k) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (pushExecGame (stepCountSystem k) (constStepDriver z k) κ)
      (pushExecGame neverHaltSystem (constStepDriver z k) κ) = 1 := by
  rw [pushExecGame_constStepDriver, pushExecGame_constStepDriver,
    eval_pushExec_stepCount_of_ge hk κ z le_rfl, eval_pushExec_neverHalt,
    Game.advantage_pure_false]
  simp [Game.succProbability]

/-- `1`-node reactive machine that samples uniformly from `Fin (d + 1)` on each activation,
halting with `true` on `0` (probability `1 / (d + 1)`) and yielding otherwise. -/
@[expose] def bernoulliHaltNode (d : ℕ) : ReactiveNode 1 Unit where
  State := Unit
  init := pure ()
  handle _ _ := do
    let x ← ProbOracleComp.sample (ProbComp.unifFin d)
    if x = 0 then return (.halt true, ()) else return (.yield, ())

/-- `1`-node push system whose single node halts with `true` with exact probability `1 / (d + 1)`
independently at each activation. -/
@[expose] def bernoulliHaltSystem (d : ℕ) : PushSystem 1 Unit where
  node _ _ := bernoulliHaltNode d
  initial := 0
  control _ _ := true

/-- Every activation of `bernoulliHaltNode d` is `1 / (d + 1)`-close to `neverHaltNode`. -/
theorem closeTo_bernoulliHaltNode_neverHalt (d : ℕ) (del : Delivery 1 Unit) (s : Unit) :
    CloseTo
      ((Machine.closeEval (((bernoulliHaltNode d).handle del).run s)).map
        (Prod.map _root_.id _root_.id))
      (Machine.closeEval ((neverHaltNode.handle del).run s))
      (((1 : ℝ≥0) / (d + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  cases s
  rw [Prod.map_id, PMF.map_id]
  have h1 : Machine.closeEval (((bernoulliHaltNode d).handle del).run ()) =
      (ProbComp.unifFin d).eval.map fun x : Fin (d + 1) =>
        if x = 0 then (Outcome.halt true, ()) else (Outcome.yield, ()) := by
    simp only [bernoulliHaltNode, StateT.run, Machine.closeEval, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind]
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun x => ?_)
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte, Function.comp_apply, Machine.closeProgram_pure, ProbComp.eval_pure]
    · simp only [hx, ↓reduceIte, Function.comp_apply, Machine.closeProgram_pure, ProbComp.eval_pure]
  have h2 : Machine.closeEval ((neverHaltNode.handle del).run ()) = PMF.pure (.yield, ()) := by
    simp only [neverHaltNode, StateT.run, Machine.closeEval, Machine.closeProgram_pure,
      ProbComp.eval_pure]
  rw [h1]
  erw [h2]
  change CloseTo
    ((ProbComp.unifFin d).eval.map fun x : Fin (d + 1) =>
      if x = 0 then (Outcome.halt true, ()) else (Outcome.yield, ()))
    (PMF.pure (Outcome.yield, ()))
    (((1 : ℝ≥0) / (d + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞)
  rw [closeTo_pure_iff, PMF.toOuterMeasure_map_apply, ProbComp.eval_unifFin]
  have hpre : (fun x : Fin (d + 1) =>
      if x = 0 then ((Outcome.halt true : Outcome 1 Unit), ()) else (.yield, ())) ⁻¹'
      {((Outcome.yield : Outcome 1 Unit), ())}ᶜ = {0} := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin]
  have hcoe : (((1 : ℝ≥0) / (d + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_add, ENNReal.coe_natCast,
      ENNReal.coe_one, one_div, Nat.cast_add, Nat.cast_one]
  rw [hcoe]

/-- **Concrete upper bound for `bernoulliHaltSystem d`**: every `k`-step driver distinguishes
`bernoulliHaltSystem d` from `neverHaltSystem` with advantage at most `k * (1 / (d + 1))`. -/
theorem indistinguishableWithin_bernoulliHalt_neverHalt (d : ℕ) :
    Game.IndistinguishableWithin (pushExecGame (bernoulliHaltSystem d))
      (pushExecGame neverHaltSystem) pushWithinSteps
      (fun _ k => k * ((1 : ℝ≥0) / (d + 1 : ℝ≥0))) := by
  have h := pushExecGame_indistinguishableWithin_of_closeTo
    (bernoulliHaltSystem d) neverHaltSystem rfl rfl
    (fun _ _ => _root_.id) (δ := fun _ _ => 0) (ε := fun _ => (1 : ℝ≥0) / (d + 1 : ℝ≥0))
    (fun _ _ => by
      change CloseTo ((pure () : ProbComp Unit).eval.map _root_.id) (pure () : ProbComp Unit).eval 0
      simpa only [PMF.map_id] using CloseTo.refl _)
    (fun _ _ del s => closeTo_bernoulliHaltNode_neverHalt d del s)
  simpa only [Finset.sum_const_zero, zero_add] using h

private theorem closeEval_runFrom_bernoulliHalt_eq (d κ f : ℕ) (ts : TokenState 1 Unit)
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    ((Machine.closeEval
        ((SSP.parFin ((bernoulliHaltSystem d).node κ)).runFrom
          (OracleComp.iterate f (step (bernoulliHaltSystem d)) ts) (fun _ => ()))).map
      (TokenState.output ∘ Prod.fst)) none =
      ((d : ℝ≥0∞) / ((d + 1 : ℕ) : ℝ≥0∞)) ^ f ∧
    ((Machine.closeEval
        ((SSP.parFin ((bernoulliHaltSystem d).node κ)).runFrom
          (OracleComp.iterate f (step (bernoulliHaltSystem d)) ts) (fun _ => ()))).map
      (TokenState.output ∘ Prod.fst)) (some false) = 0 := by
  let out (g : ℕ) (t : TokenState 1 Unit) : PMF (Option Bool) :=
    (Machine.closeEval
      ((SSP.parFin ((bernoulliHaltSystem d).node κ)).runFrom
        (OracleComp.iterate g (step (bernoulliHaltSystem d)) t) (fun _ => ()))).map
      (TokenState.output ∘ Prod.fst)
  change out f ts none = _ ∧ out f ts (some false) = 0
  induction f generalizing ts with
  | zero =>
    simp only [out, OracleComp.iterate_zero]
    erw [Machine.runFrom_pure]
    rw [Machine.closeEval_pure, PMF.pure_map]
    simp [ho]
  | succ f ih =>
    have hrun := runFrom_iterate_step_succ_of_not_mem_halted (bernoulliHaltSystem d) κ f ho
      (by simp [hh]) (fun _ => ())
    have hupd : Function.update (fun _ : Fin 1 => ()) ts.target () = fun _ => () := by
      funext j
      fin_cases j
      simp
    have hmap : out (f + 1) ts =
        (ProbComp.unifFin d).eval.bind fun x : Fin (d + 1) =>
          if x = 0 then PMF.pure (some true)
          else out f (ts.next (bernoulliHaltSystem d) .yield) := by
      dsimp only [out]
      rw [hrun]
      simp only [bernoulliHaltSystem, bernoulliHaltNode, StateT.run, bind_assoc,
        Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
      refine congrArg _ (funext fun x => ?_)
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte, Machine.closeEval_pure, PMF.pure_bind, hupd]
        have hnext := TokenState.next_halt_of_target_eq (bernoulliHaltSystem d) ts true
          (Fin.eq_zero ts.target)
        change out f (ts.next (bernoulliHaltSystem d) (.halt true)) = PMF.pure (some true)
        rw [hnext]
        simp only [out]
        erw [runFrom_iterate_step_of_output_isSome (bernoulliHaltSystem d) κ f (by simp)]
        rw [Machine.closeEval_pure, PMF.pure_map]
        rfl
      · simp only [hx, ↓reduceIte, Machine.closeEval_pure, PMF.pure_bind, hupd]
    rw [hmap]
    obtain ⟨ih_none, ih_false⟩ := ih (ts.next (bernoulliHaltSystem d) .yield) ho hh
    constructor
    · rw [PMF.bind_apply, ProbComp.eval_unifFin, tsum_fintype,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))]
      simp only [↓reduceIte, PMF.pure_apply, reduceCtorEq, mul_zero, zero_add]
      rw [Finset.sum_congr rfl
        (g := fun _ => (((d + 1 : ℕ) : ℝ≥0∞))⁻¹ * ((d : ℝ≥0∞) / ((d + 1 : ℕ) : ℝ≥0∞)) ^ f)
        fun x hx => by
          simp only [(Finset.mem_erase.mp hx).1, ↓reduceIte, PMF.uniformOfFintype_apply,
            Fintype.card_fin, ih_none]]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
        pow_succ']
    · rw [PMF.bind_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        rw [ih_false, mul_zero]

/-- Exact non-halting probability of `bernoulliHaltSystem d` after `f` steps:
`(d / (d + 1)) ^ f`. -/
theorem eval_pushRun_bernoulliHalt_none (d κ : ℕ) (z : List Bool) (f : ℕ) :
    (pushRun (bernoulliHaltSystem d) κ z f).eval none =
      ((d : ℝ≥0∞) / ((d + 1 : ℕ) : ℝ≥0∞)) ^ f := by
  rw [eval_pushRun_of_init_pure (bernoulliHaltSystem d) κ z f (fun _ => ()) (fun _ => rfl),
    ProbComp.eval_map]
  exact (closeEval_runFrom_bernoulliHalt_eq d κ f (TokenState.initialFor 0 z) rfl rfl).1

/-- Exact acceptance probability of `bernoulliHaltSystem d` after `f` steps:
`1 - (d / (d + 1)) ^ f`. -/
theorem eval_pushExec_bernoulliHalt_true (d κ : ℕ) (z : List Bool) (f : ℕ) :
    (pushExec (bernoulliHaltSystem d) κ z f).eval true =
      1 - ((d : ℝ≥0∞) / ((d + 1 : ℕ) : ℝ≥0∞)) ^ f := by
  have hpair := closeEval_runFrom_bernoulliHalt_eq d κ f (TokenState.initialFor 0 z) rfl rfl
  have hrun : (pushRun (bernoulliHaltSystem d) κ z f).eval none =
      ((d : ℝ≥0∞) / ((d + 1 : ℕ) : ℝ≥0∞)) ^ f ∧
      (pushRun (bernoulliHaltSystem d) κ z f).eval (some false) = 0 := by
    rw [eval_pushRun_of_init_pure (bernoulliHaltSystem d) κ z f (fun _ => ()) (fun _ => rfl),
      ProbComp.eval_map]
    exact hpair
  have hsum : (pushRun (bernoulliHaltSystem d) κ z f).eval (some true) +
      (pushRun (bernoulliHaltSystem d) κ z f).eval none = 1 := by
    have hts := (pushRun (bernoulliHaltSystem d) κ z f).eval.tsum_coe
    rw [tsum_fintype, Fintype.sum_option, Fintype.sum_bool, hrun.2, add_zero, add_comm] at hts
    exact hts
  have htrue : (pushExec (bernoulliHaltSystem d) κ z f).eval true =
      (pushRun (bernoulliHaltSystem d) κ z f).eval (some true) := by
    rw [pushExec, ProbComp.eval_map, PMF.map_apply, tsum_eq_single (some true)]
    · simp
    · intro r hr; cases r with
      | none => simp
      | some b => cases b <;> simp_all
  rw [htrue, ← hrun.1]
  exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) hsum

/-- **Exact per-step error accumulation sharpness**: `constStepDriver z f` achieves exact
`Game.advantage = 1 - (d / (d + 1)) ^ f` between `bernoulliHaltSystem d` and `neverHaltSystem`,
attaining `1 * (1 / (d + 1))` with equality at `f = 1` and growing strictly with `f`. -/
theorem advantage_bernoulliHalt_neverHalt_eq (d : ℕ) (z : List Bool) (f κ : ℕ) :
    Game.advantage
      (pushExecGame (bernoulliHaltSystem d) (constStepDriver z f) κ)
      (pushExecGame neverHaltSystem (constStepDriver z f) κ) =
      1 - ((d : ℝ≥0) / (d + 1 : ℝ≥0)) ^ f := by
  rw [pushExecGame_constStepDriver, pushExecGame_constStepDriver, eval_pushExec_neverHalt,
    Game.advantage_pure_false]
  apply ENNReal.coe_injective
  rw [Game.coe_succProbability_ennreal, eval_pushExec_bernoulliHalt_true, ENNReal.coe_sub,
    ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_div (by positivity), ENNReal.coe_natCast,
    ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, Nat.cast_add, Nat.cast_one]

end Sharpness

end Cslib.Crypto.Protocols.UC.Push
