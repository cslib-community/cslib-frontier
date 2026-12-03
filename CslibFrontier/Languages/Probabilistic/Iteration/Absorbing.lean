/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Iteration.Add

/-!
# Fuel Monotonicity and Decision Stability for Absorbing Probabilistic Loops

When a probabilistic step `step : State → ProbComp State` leaves every state with a decided output
`output s = some b` unchanged (`step s = pure s`), running `OracleComp.iterate fuel step` from an
initial state distribution `init` satisfies four fuel-monotonicity and stability laws:

* increasing `fuel` never decreases the probability of any decided outcome `some b`
  (`Cslib.ProbComp.eval_iterate_some_mono`);
* increasing `fuel` never increases the timeout probability `none`
  (`Cslib.ProbComp.eval_iterate_none_antitone`);
* additional fuel shifts at most the earlier timeout probability mass into any `some b`
  (`Cslib.ProbComp.eval_iterate_some_le_add_none`);
* once the timeout probability at `fuel₀` vanishes, the entire output distribution is invariant for
  every `fuel ≥ fuel₀` (`Cslib.ProbComp.eval_iterate_eq_of_none_eq_zero`).

## Main results

* `Cslib.ProbComp.eval_iterate_some_mono`: monotonicity of decided-outcome probabilities in `fuel`.
* `Cslib.ProbComp.eval_iterate_none_antitone`: antitonicity of the timeout probability `none`.
* `Cslib.ProbComp.eval_iterate_some_le_add_none`: two-fuel truncation upper bound on `some b`.
* `Cslib.ProbComp.eval_iterate_eq_of_none_eq_zero`: decision stability once timeout mass is zero.
-/

public section

namespace Cslib.ProbComp

open Cslib.Probability
open scoped ENNReal

section Absorbing

variable {State Out : Type} {step : State → ProbComp State} {output : State → Option Out}

private noncomputable def iterTail (step : State → ProbComp State) (output : State → Option Out)
    (k : ℕ) (s : State) : PMF (Option Out) :=
  eval (output <$> OracleComp.iterate k step s)

private theorem eval_iter_add (init : ProbComp State) (fuel k : ℕ) :
    eval (output <$> (init >>= OracleComp.iterate (fuel + k) step)) =
      (eval (init >>= OracleComp.iterate fuel step)).bind (iterTail step output k) := by
  have hadd : (init >>= OracleComp.iterate (fuel + k) step) =
      (init >>= OracleComp.iterate fuel step) >>= OracleComp.iterate k step := by
    rw [bind_assoc]
    exact bind_congr fun s => OracleComp.iterate_add fuel k step s
  rw [hadd, eval_map, eval_bind, PMF.map_bind]
  exact congrArg _ (funext fun s => by simp only [iterTail, eval_map])

private theorem iterTail_of_output_eq_some
    (habsorb : ∀ s b, output s = some b → step s = pure s) (k : ℕ) {s : State} {b : Out}
    (hs : output s = some b) : iterTail step output k s = PMF.pure (some b) := by
  rw [iterTail, OracleComp.iterate_eq_pure k step s (habsorb s b hs), map_pure, eval_pure, hs]

open scoped Classical in
private theorem eval_iterate_le_of_pointwise (init : ProbComp State) {fuel₁ fuel₂ : ℕ}
    (h : fuel₁ ≤ fuel₂) (r : Option Out)
    (hpt : ∀ (k : ℕ) (s : State),
      (if r = output s then eval (init >>= OracleComp.iterate fuel₁ step) s else 0) ≤
        eval (init >>= OracleComp.iterate fuel₁ step) s * iterTail step output k s r) :
    eval (output <$> (init >>= OracleComp.iterate fuel₁ step)) r ≤
      eval (output <$> (init >>= OracleComp.iterate fuel₂ step)) r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [eval_iter_add, eval_map, PMF.map_apply, PMF.bind_apply]
  refine tsum_le_tsum fun s => ?_
  by_cases hro : r = output s
  · simpa [hro] using hpt k s
  · simp [hro]

/-- Fuel monotonicity: for an absorbing step, increasing `fuel` never decreases the probability of
a decided outcome `some b`. -/
theorem eval_iterate_some_mono (habsorb : ∀ s b, output s = some b → step s = pure s)
    (init : ProbComp State) {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) (b : Out) :
    eval (output <$> (init >>= OracleComp.iterate fuel₁ step)) (some b) ≤
      eval (output <$> (init >>= OracleComp.iterate fuel₂ step)) (some b) := by
  refine eval_iterate_le_of_pointwise init h (some b) fun k s => ?_
  cases hs : output s with
  | none => simp only [reduceCtorEq, ↓reduceIte]; exact zero_le
  | some _ =>
    rw [iterTail_of_output_eq_some habsorb k hs, PMF.pure_apply]
    split_ifs
    · simp only [mul_one, le_rfl]
    · simp only [mul_zero, le_rfl]

/-- Timeout antitonicity: for an absorbing step, increasing `fuel` never increases the probability
of remaining undecided (`none`). -/
theorem eval_iterate_none_antitone (habsorb : ∀ s b, output s = some b → step s = pure s)
    (init : ProbComp State) {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) :
    eval (output <$> (init >>= OracleComp.iterate fuel₂ step)) none ≤
      eval (output <$> (init >>= OracleComp.iterate fuel₁ step)) none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [eval_iter_add, eval_map, PMF.bind_apply, PMF.map_apply]
  refine tsum_le_tsum fun s => ?_
  cases hs : output s with
  | none =>
    simp only [↓reduceIte]
    exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  | some _ =>
    rw [iterTail_of_output_eq_some habsorb k hs]
    simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, le_rfl]

/-- Two-fuel upper bound: additional fuel shifts at most the earlier timeout mass `none` into any
decided outcome `some b`. -/
theorem eval_iterate_some_le_add_none (habsorb : ∀ s b, output s = some b → step s = pure s)
    (init : ProbComp State) {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) (b : Out) :
    eval (output <$> (init >>= OracleComp.iterate fuel₂ step)) (some b) ≤
      eval (output <$> (init >>= OracleComp.iterate fuel₁ step)) (some b) +
        eval (output <$> (init >>= OracleComp.iterate fuel₁ step)) none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [eval_iter_add, eval_map, PMF.bind_apply, PMF.map_apply, PMF.map_apply,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine tsum_le_tsum fun s => ?_
  cases hs : output s with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add]
    exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  | some b' =>
    rw [iterTail_of_output_eq_some habsorb k hs, PMF.pure_apply]
    by_cases hb : some b = some b'
    · simp only [hb, ↓reduceIte, mul_one, reduceCtorEq, add_zero, le_rfl]
    · simp only [hb, ↓reduceIte, mul_zero, reduceCtorEq, add_zero, le_rfl]

/-- Decision stability: if the timeout probability vanishes at `fuel₀`, the entire output law is
invariant for every `fuel ≥ fuel₀`. -/
theorem eval_iterate_eq_of_none_eq_zero (habsorb : ∀ s b, output s = some b → step s = pure s)
    (init : ProbComp State) {fuel₀ fuel : ℕ}
    (hzero : eval (output <$> (init >>= OracleComp.iterate fuel₀ step)) none = 0)
    (hle : fuel₀ ≤ fuel) :
    eval (output <$> (init >>= OracleComp.iterate fuel step)) =
      eval (output <$> (init >>= OracleComp.iterate fuel₀ step)) := by
  ext r
  cases r with
  | none =>
    rw [hzero]
    exact le_antisymm ((eval_iterate_none_antitone habsorb init hle).trans_eq hzero) bot_le
  | some b =>
    refine le_antisymm ?_ (eval_iterate_some_mono habsorb init hle b)
    simpa only [hzero, add_zero] using eval_iterate_some_le_add_none habsorb init hle b

end Absorbing

end Cslib.ProbComp
