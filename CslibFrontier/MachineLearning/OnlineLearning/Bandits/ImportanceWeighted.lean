/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Oblivious
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Importance-weighted single-arm bandit estimator

In adversarial partial-information (`K`-armed) bandits, the learner observes only the scalar
feedback of the arm `I_t` it pulls in round `t`. Dividing that observed scalar by the selection
probability `p_t(I_t)` and zeroing out all unpulled arms gives the *importance-weighted
estimator* `importanceWeightedEst`
([AuerCesaBianchiFreundSchapire2002, §3]; [BubeckCesaBianchi2012, §3.1], locators not re-verified
against primary PDF):

  `ṽ_t(i) = (v_t(I_t) / p_t(I_t)) * 1_{i = I_t}`.

This module provides the pathwise and tower-property expectation identities shared by both
loss-based `EXP3` (`EXP3`) and reward-based `Exp3` (`EXP3Gamma`), together with the AM-GM
balancing identity `mul_add_div_eq_two_mul_sqrt` used to tune optimal learning and exploration
rates.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.importanceWeightedEst`: single-arm importance
  estimator `(step.value / p step.arm) * 1_{i = step.arm}`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.sum_importanceWeightedEst`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.sum_mul_importanceWeightedEst`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.sum_mul_sq_importanceWeightedEst`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.sum_expected_sq_importanceWeightedEst`:
  conditional unbiasedness, pathwise inner-product / second-moment identities, and expected
  weighted second moment of `importanceWeightedEst`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.expected_sum_importanceWeightedEst_eq`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.expected_sum_sq_div_probFn_eq`:
  tower-property trajectory expectation identities for cumulative importance-weighted estimates and
  variance proxies.
* `Cslib.MachineLearning.OnlineLearning.Bandits.mul_add_div_eq_two_mul_sqrt`:
  optimal rate balancing identity `√(b / a) * a + b / √(b / a) = 2 * √(a * b)`.

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset Real
open scoped BigOperators

section Estimator

variable {ι : Type*} [DecidableEq ι]

/-- Importance-weighted single-arm estimator `(step.value / p step.arm) * 1_{i = step.arm}`
([AuerCesaBianchiFreundSchapire2002, §3]; [BubeckCesaBianchi2012, §3.1], locators not re-verified
against primary PDF). -/
noncomputable def importanceWeightedEst (p : ι → ℝ) (step : BanditStep ι) (i : ι) : ℝ :=
  if i = step.arm then step.value / p step.arm else 0

@[simp]
theorem importanceWeightedEst_apply (p : ι → ℝ) (step : BanditStep ι) (i : ι) :
    importanceWeightedEst p step i = if i = step.arm then step.value / p step.arm else 0 := by
  rw [importanceWeightedEst]

theorem importanceWeightedEst_nonneg {p : ι → ℝ} {step : BanditStep ι}
    (hp : 0 ≤ p step.arm) (hv : 0 ≤ step.value) (i : ι) :
    0 ≤ importanceWeightedEst p step i := by
  rw [importanceWeightedEst_apply]
  split_ifs
  · exact div_nonneg hv hp
  · exact le_rfl

/-- **Unbiasedness of importance weighting**: drawing `a` with mass `p a` makes
`importanceWeightedEst p ⟨a, f a⟩ i` an unbiased estimator of `f i` whenever `p i ≠ 0`. -/
theorem sum_importanceWeightedEst [Fintype ι] {p : ι → ℝ} (f : ι → ℝ) {i : ι} (hp : p i ≠ 0) :
    ∑ a : ι, p a * importanceWeightedEst p ⟨a, f a⟩ i = f i := by
  rw [sum_eq_single i]
  · simp [importanceWeightedEst_apply, mul_div_cancel₀ _ hp]
  · intro a _ ha
    simp [importanceWeightedEst_apply, ha.symm]
  · simp

/-- Pathwise inner product `∑_i p(i) * ṽ(i)` recovers the realized scalar `step.value`. -/
theorem sum_mul_importanceWeightedEst [Fintype ι] {p : ι → ℝ} {step : BanditStep ι}
    (hp : p step.arm ≠ 0) :
    ∑ i : ι, p i * importanceWeightedEst p step i = step.value := by
  rw [sum_eq_single step.arm]
  · simp [importanceWeightedEst_apply, mul_div_cancel₀ _ hp]
  · intro i _ hi
    simp [importanceWeightedEst_apply, hi]
  · simp

/-- Pathwise weighted second moment `∑_i p(i) * ṽ(i)² = step.value² / p(step.arm)`. -/
theorem sum_mul_sq_importanceWeightedEst [Fintype ι] {p : ι → ℝ} {step : BanditStep ι}
    (hp : p step.arm ≠ 0) :
    ∑ i : ι, p i * importanceWeightedEst p step i ^ 2 = step.value ^ 2 / p step.arm := by
  rw [sum_eq_single step.arm]
  · simp only [importanceWeightedEst_apply, ↓reduceIte]
    field_simp
  · intro i _ hi
    simp [importanceWeightedEst_apply, hi]
  · simp

/-- Expected weighted second moment under `a ∼ p` equals `∑_a f(a)²`. -/
theorem sum_expected_sq_importanceWeightedEst [Fintype ι] {p : ι → ℝ} (f : ι → ℝ)
    (hp : ∀ a, p a ≠ 0) :
    ∑ a : ι, p a * (∑ i : ι, p i * importanceWeightedEst p ⟨a, f a⟩ i ^ 2) =
      ∑ a : ι, f a ^ 2 := by
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul_sq_importanceWeightedEst (hp a), mul_div_cancel₀ _ (hp a)]

/-- Tower-property unbiasedness over a `T`-round trajectory: for any randomized policy `pol` with
strictly positive arm probabilities `probFn`, the expected sum of importance-weighted estimates for
arm `i` equals `∑ t ∈ range T, env t i`. -/
theorem expected_sum_importanceWeightedEst_eq [Fintype ι] (pol : RandomizedPolicy ι)
    (probFn : List (BanditStep ι) → ι → ℝ)
    (hplay : ∀ hist a, (pol.play hist a).toReal = probFn hist a)
    (hne : ∀ hist a, probFn hist a ≠ 0)
    (env : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    (∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal *
      ∑ t : Fin T, importanceWeightedEst (probFn (prefixHistory env traj t.val t.isLt.le))
        ⟨traj t, env t (traj t)⟩ i) =
      ∑ t ∈ range T, env t i :=
  expected_sum_prefix_eq pol env
    (fun t hist a => importanceWeightedEst (probFn hist) ⟨a, env t a⟩ i)
    (fun t => env t i)
    (fun t hist => by
      simp_rw [hplay]
      exact sum_importanceWeightedEst (env t) (hne hist i))
    T

omit [DecidableEq ι] in
/-- Tower-property second-moment identity `𝔼[∑_t v_t(I_t)² / p_t(I_t)] = ∑_{t < T} ∑_a v_t(a)²`
for any randomized policy `pol` with strictly positive arm probabilities `probFn`. -/
theorem expected_sum_sq_div_probFn_eq [Fintype ι] (pol : RandomizedPolicy ι)
    (probFn : List (BanditStep ι) → ι → ℝ)
    (hplay : ∀ hist a, (pol.play hist a).toReal = probFn hist a)
    (hne : ∀ hist a, probFn hist a ≠ 0)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    (∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal *
      ∑ t : Fin T, env t (traj t) ^ 2 / probFn (prefixHistory env traj t.val t.isLt.le) (traj t)) =
      ∑ t ∈ range T, ∑ a : ι, env t a ^ 2 :=
  expected_sum_prefix_eq pol env
    (fun t hist a => env t a ^ 2 / probFn hist a)
    (fun t => ∑ a : ι, env t a ^ 2)
    (fun t hist => by
      simp_rw [hplay]
      exact sum_congr rfl fun a _ => mul_div_cancel₀ _ (hne hist a))
    T

end Estimator

/-- Optimal learning-rate balancing identity `√(b / a) * a + b / √(b / a) = 2 * √(a * b)` for
positive coefficients `a` and `b`. -/
theorem mul_add_div_eq_two_mul_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(b / a) * a + b / √(b / a) = 2 * √(a * b) := by
  set r := √(b / a) with hrdef
  have hr_pos : 0 < r := sqrt_pos.mpr (div_pos hb ha)
  have hsq : r * r = b / a := mul_self_sqrt (div_nonneg hb.le ha.le)
  have hprod : r * √(a * b) = b := by
    rw [hrdef, ← sqrt_mul (div_nonneg hb.le ha.le)]
    have h1 : b / a * (a * b) = b ^ 2 := by field_simp
    rw [h1, sqrt_sq hb.le]
  apply mul_left_cancel₀ hr_pos.ne'
  calc r * (r * a + b / r)
      = (r * r) * a + b := by field_simp
    _ = b / a * a + b := by rw [hsq]
    _ = 2 * b := by
      rw [div_mul_cancel₀ _ ha.ne']
      ring
    _ = r * (2 * √(a * b)) := by linarith [hprod]

end Cslib.MachineLearning.OnlineLearning.Bandits
