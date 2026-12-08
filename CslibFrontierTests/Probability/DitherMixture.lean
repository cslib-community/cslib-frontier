/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.DitherMixture
import Mathlib.Probability.UniformOn

/-!
# Gaussian traces with a discrete dither: a uniform-dither client

One sample per trace. The dither takes `L = n + 1` equally likely levels `0, s, 2 s, …, n s`,
and the leakage equals the step: the mean is `s` under secret `0` and `0` under secret `1`. So
level `t` under secret `0` has the same mean as level `t + 1` under secret `1`, and the cyclic
coupling `t ↦ t + 1` pays only for its wrap-around pair `n ↦ 0`, of mass `1 / L`. Every test on
`N` traces then has advantage at most `√(2 N / L)` (`uniformDither_abs_measureReal_sub_le`),
whatever the noise variance, while the Gaussian-floor bound is `√(N s² / (4 σ²))`.

Numeric instance (`L = 16`, `s = 1`, `σ² = 1`, `N = 2`): the dither bound is `1/2`, below the
floor's `√(1/2) ≈ 0.707` and the diagonal coupling's `√(1 - exp (-1/2)) ≈ 0.627`.

The last example runs the rational form with `L = 4`: the coupling check and the per-trace sum
are discharged by `decide +kernel`.
-/

set_option linter.privateModule false

namespace Cslib.Probability.DitherMixtureTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The uniform law on `n + 1` levels gives each level probability `1 / (n + 1)`. -/
theorem uniformOn_real_singleton (n : ℕ) (t : Fin (n + 1)) :
    (uniformOn (Set.univ : Set (Fin (n + 1)))).real {t} = 1 / (n + 1) := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp only [Fintype.card_fin, one_div, ENNReal.toReal_inv]
  rw [ENNReal.toReal_natCast, Nat.cast_add_one]

/-- The cyclic coupling of the uniform law with itself: level `t` with level `t + 1`. -/
noncomputable def cyclicCoupling (n : ℕ) (t t' : Fin (n + 1)) : ℝ :=
  if t' = t + 1 then 1 / (n + 1) else 0

theorem cyclicCoupling_row (n : ℕ) (t : Fin (n + 1)) :
    ∑ t', cyclicCoupling n t t' = (uniformOn (Set.univ : Set (Fin (n + 1)))).real {t} := by
  simp [cyclicCoupling, uniformOn_real_singleton]

theorem cyclicCoupling_col (n : ℕ) (t' : Fin (n + 1)) :
    ∑ t, cyclicCoupling n t t' = (uniformOn (Set.univ : Set (Fin (n + 1)))).real {t'} := by
  simp only [cyclicCoupling, uniformOn_real_singleton, eq_comm (a := t'), ← eq_sub_iff_add_eq]
  simp

/-- **The uniform-dither client.** With `n + 1` equally likely dither levels of step `s` and
leakage `s`, every measurable test on `N` traces has advantage at most `√(2 N / (n + 1))`. -/
theorem uniformDither_abs_measureReal_sub_le (n N : ℕ) {s σsq : ℝ} {v : ℝ≥0} (hσ : 0 < σsq)
    (hv : σsq ≤ v) {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin N => gaussianMixture (uniformOn (Set.univ : Set (Fin (n + 1))))
          (fun t _ => s + (t : ℕ) * s) v).real A -
        (Measure.pi fun _ : Fin N => gaussianMixture (uniformOn (Set.univ : Set (Fin (n + 1))))
          (fun t _ => 0 + (t : ℕ) * s) v).real A| ≤
      √(2 * N * (1 / (n + 1))) := by
  refine abs_measureReal_pi_ditherMixture_sub_le_sqrt _
    (fun (t : Fin (n + 1)) _ => ((t : ℕ) : ℝ) * s)
    (m₀ := fun _ _ => s) (m₁ := fun _ _ => 0) (π := fun _ => cyclicCoupling n) hσ hv
    (fun _ => ⟨fun t t' => ?_, cyclicCoupling_row n, cyclicCoupling_col n⟩) (fun j => ?_) hA
  · unfold cyclicCoupling
    split_ifs <;> positivity
  · have hterm (t : Fin (n + 1)) : (1 / (n + 1) : ℝ) * min 1
        ((s + (t : ℕ) * s - (0 + ((t + 1 : Fin (n + 1)) : ℕ) * s)) ^ 2 / (8 * σsq)) ≤
        if t = Fin.last n then (1 / (n + 1) : ℝ) else 0 := by
      split_ifs with ht
      · exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
      · simp only [Fin.val_add_one, ht, ite_false]
        push_cast
        rw [show s + ((t : ℕ) : ℝ) * s - (0 + (((t : ℕ) : ℝ) + 1) * s) = 0 by ring]
        simp
    calc ∑ t, ∑ t', cyclicCoupling n t t' * min 1 ((∑ k : Fin 1,
          (s + ((t : ℕ) : ℝ) * s - (0 + ((t' : ℕ) : ℝ) * s)) ^ 2) / (8 * σsq))
        = ∑ t : Fin (n + 1), (1 / (n + 1) : ℝ) * min 1
            ((s + (t : ℕ) * s - (0 + ((t + 1 : Fin (n + 1)) : ℕ) * s)) ^ 2 / (8 * σsq)) := by
          simp [cyclicCoupling]
      _ ≤ ∑ t : Fin (n + 1), if t = Fin.last n then (1 / (n + 1) : ℝ) else 0 :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = 1 / (n + 1) := by simp

/-- **The numeric instance.** Sixteen levels, step and leakage `1`, noise variance at least `1`,
two traces: every test has advantage at most `1/2`. -/
theorem uniformDither_sixteen {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 2 → Fin 1 → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 1 + (t : ℕ) * 1) v).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 0 + (t : ℕ) * 1) v).real A| ≤ 1 / 2 := by
  refine (uniformDither_abs_measureReal_sub_le 15 2 one_pos hv hA).trans_eq ?_
  rw [show (2 : ℝ) * (2 : ℕ) * (1 / ((15 : ℕ) + 1)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **The floor is weaker here.** For the same traces, the Gaussian-floor bound of
`Probability/ShiftMixture` is `√(1/2)`, and the dither bound `1/2` is strictly below it. -/
example {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 2 → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 1 + (t : ℕ) * 1) v).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 0 + (t : ℕ) * 1) v).real A| ≤ √(1 / 2) ∧
      (1 / 2 : ℝ) < √(1 / 2) := by
  refine ⟨(abs_measureReal_pi_gaussianMixture_sub_le (a := 1) _ one_pos hv
    (fun _ _ => by simp) hA).trans_eq (by norm_num), ?_⟩
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)

/-- **The diagonal coupling.** For the same traces the diagonal coupling gives
`√(1 - exp (-1/2))`, which is at most the floor's `√(1/2)` and above the dither bound `1/2`. -/
example {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 2 → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 1 + (t : ℕ) * 1) v).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn (Set.univ : Set (Fin 16)))
          (fun t _ => 0 + (t : ℕ) * 1) v).real A| ≤ √(1 - Real.exp (-(1 / 2))) ∧
      √(1 - Real.exp (-(1 / 2))) ≤ √(1 / 2) ∧ (1 / 2 : ℝ) < √(1 - Real.exp (-(1 / 2))) := by
  refine ⟨(abs_measureReal_pi_ditherMixture_sub_le_of_diag _
    (fun (t : Fin 16) _ => ((t : ℕ) : ℝ) * 1)
    (m₀ := fun _ _ => 1) (m₁ := fun _ _ => 0) (a := 1) one_pos hv (fun _ => by simp) hA).trans_eq
    (by norm_num), Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]),
    (Real.lt_sqrt (by norm_num)).2 ?_⟩
  -- `exp (-1/2) < 3/4`, since `exp (1/2) ≥ 3/2`
  have hmul : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.add_one_le_exp (1 / 2 : ℝ), Real.exp_pos (-(1 / 2) : ℝ)]

/-- **The rational form**, for four levels and one trace: the coupling check and the per-trace
sum are decided over `ℚ`, giving advantage at most `√(2 · 1/4)`. -/
example {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) {A : Set (Fin 1 → Fin 1 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 1 => gaussianMixture (uniformOn (Set.univ : Set (Fin 4)))
          (fun t _ => (((1 + (t : ℕ) : ℕ) : ℚ) : ℝ)) v).real A -
        (Measure.pi fun _ : Fin 1 => gaussianMixture (uniformOn (Set.univ : Set (Fin 4)))
          (fun t _ => (((t : ℕ) : ℚ) : ℝ)) v).real A| ≤
      √(2 * (1 : ℕ) * ((1 / 4 : ℚ) : ℝ)) :=
  abs_measureReal_pi_gaussianMixture_sub_le_sqrt_of_rat (T := Fin 4) _ (w := fun _ => 1 / 4)
    (fun t => by rw [uniformOn_real_singleton 3]; norm_num)
    (π := fun _ t t' => if t' = t + 1 then 1 / 4 else 0) (by decide +kernel)
    (M₀ := fun _ t _ => ((1 + (t : ℕ) : ℕ) : ℚ)) (M₁ := fun _ t _ => ((t : ℕ) : ℚ))
    (σsq := 1) (by norm_num) (by exact_mod_cast hv) (by decide +kernel) hA

end Cslib.Probability.DitherMixtureTests
