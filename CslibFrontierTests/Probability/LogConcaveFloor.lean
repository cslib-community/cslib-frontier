/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for the log-concave measured noise floor)

import CslibFrontier.Probability.Distinguishing.LogConcaveFloor

/-!
# A measured noise floor for log-concave noise: an instance

Noise uniform on `[0, 1]` (log-concave, largest density value `1`), the same on the test bench and
in the attack. The spread test certifies `sup f ≤ 20` from `200` noise-only pairs: accept when at
least `70` pairs are more than `3/10` apart. With `n = 6` steps of `t = 1/40`, peaked noise
(`f x₀ ≥ 20` somewhere) spreads a pair with probability at most `2 / (3/2)^6 = 128/729`, and the
test passes it with probability at most `(857/729)^200 / 2^70 ≤ e^{-16}` (with `r = 2`). With `10`
attack traces of `2` samples whose signals differ by at most `1/2000` in `ℓ¹` per trace, every event
of the released record has advantage at most `10 · (1/2000) · 20 = 1/10`.

For this noise a pair is more than `3/10` apart with probability `(7/10)^2 = 49/100`, so a healthy
device fails the test (fewer than `70` of `200`) only rarely (about `e^{-7.8}` by Hoeffding; this
completeness figure is computed, not proved here).
-/

open MeasureTheory Set

set_option linter.privateModule false
open scoped ENNReal NNReal

namespace Cslib.Probability.LogConcaveFloorTest

/-- A pair more than `w = 1` apart passes the spread test with `k = 1`. -/
example : ![((2 : ℝ), 0), (0, 0)] ∈ spreadAccept 2 1 1 := by
  rw [mem_spreadAccept]
  exact Finset.card_pos.2 ⟨0, by norm_num⟩

/-- Pairs exactly `w = 1` apart do not count: the test asks for a strict excess. -/
example : ![((1 : ℝ), 0), (0, 1)] ∉ spreadAccept 2 1 1 := by
  rw [mem_spreadAccept, Finset.card_filter]
  norm_num [Fin.sum_univ_succ]

/-- The uniform density on `[0, 1]`. -/
private noncomputable def u01 : ℝ → ℝ≥0 := (Icc (0 : ℝ) 1).indicator 1

/-- The uniform density on `[0, 1]` is log-concave. -/
private theorem isLogConcave_u01 : IsLogConcave u01 := by
  intro x y θ h0 h1
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  rcases h1.eq_or_lt with rfl | h1'
  · simp
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · have h : (1 - θ) * x + θ * y ∈ Icc (0 : ℝ) 1 :=
        convex_Icc (0 : ℝ) 1 hx hy (by linarith) h0 (by ring)
      simp [u01, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem h]
    · simp [u01, indicator_of_notMem hy, NNReal.zero_rpow h0'.ne']
  · simp [u01, indicator_of_notMem hx, NNReal.zero_rpow (by linarith : (1 : ℝ) - θ ≠ 0)]

/-- The uniform density on `[0, 1]` has total mass `1`. -/
private theorem lintegral_u01 : ∫⁻ x, (u01 x : ℝ≥0∞) = 1 := by
  simp only [u01, ENNReal.coe_indicator]
  rw [lintegral_indicator measurableSet_Icc]
  simp

/-- `200` noise-only pairs gate `10` attack traces of `2` samples: advantage at most `1/10`. -/
example {s₀ s₁ : Fin 10 → Fin 2 → ℝ} (hs : ∀ j, ∑ l, |s₀ j l - s₁ j l| ≤ 1 / 2000)
    (B : Set ((Fin 200 → ℝ × ℝ) × (Fin 10 → Fin 2 → ℝ))) :
    |((Measure.pi fun _ : Fin 200 => (volume.withDensity fun x => (u01 x : ℝ≥0∞)).prod
            (volume.withDensity fun x => (u01 x : ℝ≥0∞))).prod
          (Measure.pi fun j => Measure.pi fun l =>
            volume.withDensity fun x => (u01 (x - s₀ j l) : ℝ≥0∞))).real
          (B ∩ spreadAccept 200 70 (3 / 10) ×ˢ univ) -
        ((Measure.pi fun _ : Fin 200 => (volume.withDensity fun x => (u01 x : ℝ≥0∞)).prod
            (volume.withDensity fun x => (u01 x : ℝ≥0∞))).prod
          (Measure.pi fun j => Measure.pi fun l =>
            volume.withDensity fun x => (u01 (x - s₁ j l) : ℝ≥0∞))).real
          (B ∩ spreadAccept 200 70 (3 / 10) ×ˢ univ)| ≤ 1 / 10 := by
  refine (abs_measureReal_spreadAccept_prod_sub_le (n := 6) (M := 20) (t := 1 / 40) (r := 2)
    isLogConcave_u01 lintegral_u01 (fun _ _ => isLogConcave_u01.quasiconcaveOn)
    (fun _ _ => lintegral_u01) (fun _ _ x => le_iSup (fun y => (u01 y : ℝ≥0∞)) x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs B).trans (max_le ?_ ?_)
  · norm_num
  · norm_num

end Cslib.Probability.LogConcaveFloorTest
