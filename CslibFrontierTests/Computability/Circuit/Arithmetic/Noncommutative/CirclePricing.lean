/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Circle Placement, Auxiliary-Hub Geometry, and Euclidean Pricing

Concrete non-vacuity checks for `CirclePricing`:
* Explicit coordinates, unit norms, antipodal distance `2`, step distance `√2`, and zero sum for
  the `d = 4` circle sites `(1, 0), (0, 1), (-1, 0), (0, -1)`.
* Concrete balanced interval `[1, 3)` in `BalancedInterval 4`: exact centroid norm `√2 ≥ 1`,
  hub distance `2 / 3`, and total star-wire length `≤ 32 / 9`.
* Concrete path-wire diagonal restriction `unit ℚ (Fin 4) 2 ≤ prod path wires` and universal
  circle rate bound `δ ≤ 2π`.
* Client instantiation of `priceBits_noncommWordTensor_doubled` and `delta_circleSite_le_two_pi`
  from `TwoCases.FlatCase`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing

open Cslib.Circuits.Arithmetic Cslib.PartyTensor

/-! ### Concrete `d = 4` circle placement checks -/

/-- The four `d = 4` circle sites are `(1, 0), (0, 1), (-1, 0), (0, -1)`. -/
example :
    circleSite 4 0 0 = 1 ∧ circleSite 4 0 1 = 0 ∧
    circleSite 4 1 0 = 0 ∧ circleSite 4 1 1 = 1 ∧
    circleSite 4 2 0 = -1 ∧ circleSite 4 2 1 = 0 ∧
    circleSite 4 3 0 = 0 ∧ circleSite 4 3 1 = -1 := by
  have h0 : 2 * Real.pi * ((0 : Fin 4).val : ℝ) / (4 : ℕ) = 0 := by norm_num
  have h1 : 2 * Real.pi * ((1 : Fin 4).val : ℝ) / (4 : ℕ) = Real.pi / 2 := by
    change 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi / 2; push_cast; ring
  have h2 : 2 * Real.pi * ((2 : Fin 4).val : ℝ) / (4 : ℕ) = Real.pi := by
    change 2 * Real.pi * (2 : ℕ) / (4 : ℕ) = Real.pi; push_cast; ring
  have h3 : 2 * Real.pi * ((3 : Fin 4).val : ℝ) / (4 : ℕ) = Real.pi / 2 + Real.pi := by
    change 2 * Real.pi * (3 : ℕ) / (4 : ℕ) = Real.pi / 2 + Real.pi; push_cast; ring
  simp only [circleSite_apply_zero, circleSite_apply_one, h0, h1, h2, h3,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi, Real.cos_add_pi, Real.sin_add_pi]
  norm_num

/-- Unit norm, antipodal distance `2`, step chord distance `√2`, and zero sum for `d = 4`. -/
example :
    ‖circleSite 4 1‖ = 1 ∧
    dist (circleSite 4 (firstSlot (m := 2) 0)) (circleSite 4 (secondSlot (m := 2) 0)) = 2 ∧
    dist (circleSite 4 0) (circleSite 4 1) = √2 ∧
    ∑ j : Fin 4, circleSite 4 j = 0 := by
  refine ⟨norm_circleSite 4 1, dist_circleSite_antipodal (k := 2) 0, ?_, sum_circleSite (by decide)⟩
  rw [dist_circleSite_step (d := 4) 0 1 rfl]
  have hden : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
  rw [hden, Real.sin_pi_div_four]
  ring

/-! ### Concrete balanced interval `[1, 3)` at `d = 4` -/

private def interval4 : BalancedInterval 4 :=
  ⟨1, 3, by decide, by decide, by decide⟩

/-- Exact centroid norm `√2`, lower bound `1 ≤ √2`, hub distance `2 / 3`, and star-wire bound
`≤ 32 / 9` for `interval4 = [1, 3)`. -/
example :
    ‖intervalCentroidSum interval4‖ = √2 ∧
    (4 : ℝ) / 4 ≤ ‖intervalCentroidSum interval4‖ ∧
    dist (auxSiteLeft interval4) (auxSiteRight interval4) = 2 / 3 ∧
    ∑ j : Fin 4, dist (circleSite 4 j)
      (if interval4.mem j then auxSiteLeft interval4 else auxSiteRight interval4) ≤ 32 / 9 := by
  refine ⟨?_, quarter_mul_le_norm_intervalCentroidSum (by decide) interval4,
    dist_auxSiteLeft_auxSiteRight (by decide) interval4, ?_⟩
  · rw [norm_intervalCentroidSum (by decide) interval4]
    have hnum : Real.pi * ((interval4.stop - interval4.start : ℕ) : ℝ) / (4 : ℕ) = Real.pi / 2 := by
      change Real.pi * ((3 - 1 : ℕ) : ℝ) / (4 : ℕ) = Real.pi / 2
      norm_num
      ring
    have hden : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
    rw [hnum, hden, Real.sin_pi_div_two, Real.sin_pi_div_four]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : √2 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  · simpa only [Nat.cast_ofNat] using
      (by norm_num : (8 * (4 : ℝ) / 9) = 32 / 9) ▸
        sum_dist_circleSite_aux_le (by decide) interval4

/-! ### Path-wire diagonal restriction and spectral-space client instantiations -/

/-- Concrete path-wire restriction of the 4-party binary diagonal over `ℚ`. -/
example :
    unit ℚ (Fin 4) 2 ≤
      prod fun j : Fin 3 => wire ℚ 2 (pathLeft (d := 4) j) (pathRight (d := 4) j) :=
  unit_le_prod_path_wire ℚ 4 2

/-- Client check: `FlatCase K` supplies a `SpectralSpace K (EuclideanSpace ℝ (Fin 2))` via
`SpectralSpace.nonempty_iff_isPrice`, giving exact price `4 · log₂ 3` for `doubled K (Fin 3) 2`
and universal circle rate `≤ 2π`. -/
example {K : Type} [Field K]
    (hK : Cslib.Circuits.Arithmetic.Separation.TwoCases.FlatCase K) :
    ∃ S : SpectralSpace K (EuclideanSpace ℝ (Fin 2)),
      S.delta (Finset.univ.image (circleSite 4)) ≤ 2 * Real.pi ∧
      S.toPricedSpace.priceBits (circleSite 4)
        (noncommWordTensor K (doubled K (Fin 3) 2) 4) = ↑((4 : ℝ) * Real.logb 2 3) := by
  have hisPrice : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :=
    isPrice_of_finset fun A => hK 2 A Subtype.val
  obtain ⟨S⟩ := (SpectralSpace.nonempty_iff_isPrice (K := K)
    (X := EuclideanSpace ℝ (Fin 2))).mpr hisPrice
  refine ⟨S, delta_circleSite_le_two_pi S (by decide), ?_⟩
  have h := priceBits_noncommWordTensor_doubled S 2 (n := 3) (by decide)
  norm_num at h ⊢
  exact h

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing
