/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.FourierSpectralPlane
import CslibFrontier.Computability.Circuit.Linear.FourierUpper

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity Tests for Batched Fourier Complexity Bounds

Client-level concrete witnesses exercising `AffineComplexity`, `FourierBlock`, `FourierUpper`, and
`FourierSpectralPlane` over `ℚ`, `ZMod 5`, and `ZMod 7`:
* exact `linearComplexity (dftMatrix 2 (-1 : ℚ)) = 2` and `AcyclicStateSpace` extraction,
* `3 ≤ linearComplexity (dftMatrix 3 (2 : ZMod 7)) ≤ 6` and inverse-DFT symmetry,
* `6 ≤ linearComplexity (batchMatrix B)` on a mixed forward/inverse batch over `ZMod 7`,
* `4 ≤ linearComplexity (dftMatrix 4 (2 : ZMod 5)) ≤ 8` via radix-2 Cooley–Tukey.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.FourierBounds

open Cslib.Circuits

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem isPrimitiveRoot_neg_one_rat : IsPrimitiveRoot (-1 : ℚ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl => ?_⟩
  by_contra h
  have hodd : l % 2 = 1 := by omega
  have hpow : (-1 : ℚ) ^ l = -1 := by
    rw [← Nat.div_add_mod l 2, pow_add, pow_mul, hodd]
    norm_num
  rw [hpow] at hl
  norm_num at hl

private theorem isPrimitiveRoot_two_zmod7 : IsPrimitiveRoot (2 : ZMod 7) 3 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (2 : ZMod 7) ^ (l % 3) = 1 := by
    have hdiv := Nat.div_add_mod l 3
    have h1 : (2 : ZMod 7) ^ (3 * (l / 3) + l % 3) = 1 := by rwa [hdiv]
    have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [pow_add, pow_mul, h23, one_pow, one_mul] at h1
    exact h1
  have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
  have hz : l % 3 = 0 := by
    interval_cases l % 3
    · rfl
    · exact absurd hmod (by decide)
    · exact absurd hmod (by decide)
  exact Nat.dvd_of_mod_eq_zero hz

private theorem isPrimitiveRoot_two_zmod5 : IsPrimitiveRoot (2 : ZMod 5) 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (2 : ZMod 5) ^ (l % 4) = 1 := by
    have hdiv := Nat.div_add_mod l 4
    have h1 : (2 : ZMod 5) ^ (4 * (l / 4) + l % 4) = 1 := by rwa [hdiv]
    have h24 : (2 : ZMod 5) ^ 4 = 1 := by decide
    rw [pow_add, pow_mul, h24, one_pow, one_mul] at h1
    exact h1
  have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
  have hz : l % 4 = 0 := by
    interval_cases l % 4
    · rfl
    · exact absurd hmod (by decide)
    · exact absurd hmod (by decide)
    · exact absurd hmod (by decide)
  exact Nat.dvd_of_mod_eq_zero hz

/-- Exact order-2 DFT complexity over `ℚ` (`linearComplexity = 2`) with acyclic state-space
realization witness. -/
example :
    linearComplexity (dftMatrix 2 (-1 : ℚ)) = 2 ∧
      ∃ r ≤ 2, Nonempty (AcyclicStateSpace (dftMatrix 2 (-1 : ℚ)) r) := by
  have hζ := isPrimitiveRoot_neg_one_rat
  have hup : linearComplexity (dftMatrix 2 (-1 : ℚ)) ≤ 2 := by
    simpa using linearComplexity_dftMatrix_two_pow_le (K := ℚ) 1 (ω := -1) (by norm_num)
  let B : Fin 1 → FourierBlock ℚ 2 := fun _ =>
    { G := ZMod 2
      admissible := admissible_zmod hζ
      points := (ZMod.finEquiv 2).toEquiv
      frequencies := cyclicCharacterEquiv hζ
      inverse := false }
  have hmat : (B 0).matrix = dftMatrix 2 (-1 : ℚ) := reindex_fourierMatrix_zmod hζ
  have hlow : 2 ≤ linearComplexity (dftMatrix 2 (-1 : ℚ)) := by
    have h := batchFourier_card_le B (by decide)
    have hsum := linearComplexity_blockDiagonal_sum_le (fun j : Fin 1 => (B j).matrix)
    change 1 * 2 ≤ linearComplexity (Matrix.blockDiagonal fun j : Fin 1 => (B j).matrix) at h
    rw [Fin.sum_univ_one, hmat] at hsum
    omega
  have heq : linearComplexity (dftMatrix 2 (-1 : ℚ)) = 2 := le_antisymm hup hlow
  exact ⟨heq, exists_acyclicStateSpace_of_linearComplexity _ heq.le⟩

/-- Concrete order-3 DFT over `ZMod 7`: bounds `3 ≤ linearComplexity ≤ 6`, inverse equality, and
mixed forward/inverse batch lower bound `6 ≤ linearComplexity (batchMatrix B)`. -/
example :
    3 ≤ linearComplexity (dftMatrix 3 (2 : ZMod 7)) ∧
      linearComplexity (dftMatrix 3 (2 : ZMod 7)) ≤ 6 ∧
      linearComplexity (inverseDftMatrix isPrimitiveRoot_two_zmod7) =
        linearComplexity (dftMatrix 3 (2 : ZMod 7)) ∧
      let B : Fin 2 → FourierBlock (ZMod 7) 3 := fun j =>
        { G := ZMod 3
          admissible := admissible_zmod isPrimitiveRoot_two_zmod7
          points := (ZMod.finEquiv 3).toEquiv
          frequencies := cyclicCharacterEquiv isPrimitiveRoot_two_zmod7
          inverse := j.val == 1 }
      6 ≤ linearComplexity (batchMatrix B) := by
  have hζ := isPrimitiveRoot_two_zmod7
  have h23 : (2 : ZMod 7) ^ (3 ^ 1) = 1 := by decide
  have hup : linearComplexity (dftMatrix 3 (2 : ZMod 7)) ≤ 6 := by
    simpa using linearComplexity_dftMatrix_three_pow_le (K := ZMod 7) 1 (ω := 2) h23
  let B₁ : Fin 1 → FourierBlock (ZMod 7) 3 := fun _ =>
    { G := ZMod 3
      admissible := admissible_zmod hζ
      points := (ZMod.finEquiv 3).toEquiv
      frequencies := cyclicCharacterEquiv hζ
      inverse := false }
  have hlow : 3 ≤ linearComplexity (dftMatrix 3 (2 : ZMod 7)) := by
    have h := batchFourier_card_le B₁ (by decide)
    have hsum := linearComplexity_blockDiagonal_sum_le (fun j : Fin 1 => (B₁ j).matrix)
    have hmat : (B₁ 0).matrix = dftMatrix 3 (2 : ZMod 7) := reindex_fourierMatrix_zmod hζ
    change 1 * 3 ≤ linearComplexity (Matrix.blockDiagonal fun j : Fin 1 => (B₁ j).matrix) at h
    rw [Fin.sum_univ_one, hmat] at hsum
    omega
  refine ⟨hlow, hup, linearComplexity_inverseDftMatrix hζ, ?_⟩
  intro B
  simpa using batchFourier_card_le B (by decide)

/-- Concrete radix-2 order-4 DFT over `ZMod 5`: `4 ≤ linearComplexity ≤ 8`. -/
example :
    4 ≤ linearComplexity (dftMatrix 4 (2 : ZMod 5)) ∧
      linearComplexity (dftMatrix 4 (2 : ZMod 5)) ≤ 8 := by
  have hζ := isPrimitiveRoot_two_zmod5
  have h24 : (2 : ZMod 5) ^ (2 ^ 2) = 1 := by decide
  have hup : linearComplexity (dftMatrix 4 (2 : ZMod 5)) ≤ 8 := by
    simpa using linearComplexity_dftMatrix_two_pow_le (K := ZMod 5) 2 (ω := 2) h24
  let B : Fin 1 → FourierBlock (ZMod 5) 4 := fun _ =>
    { G := ZMod 4
      admissible := admissible_zmod hζ
      points := (ZMod.finEquiv 4).toEquiv
      frequencies := cyclicCharacterEquiv hζ
      inverse := false }
  have hlow : 4 ≤ linearComplexity (dftMatrix 4 (2 : ZMod 5)) := by
    have h := batchFourier_card_le B (by decide)
    have hsum := linearComplexity_blockDiagonal_sum_le (fun j : Fin 1 => (B j).matrix)
    have hmat : (B 0).matrix = dftMatrix 4 (2 : ZMod 5) := reindex_fourierMatrix_zmod hζ
    change 1 * 4 ≤ linearComplexity (Matrix.blockDiagonal fun j : Fin 1 => (B j).matrix) at h
    rw [Fin.sum_univ_one, hmat] at hsum
    omega
  exact ⟨hlow, hup⟩

/-- Concrete non-vacuity of `appendLabel_le_mul_wire` and `planeSiteCone`. -/
example (x : Plane) :
    planeSiteCone.dil 2 x = (2 : ℝ) • x ∧
      appendLabel (Cslib.PartyTensor.unit ℚ (Fin 3) 2) (2 : Fin 3) 2 (fun u => u 0) ≤
        Cslib.PartyTensor.unit ℚ (Fin 3) 2 * Cslib.PartyTensor.wire ℚ 2 (0 : Fin 3) 2 :=
  ⟨rfl, appendLabel_le_mul_wire (Cslib.PartyTensor.unit ℚ (Fin 3) 2) 0 2 2 id⟩

end CslibFrontierTests.Computability.Circuit.Linear.FourierBounds
