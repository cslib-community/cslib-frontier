/-
Copyright (c) 2026 Vincent Liew, Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Jiahao Zhang
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.BooleanAnalysis.CorrelationImmunity
public import Mathlib.Data.ZMod.Basic

/-! # Tests for correlation immunity and the `𝔽₂`-degree

Both `𝔽₂`-degree bounds are attained. `(x₀ ⊕ x₁) ∧ (x₁ ⊕ x₂)`, the case `m = 1` of
[O'Donnell, Example 6.16][ODonnell2014], is first-order correlation immune but true on only a
quarter of the cube, and its `𝔽₂`-degree is `2 = 3 - 1`, Siegenthaler's bound; so it is not
second-order correlation immune. `x₀ ⊕ x₁ ⊕ (x₂ ∧ x₃)` is `1`-resilient and its `𝔽₂`-degree is
`2 = 4 - 1 - 1`, the bound of Proposition 6.24. The conjunction of two bits is true at one point,
so it has full `𝔽₂`-degree by Corollary 6.22. -/

public section

namespace CslibFrontierTests.BooleanAnalysisCorrelationImmunity

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- A Boolean function at Hamming distance `2 ^ (n - 1)` from every dictator is first-order
correlation immune: each singleton Fourier coefficient vanishes. -/
private theorem isCorrelationImmune_one_of_hammingDist {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h : ∀ i, hammingDist f (parityOn {i}) * 2 = 2 ^ n) : IsCorrelationImmune 1 f := by
  intro S hS hS1
  obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hS1 hS.card_pos)
  rw [fourierCoeff_signVal, Fintype.card_fin, sub_eq_zero,
    eq_div_iff (pow_ne_zero _ two_ne_zero), one_mul]
  exact_mod_cast (h i).symm.trans (mul_comm _ _)

/-- A Boolean function true at an odd number of the points whose support lies in `S` has
`𝔽₂`-degree at least `#S`: the coefficient of the monomial of `S` does not vanish. -/
private theorem card_le_totalDegree_of_not_even {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (h : ¬ Even #{x | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true}) :
    #S ≤ totalDegree (fun x => bitVal (ZMod 2) (f x)) := by
  by_contra hlt
  refine h ?_
  convert (subsetMobius_bitVal_eq_zero_iff (R := ZMod 2) f S).1
    (mem_lowDegree_iff_subsetMobius_eq_zero.1
      (mem_lowDegree_totalDegree fun x => bitVal (ZMod 2) (f x)) S (not_le.1 hlt))

/-- `(x₀ ⊕ x₁) ∧ (x₁ ⊕ x₂)`, the case `m = 1` of [O'Donnell, Example 6.16][ODonnell2014]. -/
def immune (x : Fin 3 → Bool) : Bool :=
  (x 0 ^^ x 1) && (x 1 ^^ x 2)

/-- `immune` is first-order correlation immune: it is at Hamming distance `4` from each
dictator. -/
theorem isCorrelationImmune_immune : IsCorrelationImmune 1 immune :=
  isCorrelationImmune_one_of_hammingDist (by decide)

/-- `immune` is true at two of the eight points, so it is not resilient. -/
theorem card_immune : #{x | immune x = true} = 2 := by
  decide

/-- The `𝔽₂`-degree of `immune` is `2 = 3 - 1`: Siegenthaler's bound is attained. -/
theorem totalDegree_immune : totalDegree (fun x => bitVal (ZMod 2) (immune x)) = 2 :=
  le_antisymm (by simpa using isCorrelationImmune_immune.totalDegree_le_card_sub (R := ZMod 2))
    (card_le_totalDegree_of_not_even immune {0, 1} (by decide))

/-- So `immune` is not second-order correlation immune. -/
theorem not_isCorrelationImmune_two_immune : ¬ IsCorrelationImmune 2 immune := fun h => by
  have := h.totalDegree_le_card_sub (R := ZMod 2)
  rw [totalDegree_immune] at this
  simp at this

/-- `x₀ ⊕ x₁ ⊕ (x₂ ∧ x₃)`, a parity of two coordinates times a function of the others, which is
`1`-resilient by [O'Donnell, Example 6.16][ODonnell2014]. -/
def resilient (x : Fin 4 → Bool) : Bool :=
  x 0 ^^ x 1 ^^ (x 2 && x 3)

/-- `resilient` is first-order correlation immune. -/
theorem isCorrelationImmune_resilient : IsCorrelationImmune 1 resilient :=
  isCorrelationImmune_one_of_hammingDist (by decide)

/-- `resilient` is unbiased. -/
theorem expect_signVal_resilient : 𝔼 x, signVal (resilient x) = 0 := by
  have h := fourierCoeff_signVal resilient ∅
  rw [fourierCoeff_empty, show hammingDist resilient (parityOn ∅) = 8 by decide] at h
  rw [h]
  norm_num

/-- The `𝔽₂`-degree of `resilient` is `2 = 4 - 1 - 1`: the bound of Proposition 6.24 is
attained. -/
theorem totalDegree_resilient : totalDegree (fun x => bitVal (ZMod 2) (resilient x)) = 2 := by
  have hle := isCorrelationImmune_resilient.totalDegree_le_card_sub_sub_one (R := ZMod 2)
    expect_signVal_resilient (by simp)
  exact le_antisymm (by simpa using hle)
    (card_le_totalDegree_of_not_even resilient {2, 3} (by decide))

/-- The conjunction of two bits is true at one point, so its `𝔽₂`-degree is `2`
[O'Donnell, Corollary 6.22 and Example 6.19][ODonnell2014]. -/
theorem totalDegree_and :
    totalDegree (fun x : Fin 2 → Bool => bitVal (ZMod 2) (x 0 && x 1)) = 2 := by
  simpa using
    (totalDegree_bitVal_eq_card_iff (R := ZMod 2) fun x : Fin 2 → Bool => x 0 && x 1).2 (by decide)

end CslibFrontierTests.BooleanAnalysisCorrelationImmunity

end
