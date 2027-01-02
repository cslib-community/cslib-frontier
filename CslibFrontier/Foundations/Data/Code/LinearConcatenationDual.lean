/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal
import CslibFrontier.Foundations.Data.Code.LinearProjection

/-!
# The dual of a linearly concatenated code

The dual of a concatenated code contains the dual of the inner code in each block, so its minimum
distance is at most the dual distance `d'` of the inner code. Conversely, take a nonzero dual word
with fewer than `D'` nonzero blocks, where `D'` is the dual distance of the outer code. The outer
code projects onto these blocks, so each of them is orthogonal to the whole inner code and has
weight at least `d'`. Hence the minimum distance is at least `min D' d'`.

## Main results

* `Cslib.Code.min_le_minDist_orthogonal_linearConcatCode`: the lower bound `min D' d'`.
* `Cslib.Code.minDist_orthogonal_linearConcatCode_le`: the upper bound `d'`.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 12.3, pp. 383–384][Roth2006]
-/

public section

namespace Cslib.Code

open Cslib.BitString (orthogonal mem_orthogonal)

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [Fintype κ]
  [DecidableEq F]

omit [DecidableEq F] in
private theorem linearConcat_dotProduct (enc : ι → E →ₗ[F] (κ → F)) (x : ι → E)
    (c : ι × κ → F) :
    linearConcat enc x ⬝ᵥ c = ∑ i, enc i (x i) ⬝ᵥ fun j => c (i, j) := by
  rw [dotProduct, Fintype.sum_prod_type]
  rfl

private theorem hammingNorm_eq_sum_blocks (c : ι × κ → F) :
    hammingNorm c = ∑ i, hammingNorm fun j => c (i, j) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]

/-- [Roth2006], Problem 12.3(2), p. 384: the dual distance of a linearly concatenated code is at
least the smaller of the dual distances of the outer code and of the inner codes. The inner
encoders may vary with the position and need not be injective. -/
theorem min_le_minDist_orthogonal_linearConcatCode [DecidableEq E] (enc : ι → E →ₗ[F] (κ → F))
    (C : Submodule E (ι → E)) {d : ℕ∞}
    (hd : ∀ i, d ≤ minDist (orthogonal (LinearMap.range (enc i)) : Set (κ → F))) :
    min (minDist (orthogonal C : Set (ι → E))) d ≤
      minDist (orthogonal (linearConcatCode enc C) : Set (ι × κ → F)) := by
  classical
  rw [le_minDist_iff_hammingNorm]
  intro c hc hc0
  let J : Finset ι := {i | (fun j => c (i, j)) ≠ 0}
  have hweight : hammingNorm c = ∑ i ∈ J, hammingNorm fun j => c (i, j) := by
    rw [hammingNorm_eq_sum_blocks, Finset.sum_filter_of_ne]
    exact fun i _ h => hammingNorm_ne_zero_iff.mp h
  have hJ : (J.card : ℕ∞) ≤ hammingNorm c := by
    rw [hweight, Finset.card_eq_sum_ones]
    refine Nat.cast_le.mpr (Finset.sum_le_sum fun i hi => ?_)
    exact Nat.one_le_iff_ne_zero.mpr (hammingNorm_ne_zero_iff.mpr (Finset.mem_filter.mp hi).2)
  by_cases hD : minDist (orthogonal C : Set (ι → E)) ≤ J.card
  · exact (min_le_left _ _).trans (hD.trans hJ)
  refine (min_le_right _ _).trans ?_
  obtain ⟨i, hi⟩ : J.Nonempty := by
    obtain ⟨⟨i, j⟩, hij⟩ := Function.ne_iff.mp hc0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h => hij (congrFun h j)⟩⟩
  have htop := punctureLinear_eq_top_of_card_lt_minDist_orthogonal C
    (Function.Embedding.subtype (· ∈ J)) (by simpa using lt_of_not_ge hD)
  have hblock : (fun j => c (i, j)) ∈ orthogonal (LinearMap.range (enc i)) := by
    rw [mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    -- An outer codeword with the symbol `x` at `i` and zeros on the rest of the support.
    obtain ⟨z, hz, hzx⟩ := mem_punctureLinear.mp
      (show Pi.single ⟨i, hi⟩ x ∈ punctureLinear C (Function.Embedding.subtype (· ∈ J)) by
        rw [htop]; trivial)
    have h := mem_orthogonal.mp hc (linearConcat enc z) ⟨z, hz, rfl⟩
    rw [linearConcat_dotProduct, Finset.sum_eq_single i] at h
    · have hzi : z i = x := by simpa using congrFun hzx ⟨i, hi⟩
      rwa [hzi] at h
    · intro j _ hji
      by_cases hj : j ∈ J
      · have hzj : z j = 0 := by
          have h' := congrFun hzx ⟨j, hj⟩
          rw [Pi.single_eq_of_ne (fun h => hji (congrArg Subtype.val h))] at h'
          exact h'
        rw [hzj, map_zero, zero_dotProduct]
      · have hcj : (fun k => c (j, k)) = 0 := by
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        rw [hcj, dotProduct_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  refine ((le_minDist_iff_hammingNorm _).mp (hd i) _ hblock (Finset.mem_filter.mp hi).2).trans ?_
  rw [hweight]
  exact Nat.cast_le.mpr (Finset.single_le_sum (f := fun i => hammingNorm fun j => c (i, j))
    (fun _ _ => Nat.zero_le _) hi)

/-- [Roth2006], Problem 12.3(3), p. 384: the dual distance of a linearly concatenated code is at
most the dual distance of any of its inner codes, because a dual word of an inner code, padded
with zeros, is a dual word of the concatenated code. -/
theorem minDist_orthogonal_linearConcatCode_le (enc : ι → E →ₗ[F] (κ → F))
    (C : Submodule E (ι → E)) (i : ι) :
    minDist (orthogonal (linearConcatCode enc C) : Set (ι × κ → F)) ≤
      minDist (orthogonal (LinearMap.range (enc i)) : Set (κ → F)) := by
  classical
  rw [le_minDist_iff_hammingNorm]
  intro b hb hb0
  let c : ι × κ → F := fun x => if x.1 = i then b x.2 else 0
  have hblock (l : ι) : (fun j => c (l, j)) = if l = i then b else 0 := by
    by_cases h : l = i <;> simp [c, h, Pi.zero_def]
  have hc : c ∈ orthogonal (linearConcatCode enc C) := by
    rw [mem_orthogonal]
    rintro _ ⟨z, -, rfl⟩
    rw [linearConcat_dotProduct, Finset.sum_eq_single i]
    · rw [hblock, ite_eq_left rfl]
      exact mem_orthogonal.mp hb _ ⟨z i, rfl⟩
    · intro l _ hl
      rw [hblock, ite_eq_right hl, dotProduct_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hw : hammingNorm c = hammingNorm b := by
    rw [hammingNorm_eq_sum_blocks, Finset.sum_eq_single i]
    · rw [hblock, ite_eq_left rfl]
    · intro l _ hl
      rw [hblock, ite_eq_right hl, hammingNorm_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hc0 : c ≠ 0 := by
    rw [← hammingNorm_ne_zero_iff, hw]
    exact hammingNorm_ne_zero_iff.mpr hb0
  exact hw ▸ (le_minDist_iff_hammingNorm _).mp le_rfl c hc hc0

end Cslib.Code
