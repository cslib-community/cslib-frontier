/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
public import CslibFrontier.Computability.Communication.Lifting.TagStep
import CslibFrontier.Computability.Communication.Lifting.TagFourth
import CslibFrontier.Computability.Communication.Lifting.TagProduct
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

/-!
# A one-sided hitting lemma for tagged bits

A row has two groups of four bits at each coordinate. A probe picks a group,
an offset and a proposed bit. This original lemma finds a row and a probe vector
in the supports of two bounded functions such that every proposed bit is correct.
Only the function on rows must have small smoothed influences.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def fillRow (u : ι → Reveal) (x : RowBit ι → Bool) (p : RowBit ι) : Bool :=
  if p.2 = (u p.1.1 p.1.2).1 then (u p.1.1 p.1.2).2 else x p

-- Swapping each revealed bit with the row bit at its offset preserves the uniform law.
private theorem expect_tagMean (f : (RowBit ι → Bool) → ℝ) :
    (𝔼 u, tagMean f u) = 𝔼 x, f x := by
  let swap : (ι → Reveal) × (RowBit ι → Bool) → (ι → Reveal) × (RowBit ι → Bool) :=
    fun ⟨u, x⟩ => (fun i b => ((u i b).1, x ((i, b), (u i b).1)), fillRow u x)
  have hinv : Function.Involutive swap := by
    rintro ⟨u, x⟩
    apply Prod.ext
    · funext i b
      simp [swap, fillRow]
    · funext p
      rcases p with ⟨⟨i, b⟩, j⟩
      by_cases hj : j = (u i b).1 <;> simp [swap, fillRow, hj]
  have h := Fintype.expect_equiv (hinv.toPerm swap)
    (fun p => f (fillRow p.1 p.2)) (fun p => f p.2) fun _ => rfl
  simp only [Fintype.expect_prod_type, Fintype.expect_const] at h
  exact h

private def outsideBlock (i : ι) : Finset (RowBit ι) := {p | p.1.1 ≠ i}

-- Resampling a reveal amounts to resampling its entire row block before revealing.
private theorem expect_tagMean_update (f : (RowBit ι → Bool) → ℝ) (u : ι → Reveal) (i : ι) :
    (𝔼 r, tagMean f (Function.update u i r)) =
      tagMean (fun x => 𝔼 z, f ((outsideBlock i).piecewise x z)) u := by
  let J := outsideBlock i
  have h (v : ι → Reveal) :
      tagMean f (Function.update u i (v i)) =
        𝔼 x, 𝔼 z, f (J.piecewise (fillRow u x) (fillRow v z)) := by
    let F (x) := f (fillRow (Function.update u i (v i)) x)
    have he : (𝔼 x, 𝔼 z, F (J.piecewise x z)) = 𝔼 x, F x := by
      simpa using fourierCoeff_expect_piecewise F J ∅
    change (𝔼 x, F x) = _
    rw [← he]
    refine expect_congr rfl fun x _ => expect_congr rfl fun z _ => ?_
    apply congrArg f
    funext p
    by_cases hp : p.1.1 = i <;> simp [fillRow, piecewise, J, outsideBlock, hp]
  rw [← expect_pi_eval i (fun r => tagMean f (Function.update u i r))]
  simp only [h]
  rw [expect_comm]
  exact expect_congr rfl fun x _ => expect_tagMean (fun z => f (J.piecewise (fillRow u x) z))

private theorem tagMean_update_fourth (f : (RowBit ι → Bool) → ℝ) (i : ι) :
    (𝔼 u, (tagMean f u - 𝔼 r, tagMean f (Function.update u i r)) ^ 4) ≤ tagInf f i ^ 2 := by
  let F (x) := f x - 𝔼 z, f ((outsideBlock i).piecewise x z)
  have h (u : ι → Reveal) :
      tagMean f u - (𝔼 r, tagMean f (Function.update u i r)) = tagMean F u := by
    rw [expect_tagMean_update]
    simp only [tagMean, F, expect_sub_distrib]
  simp only [h]
  refine (tagMean_fourth F).trans_eq ?_
  rw [tagInf, sum_filter]
  unfold RowBit.coord
  apply congrArg (fun r : ℝ => r ^ 2)
  refine sum_congr rfl fun S _ => ?_
  have hs : S ⊆ outsideBlock i ↔ i ∉ S.image (fun p => p.1.1) := by
    simp only [Finset.subset_iff, outsideBlock, mem_filter, mem_univ, true_and, mem_image,
      not_exists, not_and, ne_eq]
  unfold F
  rw [fourierCoeff_sub, fourierCoeff_expect_piecewise]
  by_cases hi : i ∈ S.image (fun p => p.1.1) <;> simp [hs, hi]

/-- **One-sided hitting lemma.** If the squared smoothed influences of the row function
sum to less than the fourth power of the product of the densities divided by `2^256`,
then the supports contain a row and a probe vector agreeing in every coordinate. -/
theorem tag_hit (f : (RowBit ι → Bool) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (h : (2 : ℝ) ^ 256 * ∑ i, tagInf f i ^ 2 < (𝔼 x, f x) ^ 4 * (𝔼 y, g y) ^ 4) :
    ∃ x y, 0 < f x ∧ 0 < g y ∧ ∀ i,
      let (side, d, bit) := y i
      x ((i, side), d) = bit := by
  have hu (u) : tagMean f u ∈ Set.Icc 0 1 := by
    unfold tagMean
    exact ⟨expect_nonneg fun _ _ => (hf _).1, expect_le univ_nonempty fun _ _ => (hf _).2⟩
  have hp := tag_product (tagMean f) g hu hg
  rw [expect_tagMean] at hp
  have herr := sum_le_sum (s := (univ : Finset ι)) fun i _ => tagMean_update_fourth f i
  have hpos := pos_of_lt_add_left
    ((mul_le_mul_of_nonneg_left herr (show 0 ≤ (2 : ℝ) ^ 256 by positivity)).trans_lt
      (h.trans_le hp))
  obtain ⟨u, _, hpos⟩ := exists_lt_of_lt_expect univ_nonempty hpos
  obtain ⟨b, _, hpos⟩ := exists_lt_of_lt_expect univ_nonempty hpos
  have hx := pos_of_mul_pos_left hpos (hg _).1
  unfold tagMean at hx
  obtain ⟨x, _, hx⟩ := exists_lt_of_lt_expect univ_nonempty hx
  refine ⟨fillRow u x, fun i => (b i, u i (b i)), hx, pos_of_mul_pos_right hpos (hu u).1, ?_⟩
  exact fun i => by simp [fillRow]

end Cslib.Communication.Lifting
