/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing blocks of large smoothed influence

A row supplies eight independent bits at every coordinate. Revealing a block increases
the mean Fourier energy of each restricted function when the energy discounts high
degrees geometrically.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

/-- A row bit is indexed by the logical coordinate, a group and an offset within the group. -/
abbrev RowBit (ι : Type*) := (ι × Bool) × Fin 4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logical coordinate to which a row bit belongs. -/
@[expose] def RowBit.coord {ι : Type*} (p : RowBit ι) : ι :=
  let ((i, _), _) := p
  i

/-- The degree-discounted Fourier weight on terms meeting the given block. -/
@[expose] noncomputable def tagInf (f : (RowBit ι → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ S : Finset (RowBit ι) with i ∈ S.image RowBit.coord,
    (3 / 4 : ℝ) ^ S.card * fourierCoeff f S ^ 2

/-- The smoothed influence of a block is nonnegative. -/
theorem tagInf_nonneg (f : (RowBit ι → Bool) → ℝ) (i : ι) : 0 ≤ tagInf f i :=
  sum_nonneg fun _ _ => by positivity

/-- A function which ignores a block has zero smoothed influence on it. -/
theorem tagInf_of_indep (f : (RowBit ι → Bool) → ℝ) (i : ι)
    (h : ∀ x y, (∀ p : RowBit ι, RowBit.coord p ≠ i → x p = y p) → f x = f y) : tagInf f i = 0 := by
  let J : Finset (RowBit ι) := univ.filter fun p => RowBit.coord p ≠ i
  have heq : (fun x => 𝔼 a, f (J.piecewise x a)) = f := by
    funext x
    have hx (a : RowBit ι → Bool) : f (J.piecewise x a) = f x := by
      apply h
      intro p hp
      simp [piecewise, J, hp]
    simp only [hx, expect_const univ_nonempty]
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨p, hp, hpi⟩ := mem_image.mp (mem_filter.mp hS).2
  have hn : ¬ S ⊆ J := fun hsub => (mem_filter.mp (hsub hp)).2 hpi
  have hz := fourierCoeff_expect_piecewise f J S
  rw [heq, ite_eq_right hn] at hz
  simp [hz]

private theorem mass_le_one (f : (RowBit ι → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (∑ S, fourierCoeff f S ^ 2) ≤ 1 := by
  rw [← expect_sq_eq_sum_fourierCoeff_sq]
  refine expect_le univ_nonempty fun x _ => ?_
  exact pow_le_one₀ (hf x).1 (hf x).2

private theorem discount_le_one (n : ℕ) : (3 / 4 : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- The smoothed influence of a block is at most one on unit-interval-valued functions. -/
theorem tagInf_le_one (f : (RowBit ι → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (i : ι) :
    tagInf f i ≤ 1 := by
  refine le_trans ?_ (mass_le_one f hf)
  unfold tagInf
  rw [sum_filter]
  refine sum_le_sum fun S _ => ?_
  split
  · exact mul_le_of_le_one_left (sq_nonneg _) (discount_le_one _)
  · exact sq_nonneg _

private theorem degree_discount_le (n : ℕ) : (n : ℝ) * (3 / 4 : ℝ) ^ n ≤ 16 := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [Nat.cast_succ, pow_succ]
    linarith [discount_le_one n]

/-- Summing over the blocks costs only a constant, independently of the row length. -/
theorem sum_tagInf_le (f : (RowBit ι → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (∑ i, tagInf f i) ≤ 16 := by
  calc
    (∑ i, tagInf f i) ≤ 16 * ∑ S, fourierCoeff f S ^ 2 := by
      simp only [tagInf, sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun S _ => ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (degree_discount_le S.card)) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)
    _ ≤ 16 := mul_le_of_le_one_right (by norm_num) (mass_le_one f hf)

/-- Averaging a finite family cannot increase the mean smoothed influence. -/
theorem tagInf_expect_le {α : Type*} [Fintype α] (f : α → (RowBit ι → Bool) → ℝ) (i : ι) :
    tagInf (fun x => 𝔼 a, f a x) i ≤ 𝔼 a, tagInf (f a) i := by
  unfold tagInf
  rw [expect_sum_comm]
  refine sum_le_sum fun S _ => ?_
  have h : fourierCoeff (fun x => 𝔼 a, f a x) S = 𝔼 a, fourierCoeff (f a) S := by
    simp only [fourierCoeff, expect_mul]
    exact expect_comm _ _ _
  rw [h, ← mul_expect]
  exact mul_le_mul_of_nonneg_left (sq_expect_le_expect_sq _ _) (by positivity)

/-! ### Choosing blocks by maximizing a penalized energy -/

/-- Averaging the square of each restricted coefficient collects exactly the mass
of the original sets whose part in the free coordinates is that coefficient's index. -/
private theorem expect_tagInf_piecewise (f : (RowBit ι → Bool) → ℝ)
    (J : Finset (RowBit ι)) (i : ι) :
    (𝔼 a, tagInf (fun x => f (J.piecewise x a)) i) =
      ∑ S, if i ∈ (S ∩ J).image RowBit.coord then
        (3 / 4 : ℝ) ^ (S ∩ J).card * fourierCoeff f S ^ 2 else 0 := by
  unfold tagInf
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_fourierCoeff_piecewise_sq, mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_eq]
  simp

private def freeBits (I : Finset ι) : Finset (RowBit ι) :=
  univ.filter fun p => RowBit.coord p ∉ I

private noncomputable def tagEnergy (f : (RowBit ι → Bool) → ℝ) (I : Finset ι) : ℝ :=
  ∑ S, (3 / 4 : ℝ) ^ (S ∩ freeBits I).card * fourierCoeff f S ^ 2

private theorem tagEnergy_nonneg (f : (RowBit ι → Bool) → ℝ) (I : Finset ι) :
    0 ≤ tagEnergy f I :=
  sum_nonneg fun _ _ => by positivity

private theorem tagEnergy_le_one (f : (RowBit ι → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (I : Finset ι) : tagEnergy f I ≤ 1 := by
  refine le_trans ?_ (mass_le_one f hf)
  exact sum_le_sum fun S _ => mul_le_of_le_one_left (sq_nonneg _) (discount_le_one _)

/-- Each set meeting block `i` loses at least one free bit upon revealing that block.
Thus its weight increases by at least a third of its original weight. -/
private theorem tagEnergy_gain (f : (RowBit ι → Bool) → ℝ) (I : Finset ι) (i : ι) :
    (𝔼 a, tagInf (fun x => f ((freeBits I).piecewise x a)) i) ≤
      3 * (tagEnergy f (insert i I) - tagEnergy f I) := by
  rw [expect_tagInf_piecewise, tagEnergy, tagEnergy, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hsub : S ∩ freeBits (insert i I) ⊆ S ∩ freeBits I := by
    intro p hp
    simp only [mem_inter, freeBits, mem_filter, mem_insert, not_or] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
  split
  next h =>
    obtain ⟨p, hp, hpi⟩ := mem_image.mp h
    have hlt : S ∩ freeBits (insert i I) ⊂ S ∩ freeBits I := by
      exact (ssubset_iff_of_subset hsub).mpr ⟨p, hp, by simp [freeBits, hpi]⟩
    have hpow := pow_le_pow_of_le_one (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
      (Nat.succ_le_of_lt (card_lt_card hlt))
    rw [pow_succ] at hpow
    linarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg (fourierCoeff f S))]
  next =>
    refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card hsub)) (sq_nonneg _)

/-- A single small set of blocks suffices for a whole family. After assigning those
blocks uniformly, every remaining block has expected smoothed influence at most `ξ`
on each member of the family. -/
theorem exists_small_tagInf (F : Finset ((RowBit ι → Bool) → ℝ))
    (hf : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc 0 1) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ I : Finset ι, (I.card : ℝ) * ξ ≤ 4 * (F.card : ℝ) ∧
      ∀ f ∈ F, ∀ i ∉ I,
        (𝔼 a : RowBit ι → Bool,
          tagInf (fun x => f (fun p => if RowBit.coord p ∈ I then a p else x p)) i) ≤ ξ := by
  let E (I : Finset ι) := ∑ f ∈ F, tagEnergy f I
  obtain ⟨I, _, hmax⟩ := exists_max_image univ
    (fun I : Finset ι => 4 * E I - I.card * ξ) univ_nonempty
  refine ⟨I, ?_, ?_⟩
  · -- The empty set is an admissible competitor.
    have h₀ : 0 ≤ E ∅ := sum_nonneg fun f _ => tagEnergy_nonneg f _
    have h₁ : E I ≤ (F.card : ℝ) := by
      simpa using sum_le_card_nsmul F (fun f => tagEnergy f I) (1 : ℝ)
        (fun f h => tagEnergy_le_one f (hf f h) I)
    have h := hmax ∅ (mem_univ _)
    simp only [card_empty, Nat.cast_zero, zero_mul, sub_zero] at h
    linarith
  · intro f hF i hi
    -- Revealing another block must have total energy gain at most its penalty.
    have h := hmax (insert i I) (mem_univ _)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at h
    have hgain : 3 * (E (insert i I) - E I) ≤ ξ := by linarith
    have hbound : (𝔼 a, tagInf (fun x => f ((freeBits I).piecewise x a)) i) ≤ ξ := by
      refine le_trans ?_ hgain
      unfold E
      rw [← sum_sub_distrib, mul_sum]
      refine le_trans (tagEnergy_gain f I i) (single_le_sum
        (f := fun g => 3 * (tagEnergy g (insert i I) - tagEnergy g I)) (fun g _ => ?_) hF)
      exact le_trans (expect_nonneg fun _ _ => tagInf_nonneg _ _) (tagEnergy_gain g I i)
    have heq (x a : RowBit ι → Bool) :
        (freeBits I).piecewise x a = (fun p => if RowBit.coord p ∈ I then a p else x p) := by
      funext p
      simp [piecewise, freeBits]
    simpa only [heq] using hbound

end Cslib.Communication.Lifting
