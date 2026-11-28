/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.PiLex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Independent Hash Discrepancy, Lexicographic Midpoint Bound, and `L¹` Total Variation

This module provides discrete probabilistic, combinatorial, and measure-theoretic bounds for
pairwise-independent Boolean hash families, convex integer point sets, and density measures:

* Exact second moment of signed sums under a pairwise-independent Boolean hash family
  (`expect_sq_weighted_sign_sum`), exact weighted discrepancy when a single weight is at least
  `1 / 2` (`weighted_discrepancy_eq_of_ge_half`), uniform discrepancy bound `≤ |S| / 2` for
  `|S| ≥ 2` (`uniform_discrepancy_le_half`), and the sharp three-case weighted discrepancy bound
  `≤ 2 / 3` whenever every probability weight is at most `2 / 3`
  (`weighted_discrepancy_le_two_thirds`).
* A lexicographic midpoint parity bound on finite integer point sets closed under dyadic
  convex combinations: every modulo-2 parity class has cardinality at most `(F.card + 1) / 2`
  (`lex_midpoint_int_bound`).
* The exact `L¹` total variation distance formula between two measures defined by measurable
  integrable nonnegative densities (`tvDist_withDensity_eq`).

## Main definitions

* `CslibFrontier.Probability.PairwiseIndependentHash.boolSign`: signed `±1` encoding of a Boolean.
* `CslibFrontier.Probability.PairwiseIndependentHash.intParity`: coordinatewise modulo-2 parity of
  an integer vector.

## Main results

* `CslibFrontier.Probability.PairwiseIndependentHash.expect_sq_weighted_sign_sum`: exact second
  moment `𝔼_i[(∑ a, w a * (-1)^{H i a})²] = ∑ a, (w a)²`.
* `CslibFrontier.Probability.PairwiseIndependentHash.weighted_discrepancy_eq_of_ge_half`: exact
  weighted discrepancy `= w a₁` whenever `1 / 2 ≤ w a₁`.
* `CslibFrontier.Probability.PairwiseIndependentHash.uniform_discrepancy_le_half`: uniform
  pairwise-independent discrepancy bound `≤ |S| / 2` for `|S| ≥ 2`.
* `CslibFrontier.Probability.PairwiseIndependentHash.weighted_discrepancy_le_two_thirds`: sharp
  weighted discrepancy bound `≤ 2 / 3` when every weight is at most `2 / 3`.
* `CslibFrontier.Probability.PairwiseIndependentHash.lex_midpoint_int_bound`:
  `2 * #{c ∈ F | intParity c = z} ≤ F.card + 1`.
* `CslibFrontier.Probability.PairwiseIndependentHash.tvDist_withDensity_eq`: exact `L¹` formula
  for `MeasureTheory.tvDist` between density measures.
-/

public section

noncomputable section

open Cslib.Probability MeasureTheory
open scoped BigOperators ENNReal

namespace CslibFrontier.Probability.PairwiseIndependentHash

/-! ### 1. Pairwise-Independent Hash Discrepancy (Uniform `≤ t/2` and Weighted `≤ 2/3`) -/

section PairwiseDiscrepancy

variable {ι α : Type*} [Fintype ι]

/-- Signed `±1` encoding of a Boolean value: `false ↦ 1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem boolSign_false : boolSign false = 1 := by rfl

theorem boolSign_true : boolSign true = -1 := by rfl

theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- Finite Cauchy–Schwarz inequality: `(∑ i, f i)² ≤ |ι| * ∑ i, (f i)²`. -/
private theorem sq_sum_le_card_mul_sum_sq_univ (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 - (∑ i : ι, f i) ^ 2) := by
    have h1 (i j : ι) : (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- Cardinality of seeds hitting a given bit is `|ι| / 2` for a pairwise-independent hash family. -/
theorem card_filter_hash_eq {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (a : α) (b : Bool) :
    ((Finset.univ.filter fun i : ι => H i a = b).card : ℝ) = (Fintype.card ι : ℝ) / 2 := by
  have hne : Nonempty ι := hH.nonempty a b
  have hd := hH.dens_filter_apply_eq a b
  simp only [Finset.dens, Fintype.card_bool, Nat.cast_ofNat] at hd
  have hq : ((Finset.univ.filter fun i : ι => H i a = b).card : ℚ≥0) =
      (Fintype.card ι : ℚ≥0) / 2 := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hd
    rw [hd, div_eq_mul_inv, mul_comm]
  have hr : (((Finset.univ.filter fun i : ι => H i a = b).card : ℚ≥0) : ℝ) =
      (((Fintype.card ι : ℚ≥0) / 2 : ℚ≥0) : ℝ) := congrArg (fun q : ℚ≥0 => (q : ℝ)) hq
  simpa using hr

/-- Cardinality of seeds hitting `(b₁, b₂)` on distinct `(a₁, a₂)` is `|ι| / 4`. -/
theorem card_filter_hash_pair_eq {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {a₁ a₂ : α} (hne_a : a₁ ≠ a₂) (b₁ b₂ : Bool) :
    ((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).card : ℝ) =
      (Fintype.card ι : ℝ) / 4 := by
  have hne : Nonempty ι := hH.nonempty a₁ b₁
  have hd := hH.dens_filter_apply_eq_and_apply_eq hne_a b₁ b₂
  simp only [Finset.dens, Fintype.card_bool, Nat.cast_ofNat] at hd
  have hq : ((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).card : ℚ≥0) =
      (Fintype.card ι : ℚ≥0) / 4 := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hd
    rw [hd, div_eq_mul_inv, mul_comm]
    norm_num
  have hr : (((Finset.univ.filter fun i : ι => H i a₁ = b₁ ∧ H i a₂ = b₂).card : ℚ≥0) : ℝ) =
      (((Fintype.card ι : ℚ≥0) / 4 : ℚ≥0) : ℝ) := congrArg (fun q : ℚ≥0 => (q : ℝ)) hq
  simpa using hr

/-- Zero mean: `∑ i, boolSign (H i a) = 0`. -/
theorem sum_boolSign_eq_zero {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (a : α) :
    ∑ i : ι, boolSign (H i a) = 0 := by
  have hsplit : ∑ i : ι, boolSign (H i a) =
      ((Finset.univ.filter fun i : ι => H i a = false).card : ℝ) -
        ((Finset.univ.filter fun i : ι => H i a = true).card : ℝ) := by
    have h1 : ∀ i : ι, boolSign (H i a) =
        (if H i a = false then (1 : ℝ) else 0) - (if H i a = true then 1 else 0) := fun i => by
      cases H i a <;> norm_num [boolSign]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [hsplit, card_filter_hash_eq hH a false, card_filter_hash_eq hH a true, sub_self]

/-- Zero covariance for distinct inputs: `∑ i, boolSign (H i a₁) * boolSign (H i a₂) = 0`. -/
theorem sum_boolSign_mul_eq_zero {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    ∑ i : ι, boolSign (H i a₁) * boolSign (H i a₂) = 0 := by
  have h1 (i : ι) : boolSign (H i a₁) * boolSign (H i a₂) =
      (if H i a₁ = false ∧ H i a₂ = false then (1 : ℝ) else 0) +
      (if H i a₁ = true ∧ H i a₂ = true then 1 else 0) -
      (if H i a₁ = false ∧ H i a₂ = true then 1 else 0) -
      (if H i a₁ = true ∧ H i a₂ = false then 1 else 0) := by
    cases H i a₁ <;> cases H i a₂ <;> norm_num [boolSign]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]
  rw [card_filter_hash_pair_eq hH hne false false, card_filter_hash_pair_eq hH hne true true,
    card_filter_hash_pair_eq hH hne false true, card_filter_hash_pair_eq hH hne true false]
  ring

/-- Exact second moment of a weighted pairwise-independent sign sum:
`𝔼_i[(∑ a, w a * boolSign (H i a))²] = ∑ a, (w a)²`. -/
theorem expect_sq_weighted_sign_sum [Fintype α] [Nonempty α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) (w : α → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2 =
      ∑ a : α, w a ^ 2 := by
  classical
  have hne : Nonempty ι := hH.nonempty (Classical.arbitrary α) false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hexp (i : ι) : (∑ a : α, w a * boolSign (H i a)) ^ 2 =
      ∑ a : α, ∑ b : α, (w a * w b) * (boolSign (H i a) * boolSign (H i b)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner (a : α) :
      ∑ i : ι, ∑ b : α, (w a * w b) * (boolSign (H i a) * boolSign (H i b)) =
        (Fintype.card ι : ℝ) * w a ^ 2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp_rw [← Finset.mul_sum, ← sq, boolSign_sq, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      ring
    · intro b _ hba
      rw [← Finset.mul_sum, sum_boolSign_mul_eq_zero hH hba.symm, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hinner, ← Finset.mul_sum]
  field_simp [hcard_pos.ne']

/-- Exact pairwise-independent discrepancy when a single weight satisfies `w a₁ ≥ 1 / 2`:
`𝔼_i[|∑ a, w a * boolSign (H i a)|] = w a₁`. -/
theorem weighted_discrepancy_eq_of_ge_half [Fintype α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) {a₁ : α} (ha₁ : 1 / 2 ≤ w a₁) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)| = w a₁ := by
  classical
  have hne : Nonempty ι := hH.nonempty a₁ false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrest_sum : ∑ a ∈ Finset.univ.erase a₁, w a = 1 - w a₁ := by
    have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
    linarith
  have habs (i : ι) : |∑ a : α, w a * boolSign (H i a)| =
      w a₁ + ∑ a ∈ Finset.univ.erase a₁, w a * (boolSign (H i a₁) * boolSign (H i a)) := by
    have hsplit : ∑ a : α, w a * boolSign (H i a) =
        w a₁ * boolSign (H i a₁) + ∑ a ∈ Finset.univ.erase a₁, w a * boolSign (H i a) :=
      (Finset.add_sum_erase Finset.univ (fun a => w a * boolSign (H i a)) (Finset.mem_univ a₁)).symm
    have hmul_sign : boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) =
        w a₁ + ∑ a ∈ Finset.univ.erase a₁, w a * (boolSign (H i a₁) * boolSign (H i a)) := by
      rw [hsplit, mul_add, ← mul_assoc, mul_comm (boolSign _) (w a₁), mul_assoc, ← sq,
        boolSign_sq, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by ring
    have hnonneg : 0 ≤ boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) := by
      rw [hmul_sign]
      have hbound : -(1 - w a₁) ≤
          ∑ a ∈ Finset.univ.erase a₁, w a * (boolSign (H i a₁) * boolSign (H i a)) := by
        have h1 : ∀ a ∈ Finset.univ.erase a₁,
            -w a ≤ w a * (boolSign (H i a₁) * boolSign (H i a)) := fun a _ => by
          have hs : -1 ≤ boolSign (H i a₁) * boolSign (H i a) := by
            cases H i a₁ <;> cases H i a <;> norm_num [boolSign]
          nlinarith [hw_nn a]
        have h2 := Finset.sum_le_sum h1
        rw [Finset.sum_neg_distrib, hrest_sum] at h2
        exact h2
      linarith
    have heq : |∑ a : α, w a * boolSign (H i a)| =
        boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) := by
      calc
        |∑ a : α, w a * boolSign (H i a)|
          = |boolSign (H i a₁)| * |∑ a : α, w a * boolSign (H i a)| := by
            rw [abs_boolSign, one_mul]
        _ = |boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a))| := (abs_mul _ _).symm
        _ = boolSign (H i a₁) * (∑ a : α, w a * boolSign (H i a)) := abs_of_nonneg hnonneg
    rw [heq, hmul_sign]
  simp_rw [habs, Finset.sum_add_distrib]
  have hcross : ∑ i : ι, ∑ a ∈ Finset.univ.erase a₁,
      w a * (boolSign (H i a₁) * boolSign (H i a)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [← Finset.mul_sum, sum_boolSign_mul_eq_zero hH (Finset.ne_of_mem_erase ha).symm, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_pos.ne']

/-- Uniform pairwise-independent discrepancy bound: for any subset `S : Finset α` with
`2 ≤ S.card` and any pairwise-independent Boolean hash family `H`,
`𝔼_i[|∑_{a ∈ S} (-1)^{H i a}|] ≤ |S| / 2`. -/
theorem uniform_discrepancy_le_half {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {S : Finset α} (hS : 2 ≤ S.card) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, boolSign (H i a)| ≤ (S.card : ℝ) / 2 := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hne_i : Nonempty ι := hH.nonempty hSne.choose false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h4 : 4 ≤ S.card
  · have hsq_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2 =
        (S.card : ℝ) := by
      have hexp (i : ι) : (∑ a ∈ S, boolSign (H i a)) ^ 2 =
          ∑ a ∈ S, ∑ b ∈ S, boolSign (H i a) * boolSign (H i b) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hinner (a : α) (ha : a ∈ S) :
          ∑ i : ι, ∑ b ∈ S, boolSign (H i a) * boolSign (H i b) = (Fintype.card ι : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · simp_rw [← sq, boolSign_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        · intro b _ hba
          exact sum_boolSign_mul_eq_zero hH hba.symm
        · intro hna; exact absurd ha hna
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    have hcs : (∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq_univ (fun i : ι => |∑ a ∈ S, boolSign (H i a)|)
      simpa only [sq_abs] using h
    have hexp_sq : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2 ≤
        (S.card : ℝ) := by
      rw [mul_pow, ← hsq_eq]
      have hdiv := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (Fintype.card ι : ℝ)))
      calc
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2
          = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i : ι, |∑ a ∈ S, boolSign (H i a)|) ^ 2 := by
            rw [inv_pow]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
              ((Fintype.card ι : ℝ) * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2) := hdiv
        _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a ∈ S, boolSign (H i a)) ^ 2 := by
            field_simp [hcard_pos.ne']
    have h4r : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h4
    have hsq_le : (S.card : ℝ) ≤ ((S.card : ℝ) / 2) ^ 2 := by nlinarith
    have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a ∈ S, boolSign (H i a)| := by
      positivity
    nlinarith
  · have h23 : S.card = 2 ∨ S.card = 3 := by omega
    rcases h23 with h2 | h3
    · rw [Finset.card_eq_two] at h2
      obtain ⟨a₁, a₂, hne, rfl⟩ := h2
      have hterm (i : ι) : |boolSign (H i a₁) + boolSign (H i a₂)| =
          1 + boolSign (H i a₁) * boolSign (H i a₂) := by
        cases H i a₁ <;> cases H i a₂ <;> norm_num [boolSign]
      simp_rw [Finset.sum_pair hne, hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, sum_boolSign_mul_eq_zero hH hne, add_zero,
        Finset.card_pair hne]
      field_simp [hcard_pos.ne']
      norm_num
    · rw [Finset.card_eq_three] at h3
      obtain ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩ := h3
      have hterm (i : ι) :
          |boolSign (H i a₁) + (boolSign (H i a₂) + boolSign (H i a₃))| =
            (3 + boolSign (H i a₁) * boolSign (H i a₂) +
              boolSign (H i a₁) * boolSign (H i a₃) +
              boolSign (H i a₂) * boolSign (H i a₃)) / 2 := by
        cases H i a₁ <;> cases H i a₂ <;> cases H i a₃ <;> norm_num [boolSign]
      have hsum_triple (i : ι) :
          ∑ a ∈ ({a₁, a₂, a₃} : Finset α), boolSign (H i a) =
            boolSign (H i a₁) + (boolSign (H i a₂) + boolSign (H i a₃)) := by
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
      have hcard3 : (({a₁, a₂, a₃} : Finset α).card : ℝ) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        norm_num
      simp_rw [hsum_triple, hterm, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sum_boolSign_mul_eq_zero hH h12, sum_boolSign_mul_eq_zero hH h13,
        sum_boolSign_mul_eq_zero hH h23]
      rw [hcard3]
      field_simp [hcard_pos.ne']
      linarith

/-- Sharp weighted pairwise-independent discrepancy bound: for any probability weights
`w : α → ℝ` (`0 ≤ w a`, `∑ w = 1`, `∀ a, w a ≤ 2 / 3`) and any pairwise-independent Boolean
hash family `H : ι → α → Bool`, `𝔼_i[|∑ a, w a * (-1)^{H i a}|] ≤ 2 / 3`. -/
theorem weighted_discrepancy_le_two_thirds [Fintype α] [Nonempty α] {H : ι → α → Bool}
    (hH : IsPairwiseIndependentHash H) {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) (hw_max : ∀ a, w a ≤ 2 / 3) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)| ≤ 2 / 3 := by
  classical
  have hne_i : Nonempty ι := hH.nonempty (Classical.arbitrary α) false
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨a₁, _, ha₁_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  by_cases hA : 1 / 2 ≤ w a₁
  · rw [weighted_discrepancy_eq_of_ge_half hH hw_nn hw_sum hA]
    exact hw_max a₁
  · push Not at hA
    have herase_ne : (Finset.univ.erase a₁).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
      rw [hempty, Finset.sum_empty, add_zero, hw_sum] at h1
      linarith
    obtain ⟨a₂, ha₂_mem, ha₂_max⟩ := Finset.exists_max_image _ w herase_ne
    have h12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂_mem).symm
    by_cases hB : 1 / 3 ≤ w a₂
    · let R : ℝ := ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a
      have hR_eq : R = 1 - w a₁ - w a₂ := by
        have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a₁) w ha₂_mem
        dsimp only [R]
        linarith
      have hpair_abs (i : ι) : |w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)| =
          w a₁ + w a₂ * (boolSign (H i a₁) * boolSign (H i a₂)) := by
        have hle : w a₂ ≤ w a₁ := ha₁_max a₂ (Finset.mem_univ _)
        cases H i a₁ <;> cases H i a₂ <;> simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
        · rw [abs_of_nonneg (by linarith [hw_nn a₁, hw_nn a₂])]; ring
        · rw [abs_of_nonneg (by linarith [hw_nn a₁, hw_nn a₂])]; ring
        · rw [abs_of_nonpos (by linarith [hw_nn a₁, hw_nn a₂])]; ring
        · rw [abs_of_nonpos (by linarith [hw_nn a₁, hw_nn a₂])]; ring
      have hpt (i : ι) : |∑ a : α, w a * boolSign (H i a)| ≤
          w a₁ + w a₂ * (boolSign (H i a₁) * boolSign (H i a₂)) + R := by
        have hsplit : ∑ a : α, w a * boolSign (H i a) =
            (w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)) +
              ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a) := by
          have h1 := Finset.add_sum_erase Finset.univ (fun a => w a * boolSign (H i a))
            (Finset.mem_univ a₁)
          have h2 := Finset.add_sum_erase (Finset.univ.erase a₁) (fun a => w a * boolSign (H i a))
            ha₂_mem
          linarith
        have hrest_le : |∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)| ≤ R := by
          calc
            |∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)|
              ≤ ∑ a ∈ (Finset.univ.erase a₁).erase a₂, |w a * boolSign (H i a)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = R := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [abs_mul, abs_boolSign, mul_one, abs_of_nonneg (hw_nn a)]
        rw [hsplit]
        calc
          |(w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)) +
              ∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)|
            ≤ |w a₁ * boolSign (H i a₁) + w a₂ * boolSign (H i a₂)| +
                |∑ a ∈ (Finset.univ.erase a₁).erase a₂, w a * boolSign (H i a)| := abs_add_le _ _
          _ ≤ w a₁ + w a₂ * (boolSign (H i a₁) * boolSign (H i a₂)) + R := by
              rw [hpair_abs i]; linarith
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_boolSign_mul_eq_zero hH h12,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      have hrhs : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * w a₁ +
        (Fintype.card ι : ℝ) * R) =
          1 - w a₂ := by
        rw [hR_eq]
        field_simp [hcard_pos.ne']
        ring
      rw [hrhs] at hdiv
      linarith
    · push Not at hB
      have hsq_le : ∑ a : α, w a ^ 2 ≤ 4 / 9 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun a => w a ^ 2) (Finset.mem_univ a₁)
        have hrest_sq : ∑ a ∈ Finset.univ.erase a₁, w a ^ 2 ≤
            (1 / 3 : ℝ) * ∑ a ∈ Finset.univ.erase a₁, w a := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a ha => ?_
          have hle : w a ≤ 1 / 3 := (ha₂_max a ha).trans hB.le
          nlinarith [hw_nn a]
        have hrest_sum : ∑ a ∈ Finset.univ.erase a₁, w a = 1 - w a₁ := by
          have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a₁)
          linarith
        have hquad : w a₁ ^ 2 + (1 / 3 : ℝ) * (1 - w a₁) ≤ 4 / 9 := by
          nlinarith [hw_nn a₁]
        linarith
      have hcs : (∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2 ≤
          (Fintype.card ι : ℝ) * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq_univ (fun i : ι => |∑ a : α, w a * boolSign (H i a)|)
        simpa only [sq_abs] using h
      have hexp_sq : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2 ≤
          4 / 9 := by
        calc
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2
            = ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i : ι, |∑ a : α, w a * boolSign (H i a)|) ^ 2 := by
              rw [mul_pow, inv_pow]
          _ ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
                ((Fintype.card ι : ℝ) * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
          _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ a : α, w a * boolSign (H i a)) ^ 2 := by
              field_simp [hcard_pos.ne']
          _ = ∑ a : α, w a ^ 2 := expect_sq_weighted_sign_sum hH w
          _ ≤ 4 / 9 := hsq_le
      have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |∑ a : α, w a * boolSign (H i a)| := by
        positivity
      nlinarith

end PairwiseDiscrepancy

/-! ### 2. Lexicographic Midpoint Bound on Convex Integer Point Sets -/

section LexMidpoint

/-- Parity vector `z ∈ Boolⁿ` of an integer vector `c : Fin n → ℤ`. -/
def intParity {n : ℕ} (c : Fin n → ℤ) : Fin n → Bool :=
  fun i => decide (c i % 2 ≠ 0)

theorem intParity_apply {n : ℕ} (c : Fin n → ℤ) (i : Fin n) :
    intParity c i = decide (c i % 2 ≠ 0) := by rfl

/-- Lexicographic midpoint bound on integer coordinates: if `F : Finset (Fin n → ℤ)` is closed
under dyadic convex combinations `(1 - 2^{-k}) a + 2^{-k} b` that land in `ℤⁿ`, then for every
parity class `z : Fin n → Bool`, `2 * #{c ∈ F | intParity c = z} ≤ F.card + 1`. -/
theorem lex_midpoint_int_bound {n : ℕ} {F : Finset (Fin n → ℤ)}
    (hconv : ∀ a ∈ F, ∀ b ∈ F, ∀ k : ℕ, 1 ≤ k →
      (∀ i, (2 ^ k : ℤ) ∣ (b i - a i)) →
      (fun i => a i + (b i - a i) / (2 ^ k : ℤ)) ∈ F)
    (z : Fin n → Bool) :
    2 * (F.filter fun c => intParity c = z).card ≤ F.card + 1 := by
  classical
  let A : Finset (Fin n → ℤ) := F.filter fun c => intParity c = z
  let B : Finset (Fin n → ℤ) := F \ A
  have hAB : A.card + B.card = F.card := by
    have hsub : A ⊆ F := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    linarith
  let ALex : Finset (Lex (Fin n → ℤ)) := A.image toLex
  have hALex_card : ALex.card = A.card :=
    Finset.card_image_of_injective A toLex.injective
  let L : List (Lex (Fin n → ℤ)) := ALex.sort (· ≤ ·)
  have hL_len : L.length = A.card := by
    rw [Finset.length_sort, hALex_card]
  have hL_le : L.Pairwise (· ≤ ·) := ALex.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := ALex.sort_nodup (· ≤ ·)
  have hL_lt (j₁ j₂ : Fin L.length) (h12 : j₁.val < j₂.val) : L.get j₁ < L.get j₂ := by
    have hle := List.pairwise_iff_get.mp hL_le j₁ j₂ h12
    have hne := List.pairwise_iff_get.mp hL_nodup j₁ j₂ h12
    exact lt_of_le_of_ne hle hne
  have hL_mem (j : Fin L.length) : ofLex (L.get j) ∈ A := by
    have hm : L.get j ∈ ALex := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L j)
    rcases Finset.mem_image.mp hm with ⟨v, hvA, hvEq⟩
    rw [← hvEq]
    exact hvA
  have hmid_exists (j : ℕ) (hj : j + 1 < L.length) :
      ∃ m ∈ B, L.get ⟨j, by omega⟩ < toLex m ∧ toLex m < L.get ⟨j + 1, hj⟩ := by
    let j0 : Fin L.length := ⟨j, by omega⟩
    let j1 : Fin L.length := ⟨j + 1, hj⟩
    let a : Fin n → ℤ := ofLex (L.get j0)
    let b : Fin n → ℤ := ofLex (L.get j1)
    have haA : a ∈ A := hL_mem j0
    have hbA : b ∈ A := hL_mem j1
    have hlt : toLex a < toLex b := hL_lt j0 j1 (Nat.lt_succ_self j)
    have hab_ne : a ≠ b := fun h => ne_of_lt hlt (congrArg toLex h)
    have heven (i : Fin n) : (2 : ℤ) ∣ (b i - a i) := by
      have ha_z : intParity a i = z i := congrFun (Finset.mem_filter.mp haA).2 i
      have hb_z : intParity b i = z i := congrFun (Finset.mem_filter.mp hbA).2 i
      have hpar : decide (a i % 2 ≠ 0) = decide (b i % 2 ≠ 0) := ha_z.trans hb_z.symm
      by_cases ha2 : a i % 2 = 0 <;> by_cases hb2 : b i % 2 = 0 <;>
        simp [ha2, hb2] at hpar <;> omega
    have hex_not_dvd : ∃ k : ℕ, ¬ ∀ i : Fin n, (2 ^ (k + 1) : ℤ) ∣ (b i - a i) := by
      have hne_coord : ∃ i : Fin n, b i - a i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hab_ne
        funext i
        linarith [hall i]
      obtain ⟨i₀, hi₀⟩ := hne_coord
      refine ⟨(b i₀ - a i₀).natAbs, fun hall => ?_⟩
      have hdvd_nat : 2 ^ ((b i₀ - a i₀).natAbs + 1) ∣ (b i₀ - a i₀).natAbs := by
        have h1 : ((2 ^ ((b i₀ - a i₀).natAbs + 1) : ℕ) : ℤ) ∣ (b i₀ - a i₀) := by
          simpa using hall i₀
        exact Int.natCast_dvd.mp h1
      have hle : 2 ^ ((b i₀ - a i₀).natAbs + 1) ≤ (b i₀ - a i₀).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hi₀) hdvd_nat
      have hlt2 : (b i₀ - a i₀).natAbs < 2 ^ ((b i₀ - a i₀).natAbs + 1) := by
        have h1 := Nat.lt_two_pow_self (n := (b i₀ - a i₀).natAbs)
        have h2 : 2 ^ (b i₀ - a i₀).natAbs ≤ 2 ^ ((b i₀ - a i₀).natAbs + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        omega
      omega
    let k : ℕ := Nat.find hex_not_dvd
    have hk_not : ¬ ∀ i : Fin n, (2 ^ (k + 1) : ℤ) ∣ (b i - a i) := Nat.find_spec hex_not_dvd
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz] at hk_not
      exact hk_not fun i => by simpa using heven i
    have hk_dvd : ∀ i : Fin n, (2 ^ k : ℤ) ∣ (b i - a i) := by
      have hkprev : k - 1 < k := by omega
      have h := Nat.find_min hex_not_dvd hkprev
      push Not at h
      have heq : k - 1 + 1 = k := by omega
      simpa only [heq] using h
    let m : Fin n → ℤ := fun i => a i + (b i - a i) / (2 ^ k : ℤ)
    have hmF : m ∈ F := hconv a (Finset.mem_filter.mp haA).1 b (Finset.mem_filter.mp hbA).1
      k hk_pos hk_dvd
    have hm_notA : m ∉ A := by
      intro hmA
      apply hk_not
      intro i
      have ha_z : intParity a i = z i := congrFun (Finset.mem_filter.mp haA).2 i
      have hm_z : intParity m i = z i := congrFun (Finset.mem_filter.mp hmA).2 i
      have hpar : decide (a i % 2 ≠ 0) = decide (m i % 2 ≠ 0) := ha_z.trans hm_z.symm
      have heven_u : (2 : ℤ) ∣ (b i - a i) / (2 ^ k : ℤ) := by
        dsimp only [m] at hpar
        by_cases ha2 : a i % 2 = 0 <;> by_cases hm2 : (a i + (b i - a i) / (2 ^ k : ℤ)) % 2 = 0 <;>
          simp [ha2, hm2] at hpar <;> omega
      obtain ⟨q, hq⟩ := hk_dvd i
      obtain ⟨r, hr⟩ := heven_u
      have h2k_ne : (2 ^ k : ℤ) ≠ 0 := by positivity
      have hq_eq : (b i - a i) / (2 ^ k : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left _ h2k_ne]
      rw [hq_eq] at hr
      refine ⟨r, ?_⟩
      rw [hq, hr, pow_succ]
      ring
    have hpow_ge2 : (2 : ℤ) ≤ (2 ^ k : ℤ) := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos
      exact_mod_cast this
    obtain ⟨i₀, hi_eq, hi_lt⟩ := hlt
    have hi_lt' : a i₀ < b i₀ := hi_lt
    have hlt_am : toLex a < toLex m := by
      refine ⟨i₀, fun j hj => ?_, ?_⟩
      · have heq_j : a j = b j := hi_eq j hj
        simp [m, heq_j]
      · change a i₀ < m i₀
        obtain ⟨q, hq⟩ := hk_dvd i₀
        have h2k_pos : (0 : ℤ) < 2 ^ k := by positivity
        have hq_pos : 0 < q := by nlinarith
        have hdiv : (b i₀ - a i₀) / (2 ^ k : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left _ h2k_pos.ne']
        dsimp only [m]
        linarith
    have hlt_mb : toLex m < toLex b := by
      refine ⟨i₀, fun j hj => ?_, ?_⟩
      · have heq_j : a j = b j := hi_eq j hj
        simp [m, heq_j]
      · change m i₀ < b i₀
        obtain ⟨q, hq⟩ := hk_dvd i₀
        have h2k_pos : (0 : ℤ) < 2 ^ k := by positivity
        have hq_pos : 0 < q := by nlinarith
        have hdiv : (b i₀ - a i₀) / (2 ^ k : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left _ h2k_pos.ne']
        dsimp only [m]
        nlinarith
    exact ⟨m, Finset.mem_sdiff.mpr ⟨hmF, hm_notA⟩, hlt_am, hlt_mb⟩
  let mid : Fin (L.length - 1) → Fin n → ℤ := fun j => (hmid_exists j.val (by omega)).choose
  have hmid_mem (j : Fin (L.length - 1)) : mid j ∈ B := (hmid_exists j.val (by omega)).choose_spec.1
  have hmid_inj : Function.Injective mid := by
    intro j₁ j₂ hEq
    by_contra hne
    have hlt_ord (u v : Fin (L.length - 1)) (huv : u.val < v.val) :
      toLex (mid u) < toLex (mid v) := by
      have hu := (hmid_exists u.val (by omega)).choose_spec.2.2
      have hv := (hmid_exists v.val (by omega)).choose_spec.2.1
      have hmid_le : L.get ⟨u.val + 1, by omega⟩ ≤ L.get ⟨v.val, by omega⟩ := by
        by_cases heq_idx : u.val + 1 = v.val
        · exact le_of_eq (congrArg L.get (Fin.ext heq_idx))
        · exact le_of_lt (hL_lt ⟨u.val + 1, by omega⟩ ⟨v.val, by omega⟩ (by dsimp; omega))
      exact lt_of_lt_of_le hu (le_trans hmid_le hv.le)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ne_of_lt (hlt_ord j₁ j₂ hlt) (congrArg toLex hEq)
    · exact ne_of_lt (hlt_ord j₂ j₁ hgt) (congrArg toLex hEq.symm)
  have hcard_le : L.length - 1 ≤ B.card := by
    calc
      L.length - 1 = (Finset.univ : Finset (Fin (L.length - 1))).card := by simp
      _ = (Finset.univ.image mid).card := (Finset.card_image_of_injective _ hmid_inj).symm
      _ ≤ B.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hmid_mem j)
  rw [hL_len] at hcard_le
  dsimp only [A] at hAB hcard_le
  omega

end LexMidpoint

/-! ### 3. Exact `L¹` Total Variation Distance for Density Measures -/

section TVDensity

/-- Exact `L¹` total variation distance between two measures with measurable integrable
nonnegative densities `f₀, f₁`:
`tvDist (μ.withDensity (ofReal ∘ f₀)) (μ.withDensity (ofReal ∘ f₁)) = ∫ x, |f₀ x - f₁ x| ∂μ`. -/
theorem tvDist_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₀ f₁ : Ω → ℝ} (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀ : Integrable f₀ μ) (hf₁ : Integrable f₁ μ) :
    tvDist (μ.withDensity fun x => ENNReal.ofReal (f₀ x))
      (μ.withDensity fun x => ENNReal.ofReal (f₁ x)) = ∫ x, |f₀ x - f₁ x| ∂μ := by
  let ν₀ := μ.withDensity fun x => ENNReal.ofReal (f₀ x)
  let ν₁ := μ.withDensity fun x => ENNReal.ofReal (f₁ x)
  have hfin₀ : IsFiniteMeasure ν₀ :=
    isFiniteMeasure_withDensity_ofReal hf₀.hasFiniteIntegral
  have hfin₁ : IsFiniteMeasure ν₁ :=
    isFiniteMeasure_withDensity_ofReal hf₁.hasFiniteIntegral
  have hreal_eq (f : Ω → ℝ) (hnn : ∀ x, 0 ≤ f x) (hint : Integrable f μ)
      {S : Set Ω} (hS : MeasurableSet S) :
      (μ.withDensity fun x => ENNReal.ofReal (f x)).real S = ∫ x in S, f x ∂μ := by
    rw [Measure.real, withDensity_apply _ hS,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
        hint.aestronglyMeasurable.restrict]
  have hetv_le : etvDist ν₀ ν₁ ≤ ENNReal.ofReal (∫ x, |f₀ x - f₁ x| ∂μ) := by
    rw [etvDist_eq_iSup_finPartition_eNorm]
    refine iSup_le fun P => ?_
    have hsum_le : ∑ p ∈ P.parts, |ν₀.real p.val - ν₁.real p.val| ≤ ∫ x, |f₀ x - f₁ x| ∂μ := by
      have hpart_le (p : Subtype (MeasurableSet (α := Ω))) :
          |ν₀.real p.val - ν₁.real p.val| ≤ ∫ x in p.val, |f₀ x - f₁ x| ∂μ := by
        rw [hreal_eq f₀ hf₀_nn hf₀ p.property, hreal_eq f₁ hf₁_nn hf₁ p.property,
          ← integral_sub hf₀.integrableOn hf₁.integrableOn]
        exact abs_integral_le_integral_abs
      have hdisj : (P.parts : Set (Subtype (MeasurableSet (α := Ω)))).PairwiseDisjoint (·.val) := by
        intro p hp q hq hpq
        have hdis := P.disjoint hp hq hpq
        exact Set.disjoint_iff.mpr (hdis inf_le_left inf_le_right)
      have hsup_eq (s : Finset (Subtype (MeasurableSet (α := Ω)))) :
          (s.sup id).val = ⋃ p ∈ s, p.val := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sup_insert]
          change a.val ∪ (t.sup id).val = ⋃ p ∈ insert a t, p.val
          rw [ih, Finset.set_biUnion_insert]
      have hunion : ⋃ p ∈ P.parts, p.val = Set.univ := by
        rw [← hsup_eq P.parts, P.sup_parts]
      calc
        ∑ p ∈ P.parts, |ν₀.real p.val - ν₁.real p.val|
          ≤ ∑ p ∈ P.parts, ∫ x in p.val, |f₀ x - f₁ x| ∂μ := Finset.sum_le_sum fun p _ => hpart_le p
        _ = ∫ x in ⋃ p ∈ P.parts, p.val, |f₀ x - f₁ x| ∂μ :=
            (integral_biUnion_finset P.parts (fun p _ => p.property) hdisj
              (fun p _ => (hf₀.sub hf₁).abs.integrableOn)).symm
        _ = ∫ x, |f₀ x - f₁ x| ∂μ := by rw [hunion, Measure.restrict_univ]
    have hesum : ∑ p ∈ P.parts, ‖ν₀.real p.val - ν₁.real p.val‖ₑ =
        ENNReal.ofReal (∑ p ∈ P.parts, |ν₀.real p.val - ν₁.real p.val|) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      refine Finset.sum_congr rfl fun p _ => Real.eNorm_eq_ofReal_abs _
    rw [hesum]
    exact ENNReal.ofReal_le_ofReal hsum_le
  have hetv_ge : ENNReal.ofReal (∫ x, |f₀ x - f₁ x| ∂μ) ≤ etvDist ν₀ ν₁ := by
    let Spos : Set Ω := {x | f₁ x ≤ f₀ x}
    have hSpos : MeasurableSet Spos := measurableSet_le hf₁_meas hf₀_meas
    have hint_pos : ∫ x in Spos, |f₀ x - f₁ x| ∂μ = ν₀.real Spos - ν₁.real Spos := by
      rw [hreal_eq f₀ hf₀_nn hf₀ hSpos, hreal_eq f₁ hf₁_nn hf₁ hSpos,
        ← integral_sub hf₀.integrableOn hf₁.integrableOn]
      refine setIntegral_congr_fun hSpos fun x hx => ?_
      exact abs_of_nonneg (sub_nonneg.mpr hx)
    have hint_neg : ∫ x in Sposᶜ, |f₀ x - f₁ x| ∂μ = ν₁.real Sposᶜ - ν₀.real Sposᶜ := by
      rw [hreal_eq f₀ hf₀_nn hf₀ hSpos.compl, hreal_eq f₁ hf₁_nn hf₁ hSpos.compl,
        ← integral_sub hf₁.integrableOn hf₀.integrableOn]
      refine setIntegral_congr_fun hSpos.compl fun x hx => ?_
      have hlt : f₀ x < f₁ x := lt_of_not_ge hx
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have habs_int : Integrable (fun x => |f₀ x - f₁ x|) μ := (hf₀.sub hf₁).abs
    have hint_split : ∫ x, |f₀ x - f₁ x| ∂μ =
        (ν₀.real Spos - ν₁.real Spos) + (ν₁.real Sposᶜ - ν₀.real Sposᶜ) := by
      rw [← hint_pos, ← hint_neg,
        ← setIntegral_union disjoint_compl_right hSpos.compl
          habs_int.integrableOn habs_int.integrableOn,
        Set.union_compl_self, Measure.restrict_univ]
    by_cases hEmp : IsEmpty Ω
    · have h0 : ∫ x, |f₀ x - f₁ x| ∂μ = 0 := by
        rw [Measure.eq_zero_of_isEmpty μ]
        exact integral_zero_measure _
      rw [h0, ENNReal.ofReal_zero]
      exact bot_le
    · rw [not_isEmpty_iff] at hEmp
      have htop_ne : (⊤ : Subtype (MeasurableSet (α := Ω))) ≠ ⊥ := by
        intro hEq
        have : (Set.univ : Set Ω) = ∅ := congrArg Subtype.val hEq
        exact Set.univ_nonempty.ne_empty this
      by_cases hS1 : Spos = ∅
      · have hle : ∫ x, |f₀ x - f₁ x| ∂μ ≤ |ν₀.real Set.univ - ν₁.real Set.univ| := by
          rw [hint_split]
          simp only [hS1, Set.compl_empty, measureReal_empty, sub_self, zero_add]
          rw [← abs_neg, neg_sub]
          exact le_abs_self _
        let P : Finpartition (⊤ : Subtype (MeasurableSet (α := Ω))) :=
          Finpartition.indiscrete htop_ne
        calc
          ENNReal.ofReal (∫ x, |f₀ x - f₁ x| ∂μ)
            ≤ ENNReal.ofReal |ν₀.real Set.univ - ν₁.real Set.univ| := ENNReal.ofReal_le_ofReal hle
          _ = ∑ p ∈ P.parts, ‖ν₀.real p.val - ν₁.real p.val‖ₑ := by
              simp [P, Finpartition.indiscrete_parts, Real.eNorm_eq_ofReal_abs]
          _ ≤ etvDist ν₀ ν₁ := by
              rw [etvDist_eq_iSup_finPartition_eNorm]
              exact le_iSup (fun Q : Finpartition (⊤ : Subtype (MeasurableSet (α := Ω))) =>
                ∑ p ∈ Q.parts, ‖ν₀.real p.val - ν₁.real p.val‖ₑ) P
      · by_cases hS2 : Sposᶜ = ∅
        · have hSu : Spos = Set.univ := Set.compl_empty_iff.mp hS2
          have hle : ∫ x, |f₀ x - f₁ x| ∂μ ≤ |ν₀.real Set.univ - ν₁.real Set.univ| := by
            rw [hint_split]
            simp only [hSu, Set.compl_univ, measureReal_empty, sub_self, add_zero]
            exact le_abs_self _
          let P : Finpartition (⊤ : Subtype (MeasurableSet (α := Ω))) :=
            Finpartition.indiscrete htop_ne
          calc
            ENNReal.ofReal (∫ x, |f₀ x - f₁ x| ∂μ)
              ≤ ENNReal.ofReal |ν₀.real Set.univ - ν₁.real Set.univ| := ENNReal.ofReal_le_ofReal hle
            _ = ∑ p ∈ P.parts, ‖ν₀.real p.val - ν₁.real p.val‖ₑ := by
                simp [P, Finpartition.indiscrete_parts, Real.eNorm_eq_ofReal_abs]
            _ ≤ etvDist ν₀ ν₁ := by
                rw [etvDist_eq_iSup_finPartition_eNorm]
                exact le_iSup (fun Q : Finpartition (⊤ : Subtype (MeasurableSet (α := Ω))) =>
                  ∑ p ∈ Q.parts, ‖ν₀.real p.val - ν₁.real p.val‖ₑ) P
        · classical
          let p₁ : Subtype (MeasurableSet (α := Ω)) := ⟨Spos, hSpos⟩
          let p₂ : Subtype (MeasurableSet (α := Ω)) := ⟨Sposᶜ, hSpos.compl⟩
          have hp1_ne : p₁ ≠ ⊥ := fun h => hS1 (congrArg Subtype.val h)
          have hp2_ne : p₂ ≠ ⊥ := fun h => hS2 (congrArg Subtype.val h)
          have hp12 : p₁ ≠ p₂ := by
            intro hEq
            have h1 : Spos = Sposᶜ := congrArg Subtype.val hEq
            have h2 : Spos ∩ Sposᶜ = ∅ := Set.inter_compl_self Spos
            rw [← h1, Set.inter_self] at h2
            exact hS1 h2
          let P : Finpartition (⊤ : Subtype (MeasurableSet (α := Ω))) :=
            { parts := {p₁, p₂}
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]
                intro a ha b hb hab
                simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hab
                · exact fun c hc1 hc2 x hx => absurd (hc1 hx) (hc2 hx)
                · exact fun c hc1 hc2 x hx => absurd (hc2 hx) (hc1 hx)
                · exact absurd rfl hab
              sup_parts := by
                apply Subtype.ext
                simp only [Finset.sup_insert, Finset.sup_singleton]
                exact Set.union_compl_self Spos
              bot_notMem := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hp1_ne.symm, hp2_ne.symm⟩ }
          have hle : ∫ x, |f₀ x - f₁ x| ∂μ ≤
              |ν₀.real Spos - ν₁.real Spos| + |ν₀.real Sposᶜ - ν₁.real Sposᶜ| := by
            rw [hint_split]
            have h1 : ν₀.real Spos - ν₁.real Spos ≤ |ν₀.real Spos - ν₁.real Spos| := le_abs_self _
            have h2 : ν₁.real Sposᶜ - ν₀.real Sposᶜ ≤ |ν₀.real Sposᶜ - ν₁.real Sposᶜ| := by
              rw [← abs_neg, neg_sub]; exact le_abs_self _
            linarith
          calc
            ENNReal.ofReal (∫ x, |f₀ x - f₁ x| ∂μ)
              ≤ ENNReal.ofReal (|ν₀.real Spos - ν₁.real Spos| + |ν₀.real Sposᶜ - ν₁.real Sposᶜ|) :=
                ENNReal.ofReal_le_ofReal hle
            _ = ‖ν₀.real p₁.val - ν₁.real p₁.val‖ₑ + ‖ν₀.real p₂.val - ν₁.real p₂.val‖ₑ := by
                rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
                  Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
            _ = ∑ p ∈ P.parts, ‖ν₀.real p.val - ν₁.real p.val‖ₑ := by
                simp [P, Finset.sum_pair hp12]
            _ ≤ etvDist ν₀ ν₁ := by
                rw [etvDist_eq_iSup_finPartition_eNorm]
                exact le_iSup (fun Q : Finpartition (⊤ : Subtype (MeasurableSet (α := Ω))) =>
                  ∑ p ∈ Q.parts, ‖ν₀.real p.val - ν₁.real p.val‖ₑ) P
  have hetv_eq : etvDist ν₀ ν₁ = ENNReal.ofReal (∫ x, |f₀ x - f₁ x| ∂μ) :=
    le_antisymm hetv_le hetv_ge
  rw [tvDist, hetv_eq, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => abs_nonneg _

end TVDensity

end CslibFrontier.Probability.PairwiseIndependentHash

end
