/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Philipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualComposition.Operator
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Closed-Form Barycentric Dual Polynomials for `OR_n` and `AND_n`

This module constructs explicit closed-form symmetrized barycentric dual polynomials `orDualPoly`
and `andDualPoly` on the quadratic grid `{0, 1} ∪ {M * k ^ 2 : 1 ≤ k ≤ d}` of
[Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015] (extending
[Špalek, Section 3][Spalek2008]).

## Main definitions

* `Cslib.QueryComplexity.orDualPoly`, `Cslib.QueryComplexity.andDualPoly`: explicit closed-form
  barycentric dual polynomials for `OR_n` and `AND_n`.

## Main results

* `Cslib.QueryComplexity.isDualPoly_orDualPoly`,
  `Cslib.QueryComplexity.isDualPoly_andDualPoly`: explicit `IsDualPoly d (1 - 4 / (M + 3))`
  witness theorems for `threshold n 1` and `threshold n n` whenever `2 ≤ M` and
  `max 1 (M * d ^ 2) ≤ n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.QueryComplexity

open Finset BitString Communication Polynomial

/-- Exact quadratic grid `{0, 1} ∪ {M * k ^ 2 : 1 ≤ k ≤ d}` supporting the explicit symmetrized
dual polynomial for `OR_n` ([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3, Definition 3][Spalek2008]). -/
private def orDualNode (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => M * (k + 1) ^ 2

private theorem orDualNode_strictMono {M : ℕ} (hM : 2 ≤ M) : StrictMono (orDualNode M) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  match i with
  | 0 => simp [orDualNode]
  | 1 =>
    simp only [orDualNode]
    nlinarith
  | k + 2 =>
    simp only [orDualNode]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (by omega)

/-- Unnormalized signed barycentric Lagrange weight on the `d + 2` nodes `orDualNode M 0, …,
orDualNode M (d + 1)`, oriented so that weight `0` is strictly positive and weight `i` has sign
`(-1) ^ i`. -/
private noncomputable def orDualRawWeight (M d : ℕ) (i : Fin (d + 2)) : ℝ :=
  ((-1 : ℝ) ^ (d + 1)) /
    ∏ j ∈ univ.erase i, ((orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ))

/-- `ℓ¹`-normalized univariate barycentric weight on the `d + 2` nodes `orDualNode M`. -/
private noncomputable def orDualWeight (M d : ℕ) (i : Fin (d + 2)) : ℝ :=
  orDualRawWeight M d i / ∑ l : Fin (d + 2), |orDualRawWeight M d l|

/-- **Explicit closed-form symmetrized dual polynomial for `OR_n = threshold n 1`**
([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3][Spalek2008]): places barycentric Lagrange weight uniformly across the Hamming
layers `{z : BitString n | weight z = s_i}` on the quadratic grid
`{0, 1} ∪ {M * k ^ 2 : 1 ≤ k ≤ d}`. -/
noncomputable def orDualPoly (M d n : ℕ) (z : BitString n) : ℝ :=
  ∑ i : Fin (d + 2),
    if weight z = orDualNode M i.val then
      orDualWeight M d i / (n.choose (orDualNode M i.val) : ℝ)
    else 0

/-- **Explicit closed-form symmetrized dual polynomial for `AND_n = threshold n n`** obtained by
negating `orDualPoly` and flipping all input bits. -/
noncomputable def andDualPoly (M d n : ℕ) (z : BitString n) : ℝ :=
  -orDualPoly M d n (fun i => !z i)

/-- Unfolding equation for `andDualPoly`. -/
theorem andDualPoly_apply (M d n : ℕ) (z : BitString n) :
    andDualPoly M d n z = -orDualPoly M d n (fun i => !z i) := by
  rw [andDualPoly]

private theorem orDualNode_le_of_bound {M d n : ℕ} (hn : max 1 (M * d ^ 2) ≤ n)
    (i : Fin (d + 2)) : orDualNode M i.val ≤ n := by
  have h1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h2 : M * d ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => simp [orDualNode]
  | 1 => simpa [orDualNode] using h1
  | k + 2 =>
    simp only [orDualNode]
    have hsq : (k + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

private theorem orDualNode_of_ge_two {M j : ℕ} (hj : 2 ≤ j) :
    orDualNode M j = M * (j - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [orDualNode]

private theorem fin_filter_ge_two_eq_erase_zero_one (d : ℕ) :
    univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val) = (univ.erase (0 : Fin (d + 2))).erase 1 := by
  ext j
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  have h0val : (0 : Fin (d + 2)).val = 0 := rfl
  have h1val : (1 : Fin (d + 2)).val = 1 := by simp
  constructor
  · intro hj
    exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
  · rintro ⟨h1, h0⟩
    have hv0 : j.val ≠ 0 := h0val ▸ Fin.val_ne_of_ne h0
    have hv1 : j.val ≠ 1 := h1val ▸ Fin.val_ne_of_ne h1
    omega

private theorem injOn_val_sub_one_ge_two (d : ℕ) :
    Set.InjOn (fun j : Fin (d + 2) => j.val - 1)
      ↑(univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val)) := fun a ha b hb h => by
  have ha2 : 2 ≤ a.val := (mem_filter.mp ha).2
  have hb2 : 2 ≤ b.val := (mem_filter.mp hb).2
  dsimp only at h
  exact Fin.ext (by omega)

private theorem image_val_sub_one_ge_two (d : ℕ) :
    (univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val)).image (fun j => j.val - 1) =
      Finset.Ico 1 (d + 1) := by
  ext r
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hr1, hrd⟩
    exact ⟨⟨r + 1, by omega⟩, show 2 ≤ r + 1 by omega, Nat.add_sub_cancel r 1⟩

private theorem sum_fin_add_two {d : ℕ} (f : Fin (d + 2) → ℝ) :
    ∑ i : Fin (d + 2), f i =
      f 0 + f 1 + ∑ i ∈ univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val), f i := by
  have h1 : (1 : Fin (d + 2)) ∈ univ.erase (0 : Fin (d + 2)) :=
    mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin (d + 2))), ← Finset.add_sum_erase _ _ h1,
    ← fin_filter_ge_two_eq_erase_zero_one, add_assoc]

/-- Exact closed form for node-`0` raw barycentric weight on Bun–Thaler's
`{0, 1} ∪ {M * k ^ 2}` grid: `orDualRawWeight M d 0 = 1 / (M ^ d * (d!) ^ 2)`. -/
private theorem orDualRawWeight_zero_eq (M d : ℕ) :
    orDualRawWeight M d 0 = 1 / ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2) := by
  have h1 : (1 : Fin (d + 2)) ∈ univ.erase (0 : Fin (d + 2)) :=
    mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), mem_univ _⟩
  have hden : ∏ j ∈ univ.erase (0 : Fin (d + 2)),
      ((orDualNode M (0 : Fin (d + 2)).val : ℝ) - (orDualNode M j.val : ℝ)) =
      (-1 : ℝ) ^ (d + 1) * ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2) := by
    simp_rw [Fin.val_zero, show orDualNode M 0 = 0 from rfl, Nat.cast_zero, zero_sub]
    rw [Finset.prod_neg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      show d + 2 - 1 = d + 1 by omega, ← Finset.mul_prod_erase _ _ h1,
      show (orDualNode M (1 : Fin (d + 2)).val : ℝ) = 1 by simp [orDualNode],
      one_mul, ← fin_filter_ge_two_eq_erase_zero_one]
    have hcongr : ∏ j ∈ univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val), (orDualNode M j.val : ℝ) =
        ∏ j ∈ univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val),
          ((M : ℝ) * ((j.val - 1 : ℕ) : ℝ) ^ 2) :=
      prod_congr rfl fun j hj => by
        rw [orDualNode_of_ge_two (mem_filter.mp hj).2]
        push_cast
        rfl
    rw [hcongr, ← Finset.prod_image (f := fun r : ℕ => (M : ℝ) * (r : ℝ) ^ 2)
        (injOn_val_sub_one_ge_two d), image_val_sub_one_ge_two, prod_mul_distrib, prod_const,
      Nat.card_Ico, Nat.add_sub_cancel, prod_pow, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  rw [orDualRawWeight, hden, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num))]

private theorem sum_abs_orDualRawWeight_pos {M d : ℕ} (hM : 2 ≤ M) :
    0 < ∑ l : Fin (d + 2), |orDualRawWeight M d l| := by
  have h0 : 0 < orDualRawWeight M d 0 := by
    rw [orDualRawWeight_zero_eq]
    have hMpos : (0 : ℝ) < M := by cast_linarith [hM]
    positivity
  exact lt_of_lt_of_le (abs_pos.mpr h0.ne')
    (single_le_sum (f := fun l : Fin (d + 2) => |orDualRawWeight M d l|)
      (fun _ _ => abs_nonneg _) (mem_univ (0 : Fin (d + 2))))

/-- Univariate orthogonality of the raw barycentric weights `orDualRawWeight` to all polynomials of
degree at most `d`, via Mathlib's `Lagrange.coeff_eq_sum`. -/
private theorem orDualRawWeight_orth_poly {M d : ℕ} (hM : 2 ≤ M) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    ∑ i : Fin (d + 2), orDualRawWeight M d i * q.eval (orDualNode M i.val : ℝ) = 0 := by
  have hinj : Function.Injective (fun i : Fin (d + 2) => (orDualNode M i.val : ℝ)) :=
    fun a b h => Fin.ext ((orDualNode_strictMono hM).injective (Nat.cast_injective h))
  have hdeg : q.degree < ((univ : Finset (Fin (d + 2))).card : WithBot ℕ) := by
    simp only [card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (by omega : q.natDegree < d + 2))
  have hcoeff := Lagrange.coeff_eq_sum (s := (univ : Finset (Fin (d + 2))))
    (v := fun i : Fin (d + 2) => (orDualNode M i.val : ℝ)) hinj.injOn hdeg
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using Nat.lt_succ_of_le hq)] at hcoeff
  have hrew :
      ∑ i : Fin (d + 2), orDualRawWeight M d i * q.eval (orDualNode M i.val : ℝ) =
        (-1 : ℝ) ^ (d + 1) *
          ∑ i : Fin (d + 2), q.eval (orDualNode M i.val : ℝ) /
            ∏ j ∈ univ.erase i, ((orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [orDualRawWeight]
      ring
  rw [hrew, ← hcoeff, mul_zero]

private theorem card_weight_layer_eq_choose (n k : ℕ) :
    (#(univ.filter fun z : BitString n => weight z = k) : ℝ) = (n.choose k : ℝ) := by
  exact_mod_cast (card_filter_weight_eq (ι := Fin n) k).trans (by simp [Fintype.card_fin])

/-- Inner product of `orDualPoly` with any function lifts to the weighted sum of its Hamming layer
averages at `orDualNode M i`. -/
private theorem sum_orDualPoly_mul_eq_layerAverage {M d n : ℕ} (f : BitString n → ℝ) :
    ∑ z : BitString n, orDualPoly M d n z * f z =
      ∑ i : Fin (d + 2), orDualWeight M d i * layerAverage f (orDualNode M i.val) := by
  simp only [orDualPoly, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [layerAverage, expect_eq_sum_div_card, card_weight_layer_eq_choose]
  have hlhs :
      ∑ z : BitString n,
          (if weight z = orDualNode M i.val then
            orDualWeight M d i / (n.choose (orDualNode M i.val) : ℝ) else 0) * f z =
        ∑ z ∈ univ.filter (fun z : BitString n => weight z = orDualNode M i.val),
          (orDualWeight M d i / (n.choose (orDualNode M i.val) : ℝ)) * f z := by
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by split_ifs <;> simp
  rw [hlhs, ← mul_sum]
  ring

/-- `orDualPoly M d n` has exact `ℓ¹` norm `1` whenever `2 ≤ M` and `max 1 (M * d ^ 2) ≤ n`. -/
private theorem sum_abs_orDualPoly_eq_one {M d n : ℕ} (hM : 2 ≤ M)
    (hn : max 1 (M * d ^ 2) ≤ n) : ∑ z : BitString n, |orDualPoly M d n z| = 1 := by
  have hch (i : Fin (d + 2)) : (0 : ℝ) < (n.choose (orDualNode M i.val) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (orDualNode_le_of_bound hn i))
  have hpt (z : BitString n) :
      |orDualPoly M d n z| = ∑ i : Fin (d + 2),
        if weight z = orDualNode M i.val then
          |orDualWeight M d i| / (n.choose (orDualNode M i.val) : ℝ) else 0 := by
    unfold orDualPoly
    by_cases hex : ∃ i : Fin (d + 2), weight z = orDualNode M i.val
    · obtain ⟨i₀, hi₀⟩ := hex
      have huniq {i} (hne : i ≠ i₀) : weight z ≠ orDualNode M i.val :=
        fun h => hne (Fin.ext ((orDualNode_strictMono hM).injective (hi₀.symm.trans h).symm))
      rw [sum_eq_single i₀ (fun _ _ h => by simp only [huniq h, ↓reduceIte]) (by simp),
        sum_eq_single i₀ (fun _ _ h => by simp only [huniq h, ↓reduceIte]) (by simp)]
      simp only [hi₀, ↓reduceIte, abs_div, abs_of_pos (hch i₀)]
    · push Not at hex
      simp [hex]
  simp_rw [hpt]
  rw [sum_comm]
  have hinner (i : Fin (d + 2)) :
      ∑ z : BitString n, (if weight z = orDualNode M i.val then
          |orDualWeight M d i| / (n.choose (orDualNode M i.val) : ℝ) else 0) =
        |orDualWeight M d i| := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_weight_layer_eq_choose]
    exact mul_div_cancel₀ _ (hch i).ne'
  simp_rw [hinner]
  have hl1 := sum_abs_orDualRawWeight_pos (d := d) hM
  simp only [orDualWeight, abs_div, abs_of_pos hl1, ← sum_div]
  exact div_self hl1.ne'

/-- Exact denominator formula at node `i` with `2 ≤ i.val` (`k = i.val - 1 ∈ [1, d]`):
`2 * ∏_{j ≠ i} |s_i - s_j| = (M * k ^ 2 - 1) * M ^ d * ((d - k)! * (d + k)!)`. -/
private theorem two_mul_orDualNode_denom_pos_idx_eq {M d : ℕ} (hM : 2 ≤ M) (i : Fin (d + 2))
    (hi : 2 ≤ i.val) :
    let k : ℕ := i.val - 1
    2 * ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| =
      ((M : ℝ) * (k : ℝ) ^ 2 - 1) * (M : ℝ) ^ d *
        (((d - k).factorial : ℝ) * ((d + k).factorial : ℝ)) := by
  intro k
  have hk1 : 1 ≤ k := by omega
  have hkd : k ≤ d := by omega
  have h0val : (0 : Fin (d + 2)).val = 0 := rfl
  have h1val : (1 : Fin (d + 2)).val = 1 := by simp
  let S := univ.filter (fun j : Fin (d + 2) => 2 ≤ j.val)
  rw [← Finset.mul_prod_erase _ _
      (mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega : (0 : Fin (d + 2)).val ≠ i.val), mem_univ _⟩),
    ← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp),
      mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega : (1 : Fin (d + 2)).val ≠ i.val), mem_univ _⟩⟩),
    show |(orDualNode M i.val : ℝ) - (orDualNode M (0 : Fin (d + 2)).val : ℝ)| =
      (M : ℝ) * (k : ℝ) ^ 2 by
      rw [h0val, orDualNode, orDualNode_of_ge_two hi, Nat.cast_zero, sub_zero, Nat.cast_mul,
        Nat.cast_pow, abs_of_nonneg (by positivity)],
    show |(orDualNode M i.val : ℝ) - (orDualNode M (1 : Fin (d + 2)).val : ℝ)| =
      (M : ℝ) * (k : ℝ) ^ 2 - 1 by
      have : (1 : ℝ) ≤ (M : ℝ) * (k : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ M * k ^ 2)
      rw [h1val, orDualNode, orDualNode_of_ge_two hi, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
        abs_of_nonneg (by linarith)],
    show ((univ.erase i).erase 0).erase 1 = S.erase i by
      rw [show S = (univ.erase (0 : Fin (d + 2))).erase 1 from
          fin_filter_ge_two_eq_erase_zero_one d,
        erase_right_comm (a := i) (b := 0), erase_right_comm (a := i) (b := 1)],
    prod_congr rfl fun j hj => show |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| =
        (M : ℝ) * |(k : ℝ) ^ 2 - ((j.val - 1 : ℕ) : ℝ) ^ 2| by
      rw [orDualNode_of_ge_two hi, orDualNode_of_ge_two (mem_filter.mp (mem_erase.mp hj).2).2]
      push_cast [k]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M)],
    ← Finset.prod_image (f := fun r : ℕ => (M : ℝ) * |(k : ℝ) ^ 2 - (r : ℝ) ^ 2|)
      ((injOn_val_sub_one_ge_two d).mono (erase_subset _ _)),
    ← sdiff_singleton_eq_erase, Finset.image_sdiff_of_injOn (injOn_val_sub_one_ge_two d)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hi⟩)),
    image_val_sub_one_ge_two, image_singleton, sdiff_singleton_eq_erase,
    prod_mul_distrib, prod_const, card_erase_of_mem (mem_Ico.mpr ⟨hk1, by omega⟩), Nat.card_Ico,
    Nat.add_sub_cancel,
    show 2 * ((M : ℝ) * (k : ℝ) ^ 2 * (((M : ℝ) * (k : ℝ) ^ 2 - 1) *
        ((M : ℝ) ^ (d - 1) * ∏ r ∈ (Finset.Ico 1 (d + 1)).erase k, |(k : ℝ) ^ 2 - (r : ℝ) ^ 2|))) =
      ((M : ℝ) * (k : ℝ) ^ 2 - 1) * ((M : ℝ) * (M : ℝ) ^ (d - 1)) *
        (2 * (k : ℝ) ^ 2 *
          ∏ r ∈ (Finset.Ico 1 (d + 1)).erase k, |(k : ℝ) ^ 2 - (r : ℝ) ^ 2|) by ring,
    ← pow_succ', show d - 1 + 1 = d by omega, Finset.prod_abs_sq_sub_Ico_eq_factorial hk1 hkd]

/-- Ratio bound on barycentric weights: for `2 ≤ M` and `2 ≤ i.val`,
`|orDualRawWeight M d i| ≤ (2 / (M - 1)) * (1 / (i.val - 1) ^ 2) * orDualRawWeight M d 0`. -/
private theorem abs_orDualRawWeight_le_ratio {M d : ℕ} (hM : 2 ≤ M) (i : Fin (d + 2))
    (hi : 2 ≤ i.val) :
    |orDualRawWeight M d i| ≤
      ((2 : ℝ) / ((M : ℝ) - 1)) * (1 / ((i.val - 1 : ℕ) : ℝ) ^ 2) * orDualRawWeight M d 0 := by
  let k : ℕ := i.val - 1
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by cast_linarith [hM]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfac_le : (d.factorial : ℝ) ^ 2 ≤ ((d - k).factorial : ℝ) * ((d + k).factorial : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.factorial_sq_le_sub_mul_add (by omega : k ≤ d)
  have hk1 : 1 ≤ k := by omega
  have hMk_le : ((M : ℝ) - 1) * (k : ℝ) ^ 2 ≤ (M : ℝ) * (k : ℝ) ^ 2 - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by cast_linarith [hk1])
    linarith
  have hden_le : (((M : ℝ) - 1) * (k : ℝ) ^ 2) * ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2) ≤
      2 * ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| := by
    rw [two_mul_orDualNode_denom_pos_idx_eq (d := d) hM i hi, mul_assoc ((M : ℝ) * (k : ℝ) ^ 2 - 1)]
    exact mul_le_mul hMk_le (mul_le_mul_of_nonneg_left hfac_le (by positivity)) (by positivity)
      (by linarith [mul_pos hM1_pos (sq_pos_of_pos hk_pos)])
  rw [orDualRawWeight, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_prod,
    orDualRawWeight_zero_eq,
    show (1 : ℝ) / ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)| =
      2 / (2 * ∏ j ∈ univ.erase i, |(orDualNode M i.val : ℝ) - (orDualNode M j.val : ℝ)|) by ring,
    show (2 / ((M : ℝ) - 1)) * (1 / ((i.val - 1 : ℕ) : ℝ) ^ 2) *
        (1 / ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2)) =
      2 / ((((M : ℝ) - 1) * (k : ℝ) ^ 2) * ((M : ℝ) ^ d * (d.factorial : ℝ) ^ 2)) by
      dsimp only [k]
      field_simp]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le

/-- `ℓ¹` mass concentration of `orDualRawWeight` at node `0`: for `2 ≤ M`,
`∑ l, |orDualRawWeight M d l| ≤ 2 * ((M + 3) / (M - 1)) * orDualRawWeight M d 0`. -/
private theorem sum_abs_orDualRawWeight_le {M d : ℕ} (hM : 2 ≤ M) :
    ∑ l : Fin (d + 2), |orDualRawWeight M d l| ≤
      2 * (((M : ℝ) + 3) / ((M : ℝ) - 1)) * orDualRawWeight M d 0 := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by cast_linarith [hM]
  have hraw0_pos : 0 < orDualRawWeight M d 0 := by
    rw [orDualRawWeight_zero_eq]
    have : (0 : ℝ) < M := by cast_linarith [hM]
    positivity
  let S := univ.filter (fun i : Fin (d + 2) => 2 ≤ i.val)
  have hw1 : |orDualRawWeight M d 1| ≤
      orDualRawWeight M d 0 + ∑ i ∈ S, |orDualRawWeight M d i| := by
    have h0 : ∑ i : Fin (d + 2), orDualRawWeight M d i = 0 := by
      simpa using orDualRawWeight_orth_poly (M := M) (d := d) hM (q := 1) (by simp)
    rw [show orDualRawWeight M d 1 = -(orDualRawWeight M d 0 + ∑ i ∈ S, orDualRawWeight M d i) by
      linarith [sum_fin_add_two (orDualRawWeight M d)], abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_of_pos hraw0_pos).le (abs_sum_le_sum_abs _ _))
  have hbasel : ∑ i ∈ S, (1 : ℝ) / ((i.val - 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)
      (injOn_val_sub_one_ge_two d), image_val_sub_one_ge_two]
    exact Finset.sum_inv_sq_le_two fun k hk => (mem_Ico.mp hk).1
  have htail : ∑ i ∈ S, |orDualRawWeight M d i| ≤ (4 / ((M : ℝ) - 1)) * orDualRawWeight M d 0 := by
    refine (sum_le_sum fun i hi => abs_orDualRawWeight_le_ratio hM i (mem_filter.mp hi).2).trans ?_
    rw [show ∑ i ∈ S, ((2 : ℝ) / ((M : ℝ) - 1)) * (1 / ((i.val - 1 : ℕ) : ℝ) ^ 2) *
          orDualRawWeight M d 0 = (2 / ((M : ℝ) - 1)) * orDualRawWeight M d 0 *
          ∑ i ∈ S, (1 : ℝ) / ((i.val - 1 : ℕ) : ℝ) ^ 2 by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring]
    exact (mul_le_mul_of_nonneg_left hbasel (by positivity)).trans_eq (by ring)
  rw [sum_fin_add_two (fun l => |orDualRawWeight M d l|), abs_of_pos hraw0_pos]
  have hcoeff : 1 + 4 / ((M : ℝ) - 1) = ((M : ℝ) + 3) / ((M : ℝ) - 1) := by
    field_simp [hM1_pos.ne']
    ring
  nlinarith [hw1, htail, hcoeff]

/-- **Explicit closed-form dual witness theorem for `OR_n = threshold n 1`**
([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3][Spalek2008]):
for every `M ≥ 2` and every `d, n : ℕ` with `max 1 (M * d ^ 2) ≤ n`, `orDualPoly M d n` is an
explicit `IsDualPoly d (1 - 4 / (M + 3)) (threshold n 1) (orDualPoly M d n)` witness. -/
theorem isDualPoly_orDualPoly {M d n : ℕ} (hM : 2 ≤ M) (hn : max 1 (M * d ^ 2) ≤ n) :
    IsDualPoly d (1 - 4 / ((M : ℝ) + 3)) (threshold n 1) (orDualPoly M d n) := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by cast_linarith [hM]
  have hMp3_pos : (0 : ℝ) < (M : ℝ) + 3 := by positivity
  have hl1_raw_pos := sum_abs_orDualRawWeight_pos (d := d) hM
  have horth (S : Finset (Fin n)) (hS : #S ≤ d) : fourierCoeff (orDualPoly M d n) S = 0 := by
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card, sum_orDualPoly_mul_eq_layerAverage]
    obtain ⟨q, hq_deg, hq_avg⟩ :=
      exists_natDegree_le_eval_eq_layerAverage (lowDegree_mono hS (chi_mem_lowDegree (F := ℝ) S))
    rw [show ∑ i : Fin (d + 2), orDualWeight M d i * layerAverage (chi ℝ S) (orDualNode M i.val) =
        (∑ i : Fin (d + 2), orDualRawWeight M d i * q.eval (orDualNode M i.val : ℝ)) /
          ∑ l : Fin (d + 2), |orDualRawWeight M d l| by
        rw [sum_div]
        exact sum_congr rfl fun i _ => by
          rw [hq_avg (orDualNode M i.val) (by simpa using orDualNode_le_of_bound hn i),
            orDualWeight]
          ring,
      orDualRawWeight_orth_poly hM hq_deg, zero_div, zero_div]
  refine ⟨horth, sum_abs_orDualPoly_eq_one hM hn, ?_⟩
  have hval0 : orDualPoly M d n (fun _ => false) = orDualWeight M d 0 := by
    unfold orDualPoly
    rw [Finset.sum_eq_single (0 : Fin (d + 2)) (fun i _ hne => ite_eq_right_iff.mpr fun h => by
      have hpos : 0 < orDualNode M i.val := by
        simpa [orDualNode] using
          orDualNode_strictMono hM (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
      simp [weight] at h
      omega) (by simp)]
    simp [weight, orDualNode]
  rw [sum_mul_signVal_threshold_one_right
      (sum_eq_zero_of_fourierCoeff_empty (horth ∅ (Nat.zero_le d))),
    hval0, orDualWeight, ← mul_div_assoc, le_div_iff₀ hl1_raw_pos,
    show 1 - 4 / ((M : ℝ) + 3) = ((M : ℝ) - 1) / ((M : ℝ) + 3) by
      field_simp [hMp3_pos.ne']
      ring]
  exact (mul_le_mul_of_nonneg_left (sum_abs_orDualRawWeight_le hM) (by positivity)).trans_eq
    (by field_simp [hM1_pos.ne', hMp3_pos.ne'])

/-- De Morgan identity expressing `AND_n = threshold n n` in terms of `OR_n = threshold n 1`. -/
theorem threshold_self_eq_not_threshold_one_right (n : ℕ) :
    threshold n n = fun x => !(threshold n 1 fun i => !x i) := by
  funext x
  rw [threshold_self, threshold_one_right, ← decide_not, decide_eq_decide]
  simp

/-- **Explicit closed-form dual witness theorem for `AND_n = threshold n n`**
([Bun and Thaler, Section 4.6, Proposition 14][BunThaler2015]; extending
[Špalek, Section 3][Spalek2008]):
for every `M ≥ 2` and every `d, n : ℕ` with `max 1 (M * d ^ 2) ≤ n`, `andDualPoly M d n` is an
explicit `IsDualPoly d (1 - 4 / (M + 3)) (threshold n n) (andDualPoly M d n)` witness. -/
theorem isDualPoly_andDualPoly {M d n : ℕ} (hM : 2 ≤ M) (hn : max 1 (M * d ^ 2) ≤ n) :
    IsDualPoly d (1 - 4 / ((M : ℝ) + 3)) (threshold n n) (andDualPoly M d n) := by
  rw [threshold_self_eq_not_threshold_one_right]
  exact isDualPoly_neg_comp_not (isDualPoly_orDualPoly hM hn)

end Cslib.QueryComplexity
