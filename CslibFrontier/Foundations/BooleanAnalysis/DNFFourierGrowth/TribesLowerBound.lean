/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tribes lower bounds for DNF Fourier `L₁` growth

This module establishes the matching Tribes lower bounds for the level-`k` Fourier `L₁` weight
and total Fourier `L₁` norm of width-`w` and size-`s` DNFs:

* **Explicit monotone DNF for `Tribes_{w,s}`**: `Cslib.BitString.tribesDNF` represents `tribes w s`
  as a monotone DNF of length `s` with every term of width `w`.
* **Exact Fourier spectrum and generating polynomial of `1 - Tribes_{w,s}`** (Theorem 4(1)
  equality): `Cslib.BitString.sum_abs_fourierCoeff_one_sub_bitVal_tribes` proves
  `∑ T, |(1 - Tribes_{w,s})^(T)| = (2 * (1 - 2 ^ (-w))) ^ s`, and
  `Cslib.BitString.sum_fourierLevelL1_one_sub_bitVal_tribes_mul_pow` computes the exact generating
  polynomial `∑ k, L_{1,k}(1 - Tribes_{w,s}) z ^ k =`
  `(1 - 2 ^ (-w) + 2 ^ (-w) ((1 + z) ^ w - 1)) ^ s`, which evaluates to `1` at
  `z = 2 ^ (1 / w) - 1`.
* **Matching width-`w` and size-`s` level-`k` lower bounds** (Theorems 2(3) and 3(3)):
  `Cslib.BitString.exists_tribes_fourierLevelL1_ge` and
  `Cslib.BitString.exists_dnf_size_le_fourierLevelL1_ge` match the upper constants
  `(2 ^ (1 / w) - 1)⁻¹ > w / ln 2 - 1 / 2` and `(log₂ (s / k) - 1) / ln 2 - 1 / 2` up to a
  `1 / (100 k)` factor.
* **Balanced `Tribes_w` doubly exponential total `L₁` and degree-`w` lower bounds** (Theorem 4(2)):
  `Cslib.BitString.half_mul_two_pow_tribesSize_le_sum_abs_fourierCoeff` and
  `Cslib.BitString.fourierLevelL1_balanced_tribes_ge` show that balanced `Tribes_w` has total `L₁`
  norm at least `(1 / 2) * 2 ^ tribesSize w` and degree-`w` `L₁` norm at least
  `(1 / 2) * (w / (2 e (2 ln w + 1))) ^ w` for `w ≥ 6`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.BitString

open Finset Function Logic.PL
open scoped BigOperators

/-! ### Explicit monotone DNF representation of `Tribes_{w,s}` -/

/-- Explicit monotone width-`w`, length-`s` DNF representing `tribes w s`
[O'Donnell, Definition 2.7][ODonnell2014]. -/
@[expose] def tribesDNF (w s : ℕ) : DNF (Fin (s * w)) :=
  (List.finRange s).map fun j =>
    (List.finRange w).map fun i => (finProdFinEquiv (j, i), true)

/-- Evaluating `tribesDNF w s` agrees pointwise with `tribes w s`. -/
theorem eval_tribesDNF (w s : ℕ) (x : BitString (s * w)) :
    DNF.eval x (tribesDNF w s) = tribes w s x := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, tribes_eq_true_iff]
  constructor
  · rintro ⟨t, ht, htx⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    refine ⟨j, fun i => ?_⟩
    exact (Term.eval_eq_true_iff x _).1 htx (finProdFinEquiv (j, i), true)
      (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · rintro ⟨j, hj⟩
    refine ⟨(List.finRange w).map fun i => (finProdFinEquiv (j, i), true),
      List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩,
      (Term.eval_eq_true_iff x _).2 fun l hl => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
    exact hj i

/-- `tribesDNF w s` has exactly `s` terms. -/
theorem length_tribesDNF (w s : ℕ) : (tribesDNF w s).length = s := by
  simp only [tribesDNF, List.length_map, List.length_finRange]

/-- Every term of `tribesDNF w s` has width `w`. -/
theorem width_mem_tribesDNF {w s : ℕ} {t : Term (Fin (s * w))} (ht : t ∈ tribesDNF w s) :
    t.width = w := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
  have hinj : Function.Injective (fun i : Fin w => finProdFinEquiv (j, i)) := by
    intro i₁ i₂ h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)
  have hmap : (((List.finRange w).map fun i => (finProdFinEquiv (j, i), true)).map Prod.fst) =
      (List.finRange w).map fun i => finProdFinEquiv (j, i) := by
    rw [List.map_map]
    rfl
  have hnodup : (((List.finRange w).map fun i => finProdFinEquiv (j, i))).Nodup :=
    (List.nodup_finRange w).map hinj
  rw [Term.width, hmap, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_finRange]

/-- `tribesDNF w s` is syntactically monotone (all literals are positive). -/
theorem isMonotone_tribesDNF (w s : ℕ) : DNF.IsMonotone (tribesDNF w s) := by
  intro t ht l hl
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  rfl

/-! ### Exact Fourier coefficients, total `L₁` norm, and generating polynomial of `1 - Tribes` -/

/-- The empty-set Fourier coefficient of `1 - bitVal ℝ ∘ tribes w s` is `(1 - 2 ^ (-w)) ^ s`. -/
theorem fourierCoeff_one_sub_bitVal_tribes_empty (w s : ℕ) :
    fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) ∅ = (1 - 2⁻¹ ^ w) ^ s := by
  rw [fourierCoeff_empty, expect_sub_distrib, Fintype.expect_const, expect_bitVal_tribes]
  ring

/-- The nonempty-set Fourier coefficients of `1 - bitVal ℝ ∘ tribes w s`, derived from
`Cslib.BitString.fourierCoeff_signVal_tribes_of_ne_empty`
[O'Donnell, Proposition 4.14][ODonnell2014]. -/
theorem fourierCoeff_one_sub_bitVal_tribes_of_ne_empty {w s : ℕ} {T : Finset (Fin (s * w))}
    (hT : T ≠ ∅) :
    fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T =
      (-1) ^ (#{j | tribePart T j ≠ ∅} + #T) * 2⁻¹ ^ (#{j | tribePart T j ≠ ∅} * w) *
        (1 - 2⁻¹ ^ w) ^ (s - #{j | tribePart T j ≠ ∅}) := by
  have hsub : fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T =
      fourierCoeff (fun _ => (1 : ℝ)) T - fourierCoeff (fun x => bitVal ℝ (tribes w s x)) T :=
    fourierCoeff_sub (fun _ => (1 : ℝ)) (fun x => bitVal ℝ (tribes w s x)) T
  rw [hsub, fourierCoeff_const, ite_eq_right hT, zero_sub,
    fourierCoeff_bitVal_of_nonempty (tribes w s) (ne_empty_iff_nonempty.1 hT),
    fourierCoeff_signVal_tribes_of_ne_empty hT]
  ring

/-- Product form for the absolute value of every Fourier coefficient of `1 - Tribes_{w,s}`. -/
private theorem abs_fourierCoeff_one_sub_bitVal_tribes (w s : ℕ) (T : Finset (Fin (s * w))) :
    |fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T| =
      ∏ j : Fin s, if tribePart T j = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w := by
  have hq : 0 ≤ 1 - (2⁻¹ : ℝ) ^ w := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  by_cases hT : T = ∅
  · subst hT
    have hpart (j : Fin s) : tribePart (∅ : Finset (Fin (s * w))) j = ∅ := by
      ext i
      simp only [mem_tribePart, notMem_empty]
    simp only [hpart, ↓reduceIte]
    rw [fourierCoeff_one_sub_bitVal_tribes_empty, abs_of_nonneg (pow_nonneg hq s), prod_const,
      card_univ, Fintype.card_fin]
  · rw [fourierCoeff_one_sub_bitVal_tribes_of_ne_empty hT, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hq _)]
    set k := #{j : Fin s | tribePart T j ≠ ∅}
    rw [prod_ite, prod_const, prod_const]
    have hk' : #({j : Fin s | ¬tribePart T j = ∅} : Finset (Fin s)) = k := rfl
    have hk : #({j : Fin s | tribePart T j = ∅} : Finset (Fin s)) = s - k := by
      have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
        (fun j => tribePart T j = ∅)
      rw [card_univ, Fintype.card_fin, hk'] at hsum
      omega
    rw [hk, hk', mul_comm k w, pow_mul, mul_comm]

/-- Equivalence splitting a coordinate subset of `Fin (s * w)` into its parts across the `s`
tribes of width `w`. -/
private def tribePartsEquiv (w s : ℕ) : Finset (Fin (s * w)) ≃ (Fin s → Finset (Fin w)) where
  toFun T j := tribePart T j
  invFun U := univ.filter fun k => (finProdFinEquiv.symm k).snd ∈ U (finProdFinEquiv.symm k).fst
  left_inv T := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_tribePart, Prod.mk.eta,
      Equiv.apply_symm_apply]
  right_inv U := by
    funext j
    ext i
    simp only [mem_tribePart, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]

/-- Single-tribe sum `∑ A : Finset (Fin w), z ^ #A = (1 + z) ^ w`. -/
private theorem sum_pow_card_finset (w : ℕ) (z : ℝ) :
    ∑ A : Finset (Fin w), z ^ #A = (1 + z) ^ w := by
  have h := prod_one_add (s := (univ : Finset (Fin w))) (f := fun _ => z)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  refine sum_congr (by ext A; simp only [mem_univ, mem_powerset, subset_univ]) fun A _ => ?_
  rw [prod_const]

/-- **Generating polynomial of the level-`k` Fourier `L₁` weights of `1 - Tribes_{w,s}`**:
`∑_{k=0}^{s w} L_{1,k}(1 - Tribes_{w,s}) z ^ k =
(1 - 2 ^ (-w) + 2 ^ (-w) ((1 + z) ^ w - 1)) ^ s`. -/
theorem sum_fourierLevelL1_one_sub_bitVal_tribes_mul_pow (w s : ℕ) (z : ℝ) :
    ∑ k ∈ range (s * w + 1),
        fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w s x)) k * z ^ k =
      (1 - (2⁻¹ : ℝ) ^ w + (2⁻¹ : ℝ) ^ w * ((1 + z) ^ w - 1)) ^ s := by
  have hfib :
      ∑ k ∈ range (s * w + 1),
          fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w s x)) k * z ^ k =
        ∑ T : Finset (Fin (s * w)),
          |fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T| * z ^ #T := by
    simp_rw [fourierLevelL1, sum_mul]
    rw [← sum_fiberwise_of_maps_to (g := Finset.card)
      (fun T _ => mem_range.2 (Nat.lt_succ_of_le (by
        simpa only [Fintype.card_fin] using card_le_univ T)))]
    refine sum_congr rfl fun k _ => sum_congr rfl fun T hT => ?_
    rw [(mem_filter.1 hT).2]
  rw [hfib]
  have hprod_term (T : Finset (Fin (s * w))) :
      |fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T| * z ^ #T =
        ∏ j : Fin s,
          (if tribePart T j = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) *
            z ^ #(tribePart T j) := by
    rw [abs_fourierCoeff_one_sub_bitVal_tribes, card_eq_sum_card_tribePart T,
      ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  simp_rw [hprod_term]
  rw [Fintype.sum_equiv (tribePartsEquiv w s)
    (fun T => ∏ j : Fin s,
      (if tribePart T j = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) * z ^ #(tribePart T j))
    (fun U : Fin s → Finset (Fin w) =>
      ∏ j : Fin s, (if U j = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) * z ^ #(U j))
    (fun _ => rfl)]
  rw [← Fintype.prod_sum (fun (_ : Fin s) (A : Finset (Fin w)) =>
    (if A = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) * z ^ #A)]
  have hblock :
      ∑ A : Finset (Fin w),
          (if A = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) * z ^ #A =
        1 - (2⁻¹ : ℝ) ^ w + (2⁻¹ : ℝ) ^ w * ((1 + z) ^ w - 1) := by
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin w)))]
    simp only [↓reduceIte, card_empty, pow_zero, mul_one]
    have herase :
        ∑ A ∈ (univ : Finset (Finset (Fin w))).erase ∅,
            (if A = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) * z ^ #A =
          (2⁻¹ : ℝ) ^ w * ∑ A ∈ (univ : Finset (Finset (Fin w))).erase ∅, z ^ #A := by
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [ite_eq_right (mem_erase.1 hA).1]
    rw [herase]
    have hall : (1 : ℝ) + ∑ A ∈ (univ : Finset (Finset (Fin w))).erase ∅, z ^ #A =
        (1 + z) ^ w := by
      rw [← sum_pow_card_finset w z, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin w)))]
      simp only [card_empty, pow_zero]
    rw [show ∑ A ∈ (univ : Finset (Finset (Fin w))).erase ∅, z ^ #A = (1 + z) ^ w - 1 by linarith]
  simp_rw [hblock]
  rw [prod_const, card_univ, Fintype.card_fin]

/-- **Theorem 4(1) exact equality on `Tribes_{w,s}`**:
`∑ T, |(1 - Tribes_{w,s})^(T)| = (2 * (1 - 2 ^ (-w))) ^ s`. -/
theorem sum_abs_fourierCoeff_one_sub_bitVal_tribes (w s : ℕ) :
    ∑ T, |fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T| =
      (2 * (1 - (2⁻¹ : ℝ) ^ w)) ^ s := by
  have h := sum_fourierLevelL1_one_sub_bitVal_tribes_mul_pow w s 1
  have hlhs :
      ∑ T, |fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T| =
        ∑ k ∈ range (s * w + 1),
          fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w s x)) k * (1 : ℝ) ^ k := by
    simp only [one_pow, mul_one, fourierLevelL1]
    exact (sum_fiberwise_of_maps_to (g := Finset.card)
      (fun T _ => mem_range.2 (Nat.lt_succ_of_le (by
        simpa only [Fintype.card_fin] using card_le_univ T)))
      (fun T => |fourierCoeff (fun x => 1 - bitVal ℝ (tribes w s x)) T|)).symm
  rw [hlhs, h]
  congr 1
  have h2 : (2⁻¹ : ℝ) ^ w * (1 + 1) ^ w = 1 := by
    rw [← mul_pow]
    norm_num
  linarith

/-- At the optimal radius `z = 2 ^ (1 / w) - 1`, the level-`k` Fourier `L₁` generating polynomial
of `1 - Tribes_{w,s}` equals `1` identically. -/
theorem sum_fourierLevelL1_tribes_at_opt {w : ℕ} (hw : 1 ≤ w) (s : ℕ) :
    ∑ k ∈ range (s * w + 1),
        fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w s x)) k *
          ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) ^ k = 1 := by
  rw [sum_fourierLevelL1_one_sub_bitVal_tribes_mul_pow]
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpow : (1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ w = 2 := by
    rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [one_div_mul_cancel hw0, Real.rpow_one]
  rw [hpow]
  norm_num

/-! ### Sharp exponential base comparison `(2 ^ (1 / w) - 1)⁻¹ > w / ln 2 - 1 / 2` -/

/-- For every integer `w ≥ 1`, `w / ln 2 - 1 / 2 < (2 ^ (1 / w) - 1)⁻¹`. -/
theorem div_log_two_sub_half_lt_inv_two_rpow_sub_one {w : ℕ} (hw : 1 ≤ w) :
    (w : ℝ) / Real.log 2 - 1 / 2 < ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ := by
  set x : ℝ := Real.log 2 / w
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hx_pos : 0 < x := div_pos hlog2_pos hw_pos
  have hexp_eq : (2 : ℝ) ^ ((1 : ℝ) / w) = Real.exp x := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    simp only [x, mul_one_div]
  rw [hexp_eq]
  have hexp_gt_one : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx_pos
  have hdenom_pos : 0 < Real.exp x - 1 := sub_pos.2 hexp_gt_one
  let h : ℝ → ℝ := fun t => t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
  have hderiv (t : ℝ) : HasDerivAt h ((t - 1) * Real.exp t + 1) t := by
    have h1 : HasDerivAt (fun s => s * (Real.exp s + 1))
        (1 * (Real.exp t + 1) + t * (Real.exp t + 0)) t :=
      (hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add (hasDerivAt_const t 1))
    have h2 : HasDerivAt (fun s => 2 * (Real.exp s - 1)) (2 * (Real.exp t - 0)) t :=
      ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).const_mul 2
    convert h1.sub h2 using 1
    ring
  have hstrict : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have hneg : -t + 1 < Real.exp (-t) := Real.add_one_lt_exp (neg_ne_zero.2 ht.ne')
      have hpos : 0 < Real.exp t := Real.exp_pos t
      have hfac : (t - 1) * Real.exp t + 1 = Real.exp t * ((t - 1) + Real.exp (-t)) := by
        rw [mul_add, mul_comm (Real.exp t) (t - 1), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hfac]
      exact mul_pos hpos (by linarith)
  have hh0 : h 0 = 0 := by
    simp only [h, zero_mul, Real.exp_zero, sub_self, mul_zero]
  have hhx : 0 < h x := by
    rw [← hh0]
    exact hstrict (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx_pos.le) hx_pos
  have hxinv : (w : ℝ) / Real.log 2 = x⁻¹ := by
    simp only [x, inv_div]
  rw [hxinv, ← one_div (Real.exp x - 1), lt_div_iff₀ hdenom_pos]
  have hmul : (x⁻¹ - 1 / 2) * (Real.exp x - 1) < 1 ↔
      (2 - x) * (Real.exp x - 1) < 2 * x := by
    have h1 : (x⁻¹ - 1 / 2) * (Real.exp x - 1) = (2 - x) * (Real.exp x - 1) / (2 * x) := by
      field_simp
    rw [h1, div_lt_one (by linarith)]
  rw [hmul]
  dsimp only [h] at hhx
  linarith

/-! ### Exact per-level decomposition of `Tribes_{w,s}` by active tribes -/

/-- The number of tuples of `r` nonempty subsets of `Fin w` whose cardinalities sum to `k`,
equivalently `[z^k] ((1 + z) ^ w - 1) ^ r`. -/
private def nonemptyCardCount (w : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | r + 1, k =>
      ∑ m ∈ range (k + 1), (if 1 ≤ m ∧ m ≤ w then Nat.choose w m else 0) *
        nonemptyCardCount w r (k - m)

/-- Combinatorial interpretation of `nonemptyCardCount w r k`: the number of `r`-tuples of
nonempty subsets of `Fin w` whose total cardinality is `k`. -/
private theorem card_nonempty_finset_tuples (w r k : ℕ) :
    #{V : Fin r → Finset (Fin w) | (∀ j, V j ≠ ∅) ∧ ∑ j, #(V j) = k} =
      nonemptyCardCount w r k := by
  induction r generalizing k with
  | zero =>
    simp only [nonemptyCardCount, Fin.sum_univ_zero, IsEmpty.forall_iff, true_and]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left rfl, filter_true_of_mem (fun _ _ => rfl), card_univ, Fintype.card_unique]
    · rw [ite_eq_right hk]
      have hne : ∀ _ : Fin 0 → Finset (Fin w), ¬(0 = k) := fun _ h => hk h.symm
      rw [filter_false_of_mem (fun x _ => hne x), card_empty]
  | succ r ih =>
    simp only [nonemptyCardCount]
    set S := (univ : Finset (Fin (r + 1) → Finset (Fin w))).filter
      fun V => (∀ j, V j ≠ ∅) ∧ ∑ j, #(V j) = k
    have hsub : S.filter (fun V => #(V 0) ∈ range (k + 1)) = S := by
      refine filter_true_of_mem fun V hV => mem_range.2 ?_
      have hsum : ∑ j : Fin (r + 1), #(V j) = k := (mem_filter.1 hV).2.2
      rw [Fin.sum_univ_succ] at hsum
      omega
    rw [← hsub, ← sum_card_fiberwise_eq_card_filter (s := S) (t := range (k + 1))
      (g := fun V => #(V 0))]
    refine sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hm)
    by_cases hmw : 1 ≤ m ∧ m ≤ w
    · rw [ite_eq_left hmw, ← ih (k - m)]
      set L := (univ : Finset (Finset (Fin w))).filter fun A => #A = m
      set R := (univ : Finset (Fin r → Finset (Fin w))).filter
        fun W => (∀ j, W j ≠ ∅) ∧ ∑ j, #(W j) = k - m
      have hcardL : #L = Nat.choose w m := by
        have hL : L = (univ : Finset (Fin w)).powersetCard m := by
          ext A
          simp only [L, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
        rw [hL, card_powersetCard, card_univ, Fintype.card_fin]
      rw [← hcardL, ← card_product]
      refine Finset.card_bij (fun V _ => (V 0, fun j => V j.succ)) ?_ ?_ ?_
      · intro V hV
        obtain ⟨hVS, hV0⟩ := mem_filter.1 hV
        obtain ⟨hVne, hVsum⟩ := (mem_filter.1 hVS).2
        rw [Fin.sum_univ_succ, hV0] at hVsum
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hV0⟩,
          mem_filter.2 ⟨mem_univ _, fun j => hVne j.succ, by dsimp only; omega⟩⟩
      · intro V₁ _ V₂ _ h
        funext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) j'
      · intro p hp
        obtain ⟨hA, hW⟩ := mem_product.1 hp
        have hAcard : #p.fst = m := (mem_filter.1 hA).2
        obtain ⟨hWne, hWsum⟩ := (mem_filter.1 hW).2
        refine ⟨Fin.cons p.fst p.snd, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun j' => hWne j') j
          exact (card_pos.1 (by simp only [Fin.cons_zero, hAcard]; omega)).ne_empty
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hAcard, hWsum]
          omega
        · exact hAcard
        · exact Prod.ext rfl (funext fun _ => rfl)
    · rw [ite_eq_right hmw, zero_mul]
      refine card_eq_zero.2 (eq_empty_of_forall_notMem fun V hV => ?_)
      obtain ⟨hVS, hV0⟩ := mem_filter.1 hV
      have hne : V 0 ≠ ∅ := (mem_filter.1 hVS).2.1 0
      have h1 : 1 ≤ m := by rw [← hV0]; exact card_pos.2 (ne_empty_iff_nonempty.1 hne)
      have h2 : m ≤ w := by
        rw [← hV0]
        simpa only [Fintype.card_fin] using card_le_univ (V 0)
      exact hmw ⟨h1, h2⟩

private theorem card_tribeTuples_with_support (w s k : ℕ) (J : Finset (Fin s)) :
    #(((univ : Finset (Fin s → Finset (Fin w))).filter fun U => (∑ j, #(U j)) = k).filter
        fun U => (univ.filter fun j => U j ≠ ∅) = J) = nonemptyCardCount w #J k := by
  rw [← card_nonempty_finset_tuples]
  let e := J.equivFin
  refine Finset.card_bij (fun U _ => fun i : Fin #J => U (e.symm i).val) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hUF, hsup⟩ := mem_filter.1 hU
    have hmem (j : Fin s) : U j ≠ ∅ ↔ j ∈ J := by rw [← hsup, mem_filter]; simp
    refine mem_filter.2 ⟨mem_univ _, fun i => (hmem (e.symm i).val).2 (e.symm i).property, ?_⟩
    have hsumJ : ∑ j ∈ J, #(U j) = k := by
      rw [← (mem_filter.1 hUF).2]
      exact sum_subset (subset_univ J) fun j _ hj => by
        rw [show U j = ∅ by by_contra hne; exact hj ((hmem j).1 hne), card_empty]
    rw [← hsumJ, ← sum_attach J (fun j => #(U j))]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  · intro U₁ hU₁ U₂ hU₂ h
    funext j
    by_cases hj : j ∈ J
    · simpa only [Equiv.symm_apply_apply] using congrFun h (e ⟨j, hj⟩)
    · have h1 : U₁ j = ∅ := by
        by_contra hne; exact hj ((mem_filter.1 hU₁).2 ▸ mem_filter.2 ⟨mem_univ j, hne⟩)
      have h2 : U₂ j = ∅ := by
        by_contra hne; exact hj ((mem_filter.1 hU₂).2 ▸ mem_filter.2 ⟨mem_univ j, hne⟩)
      rw [h1, h2]
  · intro V hV
    obtain ⟨hVne, hVsum⟩ := (mem_filter.1 hV).2
    let U : Fin s → Finset (Fin w) := fun j => if hj : j ∈ J then V (e ⟨j, hj⟩) else ∅
    have hsupU : (univ.filter fun j => U j ≠ ∅) = J := by
      ext j; simp only [mem_filter, mem_univ, true_and, U]
      by_cases hj : j ∈ J
      · simp only [hj, dite_true, iff_true]; exact hVne (e ⟨j, hj⟩)
      · simp only [hj, dite_false, ne_eq, not_true_eq_false]
    have hsumU : ∑ j, #(U j) = k := by
      rw [← sum_subset (subset_univ J) (fun j _ hj => by simp only [U, hj, dite_false, card_empty]),
        ← sum_attach J (fun j => #(U j))]
      calc ∑ j ∈ J.attach, #(U j.val)
          = ∑ j : {j // j ∈ J}, #(V (e j)) :=
            sum_congr rfl fun j _ => by simp only [U, j.property, dite_true]
        _ = ∑ i : Fin #J, #(V i) := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = k := hVsum
    refine ⟨U, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hsumU⟩, hsupU⟩, funext fun i => ?_⟩
    simp only [U, (e.symm i).property, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- **Exact expansion of `L_{1,k}(1 - Tribes_{w,s})`** grouped by the number `r` of active
tribes. -/
private theorem fourierLevelL1_one_sub_bitVal_tribes (w s k : ℕ) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w s x)) k =
      ∑ r ∈ range (s + 1),
        (Nat.choose s r : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ r * (1 - (2⁻¹ : ℝ) ^ w) ^ (s - r) *
          (nonemptyCardCount w r k : ℝ) := by
  have hL1 :
      fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w s x)) k =
        ∑ U : Fin s → Finset (Fin w) with (∑ j, #(U j)) = k,
          ∏ j : Fin s, if U j = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w := by
    rw [fourierLevelL1]
    refine Finset.sum_bij (fun T _ => fun j => tribePart T j) ?_
      (fun _ _ _ _ h => (tribePartsEquiv w s).injective h) ?_
      (fun T _ => abs_fourierCoeff_one_sub_bitVal_tribes w s T)
    · intro T hT
      exact mem_filter.2 ⟨mem_univ _, by rw [← card_eq_sum_card_tribePart, (mem_filter.1 hT).2]⟩
    · intro U hU
      refine ⟨(tribePartsEquiv w s).symm U, mem_filter.2 ⟨mem_univ _, ?_⟩,
        (tribePartsEquiv w s).apply_symm_apply U⟩
      rw [card_eq_sum_card_tribePart]
      simpa only [show ∀ j, tribePart ((tribePartsEquiv w s).symm U) j = U j from
        fun j => congrFun ((tribePartsEquiv w s).apply_symm_apply U) j] using (mem_filter.1 hU).2
  rw [hL1]
  set F := (univ : Finset (Fin s → Finset (Fin w))).filter fun U => (∑ j, #(U j)) = k
  rw [← sum_fiberwise_of_maps_to (s := F) (t := (univ : Finset (Finset (Fin s))))
    (g := fun U => univ.filter fun j => U j ≠ ∅) (fun _ _ => mem_univ _)]
  have hJ (J : Finset (Fin s)) :
      ∑ U ∈ F with (univ.filter fun j => U j ≠ ∅) = J,
          (∏ j : Fin s, if U j = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) =
        ((2⁻¹ : ℝ) ^ w) ^ #J * (1 - (2⁻¹ : ℝ) ^ w) ^ (s - #J) *
          (nonemptyCardCount w #J k : ℝ) := by
    have hconst :
        ∀ U ∈ F.filter (fun U => (univ.filter fun j => U j ≠ ∅) = J),
          (∏ j : Fin s, if U j = ∅ then 1 - (2⁻¹ : ℝ) ^ w else (2⁻¹ : ℝ) ^ w) =
            ((2⁻¹ : ℝ) ^ w) ^ #J * (1 - (2⁻¹ : ℝ) ^ w) ^ (s - #J) := fun U hU => by
      have hne_card : #({j : Fin s | ¬U j = ∅} : Finset (Fin s)) = #J := by
        simpa only [ne_eq] using congrArg Finset.card (mem_filter.1 hU).2
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin s))) (fun j => U j = ∅)
      rw [card_univ, Fintype.card_fin, hne_card] at htot
      rw [prod_ite, prod_const, prod_const, hne_card,
        show #({j : Fin s | U j = ∅}) = s - #J by omega, mul_comm]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_comm, card_tribeTuples_with_support]
  simp_rw [hJ]
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (fun J _ => mem_range.2
    (Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using card_le_univ J)))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_congr rfl fun J hJ' => by rw [(mem_filter.1 hJ').2], sum_const, nsmul_eq_mul]
  have heq : ((univ : Finset (Finset (Fin s))).filter fun J => #J = r) =
      (univ : Finset (Fin s)).powersetCard r := by
    ext J; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  rw [heq, card_powersetCard, card_univ, Fintype.card_fin]; ring

/-- Any fixed positive-integer composition `a : Fin r → ℕ` summing to `k` contributes
`∏ j, C(w, a j)` to `nonemptyCardCount w r k`. -/
private theorem prod_choose_le_nonemptyCardCount {w r k : ℕ} (a : Fin r → ℕ)
    (ha : ∀ j, 1 ≤ a j) (hsum : ∑ j, a j = k) :
    ∏ j : Fin r, Nat.choose w (a j) ≤ nonemptyCardCount w r k := by
  rw [← card_nonempty_finset_tuples]
  have hsub :
      (univ : Finset (Fin r → Finset (Fin w))).filter (fun V => ∀ j, #(V j) = a j) ⊆
        (univ : Finset (Fin r → Finset (Fin w))).filter
          (fun V => (∀ j, V j ≠ ∅) ∧ ∑ j, #(V j) = k) := by
    intro V hV
    have hVa : ∀ j, #(V j) = a j := (mem_filter.1 hV).2
    refine mem_filter.2 ⟨mem_univ _, fun j => ?_, ?_⟩
    · exact (card_pos.1 (by have := ha j; rw [hVa j]; omega)).ne_empty
    · simp_rw [hVa]
      exact hsum
  refine le_trans ?_ (card_le_card hsub)
  have hpi :
      ((univ : Finset (Fin r → Finset (Fin w))).filter (fun V => ∀ j, #(V j) = a j)) =
        Fintype.piFinset (fun j : Fin r => (univ : Finset (Fin w)).powersetCard (a j)) := by
    ext V
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard, subset_univ]
  rw [hpi, Fintype.card_piFinset]
  refine le_of_eq (prod_congr rfl fun j _ => ?_)
  rw [card_powersetCard, card_univ, Fintype.card_fin]

/-! ### Theorem 4(2): Balanced `Tribes_w` doubly exponential and degree-`w` lower bounds -/

/-- **Theorem 4(2) (doubly exponential total `L₁` norm of balanced `Tribes_w`)**:
`(1 / 2) * 2 ^ tribesSize w ≤ ∑ T, |(1 - Tribes_{w, tribesSize w})^(T)|`. -/
theorem half_mul_two_pow_tribesSize_le_sum_abs_fourierCoeff (w : ℕ) :
    (1 / 2 : ℝ) * 2 ^ tribesSize w ≤
      ∑ T, |fourierCoeff (fun x => 1 - bitVal ℝ (tribes w (tribesSize w) x)) T| := by
  rw [sum_abs_fourierCoeff_one_sub_bitVal_tribes, mul_pow, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (one_div_two_le_pow_tribesSize w) (by positivity)

/-- Elementary binomial lower bound `(w / m) ^ m ≤ C(w, m)` for `1 ≤ m ≤ w`. -/
private theorem div_pow_le_choose {w m : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w) :
    ((w : ℝ) / m) ^ m ≤ (Nat.choose w m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hchoose_eq : (Nat.choose w m : ℝ) * (m.factorial : ℝ) = (Nat.descFactorial w m : ℝ) := by
    exact_mod_cast (mul_comm (Nat.choose w m) m.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose w m).symm
  have hdesc_w : (Nat.descFactorial w m : ℝ) = ∏ i ∈ range m, ((w : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    have hi_le : i ≤ w := (mem_range.1 hi).le.trans hmw
    rw [Nat.cast_sub hi_le]
  have hdesc_m : (m.factorial : ℝ) = ∏ i ∈ range m, ((m : ℝ) - i) := by
    rw [← Nat.descFactorial_self m, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (mem_range.1 hi).le]
  have hrew : ((w : ℝ) / m) ^ m = ∏ _i ∈ range m, ((w : ℝ) / m) := by
    rw [prod_const, card_range]
  have hchoose_div : (Nat.choose w m : ℝ) = (Nat.descFactorial w m : ℝ) / (m.factorial : ℝ) := by
    rw [← hchoose_eq, mul_div_cancel_right₀ _ hfac_pos.ne']
  rw [hrew, hchoose_div, hdesc_w, hdesc_m, ← prod_div_distrib]
  have hterm : ∀ i ∈ range m, (w : ℝ) / m ≤ ((w : ℝ) - i) / ((m : ℝ) - i) := by
    intro i hi
    have him : (i : ℝ) < m := Nat.cast_lt.2 (mem_range.1 hi)
    have hdenom : 0 < (m : ℝ) - i := sub_pos.2 him
    rw [div_le_div_iff₀ hm_pos hdenom]
    have hmw' : (m : ℝ) ≤ w := Nat.cast_le.2 hmw
    nlinarith
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm

/-- Honest lower bound on `tribesSize w`: `(ln 2) * 2 ^ w - 2 < tribesSize w` for `w ≥ 1`. -/
private theorem log_two_mul_two_pow_sub_two_lt_tribesSize {w : ℕ} (hw : 1 ≤ w) :
    Real.log 2 * (2 : ℝ) ^ w - 2 < (tribesSize w : ℝ) := by
  set u : ℝ := (2⁻¹ : ℝ) ^ w
  have hu_pos : 0 < u := by positivity
  have hu_lt_one : u < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h1u_pos : 0 < 1 - u := sub_pos.2 hu_lt_one
  have hlt := pow_tribesSize_add_one_lt_one_div_two w
  have hlog : Real.log ((1 - u) ^ (tribesSize w + 1)) < Real.log (1 / 2) :=
    Real.log_lt_log (pow_pos h1u_pos _) hlt
  rw [Real.log_pow, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
  have hneg_log : -Real.log (1 - u) ≤ u / (1 - u) := by
    have hinv : -Real.log (1 - u) = Real.log (1 - u)⁻¹ := (Real.log_inv (1 - u)).symm
    rw [hinv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.2 h1u_pos)).trans_eq ?_
    field_simp
    ring
  have hmul : Real.log 2 < ((tribesSize w : ℝ) + 1) * (u / (1 - u)) := by
    have h1 : Real.log 2 < ((tribesSize w : ℝ) + 1) * (-Real.log (1 - u)) := by
      push_cast at hlog
      linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left hneg_log (by positivity))
  have hratio : (1 - u) / u = (2 : ℝ) ^ w - 1 := by
    rw [sub_div, div_self hu_pos.ne']
    simp only [u, one_div, inv_pow, inv_inv]
  have hmul2 : Real.log 2 * ((2 : ℝ) ^ w - 1) < (tribesSize w : ℝ) + 1 := by
    have hpos : 0 < (1 - u) / u := div_pos h1u_pos hu_pos
    have hstep := mul_lt_mul_of_pos_right hmul hpos
    rw [mul_assoc, div_mul_div_cancel₀ h1u_pos.ne', div_self hu_pos.ne', mul_one, hratio] at hstep
    exact hstep
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    linarith
  linarith

/-- Helper: `6 * w ≤ 2 ^ w` for all `w ≥ 6`. -/
private theorem six_mul_le_two_pow {w : ℕ} (hw : 6 ≤ w) : 6 * w ≤ 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem choose_mul_two_inv_pow_ge_of_balanced {w r s : ℕ} (hr_pos : 0 < r) (hr_le_w : r ≤ w)
    (hr_lt_s : r < s) (hlogw_pos : 0 < Real.log w) (hr_fl : (r : ℝ) ≤ (w : ℝ) / Real.log w)
    (hs_sub_r_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ w ≤ (s : ℝ) - r) :
    ((2 * Real.exp 1)⁻¹ : ℝ) ^ w ≤ (Nat.choose s r : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ r := by
  have hch_nat : (s - r) ^ r ≤ Nat.choose s r * r.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc (s - r) ^ r = ∏ _i ∈ range r, (s - r) := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range r, (s - i) :=
          prod_le_prod fun i hi => Nat.sub_le_sub_left (mem_range.1 hi).le s
  have hch_real : (((s : ℝ) - r) / r) ^ r ≤ (Nat.choose s r : ℝ) := by
    have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have hch' : ((s : ℝ) - r) ^ r ≤ (Nat.choose s r : ℝ) * (r.factorial : ℝ) := by
      rw [← Nat.cast_sub hr_lt_s.le]; exact_mod_cast hch_nat
    rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.2 hr_pos) r)]
    exact hch'.trans (mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _))
  have hstep1 : ((2 * (r : ℝ))⁻¹) ^ r ≤ (Nat.choose s r : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ r := by
    have hratio : (2 * (r : ℝ))⁻¹ ≤ ((s : ℝ) - r) / r * (2⁻¹ : ℝ) ^ w := by
      have hr_cast_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr_pos
      rw [inv_pow, mul_comm (((s : ℝ) - r) / r), inv_mul_eq_div, div_div,
        ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) hratio r).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hch_real (by positivity))
  have h2r_le : (2 * (r : ℝ)) ^ r ≤ (2 * Real.exp 1) ^ w := by
    rw [mul_pow, mul_pow]
    refine mul_le_mul (pow_le_pow_right₀ one_le_two hr_le_w) ?_ (by positivity) (by positivity)
    have hmul_log : (r : ℝ) * Real.log r ≤ w := by
      calc (r : ℝ) * Real.log r
          ≤ (r : ℝ) * Real.log w := mul_le_mul_of_nonneg_left
              (Real.log_le_log (Nat.cast_pos.2 hr_pos) (Nat.cast_le.2 hr_le_w)) (by positivity)
        _ ≤ ((w : ℝ) / Real.log w) * Real.log w := mul_le_mul_of_nonneg_right hr_fl hlogw_pos.le
        _ = w := div_mul_cancel₀ _ hlogw_pos.ne'
    rw [← Real.rpow_natCast (r : ℝ) r, Real.rpow_def_of_pos (Nat.cast_pos.2 hr_pos),
      ← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.2 (by linarith)
  exact (show ((2 * Real.exp 1)⁻¹ : ℝ) ^ w ≤ ((2 * (r : ℝ))⁻¹) ^ r by
    rw [inv_pow, inv_pow]; exact inv_anti₀ (by positivity) h2r_le).trans hstep1

private theorem nonemptyCardCount_ge_div_log_pow {w r : ℕ} (hr_ge3 : 3 ≤ r) (hr_le_w : r ≤ w)
    (hlogw_pos : 0 < Real.log w) (hr_gt : (w : ℝ) / (2 * Real.log w) ≤ (r : ℝ)) :
    ((w : ℝ) / (2 * Real.log w + 1)) ^ w ≤ (nonemptyCardCount w r w : ℝ) := by
  have hr_pos : 0 < r := by omega
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
  set q := w / r; set d := w % r
  have hq_pos : 1 ≤ q := Nat.div_pos hr_le_w hr_pos
  have hd_lt : d < r := Nat.mod_lt w hr_pos
  let a : Fin r → ℕ := fun j => if j.val < d then q + 1 else q
  have ha_ge1 (j : Fin r) : 1 ≤ a j := by dsimp only [a]; split_ifs <;> omega
  have ha_le_w (j : Fin r) : a j ≤ w := by
    have : 3 * q ≤ w := (Nat.mul_le_mul_right q hr_ge3).trans (Nat.mul_div_le w r)
    dsimp only [a]; split_ifs <;> omega
  have ha_sum : ∑ j : Fin r, a j = w := by
    have hsplit : ∑ j : Fin r, a j =
        ∑ _j : Fin r, q + ∑ j : Fin r, if j.val < d then 1 else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by dsimp only [a]; split_ifs <;> omega
    have heq : (univ : Finset (Fin r)).filter (fun j => j.val < d) =
        (univ : Finset (Fin d)).map ⟨fun i => ⟨i.val, lt_trans i.isLt hd_lt⟩,
          fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [hsplit, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_boole, Nat.cast_id,
      heq, card_map, card_univ, Fintype.card_fin, Nat.div_add_mod]
  have hq_le_log : (q : ℝ) ≤ 2 * Real.log w := by
    have hqr : (q : ℝ) ≤ (w : ℝ) / r := by
      rw [le_div_iff₀ (Nat.cast_pos.2 hr_pos)]; exact_mod_cast Nat.div_mul_le_self w r
    exact hqr.trans
      ((div_le_div_of_nonneg_left hw_pos.le (by positivity) hr_gt).trans_eq (by field_simp))
  have hcount : ∏ j : Fin r, (Nat.choose w (a j) : ℝ) ≤ (nonemptyCardCount w r w : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast prod_choose_le_nonemptyCardCount a ha_ge1 ha_sum
  refine le_trans ?_ hcount
  calc ((w : ℝ) / (2 * Real.log w + 1)) ^ w
      = ∏ j : Fin r, ((w : ℝ) / (2 * Real.log w + 1)) ^ a j := by
        rw [prod_pow_eq_pow_sum, ha_sum]
    _ ≤ ∏ j : Fin r, (Nat.choose w (a j) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
          have haj_le : (a j : ℝ) ≤ 2 * Real.log w + 1 := by
            have h2 : (a j : ℝ) ≤ (q : ℝ) + 1 := by
              exact_mod_cast (show a j ≤ q + 1 by dsimp only [a]; split_ifs <;> omega)
            linarith
          have hbase := div_le_div_of_nonneg_left hw_pos.le
            (Nat.cast_pos.2 (by have := ha_ge1 j; omega)) haj_le
          exact (pow_le_pow_left₀ (by positivity) hbase (a j)).trans
            (div_pow_le_choose (ha_ge1 j) (ha_le_w j))

/-- **Theorem 4(2) (degree-`w` truncation lower bound for balanced `Tribes_w`)**:
for every `w ≥ 6`,
`(1 / 2) * (w / (2 e (2 ln w + 1))) ^ w ≤ L_{1,w}(1 - Tribes_{w, tribesSize w})`. -/
theorem fourierLevelL1_balanced_tribes_ge {w : ℕ} (hw : 6 ≤ w) :
    (1 / 2 : ℝ) * ((w : ℝ) / (2 * Real.exp 1 * (2 * Real.log w + 1))) ^ w ≤
      fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w (tribesSize w) x)) w := by
  set s := tribesSize w
  set r := ⌊(w : ℝ) / Real.log w⌋₊
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
  have hw6 : (6 : ℝ) ≤ w := Nat.cast_le.2 hw
  have hexp_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog6_gt : (3 / 2 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
    have h3 : Real.exp 1 ^ 3 < 36 :=
      (pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    nlinarith [Real.exp_pos (3 / 2)]
  have hlog6_lt : Real.log 6 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlogw_gt : (3 / 2 : ℝ) < Real.log w :=
    hlog6_gt.trans_le (Real.log_le_log (by norm_num) hw6)
  have hlogw_pos : 0 < Real.log w := by linarith
  have hlogw_le_div3 : Real.log w ≤ (w : ℝ) / 3 := by
    have hsplit : Real.log w = Real.log 6 + Real.log ((w : ℝ) / 6) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < w / 6 by positivity)]
  have hr_ge3 : 3 ≤ r := Nat.le_floor (by rw [le_div_iff₀ hlogw_pos]; norm_num; linarith)
  have hr_le_sub3 : r ≤ w - 3 := by
    have hlt : (w : ℝ) / Real.log w < ((w - 2 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hlogw_pos, Nat.cast_sub (by omega : 2 ≤ w), Nat.cast_ofNat]; nlinarith
    have := (Nat.floor_lt (by positivity)).2 hlt; omega
  have hr_le_w : r ≤ w := by omega
  have hs_sub_r_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ w ≤ (s : ℝ) - r := by
    have hs_gt := log_two_mul_two_pow_sub_two_lt_tribesSize (w := w) (by omega)
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2w : (6 * w : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast six_mul_le_two_pow hw
    have hr_cast : (r : ℝ) ≤ (w : ℝ) - 3 := by
      have h := Nat.cast_le (α := ℝ).2 hr_le_sub3
      rwa [Nat.cast_sub (by omega : 3 ≤ w), Nat.cast_ofNat] at h
    nlinarith
  have hr_lt_s : r < s := Nat.cast_lt (α := ℝ).1 (by
    have : (0 : ℝ) < (s : ℝ) - r := lt_of_lt_of_le (by positivity) hs_sub_r_ge; linarith)
  have hr_gt : (w : ℝ) / (2 * Real.log w) ≤ (r : ℝ) := by
    have hfl : (w : ℝ) / Real.log w - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (3 : ℝ) ≤ (w : ℝ) / Real.log w := by rw [le_div_iff₀ hlogw_pos]; linarith
    have hhalf : (w : ℝ) / (2 * Real.log w) = ((w : ℝ) / Real.log w) / 2 := by ring
    linarith
  have hq0 : 0 ≤ 1 - (2⁻¹ : ℝ) ^ w := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  rw [fourierLevelL1_one_sub_bitVal_tribes]
  refine le_trans ?_ (single_le_sum (f := fun j => (Nat.choose s j : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ j *
    (1 - (2⁻¹ : ℝ) ^ w) ^ (s - j) * (nonemptyCardCount w j w : ℝ)) (fun _ _ => by positivity)
    (mem_range.2 (Nat.lt_succ_of_lt hr_lt_s)))
  have hfac1 : (1 / 2 : ℝ) ≤ (1 - (2⁻¹ : ℝ) ^ w) ^ (s - r) :=
    (one_div_two_le_pow_tribesSize w).trans
      (pow_le_pow_of_le_one hq0 (sub_le_self _ (by positivity)) (Nat.sub_le s r))
  have hfac2 := choose_mul_two_inv_pow_ge_of_balanced (by omega) hr_le_w hr_lt_s hlogw_pos
    (Nat.floor_le (by positivity)) hs_sub_r_ge
  have hfac3 := nonemptyCardCount_ge_div_log_pow hr_ge3 hr_le_w hlogw_pos hr_gt
  calc (1 / 2 : ℝ) * ((w : ℝ) / (2 * Real.exp 1 * (2 * Real.log w + 1))) ^ w
      = ((2 * Real.exp 1)⁻¹ : ℝ) ^ w * (1 / 2 : ℝ) * ((w : ℝ) / (2 * Real.log w + 1)) ^ w := by
        rw [show (w : ℝ) / (2 * Real.exp 1 * (2 * Real.log w + 1)) =
          (2 * Real.exp 1)⁻¹ * ((w : ℝ) / (2 * Real.log w + 1)) by field_simp, mul_pow]; ring
    _ ≤ ((Nat.choose s r : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ r) * (1 - (2⁻¹ : ℝ) ^ w) ^ (s - r) *
          (nonemptyCardCount w r w : ℝ) :=
        mul_le_mul (mul_le_mul hfac2 hfac1 (by positivity) (by positivity)) hfac3
          (by positivity) (by positivity)

/-! ### Optimal radius, discrete PMFs, and moments for Theorem 2(3) -/

/-- Optimal evaluation radius `z_w = 2 ^ (1 / w) - 1`. -/
private noncomputable def zOpt (w : ℕ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / w) - 1

private theorem zOpt_pos {w : ℕ} (hw : 1 ≤ w) : 0 < zOpt w := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
  linarith [Real.one_lt_rpow one_lt_two (show (0 : ℝ) < (1 : ℝ) / w by positivity),
    show zOpt w = (2 : ℝ) ^ ((1 : ℝ) / w) - 1 from rfl]

private theorem one_add_zOpt_pow {w : ℕ} (hw : 1 ≤ w) : (1 + zOpt w) ^ w = 2 := by
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [zOpt, add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    one_div_mul_cancel hw0, Real.rpow_one]

private theorem zOpt_one : zOpt 1 = 1 := by
  simp only [zOpt, Nat.cast_one, div_one, Real.rpow_one]
  norm_num

private theorem sum_choose_mul_pow (n : ℕ) (z : ℝ) :
    ∑ m ∈ range (n + 1), (Nat.choose n m : ℝ) * z ^ m = (1 + z) ^ n := by
  rw [add_comm 1 z, add_pow]
  refine sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, mul_comm]

/-- Single-active-tribe size PMF `Pr[Y_1 = m] = C(w, m) z_w ^ m` for `1 ≤ m ≤ w`. -/
private noncomputable def pmfY (w m : ℕ) : ℝ :=
  if 1 ≤ m ∧ m ≤ w then (Nat.choose w m : ℝ) * zOpt w ^ m else 0

/-- Discrete convolution `(a * b)(m) = ∑_{j=0}^m a(j) b(m - j)` on `ℕ`. -/
private def discConv (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), a j * b (m - j)

/-- `r`-fold convolution PMF `Pr[Z_r = m]` of `Y_1, …, Y_r`. -/
private noncomputable def pmfZ (w : ℕ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | r + 1, m => discConv (pmfY w) (pmfZ w r) m

private theorem pmfY_nonneg {w : ℕ} (hw : 1 ≤ w) (m : ℕ) : 0 ≤ pmfY w m := by
  unfold pmfY; split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zOpt_pos hw).le m)
  · exact le_rfl

private theorem pmfY_zero (w : ℕ) : pmfY w 0 = 0 := by
  simp only [pmfY, show ¬(1 ≤ 0 ∧ 0 ≤ w) by omega, ↓reduceIte]

private theorem pmfY_eq_zero_of_gt {w m : ℕ} (h : w < m) : pmfY w m = 0 := by
  simp only [pmfY, show ¬(1 ≤ m ∧ m ≤ w) by omega, ↓reduceIte]

private theorem pmfZ_eq_nonemptyCardCount_mul_pow (w r k : ℕ) :
    pmfZ w r k = (nonemptyCardCount w r k : ℝ) * zOpt w ^ k := by
  induction r generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst hk; simp only [pmfZ, nonemptyCardCount, ↓reduceIte, Nat.cast_one, pow_zero, mul_one]
    · simp only [pmfZ, nonemptyCardCount, hk, ↓reduceIte, Nat.cast_zero, zero_mul]
  | succ r ih =>
    simp only [pmfZ, discConv, nonemptyCardCount, Nat.cast_sum, Nat.cast_mul, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [ih (k - m)]
    by_cases hmw : 1 ≤ m ∧ m ≤ w
    · simp only [pmfY, hmw, and_self, ↓reduceIte]
      have hpow : zOpt w ^ m * zOpt w ^ (k - m) = zOpt w ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hmk]
      rw [show (Nat.choose w m : ℝ) * zOpt w ^ m *
          ((nonemptyCardCount w r (k - m) : ℝ) * zOpt w ^ (k - m)) =
          (Nat.choose w m : ℝ) * (nonemptyCardCount w r (k - m) : ℝ) *
          (zOpt w ^ m * zOpt w ^ (k - m)) by ring, hpow]
    · simp only [pmfY, hmw, ↓reduceIte, Nat.cast_zero, zero_mul]

/-- Exact binomial-mixture identity at the optimal radius `z_w`. -/
private theorem fourierLevelL1_tribes_mul_zOpt_pow (w s k : ℕ) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w s x)) k * zOpt w ^ k =
      ∑ r ∈ range (s + 1),
        (Nat.choose s r : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ r * (1 - (2⁻¹ : ℝ) ^ w) ^ (s - r) *
          pmfZ w r k := by
  rw [fourierLevelL1_one_sub_bitVal_tribes, sum_mul]
  exact sum_congr rfl fun r _ => by rw [pmfZ_eq_nonemptyCardCount_mul_pow]; ring

private theorem sum_pmfY {w : ℕ} (hw : 1 ≤ w) : ∑ m ∈ range (w + 1), pmfY w m = 1 := by
  have hbin : ∑ m ∈ range (w + 1), (Nat.choose w m : ℝ) * zOpt w ^ m = 2 := by
    rw [sum_choose_mul_pow, one_add_zOpt_pow hw]
  rw [sum_range_succ'] at hbin ⊢
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, pmfY_zero, add_zero] at hbin ⊢
  have heq : ∑ j ∈ range w, pmfY w (j + 1) =
      ∑ j ∈ range w, (Nat.choose w (j + 1) : ℝ) * zOpt w ^ (j + 1) :=
    sum_congr rfl fun j hj => by
      simp only [pmfY, show 1 ≤ j + 1 ∧ j + 1 ≤ w from ⟨Nat.succ_pos j, mem_range.1 hj⟩,
        and_self, ↓reduceIte]
  rw [heq]; linarith

private theorem pmfY_one_ge_log_two {w : ℕ} (hw : 1 ≤ w) : Real.log 2 ≤ pmfY w 1 := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
  simp only [pmfY, show 1 ≤ 1 ∧ 1 ≤ w from ⟨le_rfl, hw⟩, and_self, ↓reduceIte,
    Nat.choose_one_right, pow_one]
  have hz : Real.log 2 / w ≤ zOpt w := by
    rw [zOpt, Real.rpow_def_of_pos two_pos, mul_one_div]
    linarith [Real.add_one_le_exp (Real.log 2 / w)]
  calc Real.log 2 = (w : ℝ) * (Real.log 2 / w) := (mul_div_cancel₀ _ hw_pos.ne').symm
    _ ≤ (w : ℝ) * zOpt w := mul_le_mul_of_nonneg_left hz hw_pos.le

/-- Mean `μ_Y = 𝔼[Y_1]`. -/
private noncomputable def meanY (w : ℕ) : ℝ :=
  ∑ m ∈ range (w + 1), (m : ℝ) * pmfY w m

/-- Variance `Var(Y_1) = 𝔼[(Y_1 - μ_Y)^2]`. -/
private noncomputable def varY (w : ℕ) : ℝ :=
  ∑ m ∈ range (w + 1), ((m : ℝ) - meanY w) ^ 2 * pmfY w m

private theorem meanY_eq {w : ℕ} (hw : 1 ≤ w) :
    meanY w = 2 * w * (zOpt w / (1 + zOpt w)) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have h1z_pos : 0 < 1 + zOpt (u + 1) := by linarith [zOpt_pos hw]
  unfold meanY
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ j ∈ range (u + 1),
      ((j + 1 : ℕ) : ℝ) * pmfY (u + 1) (j + 1) =
        ((u + 1 : ℕ) : ℝ) * zOpt (u + 1) * ((Nat.choose u j : ℝ) * zOpt (u + 1) ^ j) := by
    intro j hj
    simp only [pmfY, show 1 ≤ j + 1 ∧ j + 1 ≤ u + 1 from ⟨Nat.succ_pos j, mem_range.1 hj⟩,
      and_self, ↓reduceIte]
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (u + 1) (j + 1) : ℝ) =
        ((u + 1 : ℕ) : ℝ) * (Nat.choose u j : ℝ) := by
      exact_mod_cast (mul_comm (j + 1) _).trans (Nat.add_one_mul_choose_eq u j).symm
    rw [pow_succ', show ((j + 1 : ℕ) : ℝ) * ((Nat.choose (u + 1) (j + 1) : ℝ) *
      (zOpt (u + 1) * zOpt (u + 1) ^ j)) =
      (((j + 1 : ℕ) : ℝ) * (Nat.choose (u + 1) (j + 1) : ℝ)) *
      (zOpt (u + 1) * zOpt (u + 1) ^ j) by ring, hch]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_choose_mul_pow, ← mul_div_assoc, eq_div_iff h1z_pos.ne']
  have hpow : (1 + zOpt (u + 1)) ^ u * (1 + zOpt (u + 1)) = 2 := by
    rw [← pow_succ, one_add_zOpt_pow hw]
  rw [mul_assoc, hpow]; ring

private theorem second_falling_pmfY {w : ℕ} (hw : 1 ≤ w) :
    ∑ m ∈ range (w + 1), (m : ℝ) * ((m : ℝ) - 1) * pmfY w m =
      2 * w * ((w : ℝ) - 1) * (zOpt w / (1 + zOpt w)) ^ 2 := by
  rcases eq_or_lt_of_le hw with rfl | hw2
  · simp [sum_range_succ]
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ w)
    have h1z_pos : 0 < 1 + zOpt (u + 2) := by linarith [zOpt_pos hw]
    rw [sum_range_succ', sum_range_succ']
    have hz0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * pmfY (u + 2) 0 = 0 := by norm_num
    have hz1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * pmfY (u + 2) (0 + 1) = 0 := by
      norm_num
    rw [hz0, hz1, add_zero, add_zero]
    have hterm : ∀ j ∈ range (u + 1),
        ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) * pmfY (u + 2) (j + 1 + 1) =
          ((u + 2 : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) * zOpt (u + 2) ^ 2 *
            ((Nat.choose u j : ℝ) * zOpt (u + 2) ^ j) := by
      intro j hj
      have hju : 1 ≤ j + 2 ∧ j + 2 ≤ u + 2 := ⟨by omega, by have := mem_range.1 hj; omega⟩
      simp only [pmfY, hju, and_self, ↓reduceIte]
      have hch1 : (j + 2) * Nat.choose (u + 2) (j + 2) = (u + 2) * Nat.choose (u + 1) (j + 1) :=
        (mul_comm (j + 2) _).trans (Nat.add_one_mul_choose_eq (u + 1) (j + 1)).symm
      have hch2 : (j + 1) * Nat.choose (u + 1) (j + 1) = (u + 1) * Nat.choose u j :=
        (mul_comm (j + 1) _).trans (Nat.add_one_mul_choose_eq u j).symm
      have hch : (j + 2) * (j + 1) * Nat.choose (u + 2) (j + 2) =
          (u + 2) * (u + 1) * Nat.choose u j := by
        calc (j + 2) * (j + 1) * Nat.choose (u + 2) (j + 2)
            = (j + 1) * ((j + 2) * Nat.choose (u + 2) (j + 2)) := by ring
          _ = (u + 2) * ((j + 1) * Nat.choose (u + 1) (j + 1)) := by rw [hch1]; ring
          _ = (u + 2) * (u + 1) * Nat.choose u j := by rw [hch2]; ring
      have hch' : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
            (Nat.choose (u + 2) (j + 2) : ℝ) =
          ((u + 2 : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) * (Nat.choose u j : ℝ) := by
        rw [show (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
        exact_mod_cast hch
      rw [show j + 1 + 1 = j + 2 from rfl,
        show zOpt (u + 2) ^ (j + 2) = zOpt (u + 2) ^ 2 * zOpt (u + 2) ^ j by
          rw [← pow_add, add_comm j 2],
        show ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) *
          ((Nat.choose (u + 2) (j + 2) : ℝ) * (zOpt (u + 2) ^ 2 * zOpt (u + 2) ^ j)) =
          (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (Nat.choose (u + 2) (j + 2) : ℝ)) *
          (zOpt (u + 2) ^ 2 * zOpt (u + 2) ^ j) by ring, hch']
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_choose_mul_pow, div_pow, ← mul_div_assoc,
      eq_div_iff (pow_ne_zero 2 h1z_pos.ne')]
    have hpow : (1 + zOpt (u + 2)) ^ u * (1 + zOpt (u + 2)) ^ 2 = 2 := by
      rw [← pow_add, one_add_zOpt_pow hw]
    rw [mul_assoc, hpow]; push_cast; ring

private theorem varY_le_half {w : ℕ} (hw : 1 ≤ w) : varY w ≤ 1 / 2 := by
  set θ : ℝ := zOpt w / (1 + zOpt w)
  have hexpand : varY w =
      (∑ m ∈ range (w + 1), (m : ℝ) * ((m : ℝ) - 1) * pmfY w m) +
      (1 - 2 * meanY w) * (∑ m ∈ range (w + 1), (m : ℝ) * pmfY w m) +
      meanY w ^ 2 * (∑ m ∈ range (w + 1), pmfY w m) := by
    unfold varY
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hexpand, second_falling_pmfY hw, show ∑ m ∈ range (w + 1), (m : ℝ) * pmfY w m = meanY w
    from rfl, meanY_eq hw, sum_pmfY hw]
  nlinarith [sq_nonneg (2 * ((w : ℝ) * θ) - 1), mul_nonneg (Nat.cast_nonneg w) (sq_nonneg θ)]

private theorem varY_pos_of_two_le {w : ℕ} (hw : 2 ≤ w) : 0 < varY w := by
  have hw1 : 1 ≤ w := by omega
  have hz : 0 < zOpt w := zOpt_pos hw1
  have h1 : 0 < pmfY w 1 := by
    simp only [pmfY, show 1 ≤ 1 ∧ 1 ≤ w from ⟨le_rfl, hw1⟩, and_self, ↓reduceIte,
      Nat.choose_one_right, pow_one]
    have : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
    positivity
  have h2 : 0 < pmfY w 2 := by
    simp only [pmfY, show 1 ≤ 2 ∧ 2 ≤ w from ⟨by omega, hw⟩, and_self, ↓reduceIte]
    have : 0 < (Nat.choose w 2 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hw)
    positivity
  have hsub : ({1, 2} : Finset ℕ) ⊆ range (w + 1) := by
    intro m hm; simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> exact mem_range.2 (by omega)
  have hle : ∑ m ∈ ({1, 2} : Finset ℕ), ((m : ℝ) - meanY w) ^ 2 * pmfY w m ≤ varY w :=
    sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => mul_nonneg (sq_nonneg _) (pmfY_nonneg hw1 m)
  rw [sum_pair (by norm_num : (1 : ℕ) ≠ 2)] at hle
  have hge : (((1 : ℝ) - meanY w) ^ 2 + ((2 : ℝ) - meanY w) ^ 2) * min (pmfY w 1) (pmfY w 2) ≤
      ((1 : ℝ) - meanY w) ^ 2 * pmfY w 1 + ((2 : ℝ) - meanY w) ^ 2 * pmfY w 2 := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
  have hpos := lt_of_lt_of_le (mul_pos (by nlinarith [sq_nonneg (meanY w - 3 / 2)]) (lt_min h1 h2))
    hge
  push_cast at hle; linarith

/-! ### Convolution sum identities, variance of `Z_r`, and Chebyshev's inequality -/

/-- Master convolution reindexing lemma for finitely supported sequences on `ℕ`. -/
private theorem sum_discConv_mul {a b : ℕ → ℝ} {A B : ℕ}
    (ha : ∀ i, A < i → a i = 0) (hb : ∀ j, B < j → b j = 0) (f : ℕ → ℕ → ℝ) :
    ∑ m ∈ range (A + B + 1), ∑ i ∈ range (m + 1), a i * b (m - i) * f i (m - i) =
      ∑ i ∈ range (A + 1), ∑ j ∈ range (B + 1), a i * b j * f i j := by
  have hsig :
      ∑ m ∈ range (A + B + 1), ∑ i ∈ range (m + 1), a i * b (m - i) * f i (m - i) =
        ∑ p ∈ (range (A + B + 1)).sigma (fun m => range (m + 1)),
          a p.snd * b (p.fst - p.snd) * f p.snd (p.fst - p.snd) :=
    (sum_sigma (range (A + B + 1)) (fun m => range (m + 1))
      (fun p => a p.snd * b (p.fst - p.snd) * f p.snd (p.fst - p.snd))).symm
  rw [hsig, ← sum_product']
  set S := ((range (A + B + 1)).sigma fun m => range (m + 1)).filter
    fun p => p.snd ≤ A ∧ p.fst - p.snd ≤ B
  have htrim :
      ∑ p ∈ (range (A + B + 1)).sigma (fun m => range (m + 1)),
          a p.snd * b (p.fst - p.snd) * f p.snd (p.fst - p.snd) =
        ∑ p ∈ S, a p.snd * b (p.fst - p.snd) * f p.snd (p.fst - p.snd) := by
    refine (sum_subset (filter_subset _ _) fun p _ hp => ?_).symm
    simp only [mem_filter] at hp
    by_cases hA : p.snd ≤ A
    · rw [hb _ (Nat.lt_of_not_ge fun hle => hp ⟨‹_›, hA, hle⟩), mul_zero, zero_mul]
    · rw [ha _ (Nat.lt_of_not_ge hA), zero_mul, zero_mul]
  rw [htrim]
  refine Finset.sum_bij (fun p _ => (p.snd, p.fst - p.snd)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨_, hA, hB⟩ := mem_filter.1 hp
    exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le hA), mem_range.2 (Nat.lt_succ_of_le hB)⟩
  · intro p₁ hp₁ p₂ hp₂ h
    have hi : p₁.snd = p₂.snd := congrArg Prod.fst h
    have hj : p₁.fst - p₁.snd = p₂.fst - p₂.snd := congrArg Prod.snd h
    have hle₁ : p₁.snd ≤ p₁.fst :=
      Nat.lt_succ_iff.1 (mem_range.1 (mem_sigma.1 (mem_filter.1 hp₁).1).2)
    have hle₂ : p₂.snd ≤ p₂.fst :=
      Nat.lt_succ_iff.1 (mem_range.1 (mem_sigma.1 (mem_filter.1 hp₂).1).2)
    exact Sigma.ext (by omega) (heq_of_eq hi)
  · intro q hq
    obtain ⟨hA, hB⟩ := mem_product.1 hq
    have hAle : q.fst ≤ A := Nat.lt_succ_iff.1 (mem_range.1 hA)
    have hBle : q.snd ≤ B := Nat.lt_succ_iff.1 (mem_range.1 hB)
    exact ⟨⟨q.fst + q.snd, q.fst⟩, mem_filter.2 ⟨mem_sigma.2 ⟨mem_range.2 (by dsimp only; omega),
      mem_range.2 (by dsimp only; omega)⟩, hAle, by dsimp only; omega⟩,
      Prod.ext rfl (by dsimp only; omega)⟩

private theorem pmfZ_nonneg {w : ℕ} (hw : 1 ≤ w) (r m : ℕ) : 0 ≤ pmfZ w r m := by
  induction r generalizing m with
  | zero => unfold pmfZ; split_ifs <;> norm_num
  | succ r ih =>
    rw [pmfZ, discConv]
    exact sum_nonneg fun j _ => mul_nonneg (pmfY_nonneg hw j) (ih (m - j))

private theorem pmfZ_eq_zero_of_lt (w r m : ℕ) (h : m < r) : pmfZ w r m = 0 := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    rw [pmfZ, discConv]
    refine sum_eq_zero fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [pmfY_zero, zero_mul]
    · rw [ih (m - j) (by omega), mul_zero]

private theorem pmfZ_eq_zero_of_gt (w r m : ℕ) (h : r * w < m) : pmfZ w r m = 0 := by
  induction r generalizing m with
  | zero => simp only [pmfZ, show m ≠ 0 by omega, ↓reduceIte]
  | succ r ih =>
    rw [pmfZ, discConv]
    refine sum_eq_zero fun j _ => ?_
    by_cases hjw : w < j
    · rw [pmfY_eq_zero_of_gt hjw, zero_mul]
    · rw [ih (m - j) (by rw [Nat.succ_mul] at h; omega), mul_zero]

private theorem sum_pmfZ {w : ℕ} (hw : 1 ≤ w) (r : ℕ) :
    ∑ m ∈ range (r * w + 1), pmfZ w r m = 1 := by
  induction r with
  | zero => simp [pmfZ]
  | succ r ih =>
    rw [show (r + 1) * w = w + r * w by ring]
    have hrew : ∑ m ∈ range (w + r * w + 1), pmfZ w (r + 1) m =
        ∑ m ∈ range (w + r * w + 1), ∑ i ∈ range (m + 1), pmfY w i * pmfZ w r (m - i) * 1 :=
      sum_congr rfl fun m _ => by
        rw [pmfZ, discConv]; exact sum_congr rfl fun i _ => (mul_one _).symm
    rw [hrew, sum_discConv_mul (A := w) (B := r * w) (f := fun _ _ => (1 : ℝ))
      (fun _ h => pmfY_eq_zero_of_gt h) (fun _ h => pmfZ_eq_zero_of_gt w r _ h)]
    simp only [mul_one]
    have hfac : ∑ i ∈ range (w + 1), ∑ j ∈ range (r * w + 1), pmfY w i * pmfZ w r j =
        (∑ i ∈ range (w + 1), pmfY w i) * ∑ j ∈ range (r * w + 1), pmfZ w r j := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    rw [hfac, sum_pmfY hw, ih, mul_one]

private theorem var_pmfZ {w : ℕ} (hw : 1 ≤ w) (r : ℕ) :
    ∑ m ∈ range (r * w + 1), ((m : ℝ) - (r : ℝ) * meanY w) ^ 2 * pmfZ w r m =
      (r : ℝ) * varY w := by
  induction r with
  | zero => simp [pmfZ]
  | succ r ih =>
    rw [show (r + 1) * w = w + r * w by ring]
    have hrew : ∑ m ∈ range (w + r * w + 1), ((m : ℝ) - ((r + 1 : ℕ) : ℝ) * meanY w) ^ 2 *
          pmfZ w (r + 1) m =
        ∑ m ∈ range (w + r * w + 1), ∑ i ∈ range (m + 1),
          pmfY w i * pmfZ w r (m - i) *
            (((i : ℝ) - meanY w) + (((m - i : ℕ) : ℝ) - (r : ℝ) * meanY w)) ^ 2 := by
      refine sum_congr rfl fun m _ => ?_
      rw [pmfZ, discConv, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hcast : (i : ℝ) + ((m - i : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hi))
      rw [show ((i : ℝ) - meanY w) + (((m - i : ℕ) : ℝ) - (r : ℝ) * meanY w) =
        (m : ℝ) - ((r + 1 : ℕ) : ℝ) * meanY w by push_cast; linarith]
      ring
    rw [hrew, sum_discConv_mul (A := w) (B := r * w)
      (f := fun i j => (((i : ℝ) - meanY w) + ((j : ℝ) - (r : ℝ) * meanY w)) ^ 2)
      (fun _ h => pmfY_eq_zero_of_gt h) (fun _ h => pmfZ_eq_zero_of_gt w r _ h)]
    have hcenterY : ∑ i ∈ range (w + 1), ((i : ℝ) - meanY w) * pmfY w i = 0 := by
      rw [show ∑ i ∈ range (w + 1), ((i : ℝ) - meanY w) * pmfY w i =
          (∑ i ∈ range (w + 1), (i : ℝ) * pmfY w i) -
            meanY w * (∑ i ∈ range (w + 1), pmfY w i) by
          rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring,
        show ∑ i ∈ range (w + 1), (i : ℝ) * pmfY w i = meanY w from rfl, sum_pmfY hw]
      ring
    have hsplit :
        ∑ i ∈ range (w + 1), ∑ j ∈ range (r * w + 1),
            pmfY w i * pmfZ w r j *
              (((i : ℝ) - meanY w) + ((j : ℝ) - (r : ℝ) * meanY w)) ^ 2 =
          (∑ i ∈ range (w + 1), ((i : ℝ) - meanY w) ^ 2 * pmfY w i) *
            (∑ j ∈ range (r * w + 1), pmfZ w r j) +
          2 * (∑ i ∈ range (w + 1), ((i : ℝ) - meanY w) * pmfY w i) *
            (∑ j ∈ range (r * w + 1), ((j : ℝ) - (r : ℝ) * meanY w) * pmfZ w r j) +
          (∑ i ∈ range (w + 1), pmfY w i) *
            (∑ j ∈ range (r * w + 1), ((j : ℝ) - (r : ℝ) * meanY w) ^ 2 * pmfZ w r j) := by
      rw [mul_assoc, sum_mul, sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hsplit, show ∑ i ∈ range (w + 1), ((i : ℝ) - meanY w) ^ 2 * pmfY w i = varY w from rfl,
      sum_pmfZ hw r, hcenterY, sum_pmfY hw, ih]
    push_cast; ring

/-- Chebyshev's inequality for `pmfZ w r`. -/
private theorem chebyshev_pmfZ {w : ℕ} (hw : 1 ≤ w) (r : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (S : Finset ℕ) (hS : S ⊆ range (r * w + 1))
    (hdev : ∀ m ∈ S, c ≤ |(m : ℝ) - (r : ℝ) * meanY w|) :
    c ^ 2 * ∑ m ∈ S, pmfZ w r m ≤ (r : ℝ) * varY w := by
  rw [mul_sum, ← var_pmfZ hw r]
  refine le_trans (sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (pmfZ_nonneg hw r m))
    (sum_le_sum_of_subset_of_nonneg hS fun m _ _ => mul_nonneg (sq_nonneg _) (pmfZ_nonneg hw r m))
  rw [← sq_abs ((m : ℝ) - (r : ℝ) * meanY w)]
  exact pow_le_pow_left₀ hc (hdev m hm) 2

/-! ### Log-concavity and unimodality of `pmfZ w r` (3-way partition proof) -/

/-- Zero-extension of a sequence on `ℕ` to `ℤ`. -/
private def extZ (a : ℕ → ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then a n.toNat else 0

/-- Nonnegative, finitely supported `PF₂` / log-concave sequence on `[0, M] ⊆ ℤ`. -/
private def LogConcave (a : ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ (∃ M : ℕ, ∀ n : ℤ, n < 0 ∨ (M : ℤ) < n → a n = 0) ∧
    (∀ r s : ℤ, s ≤ r → a (s - 1) * a (r + 1) ≤ a r * a s)

private theorem logConcave_shift {a : ℤ → ℝ} (ha : LogConcave a) {x y : ℤ} (hxy : x ≤ y)
    (d : ℕ) : a (x - d) * a (y + d) ≤ a x * a y := by
  induction d with
  | zero => simp only [Nat.cast_zero, sub_zero, add_zero, le_rfl]
  | succ d ih =>
    have h := ha.2.2 (y + d) (x - d) (by omega)
    rw [show (x - (d : ℤ)) - 1 = x - ((d + 1 : ℕ) : ℤ) by push_cast; ring,
      show (y + (d : ℤ)) + 1 = y + ((d + 1 : ℕ) : ℤ) by push_cast; ring, mul_comm (a (y + d))] at h
    exact h.trans ih

private theorem logConcave_quad {a : ℤ → ℝ} (ha : LogConcave a) {p q r s : ℤ}
    (hpq : p ≤ q) (hsr : s ≤ r) :
    a (p - 1 - r) * a (q + 1 - s) ≤ a (q - r) * a (p - s) := by
  set x : ℤ := min (q - r) (p - s)
  set y : ℤ := max (q - r) (p - s)
  have hprod : a x * a y = a (q - r) * a (p - s) := by
    by_cases h : q - r ≤ p - s
    · simp only [x, y, min_eq_left h, max_eq_right h]
    · have h' := le_of_not_ge h; simp only [x, y, min_eq_right h', max_eq_left h', mul_comm]
  have hle : p - 1 - r ≤ x := le_min (by omega) (by omega)
  set d : ℕ := (x - (p - 1 - r)).toNat
  have hd : (d : ℤ) = x - (p - 1 - r) := Int.toNat_of_nonneg (by omega)
  have hsum : x + y = (q - r) + (p - s) := min_add_max (q - r) (p - s)
  rw [← hprod, show p - 1 - r = x - (d : ℤ) by omega, show q + 1 - s = y + (d : ℤ) by omega]
  exact logConcave_shift ha min_le_max d

private theorem extZ_pmfY_eq (w : ℕ) (n : ℤ) :
    extZ (pmfY w) n =
      if 1 ≤ n ∧ n ≤ w then (Nat.choose w n.toNat : ℝ) * zOpt w ^ n.toNat else 0 := by
  unfold extZ pmfY
  by_cases h : 1 ≤ n ∧ n ≤ w
  · rw [ite_eq_left (by omega : 0 ≤ n), ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h]
    split_ifs with h0 h1
    · exfalso; exact h (by omega)
    · rfl
    · rfl

private theorem logConcave_extZ_pmfY {w : ℕ} (hw : 1 ≤ w) : LogConcave (extZ (pmfY w)) := by
  have hnn (n : ℤ) : 0 ≤ extZ (pmfY w) n := by
    unfold extZ; split_ifs <;> [exact pmfY_nonneg hw _; exact le_rfl]
  refine ⟨hnn, ⟨w, fun n hn => by
    rw [extZ_pmfY_eq, ite_eq_right (by omega)]⟩, fun r s hsr => ?_⟩
  by_cases h : (1 ≤ s - 1 ∧ s - 1 ≤ w) ∧ (1 ≤ r + 1 ∧ r + 1 ≤ w)
  · set s' : ℕ := s.toNat
    set r' : ℕ := r.toNat
    have hs_eq : (s' : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have hr_eq : (r' : ℤ) = r := Int.toNat_of_nonneg (by omega)
    rw [extZ_pmfY_eq, extZ_pmfY_eq, extZ_pmfY_eq, extZ_pmfY_eq,
      ite_eq_left h.1, ite_eq_left h.2, ite_eq_left (by omega), ite_eq_left (by omega),
      show (s - 1).toNat = s' - 1 by omega, show (r + 1).toNat = r' + 1 by omega]
    have hpow : zOpt w ^ (s' - 1) * zOpt w ^ (r' + 1) = zOpt w ^ r' * zOpt w ^ s' := by
      rw [← pow_add, ← pow_add, show s' - 1 + (r' + 1) = r' + s' by omega]
    have hch_nat : Nat.choose w (s' - 1) * Nat.choose w (r' + 1) ≤
        Nat.choose w r' * Nat.choose w s' := by
      have h1 : s' * Nat.choose w s' = (w - (s' - 1)) * Nat.choose w (s' - 1) := by
        have := Nat.choose_succ_right_eq w (s' - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ s')] at this; linarith
      have h2 : (r' + 1) * Nat.choose w (r' + 1) = (w - r') * Nat.choose w r' := by
        linarith [Nat.choose_succ_right_eq w r']
      have hid : (w - (s' - 1)) * (r' + 1) * (Nat.choose w (s' - 1) * Nat.choose w (r' + 1)) =
          s' * (w - r') * (Nat.choose w r' * Nat.choose w s') := by
        calc (w - (s' - 1)) * (r' + 1) * (Nat.choose w (s' - 1) * Nat.choose w (r' + 1))
            = ((w - (s' - 1)) * Nat.choose w (s' - 1)) * ((r' + 1) * Nat.choose w (r' + 1)) := by
                ring
          _ = s' * (w - r') * (Nat.choose w r' * Nat.choose w s') := by rw [← h1, h2]; ring
      have hcoef : s' * (w - r') ≤ (w - (s' - 1)) * (r' + 1) := by
        rw [mul_comm (w - (s' - 1))]; exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.le_of_mul_le_mul_left (hid ▸ Nat.mul_le_mul_right _ hcoef)
        (Nat.mul_pos (by omega) (by omega))
    have hch_real : (Nat.choose w (s' - 1) : ℝ) * (Nat.choose w (r' + 1) : ℝ) ≤
        (Nat.choose w r' : ℝ) * (Nat.choose w s' : ℝ) := by exact_mod_cast hch_nat
    calc (Nat.choose w (s' - 1) : ℝ) * zOpt w ^ (s' - 1) *
          ((Nat.choose w (r' + 1) : ℝ) * zOpt w ^ (r' + 1))
        = ((Nat.choose w (s' - 1) : ℝ) * (Nat.choose w (r' + 1) : ℝ)) *
            (zOpt w ^ r' * zOpt w ^ s') := by rw [← hpow]; ring
      _ ≤ ((Nat.choose w r' : ℝ) * (Nat.choose w s' : ℝ)) * (zOpt w ^ r' * zOpt w ^ s') :=
          mul_le_mul_of_nonneg_right hch_real (by positivity [zOpt_pos hw])
      _ = (Nat.choose w r' : ℝ) * zOpt w ^ r' * ((Nat.choose w s' : ℝ) * zOpt w ^ s') := by ring
  · have hzero : extZ (pmfY w) (s - 1) * extZ (pmfY w) (r + 1) = 0 := by
      by_cases h1 : 1 ≤ s - 1 ∧ s - 1 ≤ w
      · rw [extZ_pmfY_eq w (r + 1), ite_eq_right (fun h2 => h ⟨h1, h2⟩), mul_zero]
      · rw [extZ_pmfY_eq w (s - 1), ite_eq_right h1, zero_mul]
    rw [hzero]; exact mul_nonneg (hnn r) (hnn s)

private theorem extZ_discConv_eq_sum {a b : ℕ → ℝ} {A : ℕ}
    (hA : ∀ n : ℤ, n < 0 ∨ (A : ℤ) < n → extZ a n = 0)
    (m : ℤ) {I : Finset ℤ} (hI : Icc (0 : ℤ) A ⊆ I) :
    extZ (discConv a b) m = ∑ r ∈ I, extZ a r * extZ b (m - r) := by
  have htrim : ∑ r ∈ I, extZ a r * extZ b (m - r) =
      ∑ r ∈ Icc (0 : ℤ) A, extZ a r * extZ b (m - r) :=
    (sum_subset hI fun r _ hr => by rw [mem_Icc] at hr; rw [hA r (by omega), zero_mul]).symm
  rw [htrim]
  by_cases hm : 0 ≤ m
  · set m' : ℕ := m.toNat
    have hm_eq : (m' : ℤ) = m := Int.toNat_of_nonneg hm
    rw [extZ, ite_eq_left hm, discConv]
    have htrim2 : ∑ r ∈ Icc (0 : ℤ) A, extZ a r * extZ b (m - r) =
        ∑ r ∈ (Icc (0 : ℤ) A).filter (fun r => r ≤ m), extZ a r * extZ b (m - r) :=
      (sum_subset (filter_subset _ _) fun r _ hr => by
        simp only [mem_filter] at hr
        have hneg : m - r < 0 := by have : ¬(r ≤ m) := fun h => hr ⟨‹_›, h⟩; omega
        rw [show extZ b (m - r) = 0 by simp only [extZ, not_le.2 hneg, ↓reduceIte], mul_zero]).symm
    have htrim3 : ∑ j ∈ range (m' + 1), a j * b (m' - j) =
        ∑ j ∈ (range (m' + 1)).filter (fun j => j ≤ A), a j * b (m' - j) :=
      (sum_subset (filter_subset _ _) fun j _ hj => by
        simp only [mem_filter] at hj
        have hgt : (A : ℤ) < (j : ℤ) := by have : ¬(j ≤ A) := fun h => hj ⟨‹_›, h⟩; omega
        have ha_zero : a j = 0 := by
          simpa only [extZ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using
            hA (j : ℤ) (Or.inr hgt)
        rw [ha_zero, zero_mul]).symm
    rw [htrim2, htrim3]
    refine Finset.sum_bij (fun j _ => (j : ℤ)) ?_ (fun _ _ _ _ h => Int.ofNat.inj h) ?_ ?_
    · intro j hj
      obtain ⟨hjr, hjA⟩ := mem_filter.1 hj
      have hjm : j ≤ m' := Nat.lt_succ_iff.1 (mem_range.1 hjr)
      exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.cast_nonneg j, Nat.cast_le.2 hjA⟩, by omega⟩
    · intro r hr
      obtain ⟨hrI, hrm⟩ := mem_filter.1 hr; obtain ⟨hr0, hrA⟩ := mem_Icc.1 hrI
      exact ⟨r.toNat, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, Int.toNat_of_nonneg hr0⟩
    · intro j hj
      have hjm : j ≤ m' := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hj).1)
      simp only [extZ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
        show (0 : ℤ) ≤ m - (j : ℤ) by omega, show (m - (j : ℤ)).toNat = m' - j by omega]
  · rw [extZ, ite_eq_right hm]
    exact (sum_eq_zero fun r hr => by
      have hr0 : 0 ≤ r := (mem_Icc.1 hr).1
      rw [show extZ b (m - r) = 0 by simp only [extZ, show ¬(0 ≤ m - r) by omega, ↓reduceIte],
        mul_zero]).symm

/-- Discrete convolution preserves `LogConcave`, proved via the exact 3-way partition
`{r ≥ s} ⊔ {r = s - 1} ⊔ {r ≤ s - 2}` and the involution `(r, s) ↦ (s - 1, r + 1)`. -/
private theorem logConcave_extZ_discConv {a b : ℕ → ℝ}
    (ha : LogConcave (extZ a)) (hb : LogConcave (extZ b)) :
    LogConcave (extZ (discConv a b)) := by
  obtain ⟨ha_nn, ⟨A, hA⟩, ha_lc⟩ := ha
  obtain ⟨hb_nn, ⟨B, hB⟩, hb_lc⟩ := hb
  have ha0 (n : ℕ) : 0 ≤ a n := by
    simpa only [extZ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using ha_nn (n : ℤ)
  have hb0 (n : ℕ) : 0 ≤ b n := by
    simpa only [extZ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] using hb_nn (n : ℤ)
  refine ⟨fun n => by
      unfold extZ
      split_ifs <;> [exact sum_nonneg fun j _ => mul_nonneg (ha0 j) (hb0 _); exact le_rfl],
    ⟨A + B, fun n hn => by
      rw [extZ_discConv_eq_sum hA n Subset.rfl]
      refine sum_eq_zero fun r hr => ?_
      obtain ⟨hr0, hrA⟩ := mem_Icc.1 hr
      rcases hn with hneg | hgt
      · rw [hB (n - r) (Or.inl (by omega)), mul_zero]
      · rw [hB (n - r) (Or.inr (by push_cast at hgt; omega)), mul_zero]⟩, fun q p hpq => ?_⟩
  set I₁ : Finset ℤ := Icc (-1 : ℤ) A; set I₂ : Finset ℤ := Icc (0 : ℤ) ((A : ℤ) + 1)
  have hI₁ : Icc (0 : ℤ) A ⊆ I₁ := Icc_subset_Icc (by omega) le_rfl
  have hI₂ : Icc (0 : ℤ) A ⊆ I₂ := Icc_subset_Icc le_rfl (by omega)
  let bf : ℤ → ℤ → ℝ := fun r s =>
    extZ b (q - r) * extZ b (p - s) - extZ b (p - 1 - r) * extZ b (q + 1 - s)
  have hdiff :
      extZ (discConv a b) q * extZ (discConv a b) p -
        extZ (discConv a b) (p - 1) * extZ (discConv a b) (q + 1) =
      ∑ z ∈ I₁ ×ˢ I₂, extZ a z.fst * extZ a z.snd * bf z.fst z.snd := by
    rw [extZ_discConv_eq_sum hA q hI₁, extZ_discConv_eq_sum hA p hI₂,
      extZ_discConv_eq_sum hA (p - 1) hI₁, extZ_discConv_eq_sum hA (q + 1) hI₂,
      sum_mul_sum, sum_mul_sum, sum_product, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ => (by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by dsimp only [bf]; ring)
  set P₁ := (I₁ ×ˢ I₂).filter fun z => z.snd ≤ z.fst
  set P₀ := (I₁ ×ˢ I₂).filter fun z => z.fst = z.snd - 1
  set P₂ := (I₁ ×ˢ I₂).filter fun z => z.fst ≤ z.snd - 2
  have hunion : P₁ ∪ P₀ ∪ P₂ = I₁ ×ˢ I₂ := by
    ext z; simp only [P₁, P₀, P₂, mem_union, mem_filter]
    refine ⟨by rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz, fun hz => ?_⟩
    by_cases h1 : z.snd ≤ z.fst
    · exact Or.inl (Or.inl ⟨hz, h1⟩)
    · by_cases h0 : z.fst = z.snd - 1
      · exact Or.inl (Or.inr ⟨hz, h0⟩)
      · exact Or.inr ⟨hz, by omega⟩
  have hsumP₀ : ∑ z ∈ P₀, extZ a z.fst * extZ a z.snd * bf z.fst z.snd = 0 :=
    sum_eq_zero fun z hz => by
      have heq : z.fst = z.snd - 1 := (mem_filter.1 hz).2
      have hbf : bf z.fst z.snd = 0 := by
        dsimp only [bf]
        rw [show q + 1 - z.snd = q - z.fst by omega, show p - 1 - z.fst = p - z.snd by omega]; ring
      rw [hbf, mul_zero]
  have hsumP₂ :
      ∑ z ∈ P₂, extZ a z.fst * extZ a z.snd * bf z.fst z.snd =
        ∑ z ∈ P₁, -(extZ a (z.snd - 1) * extZ a (z.fst + 1) * bf z.fst z.snd) := by
    refine (Finset.sum_bij (fun z _ => (z.snd - 1, z.fst + 1)) ?_
      (fun _ _ _ _ h => Prod.ext (by have := congrArg Prod.snd h; omega)
        (by have := congrArg Prod.fst h; omega)) ?_ ?_).symm
    · intro z hz
      obtain ⟨hmem, hle⟩ := mem_filter.1 hz; obtain ⟨hr, hs⟩ := mem_product.1 hmem
      obtain ⟨hr1, hr2⟩ := mem_Icc.1 hr; obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
        mem_Icc.2 ⟨by omega, by omega⟩⟩, by dsimp only; omega⟩
    · intro w hw
      obtain ⟨hmem, hle⟩ := mem_filter.1 hw; obtain ⟨hr, hs⟩ := mem_product.1 hmem
      obtain ⟨hr1, hr2⟩ := mem_Icc.1 hr; obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
      exact ⟨(w.snd - 1, w.fst + 1), mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
        mem_Icc.2 ⟨by omega, by omega⟩⟩, by dsimp only; omega⟩,
        Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
    · intro z _
      have hbf : bf (z.snd - 1) (z.fst + 1) = -bf z.fst z.snd := by
        dsimp only [bf]
        rw [show q - (z.snd - 1) = q + 1 - z.snd by omega,
          show p - (z.fst + 1) = p - 1 - z.fst by omega,
          show p - 1 - (z.snd - 1) = p - z.snd by omega,
          show q + 1 - (z.fst + 1) = q - z.fst by omega]; ring
      rw [hbf]; ring
  have hnonneg :
      0 ≤ extZ (discConv a b) q * extZ (discConv a b) p -
        extZ (discConv a b) (p - 1) * extZ (discConv a b) (q + 1) := by
    rw [hdiff, ← hunion,
      sum_union (Finset.disjoint_union_left.2 ⟨disjoint_filter.2 fun z _ h1 h2 => by omega,
        disjoint_filter.2 fun z _ h0 h2 => by omega⟩),
      sum_union (disjoint_filter.2 fun z _ h1 h0 => by omega), hsumP₀, add_zero, hsumP₂,
      ← sum_add_distrib]
    refine sum_nonneg fun z hz => ?_
    have hsr : z.snd ≤ z.fst := (mem_filter.1 hz).2
    rw [show extZ a z.fst * extZ a z.snd * bf z.fst z.snd +
        -(extZ a (z.snd - 1) * extZ a (z.fst + 1) * bf z.fst z.snd) =
        (extZ a z.fst * extZ a z.snd - extZ a (z.snd - 1) * extZ a (z.fst + 1)) *
          bf z.fst z.snd by ring]
    exact mul_nonneg (sub_nonneg.2 (ha_lc z.fst z.snd hsr))
      (sub_nonneg.2 (logConcave_quad ⟨hb_nn, ⟨B, hB⟩, hb_lc⟩ hpq hsr))
  linarith

private theorem logConcave_extZ_pmfZ {w : ℕ} (hw : 1 ≤ w) (r : ℕ) :
    LogConcave (extZ (pmfZ w r)) := by
  induction r with
  | zero =>
    refine ⟨fun n => by unfold extZ pmfZ; split_ifs <;> norm_num,
      ⟨0, fun n hn => by unfold extZ pmfZ; split_ifs <;> first | omega | rfl⟩,
      fun r s hsr => ?_⟩
    rw [show extZ (pmfZ w 0) (s - 1) * extZ (pmfZ w 0) (r + 1) = 0 by
      unfold extZ pmfZ; split_ifs <;> first | omega | norm_num]
    exact mul_nonneg (by unfold extZ pmfZ; split_ifs <;> norm_num)
      (by unfold extZ pmfZ; split_ifs <;> norm_num)
  | succ r ih => exact logConcave_extZ_discConv (logConcave_extZ_pmfY hw) ih

/-- Unimodality of `pmfZ w r`: there exists a mode `m` such that `pmfZ w r` is nondecreasing on
`[0, m]` and nonincreasing on `[m, ∞)`. -/
private theorem exists_mode_pmfZ {w : ℕ} (hw : 1 ≤ w) (r : ℕ) :
    ∃ m : ℕ, (∀ j k, j ≤ k → k ≤ m → pmfZ w r j ≤ pmfZ w r k) ∧
      (∀ k j, m ≤ k → k ≤ j → pmfZ w r j ≤ pmfZ w r k) := by
  obtain ⟨_, _, ha_lc⟩ := logConcave_extZ_pmfZ hw r
  obtain ⟨m, _, hm_max⟩ := exists_max_image (range (r * w + 1)) (pmfZ w r)
    ⟨0, mem_range.2 (Nat.succ_pos _)⟩
  have hm_all (n : ℕ) : pmfZ w r n ≤ pmfZ w r m := by
    by_cases hn : n ≤ r * w
    · exact hm_max n (mem_range.2 (Nat.lt_succ_of_le hn))
    · rw [pmfZ_eq_zero_of_gt w r n (Nat.lt_of_not_ge hn)]; exact pmfZ_nonneg hw r m
  have hstep_left : ∀ j : ℕ, j < m → pmfZ w r j ≤ pmfZ w r (j + 1) := by
    intro j hjm; by_contra hlt; push Not at hlt
    have hj_pos : 0 < pmfZ w r j := lt_of_le_of_lt (pmfZ_nonneg hw r (j + 1)) hlt
    have hind : ∀ d : ℕ, 1 ≤ d → pmfZ w r (j + d) < pmfZ w r j := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base => exact hlt
      | succ d hd ih =>
        have h := ha_lc ((j + d : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) (by omega)
        rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega,
          show ((j + d : ℕ) : ℤ) + 1 = ((j + (d + 1) : ℕ) : ℤ) by omega] at h
        simp only [extZ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hlt.le (pmfZ_nonneg hw r (j + d)))
          (mul_lt_mul_of_pos_right ih hj_pos))) hj_pos.le
    have hcontra := hind (m - j) (by omega)
    rw [Nat.add_sub_of_le hjm.le] at hcontra; linarith [hm_all j]
  have hstep_right : ∀ k : ℕ, m ≤ k → pmfZ w r (k + 1) ≤ pmfZ w r k := by
    intro k hmk; by_contra hlt; push Not at hlt
    have hk1_pos : 0 < pmfZ w r (k + 1) := lt_of_le_of_lt (pmfZ_nonneg hw r k) hlt
    have hind : ∀ d : ℕ, 1 ≤ d → d ≤ k + 1 → pmfZ w r (k + 1 - d) < pmfZ w r (k + 1) := by
      intro d hd hdk
      induction d, hd using Nat.le_induction with
      | base => exact hlt
      | succ d hd ih =>
        have h := ha_lc (k : ℤ) ((k + 1 - d : ℕ) : ℤ) (by omega)
        rw [show ((k + 1 - d : ℕ) : ℤ) - 1 = ((k + 1 - (d + 1) : ℕ) : ℤ) by omega,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at h
        simp only [extZ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h
        exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h (lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (ih (by omega)).le (pmfZ_nonneg hw r k))
          (mul_lt_mul_of_pos_right hlt hk1_pos))) hk1_pos.le
    have hcontra := hind (k + 1 - m) (by omega) (by omega)
    rw [show k + 1 - (k + 1 - m) = m by omega] at hcontra; linarith [hm_all (k + 1)]
  refine ⟨m, fun j k hjk hkm => ?_, fun k j hmk hkj => ?_⟩
  · induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (ih (by omega)).trans (hstep_left k (by omega))
  · induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hkj ih => exact (hstep_right j (by omega)).trans ih

/-! ### Robbins' Stirling upper bound and central binomial lower bound -/

/-- Robbins' Stirling upper bound for `m ≥ 1`:
`m! ≤ √(2 π m) (m / e) ^ m exp(1 / (12 m))`. -/
private theorem factorial_le_stirling_mul_exp {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤
      √(2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / (12 * m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hst_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm; exact Stirling.stirlingSeq'_pos m'
  have hdiff (N : ℕ) :
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + N)) ≤
        1 / (12 * (m : ℝ)) := by
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (m + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((m + k : ℕ) : ℝ))
    have hsum := sum_le_sum (s := range N) (f := fun k => f k - f (k + 1))
      (g := fun k => g k - g (k + 1)) fun k _ => by
        have hstep := Stirling.log_stirlingSeq_sdiff_le (m + k)
        have halg : (1 : ℝ) / (12 * ((m + k : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) + 1)) =
            g k - g (k + 1) := by
          dsimp only [g]
          have h1 : ((m + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          rw [show ((m + (k + 1) : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring]
          field_simp; ring
        dsimp only [f]; rw [← show m + k + 1 = m + (k + 1) by omega]
        exact hstep.trans_eq halg
    rw [sum_range_sub', sum_range_sub'] at hsum
    have hgN : 0 ≤ g N := by dsimp only [g]; positivity
    dsimp only [f, g] at hsum; simp only [add_zero] at hsum; linarith
  have htend : Filter.Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq (m + N)))
      Filter.atTop (nhds (Real.log √Real.pi)) :=
    (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
        (by simpa only [add_comm] using Filter.tendsto_add_atTop_nat m))
  have hlog_le : Real.log (Stirling.stirlingSeq m) - 1 / (12 * (m : ℝ)) ≤ Real.log √Real.pi :=
    ge_of_tendsto htend (Filter.Eventually.of_forall fun N => by linarith [hdiff N])
  have hst_le : Stirling.stirlingSeq m ≤ √Real.pi * Real.exp (1 / (12 * (m : ℝ))) := by
    rw [← Real.log_le_log_iff hst_pos (by positivity [Real.pi_pos]),
      Real.log_mul (Real.sqrt_pos.2 Real.pi_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hst_le
  refine hst_le.trans_eq ?_
  rw [show √(2 * Real.pi * m) = √Real.pi * √(2 * m) by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring]
  ring

private theorem sqrt_two_pi_mul_exp_one_sixth_le_three :
    √(2 * Real.pi) * Real.exp (1 / 6) ≤ 3 := by
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp_third : Real.exp (1 / 3) < 1.4 := by
    have hcube : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 3
    linarith [show (1.4 : ℝ) ^ 3 = 2.744 by norm_num]
  have hsq : (√(2 * Real.pi) * Real.exp (1 / 6)) ^ 2 ≤ 3 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos]), ← Real.exp_natCast_mul,
      show (2 : ℕ) * (1 / 6 : ℝ) = 1 / 3 by norm_num]
    nlinarith [Real.pi_pos, Real.exp_pos (1 / 3)]
  nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos (1 / 6)]

private theorem stirling_binom_cancel {r M : ℕ} (hr : 1 ≤ r) (hM : 2 ≤ M) (c₁ c₂ : ℝ) :
    (√(2 * Real.pi * ((r * M : ℕ) : ℝ)) * (((r * M : ℕ) : ℝ) / Real.exp 1) ^ (r * M) /
      ((√(2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r * Real.exp c₁) *
        (√(2 * Real.pi * ((r * (M - 1) : ℕ) : ℝ)) *
          (((r * (M - 1) : ℕ) : ℝ) / Real.exp 1) ^ (r * (M - 1)) * Real.exp c₂))) *
      (((M - 1 : ℕ) : ℝ) ^ (r * (M - 1)) / (M : ℝ) ^ (r * M)) =
    √((M : ℝ) / ((M - 1 : ℕ) : ℝ)) / (√(2 * Real.pi * r) * Real.exp (c₁ + c₂)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hadd_exp : r + r * (M - 1) = r * M := by
    calc r + r * (M - 1) = r * (1 + (M - 1)) := by ring
      _ = r * M := by rw [Nat.add_sub_of_le (by omega : 1 ≤ M)]
  set A : ℝ := √(2 * Real.pi * r)
  have hpow_num : (((r * M : ℕ) : ℝ) / Real.exp 1) ^ (r * M) =
      ((r : ℝ) / Real.exp 1) ^ (r * M) * (M : ℝ) ^ (r * M) := by
    rw [Nat.cast_mul, mul_div_right_comm, mul_pow]
  have hpow_den : ((r : ℝ) / Real.exp 1) ^ r *
        (((r * (M - 1) : ℕ) : ℝ) / Real.exp 1) ^ (r * (M - 1)) =
      ((r : ℝ) / Real.exp 1) ^ (r * M) * ((M - 1 : ℕ) : ℝ) ^ (r * (M - 1)) := by
    rw [Nat.cast_mul, mul_div_right_comm, mul_pow, ← mul_assoc, ← pow_add, hadd_exp]
  have hsq_num : √(2 * Real.pi * ((r * M : ℕ) : ℝ)) = A * √(M : ℝ) := by
    rw [← Real.sqrt_mul (by positivity [Real.pi_pos]), Nat.cast_mul]; congr 1; ring
  have hsq_den : √(2 * Real.pi * ((r * (M - 1) : ℕ) : ℝ)) = A * √((M - 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity [Real.pi_pos]), Nat.cast_mul]; congr 1; ring
  rw [hpow_num, hsq_num, hsq_den, Real.sqrt_div hM_pos.le _, Real.exp_add,
    show (A * ((r : ℝ) / Real.exp 1) ^ r * Real.exp c₁) *
      (A * √((M - 1 : ℕ) : ℝ) * (((r * (M - 1) : ℕ) : ℝ) / Real.exp 1) ^ (r * (M - 1)) *
        Real.exp c₂) =
      A * A * √((M - 1 : ℕ) : ℝ) * (((r : ℝ) / Real.exp 1) ^ r *
        (((r * (M - 1) : ℕ) : ℝ) / Real.exp 1) ^ (r * (M - 1))) *
      (Real.exp c₁ * Real.exp c₂) by ring, hpow_den]
  have hA_ne : A ≠ 0 := by positivity [Real.pi_pos]
  have hre_ne : ((r : ℝ) / Real.exp 1) ^ (r * M) ≠ 0 := by positivity
  have hM_ne : (M : ℝ) ^ (r * M) ≠ 0 := by positivity
  have hM1_ne : ((M - 1 : ℕ) : ℝ) ^ (r * (M - 1)) ≠ 0 := by positivity
  have hsqM1_ne : √((M - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hex1_ne : Real.exp c₁ ≠ 0 := (Real.exp_pos _).ne'
  have hex2_ne : Real.exp c₂ ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Central binomial probability lower bound: for `r ≥ 1` and `M ≥ 2`,
`1 / (3 √r) ≤ C(r M, r) M^{-r} (1 - M^{-1})^{r M - r}`. -/
private theorem binom_central_ge {r M : ℕ} (hr : 1 ≤ r) (hM : 2 ≤ M) :
    1 / (3 * √(r : ℝ)) ≤
      (Nat.choose (r * M) r : ℝ) * ((M : ℝ)⁻¹) ^ r * (1 - (M : ℝ)⁻¹) ^ (r * M - r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hM1_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hsub : r * M - r = r * (M - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hadd_exp : r + r * (M - 1) = r * M := by
    calc r + r * (M - 1) = r * (1 + (M - 1)) := by ring
      _ = r * M := by rw [Nat.add_sub_of_le (by omega : 1 ≤ M)]
  have hchoose_eq : (Nat.choose (r * M) r : ℝ) =
      ((r * M).factorial : ℝ) / ((r.factorial : ℝ) * ((r * (M - 1)).factorial : ℝ)) := by
    have hnat :=
      Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_right r (by omega : 0 < M))
    rw [hsub] at hnat
    have hreal : (Nat.choose (r * M) r : ℝ) * (r.factorial : ℝ) * ((r * (M - 1)).factorial : ℝ) =
        ((r * M).factorial : ℝ) := by exact_mod_cast hnat
    rw [eq_div_iff (by positivity)]; linarith
  set A : ℝ := √(2 * Real.pi * r)
  set c₁ : ℝ := 1 / (12 * (r : ℝ)); set c₂ : ℝ := 1 / (12 * ((r * (M - 1) : ℕ) : ℝ))
  have hrM1_pos : 0 < r * (M - 1) := Nat.mul_pos (by omega) (by omega)
  have hfrac_ge :
      √(2 * Real.pi * ((r * M : ℕ) : ℝ)) * (((r * M : ℕ) : ℝ) / Real.exp 1) ^ (r * M) /
        ((A * ((r : ℝ) / Real.exp 1) ^ r * Real.exp c₁) *
          (√(2 * Real.pi * ((r * (M - 1) : ℕ) : ℝ)) *
            (((r * (M - 1) : ℕ) : ℝ) / Real.exp 1) ^ (r * (M - 1)) * Real.exp c₂)) ≤
      (Nat.choose (r * M) r : ℝ) := by
    rw [hchoose_eq]
    exact div_le_div₀ (by positivity [Real.pi_pos]) (Stirling.le_factorial_stirling (r * M))
      (by positivity) (mul_le_mul (factorial_le_stirling_mul_exp hr)
        (factorial_le_stirling_mul_exp hrM1_pos) (by positivity) (by positivity [Real.pi_pos]))
  have hpow_prob : ((M : ℝ)⁻¹) ^ r * (1 - (M : ℝ)⁻¹) ^ (r * M - r) =
      ((M - 1 : ℕ) : ℝ) ^ (r * (M - 1)) / (M : ℝ) ^ (r * M) := by
    rw [hsub, show 1 - (M : ℝ)⁻¹ = ((M - 1 : ℕ) : ℝ) / (M : ℝ) by rw [hM1_cast]; field_simp,
      div_pow, inv_pow, mul_div_assoc', inv_mul_eq_div, div_div, ← pow_add, hadd_exp]
  have hsqrt_M : 1 ≤ √((M : ℝ) / ((M - 1 : ℕ) : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ hM1_pos, one_mul, hM1_cast]
    linarith
  have hexp_le : Real.exp (c₁ + c₂) ≤ Real.exp (1 / 6) := Real.exp_le_exp.2 (by
    have h1 : c₁ ≤ 1 / 12 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith [Nat.one_le_cast (α := ℝ).2 hr]
    have h2 : c₂ ≤ 1 / 12 := by
      have : (0 : ℝ) < ((r * (M - 1) : ℕ) : ℝ) := Nat.cast_pos.2 hrM1_pos
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith [Nat.one_le_cast (α := ℝ).2 hrM1_pos]
    linarith)
  have hden_le : A * Real.exp (c₁ + c₂) ≤ 3 * √(r : ℝ) := by
    rw [show A = √(2 * Real.pi) * √(r : ℝ) from Real.sqrt_mul (by positivity [Real.pi_pos]) _]
    have h1 := mul_le_mul_of_nonneg_left hexp_le
      (by positivity [Real.pi_pos] : 0 ≤ √(2 * Real.pi) * √(r : ℝ))
    have h2 := mul_le_mul_of_nonneg_right
      sqrt_two_pi_mul_exp_one_sixth_le_three (Real.sqrt_nonneg (r : ℝ))
    linarith
  have hstep : 1 / (3 * √(r : ℝ)) ≤ √((M : ℝ) / ((M - 1 : ℕ) : ℝ)) / (A * Real.exp (c₁ + c₂)) :=
    (one_div_le_one_div_of_le (by positivity [Real.pi_pos]) hden_le).trans
      (div_le_div_of_nonneg_right hsqrt_M (by positivity [Real.pi_pos]))
  rw [mul_assoc, hpow_prob]
  exact hstep.trans ((stirling_binom_cancel hr hM c₁ c₂) ▸
    mul_le_mul_of_nonneg_right hfrac_ge (by positivity))

/-! ### Theorem 2(3): Matching width-`w` `Tribes` level-`k` lower bound -/

/-- Helper: trimming a prefix sum of `pmfZ w r` to the support `range (r * w + 1)`. -/
private theorem sum_range_pmfZ_eq_filter (w r n : ℕ) :
    ∑ m ∈ range n, pmfZ w r m = ∑ m ∈ (range (r * w + 1)).filter (fun m => m < n), pmfZ w r m := by
  have h1 : ∑ m ∈ range n, pmfZ w r m =
      ∑ m ∈ (range n).filter (fun m => m ≤ r * w), pmfZ w r m :=
    (sum_subset (filter_subset _ _) fun m _ hm => by
      simp only [mem_filter] at hm
      exact pmfZ_eq_zero_of_gt w r m (Nat.lt_of_not_ge fun hle => hm ⟨‹_›, hle⟩)).symm
  rw [h1]; congr 1; ext m; simp only [mem_filter, mem_range]; omega

private theorem pmfZ_one_eq (r m : ℕ) : pmfZ 1 r m = if m = r then 1 else 0 := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [pmfZ, discConv]
    have hY1 (j : ℕ) : pmfY 1 j = if j = 1 then 1 else 0 := by
      unfold pmfY
      by_cases hj : j = 1
      · subst hj; simp only [le_refl, and_self, ↓reduceIte, Nat.choose_self, Nat.cast_one,
          zOpt_one, pow_one, mul_one]
      · simp only [show ¬(1 ≤ j ∧ j ≤ 1) by omega, hj, ↓reduceIte]
    simp_rw [hY1, ih]
    by_cases hm : m = r + 1
    · subst hm; rw [ite_eq_left rfl, sum_eq_single 1]
      · simp
      · intro j _ hj; rw [ite_eq_right hj, zero_mul]
      · intro h1; exact absurd (mem_range.2 (by omega)) h1
    · rw [ite_eq_right hm]
      refine sum_eq_zero fun j hj_mem => ?_
      have hjle := mem_range.1 hj_mem
      by_cases hj : j = 1
      · subst hj; rw [ite_eq_right (by omega : m - 1 ≠ r), mul_zero]
      · rw [ite_eq_right hj, zero_mul]

private theorem exists_median_crossing_pmfZ {w k : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
      1 / 2 ≤ ∑ m ∈ (range (r * w + 1)).filter (fun m => m ≤ k), pmfZ w r m ∧
      1 / 4 < ∑ m ∈ (range (r * w + 1)).filter (fun m => k ≤ m), pmfZ w r m := by
  let cdf : ℕ → ℝ := fun r => ∑ m ∈ range (k + 1), pmfZ w r m
  have hcdf_zero : cdf 0 = 1 := by
    dsimp only [cdf]; rw [sum_eq_single 0]
    · simp [pmfZ]
    · intro m _ hm; simp [pmfZ, hm]
    · intro h0; exact absurd (mem_range.2 (Nat.succ_pos k)) h0
  have hcdf_one : Real.log 2 ≤ cdf 1 := by
    dsimp only [cdf]
    have hpmf1 : pmfZ w 1 1 = pmfY w 1 := by
      simp only [pmfZ, discConv, sum_range_succ, range_one, sum_singleton, Nat.sub_zero,
        Nat.sub_self, ↓reduceIte, mul_one, pmfY_zero, zero_mul, zero_add]
    exact (pmfY_one_ge_log_two hw).trans (hpmf1 ▸ single_le_sum
      (fun m _ => pmfZ_nonneg hw 1 m) (mem_range.2 (by omega)))
  have hcdf_succ : cdf (k + 1) = 0 :=
    sum_eq_zero fun m hm => pmfZ_eq_zero_of_lt w (k + 1) m (mem_range.1 hm)
  have hex : ∃ r : ℕ, cdf r < 1 / 2 := ⟨k + 1, by rw [hcdf_succ]; norm_num⟩
  set r₁ := Nat.find hex
  have hr₁_spec : cdf r₁ < 1 / 2 := Nat.find_spec hex
  have hr₁_le : r₁ ≤ k + 1 := Nat.find_min' hex (by rw [hcdf_succ]; norm_num)
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr₁_ge2 : 2 ≤ r₁ := by
    by_contra hlt; rcases (by omega : r₁ = 0 ∨ r₁ = 1) with h0 | h1
    · rw [h0, hcdf_zero] at hr₁_spec; linarith
    · rw [h1] at hr₁_spec; linarith
  set r := r₁ - 1
  have hcdf_ge : 1 / 2 ≤ cdf r := not_lt.1 (Nat.find_min hex (by omega))
  have hcdf_next_lt : cdf (r + 1) < 1 / 2 := by rwa [show r + 1 = r₁ by omega]
  have hstep_cdf : pmfY w 1 * ∑ t ∈ range k, pmfZ w r t ≤ cdf (r + 1) := by
    dsimp only [cdf]; rw [mul_sum, sum_range_succ']
    refine le_trans (sum_le_sum fun t _ => ?_) (le_add_of_nonneg_right (pmfZ_nonneg hw (r + 1) 0))
    rw [pmfZ, discConv]
    have h1 := single_le_sum (s := range (t + 1 + 1)) (a := 1)
      (f := fun j => pmfY w j * pmfZ w r (t + 1 - j))
      (fun j _ => mul_nonneg (pmfY_nonneg hw j) (pmfZ_nonneg hw r _)) (mem_range.2 (by omega))
    rwa [Nat.add_sub_cancel] at h1
  have hlt_k : ∑ t ∈ range k, pmfZ w r t < 3 / 4 := by
    have hsum_nn : 0 ≤ ∑ t ∈ range k, pmfZ w r t := sum_nonneg fun t _ => pmfZ_nonneg hw r t
    have := mul_le_mul_of_nonneg_right (pmfY_one_ge_log_two hw) hsum_nn; nlinarith
  refine ⟨r, by omega, by omega, ?_, ?_⟩
  · have heq : cdf r = ∑ m ∈ (range (r * w + 1)).filter (fun m => m ≤ k), pmfZ w r m := by
      dsimp only [cdf]; rw [sum_range_pmfZ_eq_filter]
      refine sum_congr (by ext m; simp only [mem_filter]; exact
        ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩) (fun _ _ => rfl)
    linarith
  · have hsplit : ∑ m ∈ range (r * w + 1), pmfZ w r m =
        (∑ m ∈ (range (r * w + 1)).filter (fun m => m < k), pmfZ w r m) +
        (∑ m ∈ (range (r * w + 1)).filter (fun m => k ≤ m), pmfZ w r m) := by
      rw [← sum_filter_add_sum_filter_not (range (r * w + 1)) (fun m => m < k)]
      congr 2; ext m; simp only [mem_filter, not_lt]
    rw [sum_pmfZ hw r, ← sum_range_pmfZ_eq_filter] at hsplit; linarith

private theorem unimodal_window_pmfZ_bound {w r k L : ℕ} (hw : 1 ≤ w) {S : Finset ℕ}
    {c : ℝ} (hc : c ≤ ∑ m ∈ S, pmfZ w r m) (f : ℕ → ℕ)
    (htail : ∑ m ∈ S.filter (fun m => L ≤ f m), pmfZ w r m ≤ 1 / 9)
    (hinj : Set.InjOn f (S.filter fun m => f m < L))
    (hmono : ∀ m ∈ S.filter (fun m => f m < L), pmfZ w r m ≤ pmfZ w r k) :
    c - 1 / 9 ≤ (L : ℝ) * pmfZ w r k := by
  set W := S.filter fun m => f m < L
  have hsplit : ∑ m ∈ S, pmfZ w r m =
      (∑ m ∈ S.filter (fun m => L ≤ f m), pmfZ w r m) + ∑ m ∈ W, pmfZ w r m := by
    rw [← sum_filter_add_sum_filter_not S (fun m => L ≤ f m)]
    congr 2; ext m; simp only [W, mem_filter, not_le]
  have hW_card : #W ≤ L :=
    (card_le_card_of_injOn f (fun m hm => mem_range.2 (mem_filter.1 hm).2) hinj).trans_eq
      (card_range L)
  have hW_sum : ∑ m ∈ W, pmfZ w r m ≤ (L : ℝ) * pmfZ w r k :=
    (sum_le_sum hmono).trans (by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hW_card) (pmfZ_nonneg hw r k))
  linarith

/-- Local probability lower bound for `Z_{r*}`: for every `w ≥ 1` and `k ≥ 1`, there exists
`r ∈ [1, k]` with `1 / (33 √k) ≤ pmfZ w r k`. -/
private theorem exists_pmfZ_ge {w k : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ 1 / (33 * √(k : ℝ)) ≤ pmfZ w r k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hsqrtk_ge1 : 1 ≤ √(k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hk_pos.le, one_pow]; exact Nat.one_le_cast.2 hk
  rcases eq_or_lt_of_le hw with rfl | hw2
  · refine ⟨k, hk, le_rfl, ?_⟩
    rw [pmfZ_one_eq k k, ite_eq_left rfl, div_le_one (by positivity)]; linarith
  · obtain ⟨r, hr1, hrk, hle_sum, hge_sum⟩ := exists_median_crossing_pmfZ hw hk
    set μ : ℝ := (r : ℝ) * meanY w
    set σ : ℝ := √((r : ℝ) * varY w)
    have hvar_pos : 0 < (r : ℝ) * varY w :=
      mul_pos (Nat.cast_pos.2 (by omega)) (varY_pos_of_two_le hw2)
    have hσ_pos : 0 < σ := Real.sqrt_pos.2 hvar_pos
    have hσ_sq : σ ^ 2 = (r : ℝ) * varY w := Real.sq_sqrt hvar_pos.le
    have hσ_le : σ ≤ √((k : ℝ) / 2) := Real.sqrt_le_sqrt (by
      have : (r : ℝ) ≤ k := Nat.cast_le.2 hrk
      nlinarith [varY_le_half hw, varY_pos_of_two_le hw2])
    have hcheb_gt_quarter {S : Finset ℕ} (hS : S ⊆ range (r * w + 1))
        (hmass : 1 / 4 < ∑ m ∈ S, pmfZ w r m)
        (hdev : ∀ m ∈ S, 2 * σ ≤ |(m : ℝ) - μ|) : False := by
      have hcheb := chebyshev_pmfZ hw r (c := 2 * σ) (by positivity) S hS hdev
      have := (mul_lt_mul_of_pos_left hmass (by positivity : 0 < (2 * σ) ^ 2)).trans_le hcheb
      nlinarith [hσ_sq, hvar_pos]
    have hk_ge_mu : μ - 2 * σ ≤ (k : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hcheb_gt_quarter (S := (range (r * w + 1)).filter fun m => m ≤ k)
        (filter_subset _ _) (by linarith) fun m hm => by
        have : (m : ℝ) ≤ k := Nat.cast_le.2 (mem_filter.1 hm).2
        rw [abs_of_neg (by linarith)]; linarith
    have hk_le_mu : (k : ℝ) ≤ μ + 2 * σ := by
      by_contra hlt; push Not at hlt
      exact hcheb_gt_quarter (S := (range (r * w + 1)).filter fun m => k ≤ m)
        (filter_subset _ _) hge_sum fun m hm => by
        have : (k : ℝ) ≤ m := Nat.cast_le.2 (mem_filter.1 hm).2
        rw [abs_of_pos (by linarith)]; linarith
    set L : ℕ := ⌊5 * σ⌋₊ + 1
    have hL_gt : 5 * σ < (L : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (5 * σ)
    have hL_le : (L : ℝ) ≤ 5 * σ + 1 := by
      have := Nat.floor_le (by positivity : 0 ≤ 5 * σ); push_cast [L]; linarith
    have htail_bound (S : Finset ℕ) (hS : S ⊆ range (r * w + 1))
        (hdev : ∀ m ∈ S, 3 * σ ≤ |(m : ℝ) - μ|) : ∑ m ∈ S, pmfZ w r m ≤ 1 / 9 := by
      have hcheb := chebyshev_pmfZ hw r (c := 3 * σ) (by positivity) S hS hdev
      have : 9 * ((r : ℝ) * varY w) * ∑ m ∈ S, pmfZ w r m ≤ (r : ℝ) * varY w := by nlinarith [hσ_sq]
      nlinarith [hvar_pos]
    obtain ⟨mode, hmode_left, hmode_right⟩ := exists_mode_pmfZ hw r
    have hwindow : (5 / 36 : ℝ) ≤ (L : ℝ) * pmfZ w r k := by
      by_cases hkm : k ≤ mode
      · have h := unimodal_window_pmfZ_bound (L := L) hw hle_sum (fun m => k - m)
          (htail_bound _ ((filter_subset _ _).trans (filter_subset _ _)) fun m hm => by
            have h1 : m ≤ k := (mem_filter.1 (mem_filter.1 hm).1).2
            have h2 : L ≤ k - m := (mem_filter.1 hm).2
            have hcast : (m : ℝ) + L ≤ k := by exact_mod_cast (by omega : m + L ≤ k)
            rw [abs_of_neg (by linarith)]; linarith)
          (fun m₁ hm₁ m₂ hm₂ heq => by
            have h1 := (mem_filter.1 (mem_filter.1 hm₁).1).2
            have h2 := (mem_filter.1 (mem_filter.1 hm₂).1).2; dsimp only at heq; omega)
          (fun m hm => hmode_left m k (mem_filter.1 (mem_filter.1 hm).1).2 hkm)
        linarith
      · have hmk : mode ≤ k := by omega
        have h := unimodal_window_pmfZ_bound (L := L) hw hge_sum.le (fun m => m - k)
          (htail_bound _ ((filter_subset _ _).trans (filter_subset _ _)) fun m hm => by
            have h1 : k ≤ m := (mem_filter.1 (mem_filter.1 hm).1).2
            have h2 : L ≤ m - k := (mem_filter.1 hm).2
            have hcast : (k : ℝ) + L ≤ m := by exact_mod_cast (by omega : k + L ≤ m)
            rw [abs_of_pos (by linarith)]; linarith)
          (fun m₁ hm₁ m₂ hm₂ heq => by
            have h1 := (mem_filter.1 (mem_filter.1 hm₁).1).2
            have h2 := (mem_filter.1 (mem_filter.1 hm₂).1).2; dsimp only at heq; omega)
          (fun m hm => hmode_right k m hmk (mem_filter.1 (mem_filter.1 hm).1).2)
        linarith
    have hL_bound : 36 * (L : ℝ) ≤ 165 * √(k : ℝ) := by
      have hsqrt2 : (90 : ℝ) * √2 + 36 ≤ 165 := by
        have hsq : (30 * √2) ^ 2 ≤ 43 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hdiv2 : √((k : ℝ) / 2) = √(k : ℝ) * (√2 / 2) := by
        rw [Real.sqrt_div hk_pos.le]
        have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp; linarith
      calc 36 * (L : ℝ) ≤ 36 * (5 * √((k : ℝ) / 2) + 1) := by linarith
        _ = 90 * √2 * √(k : ℝ) + 36 := by rw [hdiv2]; ring
        _ ≤ (90 * √2 + 36) * √(k : ℝ) := by linarith
        _ ≤ 165 * √(k : ℝ) := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
    refine ⟨r, hr1, hrk, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hpmf_nn : 0 ≤ pmfZ w r k := pmfZ_nonneg hw r k
    have hL_pos : (0 : ℝ) < L := by positivity
    nlinarith

/-- **Theorem 2(3) (matching width-`w` lower bound via `Tribes_{w, r * 2^w}`)**:
for every `w ≥ 1` and `k ≥ 1`, there exists `r ∈ {1, …, k}` such that `Tribes_{w, r * 2^w}`
satisfies `L_{1,k}(1 - Tribes_{w, r * 2^w}) ≥ (1 / (100 k)) * (2 ^ (1 / w) - 1) ^ (-k)`. -/
theorem exists_tribes_fourierLevelL1_ge {w k : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
      (1 / (100 * (k : ℝ))) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ k ≤
        fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w (r * 2 ^ w) x)) k := by
  obtain ⟨r, hr1, hrk, hpmfZ⟩ := exists_pmfZ_ge hw hk
  refine ⟨r, hr1, hrk, ?_⟩
  set M := 2 ^ w
  have hM2 : 2 ≤ M := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right two_pos hw)
  have hq : 0 ≤ 1 - (2⁻¹ : ℝ) ^ w := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos (α := ℝ).2 (by omega)
  have hsqrt_le : √(r : ℝ) ≤ √(k : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.2 hrk)
  have hbin_k : 1 / (3 * √(k : ℝ)) ≤
      (Nat.choose (r * M) r : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ r * (1 - (2⁻¹ : ℝ) ^ w) ^ (r * M - r) := by
    rw [show (2⁻¹ : ℝ) ^ w = (M : ℝ)⁻¹ by simp only [M, Nat.cast_pow, Nat.cast_ofNat, inv_pow]]
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (binom_central_ge hr1 hM2)
  have hsingle :
      (Nat.choose (r * M) r : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ r * (1 - (2⁻¹ : ℝ) ^ w) ^ (r * M - r) *
          pmfZ w r k ≤
        fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w (r * M) x)) k * zOpt w ^ k := by
    rw [fourierLevelL1_tribes_mul_zOpt_pow]
    exact single_le_sum (f := fun j => (Nat.choose (r * M) j : ℝ) * ((2⁻¹ : ℝ) ^ w) ^ j *
        (1 - (2⁻¹ : ℝ) ^ w) ^ (r * M - j) * pmfZ w j k)
      (fun j _ => mul_nonneg (by positivity) (pmfZ_nonneg hw j k))
      (mem_range.2 (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right r (by omega))))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h99 : 1 / (100 * (k : ℝ)) ≤ (1 / (3 * √(k : ℝ))) * (1 / (33 * √(k : ℝ))) := by
    rw [show (1 / (3 * √(k : ℝ))) * (1 / (33 * √(k : ℝ))) = 1 / (99 * (k : ℝ)) by
      have hsq : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt hk_pos.le
      field_simp; linarith]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hprod := h99.trans ((mul_le_mul hbin_k hpmfZ (by positivity) (by positivity)).trans hsingle)
  rw [show ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ k = (zOpt w ^ k)⁻¹ by rw [zOpt, inv_pow],
    mul_inv_le_iff₀ (pow_pos (zOpt_pos hw) k)]
  exact hprod

/-- Strict corollary of Theorem 2(3) with the explicit asymptotic base `w / ln 2 - 1 / 2`. -/
theorem exists_tribes_fourierLevelL1_gt {w k : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
      (1 / (100 * (k : ℝ))) * ((w : ℝ) / Real.log 2 - 1 / 2) ^ k <
        fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w (r * 2 ^ w) x)) k := by
  obtain ⟨r, hr1, hrk, hlb⟩ := exists_tribes_fourierLevelL1_ge hw hk
  refine ⟨r, hr1, hrk, lt_of_lt_of_le ?_ hlb⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hbase_nn : 0 ≤ (w : ℝ) / Real.log 2 - 1 / 2 := by
    have hdiv : 1 ≤ (w : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith [Nat.one_le_cast (α := ℝ).2 hw]
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (div_log_two_sub_half_lt_inv_two_rpow_sub_one hw) hbase_nn (by omega))
    (by positivity)

/-! ### Theorem 3(3): Matching size-`s` DNF level-`k` lower bound -/

/-- **Theorem 3(3) (matching size-`s` DNF lower bound)**:
for all `k ≥ 1` and `s ≥ 4 k`, choosing `w = ⌊log₂ (s / k)⌋₊ ≥ 2` and `r ∈ {1, …, k}` from
Theorem 2(3) gives a monotone DNF `tribesDNF w (r * 2^w)` of length `r * 2^w ≤ s` satisfying
`L_{1,k}(1 - Tribes_{w, r * 2^w}) ≥ (1 / (100 k)) * ((log₂ (s / k) - 1) / ln 2 - 1 / 2) ^ k`
[Tal2017]. -/
theorem exists_dnf_size_le_fourierLevelL1_ge {s k : ℕ} (hk : 1 ≤ k) (hsk : 4 * k ≤ s) :
    ∃ w r : ℕ, 2 ≤ w ∧ 1 ≤ r ∧ r ≤ k ∧ r * 2 ^ w ≤ s ∧
      (tribesDNF w (r * 2 ^ w)).length ≤ s ∧
      (1 / (100 * (k : ℝ))) * ((Real.logb 2 ((s : ℝ) / k) - 1) / Real.log 2 - 1 / 2) ^ k ≤
        fourierLevelL1 (fun x => 1 - bitVal ℝ (tribes w (r * 2 ^ w) x)) k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hsk_real : (4 : ℝ) ≤ (s : ℝ) / k := by rw [le_div_iff₀ hk_pos]; exact_mod_cast hsk
  have hlogb_ge2 : (2 : ℝ) ≤ Real.logb 2 ((s : ℝ) / k) := by
    have h4 : (2 : ℝ) = Real.logb 2 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    exact h4.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) hsk_real)
  set w := ⌊Real.logb 2 ((s : ℝ) / k)⌋₊
  have hw2 : 2 ≤ w := Nat.le_floor hlogb_ge2
  obtain ⟨r, hr1, hrk, hlb⟩ := exists_tribes_fourierLevelL1_gt (by omega : 1 ≤ w) hk
  have hk2w_le_s : k * 2 ^ w ≤ s := by
    have hpow_le : (2 : ℝ) ^ w ≤ (s : ℝ) / k := by
      rw [← Real.rpow_natCast]
      exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).1 (Nat.floor_le (by linarith))
    have hmul : (k : ℝ) * (2 : ℝ) ^ w ≤ s := by rwa [le_div_iff₀' hk_pos] at hpow_le
    exact_mod_cast hmul
  have hr2w_le_s : r * 2 ^ w ≤ s := (Nat.mul_le_mul_right (2 ^ w) hrk).trans hk2w_le_s
  refine ⟨w, r, hw2, hr1, hrk, hr2w_le_s, by rw [length_tribesDNF]; exact hr2w_le_s, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hbase_nn : 0 ≤ (Real.logb 2 ((s : ℝ) / k) - 1) / Real.log 2 - 1 / 2 := by
    have hdiv : 1 ≤ (Real.logb 2 ((s : ℝ) / k) - 1) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    linarith
  have hbase_le : (Real.logb 2 ((s : ℝ) / k) - 1) / Real.log 2 - 1 / 2 ≤
      (w : ℝ) / Real.log 2 - 1 / 2 := by
    have hfl : Real.logb 2 ((s : ℝ) / k) - 1 < (w : ℝ) :=
      Nat.sub_one_lt_floor (Real.logb 2 ((s : ℝ) / k))
    have := div_le_div_of_nonneg_right hfl.le hlog2_pos.le
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_le k) (by positivity))
    hlb.le

end Cslib.BitString
