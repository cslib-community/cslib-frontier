/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic

import CslibFrontier.Foundations.Analysis.NewmanRational.AbsApprox
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newman and Zolotarev–Gonchar Rational Approximation Lower Bounds

This module proves matching exponential lower bounds for degree-`≤ n` rational approximation of
`|x|` on `[-1, 1]` and `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]` via discrete geometric
root-exclusion over `ℂ` (left-half-plane Hurwitz root factorization).

## Main results

* `Cslib.Analysis.Newman.exp_neg_seven_sqrt_le_sup_abs_sub_rat`: Newman's `[Newman1964]`
  rational lower bound `(1 / 2) * exp (-7 * √n)` for `|x|` on `[-1, 1]` (sharpening the constant
  `9` to `7`).
* `Cslib.Analysis.Newman.exp_neg_eleven_le_sup_sign_sub_rat`: Zolotarev–Gonchar rational lower
  bound `exp (-11 * d / m)` for `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`, allowing poles in
  the dead zone `(-2 ^ (-m), 2 ^ (-m))` and outside `[-1, 1]`.

## Implementation notes

* Both lower bounds are driven by a single discrete Hurwitz estimate (`hurwitz_discrete_bound`)
  on a logarithmic grid `hurwitzGridPt δ h j = δ * exp (j * h)`.
* Factoring any nonzero `H : ℝ[X]` over `ℂ` shows that right-half-plane roots contribute
  `≤ 0` to `log (|H(x)| / |H(-x)|)` for `x > 0`, while each left-half-plane root `α` (with
  `α.re < 0`) excludes at most two grid indices `hurwitzBadIdx δ h (-α.re)` and contributes at
  most `72 / 10` to the Riemann-weighted sum over the remaining good indices.
* Naming the Hurwitz kernel (`hurwitzKernel`), logarithmic grid (`hurwitzGridPt`), split index
  (`hurwitzSplitIdx`), and left-half-plane root multiset (`negRealRoots`) keeps all internal
  statements free of `let`-bindings and eliminates duplicated degree/cardinality estimates.

## References

* [D. J. Newman, *Rational approximation to `|x|`*][Newman1964] (locator not verified against
  primary text)
* A. A. Gonchar, *Zolotarev problems connected with rational functions*, *Mat. Sb.* 78 (1969)
  (locator not verified against primary text)
-/

public section

namespace Cslib.Analysis.Newman

open Finset Polynomial

/-! ### 1. Discrete Hurwitz kernel and single-root Riemann-sum bounds -/

section HurwitzKernel

/-- The Hurwitz log-ratio kernel `log ((exp t + 1) / (exp t - 1))` for `t > 0`. -/
private noncomputable def hurwitzKernel (t : ℝ) : ℝ :=
  Real.log ((Real.exp t + 1) / (Real.exp t - 1))

/-- Logarithmic grid point `δ * exp (j * h)` on `[δ, 1]`. -/
private noncomputable def hurwitzGridPt (δ h : ℝ) (j : ℕ) : ℝ :=
  δ * Real.exp ((j : ℝ) * h)

/-- Index bracketing a positive root abscissa `r` on the logarithmic grid `δ * exp (j * h)`. -/
private noncomputable def hurwitzSplitIdx (δ h r : ℝ) : ℕ :=
  if r < δ then 0 else Nat.floor (Real.log (r / δ) / h)

/-- At most two grid indices excluded around the root abscissa `r`. -/
private noncomputable def hurwitzBadIdx (δ h r : ℝ) : Finset ℕ :=
  {hurwitzSplitIdx δ h r, hurwitzSplitIdx δ h r + 1}

/-- Roots of `H : ℝ[X]` in the open left half-plane `{α : ℂ | α.re < 0}`. -/
private noncomputable def negRealRoots (H : ℝ[X]) : Multiset ℂ :=
  (H.map (algebraMap ℝ ℂ)).roots.filter (fun α : ℂ => α.re < 0)

/-- Grid indices in `range M` outside the excluded neighborhood of every left-half-plane root. -/
private noncomputable def hurwitzGoodIdx (H : ℝ[X]) (δ h : ℝ) (M : ℕ) : Finset ℕ :=
  (range M) \ (negRealRoots H).toFinset.biUnion (fun α => hurwitzBadIdx δ h (-α.re))

/-- Pointwise separation and Hurwitz kernel upper bounds for a single positive abscissa `r` at
grid index `j`. -/
private structure HurwitzRootBound (δ h r : ℝ) (j : ℕ) : Prop where
  ne : hurwitzGridPt δ h j ≠ r
  le_left : j < hurwitzSplitIdx δ h r →
    Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤
      hurwitzKernel (((hurwitzSplitIdx δ h r - j : ℕ) : ℝ) * h)
  le_right : hurwitzSplitIdx δ h r + 2 ≤ j →
    Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤
      hurwitzKernel (((j - hurwitzSplitIdx δ h r - 1 : ℕ) : ℝ) * h)

private theorem card_negRealRoots_le (H : ℝ[X]) : (negRealRoots H).card ≤ H.natDegree := by
  have hdeg : (H.map (algebraMap ℝ ℂ)).natDegree = H.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective H
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
    ((Polynomial.card_roots' _).trans_eq hdeg)

private theorem card_hurwitzBadIdx_le (δ h r : ℝ) : (hurwitzBadIdx δ h r).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

private theorem log_factorial_ge (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) * Real.log K - (K : ℝ) + 1 ≤ ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hstep : (m : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      calc
        (m : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))
            ≤ (m : ℝ) * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) - 1) :=
              mul_le_mul_of_nonneg_left hlog hm_pos.le
        _ = 1 := by
              push_cast
              field_simp [hm_pos.ne']
              ring
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hstep
    cast_linarith [hstep, ih]

variable {h : ℝ}

private theorem hurwitzKernel_nonneg (hh0 : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ hurwitzKernel ((k : ℝ) * h) := by
  have hk_pos : 0 < (k : ℝ) * h := mul_pos (Nat.cast_pos.mpr (by omega)) hh0
  have hexp : 1 < Real.exp ((k : ℝ) * h) := Real.one_lt_exp_iff.mpr hk_pos
  apply Real.log_nonneg
  rw [one_le_div (by linarith)]
  linarith

private theorem hurwitz_single_side_small_le (hh0 : 0 < h) {K : ℕ} (hK1 : 1 ≤ K)
    (hKh_le : (K : ℝ) * h ≤ 1) :
    h * ∑ k ∈ Icc 1 K, hurwitzKernel ((k : ℝ) * h) ≤ 2 * Real.log 2 + 1 := by
  -- Pointwise bound `hurwitzKernel (k * h) ≤ log (4 / (k * h))` for `k * h ≤ 1`.
  have hterm1 : ∀ k ∈ Icc 1 K,
      hurwitzKernel ((k : ℝ) * h) ≤ 2 * Real.log 2 - Real.log h - Real.log (k : ℝ) := fun k hk => by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).left
    have hkK : k ≤ K := (mem_Icc.mp hk).right
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < (k : ℝ) * h := mul_pos hk_pos hh0
    have ht_le1 : (k : ℝ) * h ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) hh0.le).trans hKh_le
    have hden_ge : (k : ℝ) * h ≤ Real.exp ((k : ℝ) * h) - 1 := by
      linarith [Real.add_one_le_exp ((k : ℝ) * h)]
    have hnum_le : Real.exp ((k : ℝ) * h) + 1 ≤ 4 := by
      linarith [Real.exp_le_exp.mpr ht_le1, Real.exp_one_lt_d9]
    have hfrac : (Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1) ≤
        4 / ((k : ℝ) * h) :=
      div_le_div₀ (by norm_num) hnum_le ht_pos hden_ge
    have hpos_lhs : 0 < (Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1) :=
      div_pos (by positivity) (by linarith)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      ring
    calc
      hurwitzKernel ((k : ℝ) * h) ≤ Real.log (4 / ((k : ℝ) * h)) :=
        Real.log_le_log hpos_lhs hfrac
      _ = Real.log 4 - (Real.log (k : ℝ) + Real.log h) := by
        rw [Real.log_div (by norm_num) ht_pos.ne', Real.log_mul hk_pos.ne' hh0.ne']
      _ = 2 * Real.log 2 - Real.log h - Real.log (k : ℝ) := by
        rw [hlog4]
        ring
  -- Sum over `1 ≤ k ≤ K` and cancel `K * log K` against `log (K!)` via `log_factorial_ge`.
  have hsum1 : ∑ k ∈ Icc 1 K, hurwitzKernel ((k : ℝ) * h) ≤
      (K : ℝ) * (2 * Real.log 2 - Real.log h) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
    have hcard : (Icc 1 K).card = K := by
      rw [Nat.card_Icc]
      omega
    calc
      ∑ k ∈ Icc 1 K, hurwitzKernel ((k : ℝ) * h)
          ≤ ∑ k ∈ Icc 1 K, (2 * Real.log 2 - Real.log h - Real.log (k : ℝ)) :=
            Finset.sum_le_sum hterm1
      _ = (∑ _k ∈ Icc 1 K, (2 * Real.log 2 - Real.log h)) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) :=
            Finset.sum_sub_distrib _ _
      _ = (K : ℝ) * (2 * Real.log 2 - Real.log h) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hfac := log_factorial_ge K hK1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < (K : ℝ) * h := mul_pos hK_pos hh0
  have hulog : -((K : ℝ) * h * (Real.log K + Real.log h)) + (K : ℝ) * h ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos)
    rw [Real.log_div one_ne_zero hu_pos.ne', Real.log_one, zero_sub,
      Real.log_mul hK_pos.ne' hh0.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
    have hrhs : (K : ℝ) * h * (1 / ((K : ℝ) * h) - 1) = 1 - (K : ℝ) * h := by
      field_simp [hu_pos.ne']
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hsum1 hh0.le
  have hfac_h := mul_le_mul_of_nonneg_left hfac hh0.le
  nlinarith

private theorem hurwitz_tail_term_le {t : ℝ} (ht : 1 < t) :
    hurwitzKernel t ≤ (54 / 17 : ℝ) * Real.exp (-t) := by
  have hexp_gt1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr (by linarith)
  have hlog_le : hurwitzKernel t ≤ 2 / (Real.exp t - 1) := by
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : 0 < Real.exp t + 1) (by linarith : 0 < Real.exp t - 1))
    have h2 : (Real.exp t + 1) / (Real.exp t - 1) - 1 = 2 / (Real.exp t - 1) := by
      field_simp [show Real.exp t - 1 ≠ 0 by linarith]
      ring
    rwa [h2] at h1
  have heneg : Real.exp (-t) ≤ 10 / 27 := calc
    Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 10 / 27 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
  have hden_ge : (17 / 27 : ℝ) * Real.exp t ≤ Real.exp t - 1 := by
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hle := mul_le_mul_of_nonneg_left heneg (Real.exp_pos t).le
    linarith
  calc
    hurwitzKernel t ≤ 2 / (Real.exp t - 1) := hlog_le
    _ ≤ 2 / ((17 / 27 : ℝ) * Real.exp t) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    _ = (54 / 17 : ℝ) * Real.exp (-t) := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos _).ne']
        ring

private theorem hurwitz_single_side_tail_le (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) {K M : ℕ}
    (hK1h_gt : 1 < ((K : ℝ) + 1) * h) :
    h * ∑ k ∈ (Icc 1 M).filter (fun k => K < k), hurwitzKernel ((k : ℝ) * h) ≤ 6 / 5 := by
  -- Bound each tail term by `(54 / 17) * exp (-k * h)` and factor out `exp (-(K + 1) * h)`.
  have hsum_le : ∑ k ∈ (Icc 1 M).filter (fun k => K < k), hurwitzKernel ((k : ℝ) * h) ≤
      (54 / 17 : ℝ) * ∑ k ∈ (Icc 1 M).filter (fun k => K < k), Real.exp (-((k : ℝ) * h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => hurwitz_tail_term_le ?_
    have hkK : K + 1 ≤ k := (mem_filter.mp hk).right
    have hkK_r : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkK
    exact hK1h_gt.trans_le (mul_le_mul_of_nonneg_right hkK_r hh0.le)
  have hsub_shift : ∑ k ∈ (Icc 1 M).filter (fun k => K < k), Real.exp (-((k : ℝ) * h)) ≤
      Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) * ∑ j ∈ range (M + 1), (Real.exp (-h)) ^ j := by
    rw [Finset.mul_sum]
    have hinj : ∑ k ∈ (Icc 1 M).filter (fun k => K < k), Real.exp (-((k : ℝ) * h)) =
        ∑ j ∈ ((Icc 1 M).filter (fun k => K < k)).image (fun k => k - (K + 1)),
          Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) * (Real.exp (-h)) ^ j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkK : K + 1 ≤ k := (mem_filter.mp hk).right
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        rw [Nat.cast_sub hkK]
        ring
      · intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        have h1 : K + 1 ≤ k₁ := (mem_filter.mp hk₁).right
        have h2 : K + 1 ≤ k₂ := (mem_filter.mp hk₂).right
        omega
    rw [hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    have hkM : k ≤ M := (mem_Icc.mp (mem_filter.mp hk).left).right
    exact mem_range.mpr (by omega)
  -- Sum the geometric series and estimate `h / (1 - exp (-h)) ≤ 101 / 100`.
  have hexp_lt1 : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-h) := by linarith
  have hgeom : ∑ j ∈ range (M + 1), (Real.exp (-h)) ^ j ≤ 1 / (1 - Real.exp (-h)) := by
    rw [geom_sum_eq hexp_lt1.ne]
    have h1 : (Real.exp (-h) ^ (M + 1) - 1) / (Real.exp (-h) - 1) =
        (1 - Real.exp (-h) ^ (M + 1)) / (1 - Real.exp (-h)) := by
      field_simp [sub_ne_zero.mpr hexp_lt1.ne, hden_pos.ne']
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos (Real.exp_pos (-h)) (M + 1)]) hden_pos.le
  have hdiv_h : h / (1 - Real.exp (-h)) ≤ 101 / 100 := by
    have h2 : Real.exp (-h) ≤ 1 / (1 + h) :=
      (Real.exp_neg h).trans_le ((one_div (1 + h)).symm ▸ inv_anti₀ (by linarith)
        (by linarith [Real.add_one_le_exp h]))
    have h3 : 1 - 1 / (1 + h) = h / (1 + h) := by
      rw [one_sub_div (by linarith)]
      ring
    calc
      h / (1 - Real.exp (-h)) ≤ h / (h / (1 + h)) :=
        div_le_div_of_nonneg_left hh0.le (by positivity) (by linarith)
      _ = 1 + h := by field_simp [hh0.ne', show (1 + h : ℝ) ≠ 0 by linarith]
      _ ≤ 101 / 100 := by linarith
  have heK1 : Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) ≤ 1 / (2718 / 1000 : ℝ) := calc
    Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by cast_linarith [hK1h_gt])
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ (2718 / 1000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 2718 / 1000) (by linarith [Real.exp_one_gt_d9])
    _ = 1 / (2718 / 1000 : ℝ) := (one_div _).symm
  have hcomb : h * ((54 / 17 : ℝ) *
      (Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) * (1 / (1 - Real.exp (-h))))) ≤ 6 / 5 := by
    have hre : h * ((54 / 17 : ℝ) *
        (Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) * (1 / (1 - Real.exp (-h))))) =
        (54 / 17 : ℝ) * Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) * (h / (1 - Real.exp (-h))) := by
      ring
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left heK1 (by norm_num : (0 : ℝ) ≤ 54 / 17)
    have h2 := mul_le_mul h1 hdiv_h (div_nonneg hh0.le hden_pos.le) (by norm_num)
    linarith
  calc
    h * ∑ k ∈ (Icc 1 M).filter (fun k => K < k), hurwitzKernel ((k : ℝ) * h)
        ≤ h * ((54 / 17 : ℝ) *
            (Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) * ∑ j ∈ range (M + 1), (Real.exp (-h)) ^ j)) :=
          mul_le_mul_of_nonneg_left
            (hsum_le.trans (mul_le_mul_of_nonneg_left hsub_shift (by norm_num))) hh0.le
    _ ≤ h * ((54 / 17 : ℝ) *
          (Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) * (1 / (1 - Real.exp (-h))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le) (by norm_num)) hh0.le
    _ ≤ 6 / 5 := hcomb

private theorem hurwitz_single_side_sum_le (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (M : ℕ) :
    h * ∑ k ∈ Icc 1 M, hurwitzKernel ((k : ℝ) * h) ≤ 36 / 10 := by
  set K := Nat.floor (1 / h)
  have h100_le : (100 : ℝ) ≤ 1 / h := (le_div_iff₀ hh0).mpr (by linarith)
  have hK100 : 100 ≤ K := Nat.le_floor h100_le
  have hKh_le : (K : ℝ) * h ≤ 1 := (le_div_iff₀ hh0).mp (Nat.floor_le (by positivity))
  have hK1h_gt : 1 < ((K : ℝ) + 1) * h := (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one (1 / h))
  have hsplit : Icc 1 M = (Icc 1 M).filter (· ≤ K) ∪ (Icc 1 M).filter (fun k => K < k) := by
    ext k
    simp only [mem_union, mem_filter, mem_Icc]
    omega
  have hdisj : Disjoint ((Icc 1 M).filter (· ≤ K)) ((Icc 1 M).filter (fun k => K < k)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hsub : (Icc 1 M).filter (· ≤ K) ⊆ Icc 1 K := fun k hk => by
    simp only [mem_filter, mem_Icc] at hk ⊢
    omega
  have hpart1 : h * ∑ k ∈ (Icc 1 M).filter (· ≤ K), hurwitzKernel ((k : ℝ) * h) ≤
      2 * Real.log 2 + 1 :=
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k hk _ => hurwitzKernel_nonneg hh0 (mem_Icc.mp hk).left)) hh0.le).trans
      (hurwitz_single_side_small_le hh0 (by omega) hKh_le)
  have hpart2 := hurwitz_single_side_tail_le (M := M) hh0 hh1 hK1h_gt
  linarith [Real.log_two_lt_d9]

private theorem log_add_div_abs_sub_le_of_ratio {a b v : ℝ} (hb : 0 < b) (hv1 : 1 < v)
    (hba : b < a) (hratio : v ≤ a / b) :
    Real.log ((a + b) / |a - b|) ≤ Real.log ((v + 1) / (v - 1)) := by
  have heq : (a + b) / |a - b| = (a / b + 1) / (a / b - 1) := by
    rw [abs_of_pos (sub_pos.mpr hba)]
    field_simp [hb.ne']
  rw [heq]
  have hu1 : 1 < a / b := lt_of_lt_of_le hv1 hratio
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem hurwitz_single_root_ptwise {δ r : ℝ} (hδ : 0 < δ) (hh0 : 0 < h) (hr : 0 < r)
    {j : ℕ} (hj_not : j ∉ hurwitzBadIdx δ h r) : HurwitzRootBound δ h r j := by
  set j₀ := hurwitzSplitIdx δ h r
  set x := hurwitzGridPt δ h j
  have hj_ne0 : j ≠ j₀ := fun heq => hj_not (by simp [hurwitzBadIdx, j₀, heq])
  have hj_ne1 : j ≠ j₀ + 1 := fun heq => hj_not (by simp [hurwitzBadIdx, j₀, heq])
  have hx_pos : 0 < x := mul_pos hδ (Real.exp_pos _)
  by_cases hrd : r < δ
  · -- When `r < δ`, `j₀ = 0` and every non-excluded index satisfies `j ≥ 2` and `r < x`.
    have hj0_eq : j₀ = 0 := by simp [j₀, hurwitzSplitIdx, hrd]
    have hgt : r < x := by
      have : (1 : ℝ) ≤ Real.exp ((j : ℝ) * h) := Real.one_le_exp (by positivity)
      dsimp only [x, hurwitzGridPt]
      nlinarith
    refine ⟨hgt.ne', fun hlt => by omega, fun hge => ?_⟩
    have hratio : Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) ≤ x / r := by
      rw [le_div_iff₀ hr]
      have h1 : Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) ≤ Real.exp ((j : ℝ) * h) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : j - j₀ - 1 ≤ j)) hh0.le)
      dsimp only [x, hurwitzGridPt]
      nlinarith [Real.exp_pos (((j - j₀ - 1 : ℕ) : ℝ) * h)]
    have hexp1 : 1 < Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) :=
      Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hh0)
    exact log_add_div_abs_sub_le_of_ratio hr hexp1 hgt hratio
  · -- When `δ ≤ r`, `r` sits in `[δ * exp (j₀ * h), δ * exp ((j₀ + 1) * h))`.
    push Not at hrd
    have hj0_eq : j₀ = Nat.floor (Real.log (r / δ) / h) := by
      simp [j₀, hurwitzSplitIdx, not_lt.mpr hrd]
    have hlog_nonneg : 0 ≤ Real.log (r / δ) := Real.log_nonneg ((one_le_div hδ).mpr hrd)
    have hxj0_le : δ * Real.exp ((j₀ : ℝ) * h) ≤ r := by
      rw [← le_div_iff₀' hδ]
      have hj0_le : (j₀ : ℝ) * h ≤ Real.log (r / δ) := by
        rw [hj0_eq]
        exact (le_div_iff₀ hh0).mp (Nat.floor_le (by positivity))
      have := Real.exp_le_exp.mpr hj0_le
      rwa [Real.exp_log (div_pos hr hδ)] at this
    have hr_lt_xj1 : r < δ * Real.exp (((j₀ + 1 : ℕ) : ℝ) * h) := by
      rw [← div_lt_iff₀' hδ]
      have hj0_gt : Real.log (r / δ) < ((j₀ + 1 : ℕ) : ℝ) * h := by
        rw [hj0_eq]
        push_cast
        exact (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _)
      have := Real.exp_lt_exp.mpr hj0_gt
      rwa [Real.exp_log (div_pos hr hδ)] at this
    rcases (by omega : j < j₀ ∨ j₀ + 2 ≤ j) with hlt | hge
    · have hxj_lt : x < r := by
        have h1 : x < δ * Real.exp ((j₀ : ℝ) * h) := mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hh0)) hδ
        linarith
      refine ⟨hxj_lt.ne, fun _ => ?_, fun h => by omega⟩
      have hratio : Real.exp (((j₀ - j : ℕ) : ℝ) * h) ≤ r / x := by
        rw [le_div_iff₀ hx_pos]
        calc
          Real.exp (((j₀ - j : ℕ) : ℝ) * h) * x
              = δ * (Real.exp (((j₀ - j : ℕ) : ℝ) * h) * Real.exp ((j : ℝ) * h)) := by
                dsimp only [x, hurwitzGridPt]
                ring
          _ = δ * Real.exp ((j₀ : ℝ) * h) := by
                rw [← Real.exp_add, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hlt.le]
          _ ≤ r := hxj0_le
      have hexp1 : 1 < Real.exp (((j₀ - j : ℕ) : ℝ) * h) :=
        Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hh0)
      rw [add_comm x r, abs_sub_comm x r]
      exact log_add_div_abs_sub_le_of_ratio hx_pos hexp1 hxj_lt hratio
    · have hr_lt : r < x := by
        have h1 : δ * Real.exp (((j₀ + 1 : ℕ) : ℝ) * h) < x := mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr
            (mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : j₀ + 1 < j)) hh0)) hδ
        linarith
      refine ⟨hr_lt.ne', fun h => by omega, fun _ => ?_⟩
      have hidx_sum : j - j₀ - 1 + (j₀ + 1) = j := by omega
      have hratio : Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) ≤ x / r := by
        rw [le_div_iff₀ hr]
        calc
          Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) * r
              ≤ Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) *
                  (δ * Real.exp (((j₀ + 1 : ℕ) : ℝ) * h)) :=
                mul_le_mul_of_nonneg_left hr_lt_xj1.le (Real.exp_pos _).le
          _ = δ * (Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) *
                Real.exp (((j₀ + 1 : ℕ) : ℝ) * h)) := by ring
          _ = x := by
                dsimp only [x, hurwitzGridPt]
                rw [← Real.exp_add, ← add_mul, ← Nat.cast_add, hidx_sum]
      have hexp1 : 1 < Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) :=
        Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hh0)
      exact log_add_div_abs_sub_le_of_ratio hr hexp1 hr_lt hratio

private theorem hurwitz_sum_le_of_inj_bound (hh0 : 0 < h) (hh1 : h ≤ 1 / 100)
    {T : Finset ℕ} {f : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℕ}
    (hpt : ∀ j ∈ T, f j ≤ hurwitzKernel ((φ j : ℝ) * h))
    (hinj : Set.InjOn φ T) (himg : ∀ j ∈ T, φ j ∈ Icc 1 B) :
    h * ∑ j ∈ T, f j ≤ 36 / 10 := by
  have h1 : ∑ j ∈ T, f j ≤ ∑ j ∈ T, hurwitzKernel ((φ j : ℝ) * h) := Finset.sum_le_sum hpt
  have h2 : ∑ j ∈ T, hurwitzKernel ((φ j : ℝ) * h) =
      ∑ k ∈ T.image φ, hurwitzKernel ((k : ℝ) * h) :=
    (Finset.sum_image (f := fun k : ℕ => hurwitzKernel ((k : ℝ) * h)) hinj).symm
  have hsub : T.image φ ⊆ Icc 1 B := Finset.image_subset_iff.mpr himg
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k hk _ => hurwitzKernel_nonneg hh0 (mem_Icc.mp hk).left)
  exact (mul_le_mul_of_nonneg_left ((h1.trans_eq h2).trans h3) hh0.le).trans
    (hurwitz_single_side_sum_le hh0 hh1 B)

private theorem hurwitz_single_root_sum_le {δ r : ℝ} (hδ : 0 < δ) (hh0 : 0 < h)
    (hh1 : h ≤ 1 / 100) (hr : 0 < r) {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ (range M) \ hurwitzBadIdx δ h r) :
    (∀ j ∈ S, hurwitzGridPt δ h j ≠ r) ∧
    h * ∑ j ∈ S, Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤ 72 / 10 := by
  set j₀ := hurwitzSplitIdx δ h r
  have hpt : ∀ j ∈ S, HurwitzRootBound δ h r j := fun j hj =>
    hurwitz_single_root_ptwise hδ hh0 hr (Finset.mem_sdiff.mp (hS hj)).right
  refine ⟨fun j hj => (hpt j hj).ne, ?_⟩
  -- Split `S` into indices strictly left of `j₀` and at least `j₀ + 2`,
  -- bounding each side by `3.6`.
  set S_L := S.filter (· < j₀)
  set S_R := S.filter (fun j => j₀ + 2 ≤ j)
  have hS_eq : S = S_L ∪ S_R := by
    ext j
    simp only [S_L, S_R, mem_union, mem_filter]
    constructor
    · intro hj
      have hnot := (Finset.mem_sdiff.mp (hS hj)).right
      have h1 : j ≠ j₀ := fun heq => hnot (by simp [hurwitzBadIdx, j₀, heq])
      have h2 : j ≠ j₀ + 1 := fun heq => hnot (by simp [hurwitzBadIdx, j₀, heq])
      by_cases hlt : j < j₀
      · exact Or.inl ⟨hj, hlt⟩
      · exact Or.inr ⟨hj, by omega⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hS_disj : Disjoint S_L S_R := Finset.disjoint_left.mpr fun j h1 h2 => by
    simp only [S_L, S_R, mem_filter] at h1 h2
    omega
  have hL : h * ∑ j ∈ S_L, Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤
      36 / 10 :=
    hurwitz_sum_le_of_inj_bound hh0 hh1 (B := max M j₀)
      (fun j hj => (hpt j (mem_filter.mp hj).left).le_left (mem_filter.mp hj).right)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have hlt1 : j₁ < j₀ := (mem_filter.mp hj₁).right
        have hlt2 : j₂ < j₀ := (mem_filter.mp hj₂).right
        omega)
      (fun j hj => by
        have hlt : j < j₀ := (mem_filter.mp hj).right
        exact mem_Icc.mpr ⟨by omega, by omega⟩)
  have hR : h * ∑ j ∈ S_R, Real.log ((hurwitzGridPt δ h j + r) / |hurwitzGridPt δ h j - r|) ≤
      36 / 10 :=
    hurwitz_sum_le_of_inj_bound hh0 hh1 (B := M)
      (fun j hj => (hpt j (mem_filter.mp hj).left).le_right (mem_filter.mp hj).right)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have hge1 : j₀ + 2 ≤ j₁ := (mem_filter.mp hj₁).right
        have hge2 : j₀ + 2 ≤ j₂ := (mem_filter.mp hj₂).right
        omega)
      (fun j hj => by
        have hj_M : j < M := mem_range.mp (Finset.mem_sdiff.mp (hS (mem_filter.mp hj).left)).left
        have hge : j₀ + 2 ≤ j := (mem_filter.mp hj).right
        exact mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hS_eq, Finset.sum_union hS_disj, mul_add]
  linarith

end HurwitzKernel

/-! ### 2. Complex factorization and master discrete Hurwitz bound -/

section HurwitzMaster

private theorem multiset_log_prod_div {x : ℝ} (s : Multiset ℂ)
    (h1 : ∀ α ∈ s, 0 < ‖(x : ℂ) - α‖) (h2 : ∀ α ∈ s, 0 < ‖((-x : ℝ) : ℂ) - α‖) :
    Real.log ((s.map fun α => ‖(x : ℂ) - α‖).prod /
      (s.map fun α => ‖((-x : ℝ) : ℂ) - α‖).prod) =
      (s.map fun α => Real.log (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      mul_div_mul_comm, Multiset.map_cons, Multiset.sum_cons]
    have ha_pos : 0 < ‖(x : ℂ) - a‖ / ‖((-x : ℝ) : ℂ) - a‖ :=
      div_pos (h1 a (Multiset.mem_cons_self a s)) (h2 a (Multiset.mem_cons_self a s))
    have hs_pos1 : 0 < (s.map fun α => ‖(x : ℂ) - α‖).prod :=
      Multiset.prod_pos fun y hy => by
        rw [Multiset.mem_map] at hy
        obtain ⟨α, hα, rfl⟩ := hy
        exact h1 α (Multiset.mem_cons_of_mem hα)
    have hs_pos2 : 0 < (s.map fun α => ‖((-x : ℝ) : ℂ) - α‖).prod :=
      Multiset.prod_pos fun y hy => by
        rw [Multiset.mem_map] at hy
        obtain ⟨α, hα, rfl⟩ := hy
        exact h2 α (Multiset.mem_cons_of_mem hα)
    rw [Real.log_mul ha_pos.ne' (div_pos hs_pos1 hs_pos2).ne',
      ih (fun α hα => h1 α (Multiset.mem_cons_of_mem hα))
        (fun α hα => h2 α (Multiset.mem_cons_of_mem hα))]

private theorem hurwitz_single_complex_root_le {x : ℝ} (hx : 0 < x) {α : ℂ}
    (hp1 : 0 < ‖(x : ℂ) - α‖) (hp2 : 0 < ‖((-x : ℝ) : ℂ) - α‖)
    (hAvoid : α.re < 0 → x ≠ -α.re) :
    Real.log (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖) ≤
      if α.re < 0 then Real.log ((x + (-α.re)) / |x - (-α.re)|) else 0 := by
  have hsq_pos : ‖(x : ℂ) - α‖ ^ 2 = (x - α.re) ^ 2 + α.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hsq_neg : ‖((-x : ℝ) : ℂ) - α‖ ^ 2 = (x + α.re) ^ 2 + α.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  by_cases hre : α.re < 0
  · simp only [hre, ↓reduceIte]
    have habs_pos : 0 < |x - (-α.re)| := abs_pos.mpr (sub_ne_zero.mpr (hAvoid hre))
    have hratio_sq : (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖) ^ 2 ≤
        ((x + (-α.re)) / |x - (-α.re)|) ^ 2 := by
      rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_pos hp2) (sq_pos_of_pos habs_pos),
        sq_abs, hsq_pos, hsq_neg]
      have hneg_re : 0 < -α.re := by linarith
      have h4 : 0 ≤ 4 * x * (-α.re) * α.im ^ 2 := by positivity
      nlinarith
    have hnonneg : 0 ≤ (x + (-α.re)) / |x - (-α.re)| := div_nonneg (by linarith) habs_pos.le
    have hratio : ‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖ ≤ (x + (-α.re)) / |x - (-α.re)| := by
      nlinarith [sq_nonneg (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖ -
        (x + (-α.re)) / |x - (-α.re)|)]
    exact Real.log_le_log (div_pos hp1 hp2) hratio
  · simp only [hre, ↓reduceIte]
    have hre0 : 0 ≤ α.re := not_lt.mp hre
    have hle_sq : ‖(x : ℂ) - α‖ ^ 2 ≤ ‖((-x : ℝ) : ℂ) - α‖ ^ 2 := by nlinarith [hsq_pos, hsq_neg]
    have hle : ‖(x : ℂ) - α‖ ≤ ‖((-x : ℝ) : ℂ) - α‖ := by nlinarith
    exact Real.log_nonpos (div_nonneg hp1.le hp2.le) ((div_le_one hp2).mpr hle)

private theorem hurwitz_complex_factor_bound {H : ℝ[X]} (hH : H ≠ 0) {x : ℝ} (hx : 0 < x)
    (hHx : H.eval x ≠ 0)
    (hAvoid : ∀ α ∈ (H.map (algebraMap ℝ ℂ)).roots, α.re < 0 → x ≠ -α.re) :
    H.eval (-x) ≠ 0 ∧
    Real.log (|H.eval x| / |H.eval (-x)|) ≤
      ((negRealRoots H).map fun α => Real.log ((x + (-α.re)) / |x - (-α.re)|)).sum := by
  classical
  set Hc : ℂ[X] := H.map (algebraMap ℝ ℂ)
  have hHc_ne : Hc ≠ 0 := fun h0 =>
    hH (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa [Hc] using h0))
  have hsplits : Hc.Splits := IsAlgClosed.splits Hc
  -- Factor `|H(u)| = ‖Hc.leadingCoeff‖ * ∏_{α ∈ Hc.roots} ‖u - α‖`.
  have hnorm_eval : ∀ u : ℝ, |H.eval u| = ‖Hc.eval (u : ℂ)‖ := fun u => by
    dsimp only [Hc]
    have h1 : (H.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ u) = algebraMap ℝ ℂ (H.eval u) :=
      Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := H) (x := u)
    change |H.eval u| = ‖(H.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ u)‖
    rw [h1]
    exact (Complex.norm_real _).symm
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  have heval_norm : ∀ u : ℝ, |H.eval u| =
      ‖Hc.leadingCoeff‖ * (Hc.roots.map fun α => ‖(u : ℂ) - α‖).prod := fun u => by
    rw [hnorm_eval u, hsplits.eval_eq_prod_roots (u : ℂ), norm_mul, hnorm_prod, Multiset.map_map]
    rfl
  have hlead_pos : 0 < ‖Hc.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hHc_ne)
  have hfactor_pos_neg : ∀ α ∈ Hc.roots, 0 < ‖((-x : ℝ) : ℂ) - α‖ := fun α hα => by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hre : -x = α.re := by simpa using congrArg Complex.re heq
    by_cases hαre : α.re < 0
    · exact hAvoid α hα hαre (by linarith)
    · linarith
  have hHneg_ne : H.eval (-x) ≠ 0 := by
    intro h0
    have hnorm0 : |H.eval (-x)| = 0 := by simp [h0]
    rw [heval_norm (-x)] at hnorm0
    have hprod_pos : 0 < (Hc.roots.map fun α => ‖((-x : ℝ) : ℂ) - α‖).prod :=
      Multiset.prod_pos fun y hy => by
        rw [Multiset.mem_map] at hy
        obtain ⟨α, hα, rfl⟩ := hy
        exact hfactor_pos_neg α hα
    linarith [mul_pos hlead_pos hprod_pos]
  refine ⟨hHneg_ne, ?_⟩
  -- Cancel the leading coefficient and sum the per-root log-ratio upper bounds.
  have hfactor_pos_pos : ∀ α ∈ Hc.roots, 0 < ‖(x : ℂ) - α‖ := fun α hα => by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have h0 : Hc.eval (x : ℂ) = 0 := by
      rw [heq]
      exact (Polynomial.mem_roots hHc_ne).mp hα
    have : |H.eval x| = 0 := by rw [hnorm_eval x, h0, norm_zero]
    exact hHx (abs_eq_zero.mp this)
  rw [heval_norm x, heval_norm (-x), mul_div_mul_left _ _ hlead_pos.ne',
    multiset_log_prod_div Hc.roots hfactor_pos_pos hfactor_pos_neg]
  have hsum_bound : ∀ s : Multiset ℂ,
      (∀ α ∈ s, 0 < ‖(x : ℂ) - α‖) → (∀ α ∈ s, 0 < ‖((-x : ℝ) : ℂ) - α‖) →
      (∀ α ∈ s, α.re < 0 → x ≠ -α.re) →
      (s.map fun α => Real.log (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖)).sum ≤
        ((s.filter (fun α : ℂ => α.re < 0)).map
          fun α => Real.log ((x + (-α.re)) / |x - (-α.re)|)).sum := fun s => by
    induction s using Multiset.induction_on with
    | empty =>
      intro _ _ _
      simp
    | cons α s ih =>
      intro h1 h2 h3
      have ih' := ih (fun β hβ => h1 β (Multiset.mem_cons_of_mem hβ))
        (fun β hβ => h2 β (Multiset.mem_cons_of_mem hβ))
        (fun β hβ => h3 β (Multiset.mem_cons_of_mem hβ))
      have hα := hurwitz_single_complex_root_le hx (h1 α (Multiset.mem_cons_self α s))
        (h2 α (Multiset.mem_cons_self α s)) (h3 α (Multiset.mem_cons_self α s))
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
      split_ifs at hα ⊢ with hre
      · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
          Multiset.sum_singleton]
        linarith
      · simp only [zero_add]
        linarith
  exact hsum_bound Hc.roots hfactor_pos_pos hfactor_pos_neg hAvoid

private theorem hurwitz_good_sum_le {H : ℝ[X]} (hH : H ≠ 0) {δ h : ℝ} (hδ0 : 0 < δ)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) {M : ℕ} {f : ℝ → ℝ}
    (hx_mem : ∀ j ∈ range M, hurwitzGridPt δ h j ∈ Set.Icc δ 1)
    (hH_pos : ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0)
    (hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x|) :
    h * ∑ j ∈ hurwitzGoodIdx H δ h M, f (hurwitzGridPt δ h j) ≤
      (H.natDegree : ℝ) * (72 / 10) := by
  classical
  set Hc : ℂ[X] := H.map (algebraMap ℝ ℂ)
  set S_good := hurwitzGoodIdx H δ h M
  have hsub_root : ∀ α ∈ negRealRoots H, S_good ⊆ (range M) \ hurwitzBadIdx δ h (-α.re) :=
    fun α hα k hk => by
      dsimp only [S_good, hurwitzGoodIdx] at hk
      rw [Finset.mem_sdiff] at hk ⊢
      refine ⟨hk.left, fun hmem => hk.right ?_⟩
      exact Finset.mem_biUnion.mpr ⟨α, Multiset.mem_toFinset.mpr hα, hmem⟩
  -- Bound `f (x j)` pointwise by summing root contributions over `negRealRoots H`.
  have hpt : ∀ j ∈ S_good,
      f (hurwitzGridPt δ h j) ≤
        ((negRealRoots H).map fun α =>
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum := by
    intro j hj
    have hj_Icc := hx_mem j (Finset.mem_sdiff.mp hj).left
    have hHx : H.eval (hurwitzGridPt δ h j) ≠ 0 := hH_pos (hurwitzGridPt δ h j) hj_Icc
    have hAvoid_j : ∀ α ∈ Hc.roots, α.re < 0 → hurwitzGridPt δ h j ≠ -α.re := fun α hα hre =>
      (hurwitz_single_root_sum_le hδ0 hh0 hh1 (by linarith)
        (hsub_root α (Multiset.mem_filter.mpr ⟨hα, hre⟩))).left j hj
    have hfac := hurwitz_complex_factor_bound hH (mul_pos hδ0 (Real.exp_pos _)) hHx hAvoid_j
    have hHneg_pos : 0 < |H.eval (-(hurwitzGridPt δ h j))| := abs_pos.mpr hfac.left
    have hexp_le : Real.exp (f (hurwitzGridPt δ h j)) ≤
        |H.eval (hurwitzGridPt δ h j)| / |H.eval (-(hurwitzGridPt δ h j))| := by
      rw [le_div_iff₀ hHneg_pos]
      have hmul := mul_le_mul_of_nonneg_left (hH_rat (hurwitzGridPt δ h j) hj_Icc)
        (Real.exp_pos (f (hurwitzGridPt δ h j))).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    have hlog_f : f (hurwitzGridPt δ h j) ≤
        Real.log (|H.eval (hurwitzGridPt δ h j)| / |H.eval (-(hurwitzGridPt δ h j))|) := by
      rw [← Real.log_exp (f (hurwitzGridPt δ h j))]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    exact hlog_f.trans hfac.right
  -- Swap the sum over `S_good` with the sum over `negRealRoots H`, applying the single-root bound.
  have hswap : ∀ s : Multiset ℂ,
      ∑ j ∈ S_good, (s.map fun α =>
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum =
        (s.map fun α => ∑ j ∈ S_good,
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  have hms_le : ∀ s : Multiset ℂ, (∀ α ∈ s, α ∈ negRealRoots H) →
      h * (s.map fun α => ∑ j ∈ S_good,
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum ≤
        (s.card : ℝ) * (72 / 10) := fun s => by
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp
    | cons α s ih =>
      intro hs
      have hα_neg : α ∈ negRealRoots H := hs α (Multiset.mem_cons_self α s)
      have hre : α.re < 0 := (Multiset.mem_filter.mp hα_neg).right
      have hroot := (hurwitz_single_root_sum_le hδ0 hh0 hh1 (by linarith)
        (hsub_root α hα_neg)).right
      have ih' := ih (fun β hβ => hs β (Multiset.mem_cons_of_mem hβ))
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Multiset.card_cons]
      cast_linarith [hroot, ih']
  calc
    h * ∑ j ∈ S_good, f (hurwitzGridPt δ h j)
        ≤ h * ∑ j ∈ S_good, ((negRealRoots H).map fun α =>
            Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hh0.le
    _ = h * ((negRealRoots H).map fun α => ∑ j ∈ S_good,
          Real.log ((hurwitzGridPt δ h j + (-α.re)) / |hurwitzGridPt δ h j - (-α.re)|)).sum := by
          rw [hswap]
    _ ≤ ((negRealRoots H).card : ℝ) * (72 / 10) := hms_le (negRealRoots H) (fun _ h => h)
    _ ≤ (H.natDegree : ℝ) * (72 / 10) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_negRealRoots_le H) (by norm_num)

/-- Master discrete Hurwitz bound: if `H ≠ 0` satisfies `|H(-x)| ≤ exp (-f x) * |H(x)|` on `[δ, 1]`
with `0 ≤ f x ≤ C_f`, then `h * ∑ j ∈ range M, f (δ * exp (j * h))` is bounded by
`2 * H.natDegree * h * C_f + (72 / 10) * H.natDegree` for `h = log (1 / δ) / M ≤ 1 / 100`. -/
private theorem hurwitz_discrete_bound {H : ℝ[X]} (hH : H ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ} {C_f : ℝ}
    (hf_nonneg : ∀ x ∈ Set.Icc δ 1, 0 ≤ f x)
    (hf_ub : ∀ x ∈ Set.Icc δ 1, f x ≤ C_f)
    (hH_pos : ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0)
    (hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x|)
    (hh1 : Real.log (1 / δ) / (M : ℝ) ≤ 1 / 100) :
    (Real.log (1 / δ) / (M : ℝ)) *
        ∑ j ∈ range M, f (hurwitzGridPt δ (Real.log (1 / δ) / (M : ℝ)) j) ≤
      2 * (H.natDegree : ℝ) * (Real.log (1 / δ) / (M : ℝ)) * C_f +
        (H.natDegree : ℝ) * (72 / 10) := by
  classical
  set h := Real.log (1 / δ) / (M : ℝ)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hh0 : 0 < h := div_pos hlog_pos hM_pos
  have hC_nonneg : 0 ≤ C_f := (hf_nonneg δ ⟨le_rfl, hδ1.le⟩).trans (hf_ub δ ⟨le_rfl, hδ1.le⟩)
  -- Verify every grid point lies in `[δ, 1]`.
  have hx_mem : ∀ j ∈ range M, hurwitzGridPt δ h j ∈ Set.Icc δ 1 := fun j hj => by
    have hj_lt : j < M := mem_range.mp hj
    dsimp only [hurwitzGridPt]
    constructor
    · have : (1 : ℝ) ≤ Real.exp ((j : ℝ) * h) := Real.one_le_exp (by positivity)
      nlinarith
    · have h1 : (j : ℝ) * h ≤ Real.log (1 / δ) := by
        dsimp only [h]
        have hjM : (j : ℝ) ≤ M := by exact_mod_cast hj_lt.le
        have := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hjM hM_pos.le) hlog_pos.le
        have hre : (j : ℝ) / (M : ℝ) * Real.log (1 / δ) =
            (j : ℝ) * (Real.log (1 / δ) / (M : ℝ)) := by ring
        linarith
      calc
        δ * Real.exp ((j : ℝ) * h) ≤ δ * Real.exp (Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hδ0.le
        _ = δ * (1 / δ) := by rw [Real.exp_log (one_div_pos.mpr hδ0)]
        _ = 1 := mul_one_div_cancel hδ0.ne'
  -- Partition `range M` into good indices and at most `2 * H.natDegree` excluded indices.
  set S_bad : Finset ℕ := (negRealRoots H).toFinset.biUnion (fun α => hurwitzBadIdx δ h (-α.re))
  have hS_bad_card : S_bad.card ≤ 2 * H.natDegree := calc
    S_bad.card
        ≤ ∑ α ∈ (negRealRoots H).toFinset, (hurwitzBadIdx δ h (-α.re)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _α ∈ (negRealRoots H).toFinset, 2 :=
          Finset.sum_le_sum fun α _ => card_hurwitzBadIdx_le _ _ _
    _ = (negRealRoots H).toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (negRealRoots H).card * 2 := Nat.mul_le_mul_right 2 (Multiset.toFinset_card_le _)
    _ ≤ H.natDegree * 2 := Nat.mul_le_mul_right 2 (card_negRealRoots_le H)
    _ = 2 * H.natDegree := mul_comm _ _
  have hsplit : ∑ j ∈ range M, f (hurwitzGridPt δ h j) =
      (∑ j ∈ hurwitzGoodIdx H δ h M, f (hurwitzGridPt δ h j)) +
        ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j) := by
    dsimp only [hurwitzGoodIdx, S_bad]
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hsplit, mul_add]
  have hbad_sum : h * ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j) ≤
      2 * (H.natDegree : ℝ) * h * C_f := by
    have hcard_le : ((range M) ∩ S_bad).card ≤ 2 * H.natDegree :=
      (Finset.card_le_card Finset.inter_subset_right).trans hS_bad_card
    have hsum_bad : ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j) ≤
        (2 * (H.natDegree : ℝ)) * C_f := calc
      ∑ j ∈ (range M) ∩ S_bad, f (hurwitzGridPt δ h j)
          ≤ ∑ _j ∈ (range M) ∩ S_bad, C_f :=
            Finset.sum_le_sum fun j hj => hf_ub _ (hx_mem j (Finset.mem_inter.mp hj).left)
      _ = (((range M) ∩ S_bad).card : ℝ) * C_f := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (H.natDegree : ℝ)) * C_f :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hC_nonneg
    have hmul := mul_le_mul_of_nonneg_left hsum_bad hh0.le
    linarith
  have hgood_sum := hurwitz_good_sum_le hH hδ0 hh0 hh1 hx_mem hH_pos hH_rat
  linarith

end HurwitzMaster

/-! ### 3. Newman (`|x|`) and Zolotarev–Gonchar (`sgn(x)`) rational lower bounds -/

section RationalLowerBounds

private theorem div_le_inv_hundred_of_ceil_le {L : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hle : Nat.ceil (100 * L) ≤ M) :
    L / (M : ℝ) ≤ 1 / 100 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hM_pos (by norm_num)]
  cast_linarith [Nat.le_ceil (100 * L), hle]

private theorem eval_mul_eval_neg_pos_of_ne_zero {q : ℝ[X]}
    (hq0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < q.eval x * q.eval (-x) := by
  have hivt_contra : ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
      q.eval a < 0 → 0 < q.eval b → False := fun a b ha hb hqa hqb => by
    have hcont : ContinuousOn (fun t => q.eval t) (Set.Icc (-1 : ℝ) 1) := q.continuous.continuousOn
    rcases le_total a b with hord | hord
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hord
        (hcont.mono (Set.Icc_subset_Icc ha.left hb.right)) ⟨hqa.le, hqb.le⟩
      exact hq0 c ⟨ha.left.trans hc.left, hc.right.trans hb.right⟩ hc0
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hord
        (hcont.mono (Set.Icc_subset_Icc hb.left ha.right)) ⟨hqa.le, hqb.le⟩
      exact hq0 c ⟨hb.left.trans hc.left, hc.right.trans ha.right⟩ hc0
  by_contra hle
  push Not at hle
  have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.right], by linarith [hx.left]⟩
  rcases lt_or_gt_of_ne (hq0 x hx) with hneg | hpos <;>
    rcases lt_or_gt_of_ne (hq0 (-x) hnx) with hneg' | hpos'
  · nlinarith
  · exact hivt_contra x (-x) hx hnx hneg hpos'
  · exact hivt_contra (-x) x hnx hx hneg' hpos
  · nlinarith

/-- Symmetrized Hurwitz test polynomial for a rational approximant `p / q` to `|x|`. -/
private noncomputable def newmanSymmPoly (p q : ℝ[X]) : ℝ[X] :=
  (p * q.comp (-X) + p.comp (-X) * q) + X * (C (2 : ℝ) * (q * q.comp (-X)))

private theorem newman_symm_poly_props {n : ℕ} {p q : ℝ[X]} {ε : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hq0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0)
    (hε_pos : 0 < ε) (hδ1 : 2 * ε < 1)
    (hall : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x|) - p.eval x / q.eval x| < ε) :
    newmanSymmPoly p q ≠ 0 ∧ (newmanSymmPoly p q).natDegree ≤ 2 * n + 1 ∧
      ∀ x ∈ Set.Icc (2 * ε) 1, 0 < (newmanSymmPoly p q).eval x ∧
        |(newmanSymmPoly p q).eval (-x)| ≤ (2 * ε / x) * |(newmanSymmPoly p q).eval x| := by
  set A : ℝ[X] := p * q.comp (-X) + p.comp (-X) * q
  set B : ℝ[X] := C (2 : ℝ) * (q * q.comp (-X))
  have hH_eq : newmanSymmPoly p q = A + X * B := rfl
  have hH_deg : (newmanSymmPoly p q).natDegree ≤ 2 * n + 1 := by
    rw [hH_eq]
    nat_degree
  have hH_props : ∀ x ∈ Set.Icc (2 * ε) 1,
      0 < (newmanSymmPoly p q).eval x ∧
        |(newmanSymmPoly p q).eval (-x)| ≤ (2 * ε / x) * |(newmanSymmPoly p q).eval x| :=
    fun x hx => by
      have hx_pos : 0 < x := by linarith [hx.left]
      have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.left], hx.right⟩
      have hnx_Icc : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.right], by linarith [hx.left]⟩
      have hB_pos : 0 < B.eval x := by
        simp only [B, Polynomial.eval_mul, Polynomial.eval_C, eval_comp_neg_X]
        linarith [eval_mul_eval_neg_pos_of_ne_zero hq0 hx_Icc]
      -- The even average `A(x) / B(x) = (p(x)/q(x) + p(-x)/q(-x)) / 2` stays within `ε` of `x`.
      have hratio : A.eval x / B.eval x =
          (p.eval x / q.eval x + p.eval (-x) / q.eval (-x)) / 2 := by
        simp only [A, B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          eval_comp_neg_X]
        field_simp [hq0 x hx_Icc, hq0 (-x) hnx_Icc]
      have herr : |x - A.eval x / B.eval x| < ε := by
        have h1 : |x - p.eval x / q.eval x| < ε := by simpa [abs_of_pos hx_pos] using hall x hx_Icc
        have h2 : |x - p.eval (-x) / q.eval (-x)| < ε := by
          simpa [abs_neg, abs_of_pos hx_pos] using hall (-x) hnx_Icc
        rw [hratio]
        have hsplit : x - (p.eval x / q.eval x + p.eval (-x) / q.eval (-x)) / 2 =
            ((x - p.eval x / q.eval x) + (x - p.eval (-x) / q.eval (-x))) / 2 := by ring
        rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_add_le (x - p.eval x / q.eval x) (x - p.eval (-x) / q.eval (-x))]
      have hA_ev : A.eval (-x) = A.eval x := by
        simp only [A, Polynomial.eval_add, Polynomial.eval_mul, eval_comp_neg_X, neg_neg]
        ring
      have hB_ev : B.eval (-x) = B.eval x := by
        simp only [B, Polynomial.eval_mul, Polynomial.eval_C, eval_comp_neg_X, neg_neg]
        ring
      have hHx_eq : (newmanSymmPoly p q).eval x = B.eval x * (A.eval x / B.eval x + x) := by
        rw [hH_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
        field_simp [hB_pos.ne']
      have hHnx_eq : (newmanSymmPoly p q).eval (-x) = B.eval x * (A.eval x / B.eval x - x) := by
        rw [hH_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hA_ev, hB_ev]
        field_simp [hB_pos.ne']
        ring
      have hlower : x < A.eval x / B.eval x + x := by linarith [(abs_lt.mp herr).right, hx.left]
      have hHx_pos : 0 < (newmanSymmPoly p q).eval x := hHx_eq ▸ mul_pos hB_pos (by linarith)
      refine ⟨hHx_pos, ?_⟩
      rw [abs_of_pos hHx_pos, hHnx_eq, abs_mul, abs_of_pos hB_pos, abs_sub_comm, hHx_eq]
      refine (mul_le_mul_of_nonneg_left herr.le hB_pos.le).trans ?_
      have h4 : ε * x ≤ (2 * ε) * (A.eval x / B.eval x + x) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hx_pos]
      nlinarith
  have hH_ne : newmanSymmPoly p q ≠ 0 := fun h0 => by
    have := (hH_props 1 ⟨hδ1.le, le_rfl⟩).left
    simp [h0] at this
  exact ⟨hH_ne, hH_deg, hH_props⟩

private theorem sum_range_cast_real (M : ℕ) :
    ∑ j ∈ range M, (j : ℝ) = ((M : ℝ) * ((M : ℝ) - 1)) / 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem exp_neg_seven_deg_zero {p q : ℝ[X]}
    (hp : p.natDegree ≤ 0) (hq : q.natDegree ≤ 0) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt ((0 : ℕ) : ℝ)) ≤
        |(|x|) - p.eval x / q.eval x| := by
  have hp_const : p = C (p.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  have hq_const : q = C (q.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  set c := p.coeff 0 / q.coeff 0
  have hev (x : ℝ) : p.eval x / q.eval x = c := by
    rw [hp_const, hq_const]
    simp [c]
  have hval : (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt ((0 : ℕ) : ℝ)) = 1 / 2 := by simp
  rw [hval]
  by_cases hc : c ≤ 1 / 2
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [hev 1, abs_one, abs_of_nonneg (by linarith)]
    linarith
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hev 0, abs_zero, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith

/-- Newman's `[Newman1964]` rational approximation lower bound `(1 / 2) * exp (-7 * √n)` on `|x|`
(sharpening the constant `9` to `7`, proved via Hurwitz root factorization). -/
theorem exp_neg_seven_sqrt_le_sup_abs_sub_rat {n : ℕ} (p q : ℝ[X])
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hq0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt n) ≤ |(|x|) - p.eval x / q.eval x| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact exp_neg_seven_deg_zero hp hq
  have hn : 1 ≤ n := hn_pos
  by_contra hall
  push Not at hall
  -- Set up the scale `δ = exp (-7 * √n)` and the symmetrized Hurwitz polynomial `H`.
  set ε := (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt n)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hε_pos : 0 < ε := by positivity
  set δ := 2 * ε
  have hδ_eq : δ = Real.exp (-7 * Real.sqrt n) := by
    dsimp only [δ, ε]
    ring
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := hδ_eq ▸ Real.exp_lt_one_iff.mpr (by linarith)
  set H := newmanSymmPoly p q
  obtain ⟨hH_ne, hH_deg, hH_props⟩ := newman_symm_poly_props hp hq hq0 hε_pos hδ1 hall
  set L := Real.log (1 / δ)
  have hL_eq : L = 7 * Real.sqrt n := by
    dsimp only [L]
    rw [hδ_eq, one_div, ← Real.exp_neg, Real.log_exp]
    ring
  -- Choose grid resolution `M` fine enough to absorb the boundary and excluded-index remainders.
  set M := Nat.ceil (100 * L) + 4 * (2 * n + 1) * Nat.ceil (L ^ 2) + 100
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hh1 : L / (M : ℝ) ≤ 1 / 100 := div_le_inv_hundred_of_ceil_le hM_ge1 (by omega)
  let f : ℝ → ℝ := fun x => Real.log (x / δ)
  have hf_nonneg : ∀ x ∈ Set.Icc δ 1, 0 ≤ f x := fun x hx =>
    Real.log_nonneg ((one_le_div hδ0).mpr hx.left)
  have hf_ub : ∀ x ∈ Set.Icc δ 1, f x ≤ L := fun x hx =>
    Real.log_le_log (div_pos (lt_of_lt_of_le hδ0 hx.left) hδ0)
      (div_le_div_of_nonneg_right hx.right hδ0.le)
  have hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x| := fun x hx => by
    have hx_pos : 0 < x := lt_of_lt_of_le hδ0 hx.left
    have hexp : Real.exp (-f x) = δ / x := by
      dsimp only [f]
      rw [Real.exp_neg, Real.exp_log (div_pos hx_pos hδ0), inv_div]
    rw [hexp]
    exact (hH_props x hx).right
  -- Apply `hurwitz_discrete_bound` and compare `L ^ 2 / 2 = (49 / 2) * n` with `7.2 * (2n + 1)`.
  have hmain := hurwitz_discrete_bound hH_ne hδ0 hδ1 hM_ge1 hf_nonneg hf_ub
    (fun x hx => (hH_props x hx).left.ne') hH_rat hh1
  set h := L / (M : ℝ)
  have hLHS : h * ∑ j ∈ range M, f (hurwitzGridPt δ h j) =
      (L ^ 2 / 2) * (1 - 1 / (M : ℝ)) := by
    have hf_val : ∀ j ∈ range M, f (hurwitzGridPt δ h j) = (j : ℝ) * h := fun j _ => by
      dsimp only [f, hurwitzGridPt]
      rw [mul_div_cancel_left₀ _ hδ0.ne', Real.log_exp]
    rw [Finset.sum_congr rfl hf_val, ← Finset.sum_mul, sum_range_cast_real M]
    dsimp only [h]
    field_simp [hM_pos.ne']
  change h * ∑ j ∈ range M, f (hurwitzGridPt δ h j) ≤
    2 * (H.natDegree : ℝ) * h * L + (H.natDegree : ℝ) * (72 / 10) at hmain
  rw [hLHS] at hmain
  have hL2 : L ^ 2 = 49 * (n : ℝ) := by
    rw [hL_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
  have hM_ge_quad : (4 * (2 * (n : ℝ) + 1)) * L ^ 2 ≤ (M : ℝ) := by
    cast_nlinarith [Nat.le_ceil (L ^ 2), show 4 * (2 * n + 1) * Nat.ceil (L ^ 2) ≤ M by omega]
  have hrem1 : (L ^ 2 / 2) * (1 / (M : ℝ)) ≤ 1 / 4 :=
    (mul_one_div (L ^ 2 / 2) (M : ℝ)).trans_le
      ((div_le_iff₀ hM_pos).mpr (by cast_nlinarith [hM_ge_quad, hn] : L ^ 2 / 2 ≤ (1 / 4 : ℝ) * M))
  have hrem2 : 2 * (H.natDegree : ℝ) * h * L ≤ 1 / 2 := by
    have hre : 2 * (H.natDegree : ℝ) * h * L = (2 * (H.natDegree : ℝ) * L ^ 2) / (M : ℝ) := by
      dsimp only [h]
      ring
    rw [hre, div_le_iff₀ hM_pos]
    cast_nlinarith [hM_ge_quad, hH_deg]
  cast_nlinarith [hmain, hL2, hrem1, hrem2, hH_deg, hn]

private theorem exp_neg_eleven_deg_zero {m : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ 0) (hq : q.natDegree ≤ 0) :
    ∃ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) ∧
      Real.exp (-11 * ((0 : ℕ) : ℝ) / (m : ℝ)) ≤ |(SignType.sign x : ℝ) - p.eval x / q.eval x| := by
  have h1_mem : 1 / (2 : ℝ) ^ m ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 1 :=
    ⟨((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))).trans_eq abs_one.symm,
      abs_one.le⟩
  have hneg1_mem : 1 / (2 : ℝ) ^ m ≤ |(-1 : ℝ)| ∧ |(-1 : ℝ)| ≤ 1 := by simpa [abs_neg] using h1_mem
  have hp_const : p = C (p.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  have hq_const : q = C (q.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  set c := p.coeff 0 / q.coeff 0
  have hev1 : p.eval 1 / q.eval 1 = c := by
    rw [hp_const, hq_const]
    simp [c]
  have hevm1 : p.eval (-1) / q.eval (-1) = c := by
    rw [hp_const, hq_const]
    simp [c]
  by_cases hc : 0 ≤ c
  · refine ⟨-1, hneg1_mem, ?_⟩
    rw [sign_neg (by norm_num : (-1 : ℝ) < 0), SignType.coe_neg_one, hevm1]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨1, h1_mem, ?_⟩
    rw [sign_pos one_pos, SignType.coe_one, hev1]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Zolotarev–Gonchar symmetrized test polynomial `(q + p) * (q - p)(-X)`. -/
private noncomputable def zolotarevPoly (p q : ℝ[X]) : ℝ[X] :=
  (q + p) * (q - p).comp (-X)

/-- If `|1 - a / b| < ε` with `b ≠ 0`, then `|b - a| < ε * |b|` and `(2 - ε) * |b| < |b + a|`. -/
private theorem abs_sub_and_add_of_div_approx {a b ε : ℝ} (hb : b ≠ 0) (h : |1 - a / b| < ε) :
    |b - a| < ε * |b| ∧ (2 - ε) * |b| < |b + a| := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hsub_eq : |b - a| = |1 - a / b| * |b| := by
    rw [← abs_mul]
    congr 1
    field_simp [hb]
  have hadd_eq : |b + a| = |1 + a / b| * |b| := by
    rw [← abs_mul]
    congr 1
    field_simp [hb]
  have h2 : 2 - ε < |1 + a / b| := by
    have := (abs_lt.mp h).right
    linarith [le_abs_self (1 + a / b)]
  exact ⟨hsub_eq ▸ mul_lt_mul_of_pos_right h hb_pos, hadd_eq ▸ mul_lt_mul_of_pos_right h2 hb_pos⟩

private theorem zolotarev_poly_props {d : ℕ} {δ ε : ℝ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε_lt1 : ε < 1)
    (hq0 : ∀ x : ℝ, (δ ≤ |x| ∧ |x| ≤ 1) → q.eval x ≠ 0)
    (hall : ∀ x : ℝ, (δ ≤ |x| ∧ |x| ≤ 1) → |(SignType.sign x : ℝ) - p.eval x / q.eval x| < ε) :
    zolotarevPoly p q ≠ 0 ∧ (zolotarevPoly p q).natDegree ≤ 2 * d ∧
      ∀ x ∈ Set.Icc δ 1, (zolotarevPoly p q).eval x ≠ 0 ∧
        |(zolotarevPoly p q).eval (-x)| ≤ ε ^ 2 * |(zolotarevPoly p q).eval x| := by
  have hH_deg : (zolotarevPoly p q).natDegree ≤ 2 * d := by
    rw [zolotarevPoly]
    nat_degree
  have hH_props : ∀ x ∈ Set.Icc δ 1,
      (zolotarevPoly p q).eval x ≠ 0 ∧
        |(zolotarevPoly p q).eval (-x)| ≤ ε ^ 2 * |(zolotarevPoly p q).eval x| :=
    fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le hδ0 hx.left
      have hx_dom : δ ≤ |x| ∧ |x| ≤ 1 := (abs_of_pos hx_pos).symm ▸ hx
      have hnx_dom : δ ≤ |-x| ∧ |-x| ≤ 1 := by rwa [abs_neg]
      have hqx := hq0 x hx_dom
      have hqnx := hq0 (-x) hnx_dom
      have hqx_pos : 0 < |q.eval x| := abs_pos.mpr hqx
      have hqnx_pos : 0 < |q.eval (-x)| := abs_pos.mpr hqnx
      -- Bound all four factors `q(±x) ± p(±x)` via `abs_sub_and_add_of_div_approx`.
      have herr_pos : |1 - p.eval x / q.eval x| < ε := by
        simpa [sign_pos hx_pos, SignType.coe_one] using hall x hx_dom
      have herr_neg : |1 - (-p.eval (-x)) / q.eval (-x)| < ε := by
        have h := hall (-x) hnx_dom
        rw [sign_neg (neg_lt_zero.mpr hx_pos), SignType.coe_neg_one] at h
        have heq : 1 - (-p.eval (-x)) / q.eval (-x) = -(-1 - p.eval (-x) / q.eval (-x)) := by ring
        rwa [heq, abs_neg]
      obtain ⟨hqp_sub, hqp_add⟩ := abs_sub_and_add_of_div_approx hqx herr_pos
      obtain ⟨hqpn_add', hqpn_sub'⟩ := abs_sub_and_add_of_div_approx hqnx herr_neg
      have hqpn_add : |q.eval (-x) + p.eval (-x)| < ε * |q.eval (-x)| := by
        simpa [sub_neg_eq_add] using hqpn_add'
      have hqpn_sub : (2 - ε) * |q.eval (-x)| < |q.eval (-x) - p.eval (-x)| := by
        simpa [sub_eq_add_neg] using hqpn_sub'
      -- Combine the opposite-sign pairs into `|H(-x)| ≤ ε ^ 2 * |H(x)|`.
      have hHx_abs : |(zolotarevPoly p q).eval x| =
          |q.eval x + p.eval x| * |q.eval (-x) - p.eval (-x)| := by
        simp [zolotarevPoly, abs_mul]
      have hHnx_abs : |(zolotarevPoly p q).eval (-x)| =
          |q.eval (-x) + p.eval (-x)| * |q.eval x - p.eval x| := by
        simp [zolotarevPoly, abs_mul]
      have hHx_lb : (2 - ε) ^ 2 * (|q.eval x| * |q.eval (-x)|) < |(zolotarevPoly p q).eval x| := by
        rw [hHx_abs]
        linarith [mul_lt_mul'' hqp_add hqpn_sub (mul_nonneg (by linarith) hqx_pos.le)
          (mul_nonneg (by linarith) hqnx_pos.le)]
      refine ⟨abs_pos.mp (lt_of_le_of_lt (by positivity) hHx_lb), ?_⟩
      have hHnx_ub : |(zolotarevPoly p q).eval (-x)| < ε ^ 2 * (|q.eval x| * |q.eval (-x)|) := by
        rw [hHnx_abs]
        linarith [mul_lt_mul'' hqpn_add hqp_sub (abs_nonneg _) (abs_nonneg _)]
      have h1lt2e : (1 : ℝ) < (2 - ε) ^ 2 := by nlinarith
      have hqq_le : |q.eval x| * |q.eval (-x)| ≤ |(zolotarevPoly p q).eval x| := by
        nlinarith [mul_pos hqx_pos hqnx_pos]
      nlinarith [sq_nonneg ε]
  have hH_ne : zolotarevPoly p q ≠ 0 := fun h0 => by
    have := (hH_props 1 ⟨hδ1.le, le_rfl⟩).left
    simp [h0] at this
  exact ⟨hH_ne, hH_deg, hH_props⟩

/-- Zolotarev–Gonchar rational lower bound `exp (-11 * d / m)` on `sgn(x)` over
`[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`, allowing poles in the dead zone `(-2 ^ (-m), 2 ^ (-m))` and
outside `[-1, 1]` while requiring `q.eval x ≠ 0` on the two-interval domain. -/
theorem exp_neg_eleven_le_sup_sign_sub_rat {m : ℕ} (hm : 1 ≤ m) (d : ℕ) (p q : ℝ[X])
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hq0 : ∀ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) → q.eval x ≠ 0) :
    ∃ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) ∧
      Real.exp (-11 * (d : ℝ) / (m : ℝ)) ≤ |(SignType.sign x : ℝ) - p.eval x / q.eval x| := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact exp_neg_eleven_deg_zero hp hq
  by_contra hall
  push Not at hall
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set ε := Real.exp (-11 * (d : ℝ) / (m : ℝ))
  have hε_lt1 : ε < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by cast_linarith [hd1]) hm_pos)
  set δ : ℝ := 1 / (2 : ℝ) ^ m
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    norm_num at this
    linarith
  -- Apply `hurwitz_discrete_bound` with constant `f = 22 * d / m` to `H = zolotarevPoly p q`.
  set H := zolotarevPoly p q
  obtain ⟨hH_ne, hH_deg, hH_props⟩ :=
    zolotarev_poly_props hp hq hδ0 hδ1 hε_lt1 hq0 hall
  set L := Real.log (1 / δ)
  have hL_eq : L = (m : ℝ) * Real.log 2 := by
    dsimp only [L, δ]
    rw [one_div_one_div, Real.log_pow]
  have hL_pos : 0 < L := hL_eq ▸ mul_pos hm_pos (by linarith [Real.log_two_gt_d9])
  set C_f := 22 * (d : ℝ) / (m : ℝ)
  have hC_pos : 0 < C_f := by positivity
  set M := Nat.ceil (100 * L) + Nat.ceil (10 * (2 * d : ℝ) * L * C_f) + 100
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hh1 : L / (M : ℝ) ≤ 1 / 100 := div_le_inv_hundred_of_ceil_le hM_ge1 (by omega)
  have hrat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-C_f) * |H.eval x| := fun x hx => by
    have hexp : Real.exp (-C_f) = ε ^ 2 := by
      dsimp only [C_f, ε]
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hexp]
    exact (hH_props x hx).right
  have hmain := hurwitz_discrete_bound hH_ne hδ0 hδ1 hM_ge1 (f := fun _ => C_f)
    (fun _ _ => hC_pos.le) (fun _ _ => le_rfl) (fun x hx => (hH_props x hx).left) hrat hh1
  have hLHS : (L / (M : ℝ)) * ∑ _j ∈ range M, C_f = 22 * Real.log 2 * (d : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hL_eq]
    dsimp only [C_f]
    field_simp [hM_pos.ne', hm_pos.ne']
  change (L / (M : ℝ)) * ∑ _j ∈ range M, C_f ≤
    2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f + (H.natDegree : ℝ) * (72 / 10) at hmain
  rw [hLHS] at hmain
  -- Contradict `22 * log 2 * d ≤ 1/5 + 14.4 * d` since `22 * log 2 > 15.24`.
  have hrem : 2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f ≤ 1 / 5 := by
    have h1 : 10 * (2 * (d : ℝ)) * L * C_f ≤ (M : ℝ) := by
      cast_linarith [Nat.le_ceil (10 * (2 * (d : ℝ)) * L * C_f),
        show Nat.ceil (10 * (2 * (d : ℝ)) * L * C_f) ≤ M by omega]
    have hre : 2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f =
        (2 * (H.natDegree : ℝ) * L * C_f) / (M : ℝ) := by ring
    rw [hre, div_le_iff₀ hM_pos]
    cast_nlinarith [h1, hH_deg]
  have hlog2 := Real.log_two_gt_d9
  cast_nlinarith [hmain, hrem, hH_deg, hd1, hlog2]

end RationalLowerBounds

end Cslib.Analysis.Newman
