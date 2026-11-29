/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Higher-order Markov brothers' inequality: root interlacing and outer region

This module establishes the first two stages of the higher-order Markov brothers' inequality for
real polynomials bounded on `[-1, 1]`:

1. **Root interlacing under differentiation**: strict interlacing between a perturbed Chebyshev
   polynomial `T_d ± (1 - ε) p` and `T_d'` persists under repeated differentiation, yielding
   `|p^{(k)}(γ)| ≤ |T_d^{(k)}(γ)|` at `±1` and at every root `γ` of `T_d^{(k+1)}`, as well as
   the top-order `k = d` bound.
2. **Outer-region Lagrange interpolation**: for `x ∈ [γ_{max}, 1]` beyond the largest root of
   `T_d^{(k+1)}`, Lagrange interpolation of `p^{(k)}` at `±1` and the roots of `T_d^{(k+1)}`
   yields `|p^{(k)}(x)| ≤ T_d^{(k)}(1)`.

## Main results

* `chebyshev_iterate_derivative_roots`
* `abs_eval_iterate_derivative_le_at_extrema`
* `abs_eval_iterate_derivative_self_le`
* `abs_eval_iterate_derivative_le_outer`
-/

public section

namespace Cslib.Analysis.MarkovBrothersHigher

open Finset Polynomial Real

/-! ### Shared polynomial factoring and Chebyshev parity helpers -/

/-- A real polynomial of degree `r` vanishing at `r` strictly increasing points factors completely
over those points. -/
theorem eq_C_leadingCoeff_mul_prod_of_roots {r : ℕ} {p : ℝ[X]} (hp : p.natDegree = r)
    (hlc : p ≠ 0) {x : Fin r → ℝ} (hx : StrictMono x) (hroot : ∀ i, p.eval (x i) = 0) :
    p = C p.leadingCoeff * ∏ i : Fin r, (X - C (x i)) := by
  classical
  have hinj : Function.Injective x := hx.injective
  have hsub : (univ.image x : Finset ℝ).val ⊆ p.roots := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := mem_image.mp (by exact ht : t ∈ univ.image x)
    exact (mem_roots hlc).mpr (hroot i)
  have hle : (univ.image x : Finset ℝ).val ≤ p.roots :=
    (Multiset.le_iff_subset (univ.image x).nodup).mpr hsub
  have hcard_img : (univ.image x : Finset ℝ).val.card = r := by
    rw [Finset.card_val, Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hcard_roots : p.roots.card = p.natDegree :=
    le_antisymm (Polynomial.card_roots' p) (hp.symm ▸ hcard_img ▸ Multiset.card_le_card hle)
  have hroots_eq : p.roots = (univ.image x : Finset ℝ).val :=
    (Multiset.eq_of_le_of_card_le hle (by rw [hcard_roots, hp, hcard_img])).symm
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots]
  rw [hroots_eq, ← Finset.prod_eq_multiset_prod, Finset.prod_image fun _ _ _ _ h ↦ hinj h]

/-- Parity of iterated derivatives of `T_d`:
`(derivative^[j] (T_d)).comp (-X) = C ((-1)^(d - j)) * derivative^[j] (T_d)`. -/
theorem chebyshev_iterate_derivative_comp_neg_X (d j : ℕ) :
    (derivative^[j] (Chebyshev.T ℝ d)).comp (-X) =
      C ((-1 : ℝ) ^ (d - j)) * derivative^[j] (Chebyshev.T ℝ d) := by
  induction j with
  | zero =>
    apply Polynomial.funext
    intro x
    simp [eval_comp, Chebyshev.T_eval_neg]
  | succ j ihj =>
    by_cases hjd : j + 1 ≤ d
    · have hder := congrArg derivative ihj
      rw [derivative_comp, derivative_neg, derivative_X, neg_one_mul, derivative_C_mul] at hder
      have hsub : d - j = (d - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ, mul_neg_one, map_neg, neg_mul] at hder
      exact neg_inj.mp (by simpa only [Function.iterate_succ_apply'] using hder)
    · have h0 : derivative^[j + 1] (Chebyshev.T ℝ d) = 0 := by
        apply Polynomial.iterate_derivative_eq_zero
        rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
        omega
      simp [h0]

/-- Parity identity `T_d^{(r)}(-1) = (-1)^(d - r) T_d^{(r)}(1)` for `r ≤ d`. -/
theorem eval_iterate_derivative_T_neg_one {d r : ℕ} :
    (derivative^[r] (Chebyshev.T ℝ d)).eval (-1) =
      (-1 : ℝ) ^ (d - r) * (derivative^[r] (Chebyshev.T ℝ d)).eval 1 := by
  have h1 := congrArg (eval 1) (chebyshev_iterate_derivative_comp_neg_X d r)
  simpa [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using h1

/-- Positivity of `T_d^{(r)}(1)` for `r ≤ d`. -/
theorem iterate_derivative_T_eval_one_pos {d r : ℕ} (hr : r ≤ d) :
    0 < (derivative^[r] (Chebyshev.T ℝ d)).eval 1 := by
  rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
  push_cast
  refine div_pos (Finset.prod_pos fun l hl ↦ ?_) (Finset.prod_pos fun l _ ↦ ?_)
  · have hlt : l < d := (mem_range.mp hl).trans_le hr
    have hltR : (l : ℝ) < d := by exact_mod_cast hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  · positivity

/-! ### Step 1: Root interlacing and bounds at Chebyshev extrema -/

/-- `g` (degree `m + 1`) and `h` (degree `m`) have positive leading coefficients and simple roots
in `(-1, 1)` strictly interlacing as `-1 < a₀ < b₀ < a₁ < ⋯ < b_{m-1} < a_m < 1`. -/
private def StrictInterlaces (g h : ℝ[X]) (m : ℕ) : Prop :=
  g.natDegree = m + 1 ∧ h.natDegree = m ∧ 0 < g.leadingCoeff ∧ 0 < h.leadingCoeff ∧
    ∃ (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ),
      -1 < a 0 ∧ a (Fin.last m) < 1 ∧
      (∀ i, g.eval (a i) = 0) ∧ (∀ j, h.eval (b j) = 0) ∧
      (∀ j : Fin m, a j.castSucc < b j ∧ b j < a j.succ)

/-- Parity sign of a product `∏ i, (t - x i)` when `m` factors are positive and the rest are
negative. -/
private theorem prod_sub_sign_pos {r : ℕ} {x : Fin r → ℝ} {t : ℝ} {m : ℕ}
    (hpos : ∀ i : Fin r, i.val < m → x i < t) (hneg : ∀ i : Fin r, m ≤ i.val → t < x i) :
    0 < (-1 : ℝ) ^ (r - m) * ∏ i : Fin r, (t - x i) := by
  classical
  let s1 : Finset (Fin r) := univ.filter fun i ↦ i.val < m
  let s2 : Finset (Fin r) := univ.filter fun i ↦ m ≤ i.val
  have hdisj : Disjoint s1 s2 := disjoint_left.mpr fun i h1 h2 ↦ by
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hunion : s1 ∪ s2 = univ := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hcard2 : #s2 = r - m := by
    have hbij : #s2 = #(Finset.Ico m r) := by
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, ?_, rfl⟩)
      · exact Finset.mem_Ico.mpr ⟨(mem_filter.mp hi).2, i.isLt⟩
      · simp [s2, (Finset.mem_Ico.mp hk).1]
    rw [hbij, Nat.card_Ico]
  rw [← hunion, Finset.prod_union hdisj]
  have h1 : 0 < ∏ i ∈ s1, (t - x i) :=
    Finset.prod_pos fun i hi ↦ sub_pos.mpr (hpos i (mem_filter.mp hi).2)
  have h2 : (-1 : ℝ) ^ (r - m) * ∏ i ∈ s2, (t - x i) = ∏ i ∈ s2, (x i - t) := by
    rw [← hcard2, ← Finset.prod_neg]
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  have h2pos : 0 < ∏ i ∈ s2, (x i - t) :=
    Finset.prod_pos fun i hi ↦ sub_pos.mpr (hneg i (mem_filter.mp hi).2)
  calc 0 < (∏ i ∈ s1, (t - x i)) * (∏ i ∈ s2, (x i - t)) := mul_pos h1 h2pos
    _ = (-1 : ℝ) ^ (r - m) * ((∏ i ∈ s1, (t - x i)) * ∏ i ∈ s2, (t - x i)) := by
      rw [← h2]; ring

/-- Sign of the derivative at the `i`-th simple root `x i` of a real-rooted polynomial. -/
private theorem deriv_at_root_sign_pos {r : ℕ} {p : ℝ[X]} (hp : p.natDegree = r)
    (hlc : 0 < p.leadingCoeff) {x : Fin r → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, p.eval (x i) = 0) (i : Fin r) :
    0 < (-1 : ℝ) ^ (r - 1 - i.val) * (derivative p).eval (x i) := by
  have hne : p ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  have hfac := eq_C_leadingCoeff_mul_prod_of_roots hp hne hx hroot
  have hnodal : p = C p.leadingCoeff * Lagrange.nodal univ x := by
    simpa [Lagrange.nodal] using hfac
  have hderiv : (derivative p).eval (x i) =
      p.leadingCoeff * ∏ j ∈ univ.erase i, (x i - x j) := by
    conv_lhs => rw [hnodal]
    rw [derivative_C_mul, eval_mul, eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
  rw [hderiv, mul_left_comm]
  refine mul_pos hlc ?_
  let s1 : Finset (Fin r) := (univ.erase i).filter fun j ↦ j.val < i.val
  let s2 : Finset (Fin r) := (univ.erase i).filter fun j ↦ i.val < j.val
  have hdisj : Disjoint s1 s2 := disjoint_left.mpr fun j h1 h2 ↦ by
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hne'
      have hne_val : j.val ≠ i.val := fun h ↦ hne' (Fin.ext h)
      omega
  have hcard2 : #s2 = r - 1 - i.val := by
    have hbij : #s2 = #(Finset.Ico (i.val + 1) r) := by
      refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, ?_, rfl⟩)
      · have hlt := (mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
      · have hge := (Finset.mem_Ico.mp hk).1
        simp only [s2, mem_filter, mem_erase, mem_univ, and_true]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
    rw [hbij, Nat.card_Ico]
    omega
  rw [← hunion, Finset.prod_union hdisj]
  have h1 : 0 < ∏ j ∈ s1, (x i - x j) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx (mem_filter.mp hj).2)
  have h2 : (-1 : ℝ) ^ (r - 1 - i.val) * ∏ j ∈ s2, (x i - x j) = ∏ j ∈ s2, (x j - x i) := by
    rw [← hcard2, ← Finset.prod_neg]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have h2pos : 0 < ∏ j ∈ s2, (x j - x i) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx (mem_filter.mp hj).2)
  calc 0 < (∏ j ∈ s1, (x i - x j)) * (∏ j ∈ s2, (x j - x i)) := mul_pos h1 h2pos
    _ = (-1 : ℝ) ^ (r - 1 - i.val) * ((∏ j ∈ s1, (x i - x j)) * ∏ j ∈ s2, (x i - x j)) := by
      rw [← h2]; ring

/-- **Interlacing preservation under differentiation**: if `g` (degree `m + 1`) and `h` (degree
`m ≥ 1`) have strictly interlacing simple roots in `(-1, 1)` and positive leading coefficients,
then so do `g'` and `h'`. -/
private theorem strictInterlaces_derivative {g h : ℝ[X]} {m : ℕ} (hm : 1 ≤ m)
    (hint : StrictInterlaces g h m) :
    StrictInterlaces (derivative g) (derivative h) (m - 1) := by
  obtain ⟨hg_deg, hh_deg, hg_lc, hh_lc, a, b, ha0, ham, ha_root, hb_root, hab⟩ := hint
  have ha_mono : StrictMono a :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hab j).1.trans (hab j).2
  have hb_mono : StrictMono b := fun i j hij ↦
    (hab i).2.trans ((ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hab j).1)
  have hg_ne : g ≠ 0 := leadingCoeff_ne_zero.mp hg_lc.ne'
  have hh_ne : h ≠ 0 := leadingCoeff_ne_zero.mp hh_lc.ne'
  -- Degree and leading coefficient of `g'` and `h'`
  have hg'_deg : (derivative g).natDegree = (m - 1) + 1 := by
    have h1 : (derivative g).natDegree = g.natDegree - 1 := Polynomial.natDegree_derivative g
    omega
  have hh'_deg : (derivative h).natDegree = m - 1 := by
    have h1 : (derivative h).natDegree = h.natDegree - 1 := Polynomial.natDegree_derivative h
    omega
  have hg'_lc : 0 < (derivative g).leadingCoeff := by
    have hlc : (derivative g).leadingCoeff = (g.natDegree : ℝ) * g.leadingCoeff := by
      have hsub : ((g.natDegree - 1 : ℕ) : ℝ) + 1 = g.natDegree := by
        exact_mod_cast Nat.sub_add_cancel (by rw [hg_deg]; omega)
      rw [leadingCoeff, leadingCoeff, Polynomial.natDegree_derivative, coeff_derivative,
        Nat.sub_add_cancel (by rw [hg_deg]; omega), hsub, mul_comm]
    rw [hlc, hg_deg]
    positivity
  have hh'_lc : 0 < (derivative h).leadingCoeff := by
    have hlc : (derivative h).leadingCoeff = (h.natDegree : ℝ) * h.leadingCoeff := by
      have hsub : ((h.natDegree - 1 : ℕ) : ℝ) + 1 = h.natDegree := by
        exact_mod_cast Nat.sub_add_cancel (by rw [hh_deg]; omega)
      rw [leadingCoeff, leadingCoeff, Polynomial.natDegree_derivative, coeff_derivative,
        Nat.sub_add_cancel (by rw [hh_deg]; omega), hsub, mul_comm]
    rw [hlc, hh_deg]
    positivity
  -- Roots `a'` of `g'` via Rolle's theorem
  have hex_a' : ∀ j : Fin m, ∃ c ∈ Set.Ioo (a j.castSucc) (a j.succ), (derivative g).eval c = 0 :=
    fun j ↦ exists_hasDerivAt_eq_zero ((hab j).1.trans (hab j).2) g.continuous.continuousOn
      ((ha_root j.castSucc).trans (ha_root j.succ).symm) fun t _ ↦ g.hasDerivAt t
  choose a' ha'_mem ha'_root using hex_a'
  have ha'_mono : StrictMono a' := fun i j hij ↦
    calc a' i < a i.succ := (ha'_mem i).2
      _ ≤ a j.castSucc := ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      _ < a' j := (ha'_mem j).1
  -- Partial fraction coefficients `r i = h(a i) / g'(a i) > 0`
  let r : Fin (m + 1) → ℝ := fun i ↦ h.eval (a i) / (derivative g).eval (a i)
  have hfac_h := eq_C_leadingCoeff_mul_prod_of_roots hh_deg hh_ne hb_mono hb_root
  have hfac_g := eq_C_leadingCoeff_mul_prod_of_roots hg_deg hg_ne ha_mono ha_root
  have hr_pos : ∀ i : Fin (m + 1), 0 < r i := by
    intro i
    have hnum : 0 < (-1 : ℝ) ^ (m - i.val) * h.eval (a i) := by
      rw [hfac_h, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      rw [mul_left_comm]
      refine mul_pos hh_lc (prod_sub_sign_pos (m := i.val) ?_ ?_)
      · intro j hj
        have hle : j.succ ≤ i := Fin.le_def.mpr hj
        exact (hab j).2.trans_le (ha_mono.monotone hle)
      · intro j hj
        have hle : i ≤ j.castSucc := Fin.le_def.mpr hj
        exact (ha_mono.monotone hle).trans_lt (hab j).1
    have hden : 0 < (-1 : ℝ) ^ (m - i.val) * (derivative g).eval (a i) := by
      have := deriv_at_root_sign_pos hg_deg hg_lc ha_mono ha_root i
      simpa using this
    have hmul : 0 < ((-1 : ℝ) ^ (m - i.val) * h.eval (a i)) /
        ((-1 : ℝ) ^ (m - i.val) * (derivative g).eval (a i)) := div_pos hnum hden
    have hsign_ne : ((-1 : ℝ) ^ (m - i.val)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rwa [mul_div_mul_left _ _ hsign_ne] at hmul
  -- Partial fraction identity `h(t) / g(t) = ∑ i, r i / (t - a i)` away from roots of `g`
  have hpf : ∀ t : ℝ, (∀ i, t ≠ a i) →
      h.eval t / g.eval t = ∑ i : Fin (m + 1), r i / (t - a i) := by
    intro t ht
    have hnodal : g = C g.leadingCoeff * Lagrange.nodal univ a := by
      simpa [Lagrange.nodal] using hfac_g
    have hdeg_h : h.degree < #(univ : Finset (Fin (m + 1))) := by
      rw [card_univ, Fintype.card_fin]
      exact degree_le_natDegree.trans_lt (by rw [hh_deg]; exact_mod_cast Nat.lt_succ_self m)
    have hlag := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := (univ : Finset (Fin (m + 1))))
      (v := a) (fun i _ j _ hij ↦ ha_mono.injective hij) hdeg_h t
    have hgt : g.eval t = g.leadingCoeff * ∏ l : Fin (m + 1), (t - a l) := by
      conv_lhs => rw [hnodal]
      rw [eval_mul, eval_C, Lagrange.eval_nodal]
    have hgt_ne : g.eval t ≠ 0 := by
      rw [hgt]
      exact mul_ne_zero hg_lc.ne' (Finset.prod_ne_zero_iff.mpr fun l _ ↦ sub_ne_zero.mpr (ht l))
    rw [hlag, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← div_eq_mul_inv]
    have hderiv_i : (derivative g).eval (a i) =
        g.leadingCoeff * ∏ l ∈ univ.erase i, (a i - a l) := by
      conv_lhs => rw [hnodal]
      rw [derivative_C_mul, eval_mul, eval_C,
        Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
    have hprod_split : ∏ l : Fin (m + 1), (t - a l) =
        (t - a i) * ∏ l ∈ univ.erase i, (t - a l) := by
      rw [← Finset.mul_prod_erase univ (fun l ↦ t - a l) (mem_univ i)]
    have hden_ne : ∏ l ∈ univ.erase i, (a i - a l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        sub_ne_zero.mpr fun heq ↦ (mem_erase.mp hl).1 (ha_mono.injective heq).symm
    have hti_ne : t - a i ≠ 0 := sub_ne_zero.mpr (ht i)
    have hnum_ne : ∏ l ∈ univ.erase i, (t - a l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ sub_ne_zero.mpr (ht l)
    simp only [r]
    rw [Lagrange.eval_basis, Finset.prod_div_distrib, hgt, hprod_split, hderiv_i]
    field_simp [hg_lc.ne', hden_ne, hti_ne, hnum_ne]
  -- At each `a' j`, `h'(a' j)` has strict sign `(-1)^(m - 1 - j)`
  have hh'_sign : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (m - 1 - j.val) * (derivative h).eval (a' j) := by
    intro j
    have ha'_ne : ∀ i : Fin (m + 1), a' j ≠ a i := by
      intro i heq
      rcases lt_or_ge i.val (j.val + 1) with hlt | hge
      · have hle : i ≤ j.castSucc := Fin.le_def.mpr (by simp; omega)
        exact absurd heq (ne_of_gt ((ha_mono.monotone hle).trans_lt (ha'_mem j).1))
      · have hle : j.succ ≤ i := Fin.le_def.mpr hge
        exact absurd heq (ne_of_lt ((ha'_mem j).2.trans_le (ha_mono.monotone hle)))
    have hg_a'_ne : g.eval (a' j) ≠ 0 := by
      rw [hfac_g, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      exact mul_ne_zero hg_lc.ne' (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (ha'_ne i))
    have hd_lhs : HasDerivAt (fun t ↦ h.eval t / g.eval t)
        (((derivative h).eval (a' j) * g.eval (a' j) - h.eval (a' j) * (derivative g).eval (a' j)) /
          g.eval (a' j) ^ 2) (a' j) :=
      (h.hasDerivAt (a' j)).div (g.hasDerivAt (a' j)) hg_a'_ne
    have hd_rhs : HasDerivAt (fun t ↦ ∑ i : Fin (m + 1), r i / (t - a i))
        (∑ i : Fin (m + 1), -(r i) / (a' j - a i) ^ 2) (a' j) := by
      have hterm : ∀ i : Fin (m + 1), HasDerivAt (fun t ↦ r i / (t - a i))
          (-(r i) / (a' j - a i) ^ 2) (a' j) := fun i ↦ by
        have hsub : HasDerivAt (fun t ↦ t - a i) 1 (a' j) :=
          (hasDerivAt_id' (a' j)).sub_const (a i)
        have hdiv := (hasDerivAt_const (a' j) (r i)).fun_div hsub (sub_ne_zero.mpr (ha'_ne i))
        simpa [zero_mul, zero_sub, mul_one] using hdiv
      simpa using HasDerivAt.fun_sum fun i _ ↦ hterm i
    have hev : (fun t ↦ h.eval t / g.eval t) =ᶠ[nhds (a' j)]
        (fun t ↦ ∑ i : Fin (m + 1), r i / (t - a i)) := by
      have hopen : IsOpen {t : ℝ | g.eval t ≠ 0} := isOpen_ne.preimage g.continuous
      filter_upwards [hopen.mem_nhds hg_a'_ne] with t ht
      refine hpf t fun i hti ↦ ht ?_
      rw [hti, ha_root i]
    have hderiv_eq : (derivative h).eval (a' j) / g.eval (a' j) =
        ∑ i : Fin (m + 1), -(r i) / (a' j - a i) ^ 2 := by
      have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
      rw [ha'_root j, mul_zero, sub_zero, sq, mul_div_mul_right _ _ hg_a'_ne] at huniq
      exact huniq
    have hneg_sum : (derivative h).eval (a' j) / g.eval (a' j) < 0 := by
      rw [hderiv_eq]
      have hne_univ : (univ : Finset (Fin (m + 1))).Nonempty := ⟨0, mem_univ 0⟩
      refine Finset.sum_neg (fun i _ ↦ ?_) hne_univ
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hr_pos i))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (ha'_ne i)))
    have hg_sign : 0 < (-1 : ℝ) ^ (m - j.val) * g.eval (a' j) := by
      rw [hfac_g, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      rw [mul_left_comm]
      have hsub_eq : m + 1 - (j.val + 1) = m - j.val := by omega
      rw [← hsub_eq]
      refine mul_pos hg_lc (prod_sub_sign_pos (m := j.val + 1) ?_ ?_)
      · intro i hi
        exact (ha_mono.monotone (Fin.le_def.mpr (by simp; omega : i.val ≤ j.castSucc.val))).trans_lt
          (ha'_mem j).1
      · intro i hi
        exact (ha'_mem j).2.trans_le (ha_mono.monotone (Fin.le_def.mpr hi))
    have hpow_eq : (-1 : ℝ) ^ (m - j.val) = -((-1 : ℝ) ^ (m - 1 - j.val)) := by
      have h1 : m - j.val = (m - 1 - j.val) + 1 := by omega
      rw [h1, pow_succ]
      ring
    have hmul_neg : ((-1 : ℝ) ^ (m - j.val) * (derivative h).eval (a' j)) =
        ((derivative h).eval (a' j) / g.eval (a' j)) * ((-1 : ℝ) ^ (m - j.val) *
          g.eval (a' j)) := by
      field_simp [hg_a'_ne]
    have hprod_neg : (-1 : ℝ) ^ (m - j.val) * (derivative h).eval (a' j) < 0 := by
      rw [hmul_neg]
      exact mul_neg_of_neg_of_pos hneg_sum hg_sign
    rw [hpow_eq, neg_mul] at hprod_neg
    linarith
  -- By IVT on each `(a' j, a' (j + 1))`, `h'` has `m - 1` interlacing roots `b'`
  let a'' : Fin ((m - 1) + 1) → ℝ := a' ∘ Fin.cast (Nat.sub_add_cancel hm)
  have hex_b' : ∀ j : Fin (m - 1),
      ∃ c ∈ Set.Ioo (a'' j.castSucc) (a'' j.succ), (derivative h).eval c = 0 := by
    intro j
    let j0 : Fin m := j.castSucc.cast (Nat.sub_add_cancel hm)
    let j1 : Fin m := j.succ.cast (Nat.sub_add_cancel hm)
    have hlt : a' j0 < a' j1 := ha'_mono (Fin.lt_def.mpr (by dsimp [j0, j1]; omega))
    have hs0 := hh'_sign j0
    have hs1 := hh'_sign j1
    have h1 : m - 1 - j0.val = (m - 1 - j1.val) + 1 := by simp [j0, j1]; omega
    rcases (m - 1 - j1.val).even_or_odd with hev | hodd
    · have hp1 : (0 : ℝ) < (derivative h).eval (a' j1) := by
        simpa [hev.neg_one_pow] using hs1
      have hp0 : (derivative h).eval (a' j0) < 0 := by
        rw [h1, pow_succ, hev.neg_one_pow] at hs0
        linarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo ((derivative h).eval (a' j0)) ((derivative h).eval (a' j1)) :=
        ⟨hp0, hp1⟩
      exact intermediate_value_Ioo hlt.le (derivative h).continuous.continuousOn h0mem
    · have hp1 : (derivative h).eval (a' j1) < 0 := by
        rw [hodd.neg_one_pow] at hs1
        linarith
      have hp0 : (0 : ℝ) < (derivative h).eval (a' j0) := by
        rw [h1, pow_succ, hodd.neg_one_pow] at hs0
        linarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo ((derivative h).eval (a' j1)) ((derivative h).eval (a' j0)) :=
        ⟨hp1, hp0⟩
      exact intermediate_value_Ioo' hlt.le (derivative h).continuous.continuousOn h0mem
  choose b' hb'_mem hb'_root using hex_b'
  refine ⟨hg'_deg, hh'_deg, hg'_lc, hh'_lc, a'', b', ?_, ?_, fun i ↦ ha'_root _, hb'_root, hb'_mem⟩
  · have h0eq : a'' 0 = a' ⟨0, by omega⟩ := rfl
    rw [h0eq]
    exact ha0.trans (ha'_mem ⟨0, by omega⟩).1
  · have hlast : a'' (Fin.last (m - 1)) = a' ⟨m - 1, by omega⟩ := rfl
    rw [hlast]
    have hlt := (ha'_mem ⟨m - 1, by omega⟩).2
    have hlast_a : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by
      ext; simp; omega
    rw [hlast_a] at hlt
    exact hlt.trans ham

private theorem strictInterlaces_iterate_derivative {g h : ℝ[X]} {d : ℕ}
    (hint : StrictInterlaces g h (d - 1)) {k : ℕ} (hk : k < d) :
    StrictInterlaces (derivative^[k] g) (derivative^[k] h) (d - 1 - k) := by
  induction k with
  | zero => simpa using hint
  | succ r ih =>
    have hr : r < d := Nat.lt_of_succ_lt hk
    have hstep := strictInterlaces_derivative (m := d - 1 - r) (by omega) (ih hr)
    have hsub : d - 1 - r - 1 = d - 1 - (r + 1) := by omega
    rw [hsub] at hstep
    simpa only [Function.iterate_succ_apply'] using hstep

/-- For `1 ≤ d`, `0 < ε ≤ 1`, `|σ| ≤ 1`, and `p` of degree `≤ d` bounded by `1` on `[-1, 1]`,
`T_d + σ (1 - ε) p` strictly interlaces `T_d'`. -/
private theorem strictInterlaces_chebyshev_perturb {d : ℕ} (hd : 1 ≤ d) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ 1)
    {ε σ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hσ : |σ| ≤ 1) :
    StrictInterlaces (Chebyshev.T ℝ d + C (σ * (1 - ε)) * p)
      (derivative (Chebyshev.T ℝ d)) (d - 1) := by
  classical
  set g : ℝ[X] := Chebyshev.T ℝ d + C (σ * (1 - ε)) * p
  set h : ℝ[X] := derivative (Chebyshev.T ℝ d)
  have hd_ne : d ≠ 0 := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- Nodes `y j = cos ((d - j) * π / d)` increasing from `-1` to `1`
  let y : Fin (d + 1) → ℝ := fun j ↦ cos (((d - j.val : ℕ) : ℝ) * π / d)
  have hy_mono : StrictMono y := by
    intro i j hij
    have h1 : 0 ≤ ((d - j.val : ℕ) : ℝ) * π / d := by positivity
    have h2 : ((d - i.val : ℕ) : ℝ) * π / d ≤ π := by
      rw [div_le_iff₀ hdR]
      have hle : ((d - i.val : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i.val
      nlinarith [pi_pos]
    have hlt : ((d - j.val : ℕ) : ℝ) * π / d < ((d - i.val : ℕ) : ℝ) * π / d := by
      have : (d - j.val : ℕ) < d - i.val := by omega
      have hcast : ((d - j.val : ℕ) : ℝ) < ((d - i.val : ℕ) : ℝ) := by exact_mod_cast this
      exact (div_lt_div_iff_of_pos_right hdR).mpr (mul_lt_mul_of_pos_right hcast pi_pos)
    exact cos_lt_cos_of_nonneg_of_le_pi h1 h2 hlt
  have hg_sign : ∀ j : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - j.val) * g.eval (y j) := by
    intro j
    have hT : (Chebyshev.T ℝ d).eval (y j) = (-1 : ℝ) ^ (d - j.val) := by
      simpa [y, Int.cast_negOnePow_natCast] using
        (Chebyshev.eval_T_real_cos_int_mul_pi_div (k := d - j.val) (n := d) hd_ne)
    have hpy : |p.eval (y j)| ≤ 1 := hM (y j) ⟨neg_one_le_cos _, cos_le_one _⟩
    have hbound : |(σ * (1 - ε)) * p.eval (y j)| ≤ 1 - ε := by
      have h1e : 0 ≤ 1 - ε := by linarith
      rw [abs_mul, abs_mul, abs_of_nonneg h1e]
      calc |σ| * (1 - ε) * |p.eval (y j)|
          ≤ 1 * (1 - ε) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hσ h1e) hpy (abs_nonneg _) (by linarith)
        _ = 1 - ε := by ring
    have hval : (-1 : ℝ) ^ (d - j.val) * g.eval (y j) =
        1 + (-1 : ℝ) ^ (d - j.val) * ((σ * (1 - ε)) * p.eval (y j)) := by
      simp only [g, eval_add, eval_mul, eval_C, hT, mul_add]
      have hsq : (-1 : ℝ) ^ (d - j.val) * (-1 : ℝ) ^ (d - j.val) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsq]
    rw [hval]
    have habs : |(-1 : ℝ) ^ (d - j.val) * ((σ * (1 - ε)) * p.eval (y j))| ≤ 1 - ε := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hbound
    linarith [(abs_le.mp habs).1]
  -- IVT gives `d` roots `a j ∈ (y j, y (j + 1))`
  have hex_a : ∀ j : Fin d, ∃ c ∈ Set.Ioo (y j.castSucc) (y j.succ), g.eval c = 0 := by
    intro j
    have hlt : y j.castSucc < y j.succ := hy_mono Fin.castSucc_lt_succ
    have hs0 := hg_sign j.castSucc
    have hs1 := hg_sign j.succ
    have hsub : d - j.castSucc.val = (d - j.succ.val) + 1 := by simp; omega
    rcases (d - j.succ.val).even_or_odd with hev | hodd
    · have hp1 : 0 < g.eval (y j.succ) := by
        rw [hev.neg_one_pow, one_mul] at hs1
        exact hs1
      have hp0 : g.eval (y j.castSucc) < 0 := by
        rw [hsub, pow_succ, hev.neg_one_pow] at hs0; linarith
      exact intermediate_value_Ioo hlt.le g.continuous.continuousOn ⟨hp0, hp1⟩
    · have hp1 : g.eval (y j.succ) < 0 := by
        rw [hodd.neg_one_pow] at hs1; linarith
      have hp0 : 0 < g.eval (y j.castSucc) := by
        rw [hsub, pow_succ, hodd.neg_one_pow] at hs0; linarith
      exact intermediate_value_Ioo' hlt.le g.continuous.continuousOn ⟨hp1, hp0⟩
  choose a ha_mem ha_root using hex_a
  have ha_mono : StrictMono a := fun i j hij ↦
    calc a i < y i.succ := (ha_mem i).2
      _ ≤ y j.castSucc := hy_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      _ < a j := (ha_mem j).1
  have hy0 : y 0 = -1 := by
    simp only [y, Fin.val_zero, Nat.sub_zero, mul_div_cancel_left₀ _ hdR.ne', cos_pi]
  have hyd : y (Fin.last d) = 1 := by
    simp [y]
  have hg1_pos : 0 < g.eval 1 := by
    have := hg_sign (Fin.last d)
    simpa [hyd] using this
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, eval_zero] at hg1_pos; exact lt_irrefl 0 hg1_pos
  have hg_deg_le : g.natDegree ≤ d := by
    refine natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_le _ _).trans hp)
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hg_deg : g.natDegree = d := by
    have hcard : d ≤ g.roots.card := by
      have hsub : (univ.image a : Finset ℝ).val ⊆ g.roots := by
        intro t ht
        obtain ⟨i, -, rfl⟩ := mem_image.mp (by exact ht : t ∈ univ.image a)
        exact (mem_roots hg_ne).mpr (ha_root i)
      have hle := Multiset.card_le_card ((Multiset.le_iff_subset (univ.image a).nodup).mpr hsub)
      rw [Finset.card_val, Finset.card_image_of_injective _ ha_mono.injective, card_univ,
        Fintype.card_fin] at hle
      exact hle
    exact le_antisymm hg_deg_le (hcard.trans (Polynomial.card_roots' g))
  have hg_lc : 0 < g.leadingCoeff := by
    have hfac := eq_C_leadingCoeff_mul_prod_of_roots hg_deg hg_ne ha_mono ha_root
    have hprod_pos : 0 < ∏ i : Fin d, (1 - a i) :=
      Finset.prod_pos fun i _ ↦ sub_pos.mpr ((ha_mem i).2.trans_le
        (hyd ▸ hy_mono.monotone (Fin.le_last i.succ)))
    have hev1 : g.eval 1 = g.leadingCoeff * ∏ i : Fin d, (1 - a i) := by
      conv_lhs => rw [hfac]
      rw [eval_mul, eval_C, eval_prod]
      simp [eval_sub, eval_X, eval_C]
    rw [hev1] at hg1_pos
    exact pos_of_mul_pos_left hg1_pos hprod_pos.le
  -- Degree, leading coeff, and roots of `h = T_d' = d * U_{d-1}`
  have hh_eq : h = C (d : ℝ) * Chebyshev.U ℝ (d - 1 : ℕ) := by
    have h1 := Chebyshev.T_derivative_eq_U (R := ℝ) (n := (d : ℤ))
    have hsub : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
    rw [hsub] at h1
    simpa [h, C_eq_natCast] using h1
  have hh_deg : h.natDegree = d - 1 := by
    rw [hh_eq, natDegree_C_mul hdR.ne', Chebyshev.natDegree_U_natCast]
  have hh_lc : 0 < h.leadingCoeff := by
    rw [hh_eq, leadingCoeff_mul, leadingCoeff_C, Chebyshev.leadingCoeff_U_natCast]
    positivity
  let b : Fin (d - 1) → ℝ := fun j ↦ y ⟨j.val + 1, by omega⟩
  have hb_root : ∀ j : Fin (d - 1), h.eval (b j) = 0 := by
    intro j
    rw [hh_eq, eval_mul, eval_C]
    have hsin_pos : 0 < sin (((d - (j.val + 1) : ℕ) : ℝ) * π / d) := by
      refine sin_pos_of_pos_of_lt_pi ?_ ?_
      · have hpos : 0 < (d - (j.val + 1) : ℕ) := by omega
        have : (0 : ℝ) < ((d - (j.val + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
        positivity
      · rw [div_lt_iff₀ hdR]
        have hlt : ((d - (j.val + 1) : ℕ) : ℝ) < d :=
          by exact_mod_cast (by omega : d - (j.val + 1) < d)
        nlinarith [pi_pos]
    have hU : (Chebyshev.U ℝ (d - 1 : ℕ)).eval (b j) * sin (((d - (j.val + 1) : ℕ) : ℝ) * π / d) =
        0 := by
      dsimp only [b, y]
      rw [Chebyshev.U_real_cos]
      have harg : ((((d - 1 : ℕ) : ℤ) : ℝ) + 1) * (((d - (j.val + 1) : ℕ) : ℝ) * π / d) =
          ((d - (j.val + 1) : ℕ) : ℝ) * π := by
        have hcast : ((((d - 1 : ℕ) : ℤ) : ℝ) + 1) = (d : ℝ) := by
          norm_cast; omega
        rw [hcast]
        field_simp [hdR.ne']
      rw [harg, sin_nat_mul_pi]
    have hU0 : (Chebyshev.U ℝ (d - 1 : ℕ)).eval (b j) = 0 :=
      (mul_eq_zero.mp hU).resolve_right hsin_pos.ne'
    rw [hU0, mul_zero]
  let a' : Fin ((d - 1) + 1) → ℝ := a ∘ Fin.cast (Nat.sub_add_cancel hd)
  refine ⟨by omega, hh_deg, hg_lc, hh_lc, a', b, ?_, ?_, fun i ↦ ha_root _, hb_root, ?_⟩
  · have h0 : a' 0 = a ⟨0, hd⟩ := rfl
    rw [h0]
    exact hy0 ▸ (ha_mem ⟨0, hd⟩).1
  · have hlast : a' (Fin.last (d - 1)) = a ⟨d - 1, by omega⟩ := rfl
    rw [hlast]
    have hlt := (ha_mem ⟨d - 1, by omega⟩).2
    have hlast_y : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := by ext; simp; omega
    rw [hlast_y, hyd] at hlt
    exact hlt
  · intro j
    let j0 : Fin d := j.castSucc.cast (Nat.sub_add_cancel hd)
    let j1 : Fin d := j.succ.cast (Nat.sub_add_cancel hd)
    have h1 : y j0.succ = b j := by
      dsimp only [b]
      exact congrArg y (Fin.ext (by simp [j0]))
    have h2 : y j1.castSucc = b j := by
      dsimp only [b]
      exact congrArg y (Fin.ext (by simp [j1]))
    exact ⟨h1 ▸ (ha_mem j0).2, h2 ▸ (ha_mem j1).1⟩

/-- For `k < d`, `T_d^{(k+1)}` has `d - k - 1` simple roots in `(-1, 1)` and positive leading
coefficient. -/
theorem chebyshev_iterate_derivative_roots {d k : ℕ} (hk : k < d) :
    (derivative^[k + 1] (Chebyshev.T ℝ d)).natDegree = d - 1 - k ∧
    0 < (derivative^[k + 1] (Chebyshev.T ℝ d)).leadingCoeff ∧
    ∃ γ : Fin (d - 1 - k) → ℝ, StrictMono γ ∧ (∀ j, γ j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ j, (derivative^[k + 1] (Chebyshev.T ℝ d)).eval (γ j) = 0 := by
  have hd : 1 ≤ d := by omega
  have h0 := strictInterlaces_chebyshev_perturb hd (p := 0) (by simp) (by simp)
    (ε := 1) (σ := 0) one_pos le_rfl (by simp)
  have h0' : StrictInterlaces (Chebyshev.T ℝ d) (derivative (Chebyshev.T ℝ d)) (d - 1) := by
    simpa using h0
  have hint := strictInterlaces_iterate_derivative h0' hk
  obtain ⟨_, hh_deg, _, hh_lc, a, b, ha0, ham, _, hb_root, hab⟩ := hint
  have ha_mono : StrictMono a :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hab i).1.trans (hab i).2
  have hiter : derivative^[k] (derivative (Chebyshev.T ℝ d)) =
      derivative^[k + 1] (Chebyshev.T ℝ d) := by
    rw [Function.iterate_succ_apply]
  rw [hiter] at hh_deg hh_lc hb_root
  refine ⟨hh_deg, hh_lc, b, ?_, ?_, hb_root⟩
  · exact fun i j hij ↦
      (hab i).2.trans ((ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hab j).1)
  · intro j
    exact ⟨ha0.trans_le ((ha_mono.monotone (Fin.zero_le _)).trans (hab j).1.le),
      (hab j).2.trans_le ((ha_mono.monotone (Fin.le_last _)).trans ham.le)⟩

/-- **Step 1 conclusion**: for `p` of degree `≤ d` bounded by `1` on `[-1, 1]` and `k < d`,
`|p^{(k)}| ≤ |T_d^{(k)}|` at `±1` and at every root `γ` of `T_d^{(k+1)}`. -/
theorem abs_eval_iterate_derivative_le_at_extrema {d k : ℕ} (hk : k < d) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ 1) :
    |(derivative^[k] p).eval 1| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 ∧
    |(derivative^[k] p).eval (-1)| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 ∧
    ∀ γ : ℝ, (derivative^[k + 1] (Chebyshev.T ℝ d)).eval γ = 0 →
      |(derivative^[k] p).eval γ| ≤ |(derivative^[k] (Chebyshev.T ℝ d)).eval γ| := by
  have hd : 1 ≤ d := by omega
  have hmain : ∀ σ : ℝ, |σ| ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      0 < (derivative^[k] (Chebyshev.T ℝ d)).eval 1 +
          σ * (1 - ε) * (derivative^[k] p).eval 1 ∧
      0 < (-1 : ℝ) ^ (d - k) * ((derivative^[k] (Chebyshev.T ℝ d)).eval (-1) +
          σ * (1 - ε) * (derivative^[k] p).eval (-1)) ∧
      ∀ γ : ℝ, (derivative^[k + 1] (Chebyshev.T ℝ d)).eval γ = 0 →
        0 < (derivative^[k] (Chebyshev.T ℝ d)).eval γ *
            ((derivative^[k] (Chebyshev.T ℝ d)).eval γ +
              σ * (1 - ε) * (derivative^[k] p).eval γ) := by
    intro σ hσ ε hε0 hε1
    set g : ℝ[X] := Chebyshev.T ℝ d + C (σ * (1 - ε)) * p
    have hint := strictInterlaces_iterate_derivative
      (strictInterlaces_chebyshev_perturb hd hp hM hε0 hε1 hσ) hk
    obtain ⟨hg_deg, hh_deg, hg_lc, hh_lc, a, b, ha0, ham, ha_root, hb_root, hab⟩ := hint
    have ha_mono : StrictMono a :=
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hab j).1.trans (hab j).2
    have hb_mono : StrictMono b := fun i j hij ↦
      (hab i).2.trans ((ha_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hab j).1)
    have hGk : derivative^[k] g = derivative^[k] (Chebyshev.T ℝ d) +
        C (σ * (1 - ε)) * derivative^[k] p := by
      have hlin : ∀ r : ℕ, derivative^[r] g = derivative^[r] (Chebyshev.T ℝ d) +
          C (σ * (1 - ε)) * derivative^[r] p := by
        intro r
        induction r with
        | zero => simp [g]
        | succ r ihr =>
          simp only [Function.iterate_succ_apply', ihr, derivative_add, derivative_C_mul]
      exact hlin k
    have hfac_G := eq_C_leadingCoeff_mul_prod_of_roots hg_deg
      (leadingCoeff_ne_zero.mp hg_lc.ne') ha_mono ha_root
    have hG1 : 0 < (derivative^[k] g).eval 1 := by
      rw [hfac_G, eval_mul, eval_C, eval_prod]
      refine mul_pos hg_lc (Finset.prod_pos fun i _ ↦ ?_)
      simp only [eval_sub, eval_X, eval_C]
      exact sub_pos.mpr ((ha_mono.monotone (Fin.le_last i)).trans_lt ham)
    have hGm1 : 0 < (-1 : ℝ) ^ (d - k) * (derivative^[k] g).eval (-1) := by
      rw [hfac_G, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      rw [mul_left_comm]
      have hsub : d - 1 - k + 1 = d - k := by omega
      have hpos := prod_sub_sign_pos (x := a) (t := -1) (m := 0)
        (fun i hi ↦ (Nat.not_lt_zero _ hi).elim)
        (fun i _ ↦ ha0.trans_le (ha_mono.monotone (Fin.zero_le i)))
      rw [Nat.sub_zero] at hpos
      rw [← hsub]
      exact mul_pos hg_lc hpos
    refine ⟨by simpa [hGk] using hG1, by simpa [hGk] using hGm1, fun γ hγ ↦ ?_⟩
    -- `γ` must be `b j` for some `j`
    have hiter : derivative^[k] (derivative (Chebyshev.T ℝ d)) =
        derivative^[k + 1] (Chebyshev.T ℝ d) := by rw [Function.iterate_succ_apply]
    rw [hiter] at hh_deg hh_lc hb_root
    have hfac_H := eq_C_leadingCoeff_mul_prod_of_roots hh_deg
      (leadingCoeff_ne_zero.mp hh_lc.ne') hb_mono hb_root
    have hmem_b : ∃ j : Fin (d - 1 - k), γ = b j := by
      rw [hfac_H, eval_mul, eval_C, eval_prod] at hγ
      rcases mul_eq_zero.mp hγ with hlc0 | hprod0
      · exact absurd hlc0 hh_lc.ne'
      · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
        exact ⟨j, hj⟩
    obtain ⟨j, rfl⟩ := hmem_b
    -- Both `G(b j)` and `T_d^{(k)}(b j)` have strict sign `(-1)^(d - 1 - k - j)`
    have hG_bj : 0 < (-1 : ℝ) ^ (d - 1 - k - j.val) * (derivative^[k] g).eval (b j) := by
      rw [hfac_G, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      rw [mul_left_comm]
      have hsub : d - 1 - k + 1 - (j.val + 1) = d - 1 - k - j.val := by omega
      rw [← hsub]
      refine mul_pos hg_lc (prod_sub_sign_pos (m := j.val + 1) ?_ ?_)
      · intro i hi
        exact (ha_mono.monotone (Fin.le_def.mpr (by simp; omega : i.val ≤ j.castSucc.val))).trans_lt
          (hab j).1
      · intro i hi
        exact (hab j).2.trans_le (ha_mono.monotone (Fin.le_def.mpr hi))
    -- Same sign for `T_d^{(k)}(b j)` via `p = 0`
    have h0_init :
        StrictInterlaces (Chebyshev.T ℝ d) (derivative (Chebyshev.T ℝ d)) (d - 1) := by
      simpa using (strictInterlaces_chebyshev_perturb hd (p := 0) (by simp) (by simp)
        (ε := 1) (σ := 0) one_pos le_rfl (by simp))
    have hint0 := strictInterlaces_iterate_derivative h0_init hk
    obtain ⟨hT_deg, _, hT_lc, _, a0, b0, _, _, ha0_root, hb0_root, hab0⟩ := hint0
    have ha0_mono : StrictMono a0 :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hab0 i).1.trans (hab0 i).2
    have hb0_mono : StrictMono b0 := fun i₁ i₂ hij ↦
      (hab0 i₁).2.trans
        ((ha0_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hab0 i₂).1)
    rw [hiter] at hb0_root
    -- `b` and `b0` are strictly increasing enumerations of the roots of `T_d^{(k+1)}`, so equal
    have hb_eq_b0 : b = b0 := by
      classical
      have hset : ∀ i, b0 i ∈ Set.range b := by
        intro i
        have h0 := hb0_root i
        rw [hfac_H, eval_mul, eval_C, eval_prod] at h0
        rcases mul_eq_zero.mp h0 with hlc0 | hprod0
        · exact absurd hlc0 hh_lc.ne'
        · obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.mp hprod0
          simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hl
          exact ⟨l, hl.symm⟩
      have himg : univ.image b0 = univ.image b := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
          obtain ⟨l, hl⟩ := hset i
          exact mem_image.mpr ⟨l, mem_univ l, hl⟩
        · rw [Finset.card_image_of_injective _ hb0_mono.injective,
            Finset.card_image_of_injective _ hb_mono.injective]
      have hord : ∀ i, b i = b0 i := by
        have hmem_b0 (i : Fin (d - 1 - k)) : ∃ l, b0 l = b i := by
          have : b i ∈ univ.image b0 := himg ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩
          obtain ⟨l, -, hl⟩ := mem_image.mp this
          exact ⟨l, hl⟩
        choose φ hφ using hmem_b0
        have hφ_mono : StrictMono φ := fun i₁ i₂ h ↦ by
          by_contra hle
          push Not at hle
          exact absurd (hb0_mono.monotone hle) (not_le.mpr (by rw [hφ, hφ]; exact hb_mono h))
        have hφ_id : ∀ i, φ i = i := by
          have hge : ∀ n : ℕ, ∀ i : Fin (d - 1 - k), i.val = n → n ≤ (φ i).val := by
            intro n
            induction n with
            | zero => intro i _; exact Nat.zero_le _
            | succ n ihn =>
              intro i hi
              have hprev := ihn ⟨n, by omega⟩ rfl
              have hlt : (φ ⟨n, by omega⟩).val < (φ i).val :=
                hφ_mono (Fin.lt_def.mpr (by dsimp; omega))
              omega
          have hle : ∀ n : ℕ, ∀ i : Fin (d - 1 - k),
            d - 1 - k - 1 - i.val = n → (φ i).val ≤ i.val := by
            intro n
            induction n with
            | zero => intro i hi; omega
            | succ n ihn =>
              intro i hi
              have hnext := ihn ⟨i.val + 1, by omega⟩ (by dsimp; omega)
              dsimp at hnext
              have hlt : (φ i).val < (φ ⟨i.val + 1, by omega⟩).val :=
                hφ_mono (Fin.lt_def.mpr (by dsimp; omega))
              omega
          intro i
          exact Fin.ext (le_antisymm (hle _ i rfl) (hge _ i rfl))
        intro i
        rw [← hφ i, hφ_id i]
      funext i
      exact hord i
    have hfac_T := eq_C_leadingCoeff_mul_prod_of_roots hT_deg
      (leadingCoeff_ne_zero.mp hT_lc.ne') ha0_mono ha0_root
    have hT_bj : 0 < (-1 : ℝ) ^ (d - 1 - k - j.val) *
        (derivative^[k] (Chebyshev.T ℝ d)).eval (b j) := by
      rw [hfac_T, eval_mul, eval_C, eval_prod, hb_eq_b0]
      simp only [eval_sub, eval_X, eval_C]
      rw [mul_left_comm]
      have hsub : d - 1 - k + 1 - (j.val + 1) = d - 1 - k - j.val := by omega
      rw [← hsub]
      refine mul_pos hT_lc (prod_sub_sign_pos (m := j.val + 1) ?_ ?_)
      · intro i hi
        exact (ha0_mono.monotone (Fin.le_def.mpr (by simp; omega : i.val ≤
          j.castSucc.val))).trans_lt
          (hab0 j).1
      · intro i hi
        exact (hab0 j).2.trans_le (ha0_mono.monotone (Fin.le_def.mpr hi))
    have hprod := mul_pos hT_bj hG_bj
    have hsq : (-1 : ℝ) ^ (d - 1 - k - j.val) * (-1 : ℝ) ^ (d - 1 - k - j.val) = 1 := by
      rw [← mul_pow]; norm_num
    have hsimp : ((-1 : ℝ) ^ (d - 1 - k - j.val) * (derivative^[k] (Chebyshev.T ℝ d)).eval (b j)) *
        ((-1 : ℝ) ^ (d - 1 - k - j.val) * (derivative^[k] g).eval (b j)) =
        (derivative^[k] (Chebyshev.T ℝ d)).eval (b j) * (derivative^[k] g).eval (b j) := by
      calc _ = ((-1 : ℝ) ^ (d - 1 - k - j.val) * (-1 : ℝ) ^ (d - 1 - k - j.val)) *
              ((derivative^[k] (Chebyshev.T ℝ d)).eval (b j) * (derivative^[k] g).eval (b j)) := by
            ring
        _ = _ := by rw [hsq, one_mul]
    rw [hsimp, hGk, eval_add, eval_mul, eval_C] at hprod
    exact hprod
  -- Helper: if `∀ ε ∈ (0, 1], (1 - ε) * a < b` then `a ≤ b`
  have hlim : ∀ a b : ℝ, (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) * a < b) → a ≤ b := by
    intro a b h
    by_contra hgt
    push Not at hgt
    rcases le_or_gt a 0 with ha | ha
    · have h1 := h 1 one_pos le_rfl
      linarith
    · set ε := min 1 ((a - b) / (2 * a))
      have hε0 : 0 < ε := lt_min one_pos (div_pos (by linarith) (by linarith))
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ (a - b) / (2 * a) := min_le_right _ _
      have h1 := h ε hε0 hε1
      have h2 : ε * a ≤ (a - b) / 2 := by
        have := mul_le_mul_of_nonneg_right hε2 ha.le
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ ha.ne'] at this
      linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have := hlim (-(derivative^[k] p).eval 1) ((derivative^[k] (Chebyshev.T ℝ d)).eval 1)
        fun ε hε0 hε1 ↦ by
          have h := (hmain 1 (by norm_num) ε hε0 hε1).1
          linarith
      linarith
    · exact hlim ((derivative^[k] p).eval 1) ((derivative^[k] (Chebyshev.T ℝ d)).eval 1)
        fun ε hε0 hε1 ↦ by
          have h := (hmain (-1) (by norm_num) ε hε0 hε1).1
          linarith
  · have hTm1 : (-1 : ℝ) ^ (d - k) * (derivative^[k] (Chebyshev.T ℝ d)).eval (-1) =
        (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
      rw [eval_iterate_derivative_T_neg_one, ← mul_assoc]
      have hsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by rw [← mul_pow]; norm_num
      rw [hsq, one_mul]
    rw [abs_le]
    constructor
    · have h := hlim (-((-1 : ℝ) ^ (d - k) * (derivative^[k] p).eval (-1)))
        ((derivative^[k] (Chebyshev.T ℝ d)).eval 1) fun ε hε0 hε1 ↦ by
          have h1 := (hmain 1 (by norm_num) ε hε0 hε1).2.1
          rw [mul_add, hTm1] at h1
          linarith
      have h' := hlim ((-1 : ℝ) ^ (d - k) * (derivative^[k] p).eval (-1))
        ((derivative^[k] (Chebyshev.T ℝ d)).eval 1) fun ε hε0 hε1 ↦ by
          have h1 := (hmain (-1) (by norm_num) ε hε0 hε1).2.1
          rw [mul_add, hTm1] at h1
          linarith
      rcases (d - k).even_or_odd with hev | hodd
      · rw [hev.neg_one_pow, one_mul] at h; linarith
      · rw [hodd.neg_one_pow, neg_one_mul] at h'; linarith
    · have h := hlim (-((-1 : ℝ) ^ (d - k) * (derivative^[k] p).eval (-1)))
        ((derivative^[k] (Chebyshev.T ℝ d)).eval 1) fun ε hε0 hε1 ↦ by
          have h1 := (hmain 1 (by norm_num) ε hε0 hε1).2.1
          rw [mul_add, hTm1] at h1
          linarith
      have h' := hlim ((-1 : ℝ) ^ (d - k) * (derivative^[k] p).eval (-1))
        ((derivative^[k] (Chebyshev.T ℝ d)).eval 1) fun ε hε0 hε1 ↦ by
          have h1 := (hmain (-1) (by norm_num) ε hε0 hε1).2.1
          rw [mul_add, hTm1] at h1
          linarith
      rcases (d - k).even_or_odd with hev | hodd
      · rw [hev.neg_one_pow, one_mul] at h'; linarith
      · rw [hodd.neg_one_pow, neg_one_mul] at h; linarith
  · intro γ hγ
    set Tγ := (derivative^[k] (Chebyshev.T ℝ d)).eval γ
    set Pγ := (derivative^[k] p).eval γ
    have hpos : ∀ σ : ℝ, |σ| ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        0 < Tγ * (Tγ + σ * (1 - ε) * Pγ) := fun σ hσ ε hε0 hε1 ↦
      (hmain σ hσ ε hε0 hε1).2.2 γ hγ
    have hTγ_ne : Tγ ≠ 0 := by
      intro h0
      have := hpos 0 (by norm_num) 1 one_pos le_rfl
      simp [h0] at this
    have h1 : |Tγ * Pγ| ≤ Tγ ^ 2 := by
      rw [abs_le]
      constructor
      · have := hlim (-(Tγ * Pγ)) (Tγ ^ 2) fun ε hε0 hε1 ↦ by
          have h := hpos 1 (by norm_num) ε hε0 hε1
          nlinarith
        linarith
      · exact hlim (Tγ * Pγ) (Tγ ^ 2) fun ε hε0 hε1 ↦ by
          have h := hpos (-1) (by norm_num) ε hε0 hε1
          nlinarith
    rw [abs_mul, sq, ← abs_mul_abs_self Tγ] at h1
    exact le_of_mul_le_mul_left h1 (abs_pos.mpr hTγ_ne)

/-- The `k = d` case of Markov's inequality: `|p^{(d)}(x)| ≤ T_d^{(d)}(1)` when `|p| ≤ 1` on
`[-1, 1]`. -/
theorem abs_eval_iterate_derivative_self_le {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ 1) (x : ℝ) :
    |(derivative^[d] p).eval x| ≤ (derivative^[d] (Chebyshev.T ℝ d)).eval 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hpC := eq_C_of_natDegree_le_zero hp
    have h0 := hM 0 (by norm_num)
    rw [hpC] at h0 ⊢
    simpa using h0
  have hconst : ∀ q : ℝ[X], q.natDegree ≤ d →
      (derivative^[d] q).eval x = (d.factorial : ℝ) * q.coeff d := by
    intro q hq
    have hdeg : (derivative^[d] q).natDegree ≤ 0 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_iterate_derivative,
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + d), smul_zero]
    rw [eq_C_of_natDegree_le_zero hdeg, eval_C, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  have hTdeg : (Chebyshev.T ℝ d).natDegree ≤ d := by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hT1 : (derivative^[d] (Chebyshev.T ℝ d)).eval 1 =
      (d.factorial : ℝ) * (Chebyshev.T ℝ d).coeff d := by
    have hdeg : (derivative^[d] (Chebyshev.T ℝ d)).natDegree ≤ 0 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_iterate_derivative,
        coeff_eq_zero_of_natDegree_lt (by omega : (Chebyshev.T ℝ d).natDegree < m + d), smul_zero]
    rw [eq_C_of_natDegree_le_zero hdeg, eval_C, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  rw [hconst p hp, hT1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hcoeff : ∀ σ : ℝ, |σ| ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      0 < (Chebyshev.T ℝ d).coeff d + σ * (1 - ε) * p.coeff d := by
    intro σ hσ ε hε0 hε1
    have hint := strictInterlaces_chebyshev_perturb hd hp hM hε0 hε1 hσ
    obtain ⟨hg_deg, _, hg_lc, _⟩ := hint
    have hdeg_eq : (Chebyshev.T ℝ d + C (σ * (1 - ε)) * p).natDegree = d := by omega
    rw [leadingCoeff, hdeg_eq, coeff_add, coeff_C_mul] at hg_lc
    exact hg_lc
  have hlim : ∀ a b : ℝ, (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) * a < b) → a ≤ b := by
    intro a b h
    by_contra hgt
    push Not at hgt
    rcases le_or_gt a 0 with ha | ha
    · have := h 1 one_pos le_rfl; linarith
    · set ε := min 1 ((a - b) / (2 * a))
      have h1 := h ε (lt_min one_pos (div_pos (by linarith) (by linarith))) (min_le_left _ _)
      have h2 : ε * a ≤ (a - b) / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right 1 ((a - b) / (2 * a))) ha.le
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ ha.ne'] at this
      linarith
  rw [abs_le]
  constructor
  · have h1 := hlim (-p.coeff d) ((Chebyshev.T ℝ d).coeff d) (fun ε h0 h1 ↦ by
      linarith [hcoeff 1 (by norm_num) ε h0 h1])
    linarith
  · exact hlim (p.coeff d) ((Chebyshev.T ℝ d).coeff d) (fun ε h0 h1 ↦ by
      linarith [hcoeff (-1) (by norm_num) ε h0 h1])

/-! ### Step 2: Outer region `|x| ≥ γ_{max}` via Lagrange interpolation -/

/-- **Step 2 conclusion**: for `1 ≤ k` and `k + 2 ≤ d`, let `γ : Fin (d - 1 - k) → ℝ` be the
strictly increasing roots of `T_d^{(k+1)}` in `(-1, 1)`. For every `x ∈ [γ_{max}, 1]`,
`|p^{(k)}(x)| ≤ T_d^{(k)}(1)`. -/
theorem abs_eval_iterate_derivative_le_outer {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ d)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ 1)
    {γ : Fin (d - 1 - k) → ℝ} (hγ_mono : StrictMono γ)
    (hγ_mem : ∀ j, γ j ∈ Set.Ioo (-1 : ℝ) 1)
    (hγ_root : ∀ j, (derivative^[k + 1] (Chebyshev.T ℝ d)).eval (γ j) = 0)
    {x : ℝ} (hx_lo : γ ⟨d - 2 - k, by omega⟩ ≤ x) (hx_hi : x ≤ 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
  have hk_lt : k < d := by omega
  obtain ⟨hAt1, hAtm1, hAtγ⟩ := abs_eval_iterate_derivative_le_at_extrema hk_lt hp hM
  -- Handle boundary points `x = γ_max` and `x = 1` directly from Step 1
  rcases eq_or_lt_of_le hx_lo with rfl | hx_lo'
  · exact (hAtγ _ (hγ_root _)).trans (Chebyshev.abs_iterate_derivative_T_real_le d k
      (abs_le.mpr ⟨(hγ_mem _).1.le, (hγ_mem _).2.le⟩))
  rcases eq_or_lt_of_le hx_hi with rfl | hx_hi'
  · exact hAt1
  -- Now `γ_{max} < x < 1`
  let m : ℕ := d - 1 - k
  have hm : 1 ≤ m := by omega
  set H : ℝ[X] := derivative^[k + 1] (Chebyshev.T ℝ d)
  set q : ℝ[X] := derivative^[k] p
  obtain ⟨hH_deg, hH_lc, -⟩ := chebyshev_iterate_derivative_roots hk_lt
  have hH_ne : H ≠ 0 := leadingCoeff_ne_zero.mp hH_lc.ne'
  have hH_fac : H = C H.leadingCoeff * ∏ j : Fin m, (X - C (γ j)) :=
    eq_C_leadingCoeff_mul_prod_of_roots hH_deg hH_ne hγ_mono hγ_root
  have hγ_lt_x : ∀ j : Fin m, γ j < x := fun j ↦
    (hγ_mono.monotone (Fin.le_def.mpr (by omega : j.val ≤ d - 2 - k))).trans_lt hx_lo'
  -- Build the `m + 2` interpolation nodes `v 0 = -1`, `v (j+1) = γ j`, `v (m+1) = 1`
  let v : Fin (m + 2) → ℝ := fun i ↦
    if h0 : i.val = 0 then -1
    else if hm1 : i.val = m + 1 then 1
    else γ ⟨i.val - 1, by omega⟩
  have hv_mono : StrictMono v := by
    intro i j hij
    have hlt : i.val < j.val := hij
    by_cases hi0 : i.val = 0
    · by_cases hj1 : j.val = m + 1
      · simp only [v, hi0, hj1, ↓reduceDIte]; norm_num
      · have hj0 : j.val ≠ 0 := by omega
        simp only [v, hi0, hj0, hj1, ↓reduceDIte]
        exact (hγ_mem _).1
    · by_cases hj1 : j.val = m + 1
      · have hi1 : i.val ≠ m + 1 := by omega
        simp only [v, hi0, hi1, hj1, ↓reduceDIte]
        exact (hγ_mem _).2
      · have hi1 : i.val ≠ m + 1 := by omega
        have hj0 : j.val ≠ 0 := by omega
        simp only [v, hi0, hi1, hj0, hj1, ↓reduceDIte]
        exact hγ_mono (Fin.lt_def.mpr (by dsimp; omega))
  -- Nodal polynomial `Ω = (1 - X^2) * H = C (-H.leadingCoeff) * ∏ i, (X - C (v i))`
  let Ω : ℝ[X] := (1 - X ^ 2) * H
  have hΩ_nodal : Ω = C (-H.leadingCoeff) * Lagrange.nodal univ v := by
    have hprod_v : Lagrange.nodal (univ : Finset (Fin (m + 2))) v =
        (X - C (-1 : ℝ)) * (X - C (1 : ℝ)) * ∏ j : Fin m, (X - C (γ j)) := by
      rw [Lagrange.nodal]
      let i0 : Fin (m + 2) := ⟨0, by omega⟩
      let i1 : Fin (m + 2) := ⟨m + 1, by omega⟩
      have hi01 : i1 ∈ (univ : Finset (Fin (m + 2))).erase i0 :=
        mem_erase.mpr ⟨by simp [Fin.ext_iff, i0, i1], mem_univ _⟩
      rw [← Finset.mul_prod_erase univ _ (mem_univ i0),
        ← Finset.mul_prod_erase _ _ hi01, ← mul_assoc]
      have hv0 : v i0 = -1 := by simp [v, i0]
      have hv1 : v i1 = 1 := by simp [v, i1]
      rw [hv0, hv1]
      congr 1
      refine Finset.prod_bij
        (fun i hi ↦ (⟨i.val - 1, by
          have hi1' : i.val ≠ m + 1 := fun h1 ↦ (mem_erase.mp hi).1 (Fin.ext h1)
          have hi0' : i.val ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h0)
          omega⟩ : Fin m))
        (fun _ _ ↦ mem_univ _) (fun a ha b hb h ↦ ?_) (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩, ?_, ?_⟩)
        (fun i hi ↦ ?_)
      · have ha0 : a ≠ i0 := (mem_erase.mp (mem_erase.mp ha).2).1
        have hb0 : b ≠ i0 := (mem_erase.mp (mem_erase.mp hb).2).1
        have ha' : a.val ≠ 0 := fun h0 ↦ ha0 (Fin.ext h0)
        have hb' : b.val ≠ 0 := fun h0 ↦ hb0 (Fin.ext h0)
        have := congrArg Fin.val h
        dsimp at this
        exact Fin.ext (by omega)
      · refine mem_erase.mpr ⟨by simp [Fin.ext_iff, i1]; omega,
          mem_erase.mpr ⟨by simp [Fin.ext_iff, i0], mem_univ _⟩⟩
      · ext; simp
      · have hi1' : i.val ≠ m + 1 := fun h1 ↦ (mem_erase.mp hi).1 (Fin.ext h1)
        have hi0' : i.val ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h0)
        simp only [v, hi0', hi1', ↓reduceDIte]
    dsimp only [Ω]
    rw [hprod_v]
    conv_lhs => rw [hH_fac]
    have h1x2 : (1 - X ^ 2 : ℝ[X]) = C (-1 : ℝ) * ((X - C (-1 : ℝ)) * (X - C (1 : ℝ))) := by
      simp [C_neg, C_1]; ring
    rw [h1x2]
    simp only [map_neg, map_one]
    ring
  -- Derivative of `Ω` via Chebyshev ODE: `Ω' = (2k - 1) X H - (d^2 - k^2) T_d^{(k)}`
  have hΩ_deriv : derivative Ω =
      C ((2 * (k : ℝ) - 1)) * X * H - C (((d : ℝ) ^ 2 - (k : ℝ) ^ 2)) *
        derivative^[k] (Chebyshev.T ℝ d) := by
    have hode := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eq_poly_in_T (R := ℝ) d k
    have hderiv_Ω : derivative Ω = (1 - X ^ 2) * derivative H - 2 * X * H := by
      simp only [Ω, derivative_mul, derivative_sub, derivative_one, derivative_X_pow]
      have h2 : (C ((2 : ℕ) : ℝ) : ℝ[X]) = 2 := by rw [map_natCast, Nat.cast_ofNat]
      rw [h2]
      norm_num
      ring
    have hH' : derivative H = derivative^[k + 2] (Chebyshev.T ℝ d) := by
      simp [H, Function.iterate_succ_apply']
    rw [hderiv_Ω, hH', hode]
    simp only [H, Int.cast_natCast, map_sub, map_mul, map_ofNat, map_natCast, map_one, map_pow]
    ring
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
    have : (k : ℝ) < d := by exact_mod_cast hk_lt
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hH1_rec : (2 * (k : ℝ) + 1) * H.eval 1 =
      ((d : ℝ) ^ 2 - (k : ℝ) ^ 2) * (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
    simpa [H, Int.cast_natCast] using
      (Chebyshev.iterate_derivative_T_eval_one_recurrence (R := ℝ) d k)
  have hH1_pos : 0 < H.eval 1 := iterate_derivative_T_eval_one_pos (by omega)
  -- Values of `|Ω'(v i)|`
  have hΩ'_at_1 : |(derivative Ω).eval 1| = 2 * H.eval 1 := by
    rw [hΩ_deriv]
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_one]
    rw [← hH1_rec]
    have hcalc : (2 * (k : ℝ) - 1) * H.eval 1 - (2 * (k : ℝ) + 1) * H.eval 1 = -(2 * H.eval 1) := by
      ring
    rw [hcalc, abs_neg, abs_of_pos (by linarith)]
  have hΩ'_at_m1 : |(derivative Ω).eval (-1)| = 2 * H.eval 1 := by
    rw [hΩ_deriv]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    have hHm1 : H.eval (-1) = (-1 : ℝ) ^ (d - (k + 1)) * H.eval 1 :=
      eval_iterate_derivative_T_neg_one
    have hTm1 : (derivative^[k] (Chebyshev.T ℝ d)).eval (-1) =
        (-1 : ℝ) ^ (d - k) * (derivative^[k] (Chebyshev.T ℝ d)).eval 1 :=
      eval_iterate_derivative_T_neg_one
    have hpow : (-1 : ℝ) ^ (d - k) = -((-1 : ℝ) ^ (d - (k + 1))) := by
      have h1 : d - k = (d - (k + 1)) + 1 := by omega
      rw [h1, pow_succ]; ring
    rw [hHm1, hTm1, hpow]
    have hcalc : (2 * (k : ℝ) - 1) * -1 * ((-1 : ℝ) ^ (d - (k + 1)) * H.eval 1) -
        ((d : ℝ) ^ 2 - (k : ℝ) ^ 2) * (-(-1 : ℝ) ^ (d - (k + 1)) *
          (derivative^[k] (Chebyshev.T ℝ d)).eval 1) =
        (-1 : ℝ) ^ (d - (k + 1)) * (2 * H.eval 1) := by
      linear_combination -((-1 : ℝ) ^ (d - (k + 1)) * hH1_rec)
    rw [hcalc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by linarith)]
  have hΩ'_at_γ : ∀ j : Fin m,
      |(derivative Ω).eval (γ j)| = ((d : ℝ) ^ 2 - (k : ℝ) ^ 2) *
        |(derivative^[k] (Chebyshev.T ℝ d)).eval (γ j)| := by
    intro j
    rw [hΩ_deriv]
    simp only [eval_sub, eval_mul, eval_C, eval_X, hγ_root j, mul_zero, zero_sub, abs_neg, abs_mul,
      abs_of_pos hdk_pos]
  -- Apply Lagrange interpolation to `q = p^{(k)}` (deg ≤ m + 1 < m + 2) at nodes `v`
  have hq_deg : q.degree < #(univ : Finset (Fin (m + 2))) := by
    rw [card_univ, Fintype.card_fin]
    have hnat : q.natDegree ≤ d - k := by
      have hiter : ∀ r : ℕ, (derivative^[r] p).natDegree ≤ p.natDegree - r := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Function.iterate_succ_apply']
          exact (natDegree_derivative_le _).trans (by omega)
      exact (hiter k).trans (by omega)
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : q.natDegree < m + 2))
  have hlag := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := (univ : Finset (Fin (m + 2))))
    (v := v) (fun i _ j _ hij ↦ hv_mono.injective hij) hq_deg x
  have hv_ne_x : ∀ i : Fin (m + 2), x ≠ v i := by
    intro i
    by_cases hi0 : i.val = 0
    · simp only [v, hi0, ↓reduceDIte]
      linarith [(hγ_mem ⟨d - 2 - k, by omega⟩).1]
    · by_cases hi1 : i.val = m + 1
      · simp only [v, hi1, ↓reduceDIte]
        exact hx_hi'.ne
      · simp only [v, hi0, hi1, ↓reduceDIte]
        exact (hγ_lt_x _).ne'
  -- Rewrite each Lagrange basis term as `Ω(x) / ((x - v i) * Ω'(v i))`
  have hbasis_eq : ∀ i : Fin (m + 2),
      (Lagrange.basis univ v i).eval x = Ω.eval x / ((x - v i) * (derivative Ω).eval (v i)) := by
    intro i
    have hΩx : Ω.eval x = -H.leadingCoeff * ∏ l : Fin (m + 2), (x - v l) := by
      rw [hΩ_nodal, eval_mul, eval_C, Lagrange.eval_nodal]
    have hΩ'i : (derivative Ω).eval (v i) =
        -H.leadingCoeff * ∏ l ∈ univ.erase i, (v i - v l) := by
      rw [hΩ_nodal, derivative_C_mul, eval_mul, eval_C,
        Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
    have hprod_split : ∏ l : Fin (m + 2), (x - v l) =
        (x - v i) * ∏ l ∈ univ.erase i, (x - v l) := by
      rw [← Finset.mul_prod_erase univ (fun l ↦ x - v l) (mem_univ i)]
    have hden_ne : ∏ l ∈ univ.erase i, (v i - v l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        sub_ne_zero.mpr fun h ↦ (mem_erase.mp hl).1 (hv_mono.injective h).symm
    have hxi_ne : x - v i ≠ 0 := sub_ne_zero.mpr (hv_ne_x i)
    rw [Lagrange.eval_basis, Finset.prod_div_distrib, hΩx, hprod_split, hΩ'i]
    field_simp [hH_lc.ne', hden_ne, hxi_ne]
    exact (mul_div_cancel_right₀ _ hH_lc.ne').symm
  -- Positivity of `H(x)` and `1 - x^2`
  have hHx_pos : 0 < H.eval x := by
    rw [hH_fac, eval_mul, eval_C, eval_prod]
    exact mul_pos hH_lc (Finset.prod_pos fun j _ ↦ by
      simp only [eval_sub, eval_X, eval_C]
      exact sub_pos.mpr (hγ_lt_x j))
  have hx_m1 : -1 < x := (hγ_mem ⟨d - 2 - k, by omega⟩).1.trans hx_lo'
  have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith
  -- Logarithmic derivative of `H`: `H'(x) = ∑ j, H(x) / (x - γ j)`
  have hH_logderiv : ∀ t : ℝ, (∀ j : Fin m, t ≠ γ j) →
      (derivative H).eval t = ∑ j : Fin m, H.eval t / (t - γ j) := by
    intro t ht
    have hnodal_H : H = C H.leadingCoeff * Lagrange.nodal univ γ := by
      simpa [Lagrange.nodal] using hH_fac
    rw [hnodal_H, derivative_C_mul, Lagrange.derivative_nodal, eval_mul, eval_C,
      eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Lagrange.eval_nodal, eval_mul, eval_C, Lagrange.eval_nodal]
    have hsplit : ∏ l : Fin m, (t - γ l) = (t - γ j) * ∏ l ∈ univ.erase j, (t - γ l) :=
      (Finset.mul_prod_erase univ (fun l ↦ t - γ l) (mem_univ j)).symm
    rw [hsplit]
    have hne : t - γ j ≠ 0 := sub_ne_zero.mpr (ht j)
    field_simp [hne]
  -- Bound `|q(x)| ≤ S(x) := ((2k + 1) H(x) + (1 - x^2) H'(x)) / (d^2 - k^2)`
  let S : ℝ[X] := C (((d : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹) *
    (C (2 * (k : ℝ) + 1) * H + (1 - X ^ 2) * derivative H)
  have hq_le_S : |q.eval x| ≤ S.eval x := by
    rw [hlag]
    calc |∑ i : Fin (m + 2), (Lagrange.basis univ v i).eval x * q.eval (v i)|
        ≤ ∑ i : Fin (m + 2), |(Lagrange.basis univ v i).eval x * q.eval (v i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (m + 2),
            |Ω.eval x / (x - v i)| * (|q.eval (v i)| / |(derivative Ω).eval (v i)|) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hbasis_eq i, abs_mul, abs_div, abs_div, abs_mul]
          ring
      _ ≤ S.eval x := by
          let i0 : Fin (m + 2) := ⟨0, by omega⟩
          let i1 : Fin (m + 2) := ⟨m + 1, by omega⟩
          have hi01 : i1 ∈ (univ : Finset (Fin (m + 2))).erase i0 :=
            mem_erase.mpr ⟨by simp [Fin.ext_iff, i0, i1], mem_univ _⟩
          rw [← Finset.add_sum_erase univ _ (mem_univ i0),
            ← Finset.add_sum_erase _ _ hi01]
          have hv0 : v i0 = -1 := by simp [v, i0]
          have hv1 : v i1 = 1 := by simp [v, i1]
          have hterm0 : |Ω.eval x / (x - v i0)| * (|q.eval (v i0)| / |(derivative Ω).eval (v i0)|) ≤
              (1 - x) * H.eval x * ((2 * (k : ℝ) + 1) / (2 * ((d : ℝ) ^ 2 - (k : ℝ) ^ 2))) := by
            rw [hv0, hΩ'_at_m1]
            have hfac0 : Ω.eval x / (x - -1) = (1 - x) * H.eval x := by
              simp only [Ω, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
              have hne : x - -1 ≠ 0 := by linarith
              field_simp [hne]; ring
            rw [hfac0, abs_of_pos (mul_pos (by linarith) hHx_pos)]
            refine mul_le_mul_of_nonneg_left ?_ (mul_pos (by linarith) hHx_pos).le
            have hrat : |q.eval (-1)| / (2 * H.eval 1) ≤
                (derivative^[k] (Chebyshev.T ℝ d)).eval 1 / (2 * H.eval 1) :=
              div_le_div_of_nonneg_right hAtm1 (by linarith)
            refine hrat.trans_eq ?_
            field_simp [hH1_pos.ne', hdk_pos.ne']
            linarith [hH1_rec]
          have hterm1 : |Ω.eval x / (x - v i1)| * (|q.eval (v i1)| / |(derivative Ω).eval (v i1)|) ≤
              (1 + x) * H.eval x * ((2 * (k : ℝ) + 1) / (2 * ((d : ℝ) ^ 2 - (k : ℝ) ^ 2))) := by
            rw [hv1, hΩ'_at_1]
            have hfac1 : Ω.eval x / (x - 1) = -((1 + x) * H.eval x) := by
              simp only [Ω, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
              have hne : x - 1 ≠ 0 := by linarith
              field_simp [hne]; ring
            rw [hfac1, abs_neg, abs_of_pos (mul_pos (by linarith) hHx_pos)]
            refine mul_le_mul_of_nonneg_left ?_ (mul_pos (by linarith) hHx_pos).le
            have hrat : |q.eval 1| / (2 * H.eval 1) ≤
                (derivative^[k] (Chebyshev.T ℝ d)).eval 1 / (2 * H.eval 1) :=
              div_le_div_of_nonneg_right hAt1 (by linarith)
            refine hrat.trans_eq ?_
            field_simp [hH1_pos.ne', hdk_pos.ne']
            linarith [hH1_rec]
          have hmid : ∑ i ∈ (univ.erase i0).erase i1,
              |Ω.eval x / (x - v i)| * (|q.eval (v i)| / |(derivative Ω).eval (v i)|) ≤
              ((d : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ * ((1 - x ^ 2) * (derivative H).eval x) := by
            have hsum_γ : ∑ i ∈ (univ.erase i0).erase i1,
                |Ω.eval x / (x - v i)| * (|q.eval (v i)| / |(derivative Ω).eval (v i)|) =
                ∑ j : Fin m, |Ω.eval x / (x - γ j)| *
                  (|q.eval (γ j)| / |(derivative Ω).eval (γ j)|) := by
              refine Finset.sum_bij
                (fun i hi ↦ (⟨i.val - 1, by
                  have hi1' : i.val ≠ m + 1 := fun h1 ↦ (mem_erase.mp hi).1 (Fin.ext h1)
                  have hi0' : i.val ≠ 0 :=
                    fun h0 ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h0)
                  omega⟩ : Fin m))
                (fun _ _ ↦ mem_univ _) (fun a ha b hb h ↦ ?_)
                (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩, ?_, ?_⟩) (fun i hi ↦ ?_)
              · have ha0 : a.val ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_erase.mp ha).2).1 (Fin.ext h0)
                have hb0 : b.val ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_erase.mp hb).2).1 (Fin.ext h0)
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
              · refine mem_erase.mpr ⟨by simp [Fin.ext_iff, i1]; omega,
                  mem_erase.mpr ⟨by simp [Fin.ext_iff, i0], mem_univ _⟩⟩
              · ext; simp
              · have hi1' : i.val ≠ m + 1 := fun h1 ↦ (mem_erase.mp hi).1 (Fin.ext h1)
                have hi0' : i.val ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h0)
                simp only [v, hi0', hi1', ↓reduceDIte]
            rw [hsum_γ, hH_logderiv x (fun j ↦ (hγ_lt_x j).ne'), Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hpos_j : 0 < Ω.eval x / (x - γ j) := by
              simp only [Ω, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
              exact div_pos (mul_pos h1x2_pos hHx_pos) (sub_pos.mpr (hγ_lt_x j))
            rw [abs_of_pos hpos_j, hΩ'_at_γ j]
            have hrat_j : |q.eval (γ j)| / (((d : ℝ) ^ 2 - (k : ℝ) ^ 2) *
                |(derivative^[k] (Chebyshev.T ℝ d)).eval (γ j)|) ≤
                ((d : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ := by
              by_cases hTz : (derivative^[k] (Chebyshev.T ℝ d)).eval (γ j) = 0
              · have hqz : q.eval (γ j) = 0 :=
                  abs_nonpos_iff.mp (by simpa [hTz] using hAtγ _ (hγ_root j))
                simp [hTz, hqz, hdk_pos.le]
              · have hTpos : 0 < |(derivative^[k] (Chebyshev.T ℝ d)).eval (γ j)| := abs_pos.mpr hTz
                rw [div_le_iff₀ (mul_pos hdk_pos hTpos)]
                calc |q.eval (γ j)| ≤ |(derivative^[k] (Chebyshev.T ℝ d)).eval (γ j)| :=
                      hAtγ _ (hγ_root j)
                  _ = ((d : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ *
                      (((d : ℝ) ^ 2 - (k : ℝ) ^ 2) *
                        |(derivative^[k] (Chebyshev.T ℝ d)).eval (γ j)|) := by
                    field_simp [hdk_pos.ne']
            have hmul := mul_le_mul_of_nonneg_left hrat_j hpos_j.le
            refine hmul.trans_eq ?_
            simp only [Ω, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
            ring
          have hsum01 :
              (1 - x) * H.eval x * ((2 * (k : ℝ) + 1) / (2 * ((d : ℝ) ^ 2 - (k : ℝ) ^ 2))) +
              (1 + x) * H.eval x * ((2 * (k : ℝ) + 1) / (2 * ((d : ℝ) ^ 2 - (k : ℝ) ^ 2))) =
              ((d : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ * ((2 * (k : ℝ) + 1) * H.eval x) := by
            field_simp [hdk_pos.ne']; ring
          have hS_eval : S.eval x =
              ((d : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ * ((2 * (k : ℝ) + 1) * H.eval x +
                (1 - x ^ 2) * (derivative H).eval x) := by
            simp [S]
          rw [hS_eval]
          linarith
  -- Show `S` is monotone on `[γ_{max}, 1]` so `S(x) ≤ S(1) = T_d^{(k)}(1)`
  have hS_mono : MonotoneOn S.eval (Set.Icc (γ ⟨d - 2 - k, by omega⟩) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) S.continuous.continuousOn
      S.differentiable.differentiableOn
    intro t ht
    rw [interior_Icc] at ht
    rw [Polynomial.deriv]
    have hγ_lt_t : ∀ j : Fin m, γ j < t := fun j ↦
      (hγ_mono.monotone (Fin.le_def.mpr (by omega : j.val ≤ d - 2 - k))).trans_lt ht.1
    have hHt_pos : 0 < H.eval t := by
      rw [hH_fac, eval_mul, eval_C, eval_prod]
      exact mul_pos hH_lc (Finset.prod_pos fun j _ ↦ by
        simp only [eval_sub, eval_X, eval_C]
        exact sub_pos.mpr (hγ_lt_t j))
    have hS'_eval : (derivative S).eval t = ((d : ℝ) ^ 2 - (k : ℝ) ^ 2)⁻¹ *
        ((2 * (k : ℝ) + 1) * (1 + t) * (derivative H).eval t -
          ((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) * H.eval t) := by
      have hode := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) d (k + 1) t
      have hH'' : (derivative (derivative H)).eval t =
          (derivative^[k + 3] (Chebyshev.T ℝ d)).eval t := by
        simp only [H, ← Function.iterate_succ_apply']
      have hH' : (derivative H).eval t = (derivative^[k + 2] (Chebyshev.T ℝ d)).eval t := by
        simp only [H, ← Function.iterate_succ_apply']
      have hode' : (1 - t ^ 2) * (derivative^[k + 3] (Chebyshev.T ℝ d)).eval t =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * t * (derivative H).eval t -
            ((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) * H.eval t := by
        rw [hH']
        simpa only [H, Int.cast_natCast] using hode
      simp only [S, derivative_add, derivative_mul, derivative_C, derivative_sub,
        derivative_one, derivative_X_pow, eval_mul, eval_C, eval_add, eval_sub, eval_one,
        eval_pow, eval_X, zero_sub, eval_neg, zero_mul, zero_add]
      rw [hH'', hode']
      push_cast
      ring
    rw [hS'_eval]
    refine mul_nonneg (inv_nonneg.mpr hdk_pos.le) ?_
    have hlog_ge :
        2 * (derivative H).eval 1 / H.eval 1 ≤ (1 + t) * (derivative H).eval t / H.eval t := by
      have h1_ne : ∀ j : Fin m, (1 : ℝ) ≠ γ j := fun j ↦ (hγ_mem j).2.ne'
      rw [hH_logderiv 1 h1_ne, hH_logderiv t (fun j ↦ (hγ_lt_t j).ne'),
        Finset.mul_sum, Finset.mul_sum, div_eq_mul_inv, div_eq_mul_inv,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      have hγ1 : -1 < γ j := (hγ_mem j).1
      have hγt : 0 < t - γ j := sub_pos.mpr (hγ_lt_t j)
      have hγ1' : 0 < 1 - γ j := sub_pos.mpr (hγ_mem j).2
      have hlhs : 2 * (H.eval 1 / (1 - γ j)) / H.eval 1 = 1 + (1 + γ j) / (1 - γ j) := by
        field_simp [hH1_pos.ne', hγ1'.ne']
        ring
      have hrhs : (1 + t) * (H.eval t / (t - γ j)) / H.eval t = 1 + (1 + γ j) / (t - γ j) := by
        field_simp [hHt_pos.ne', hγt.ne']
        ring
      rw [hlhs, hrhs]
      gcongr
      · linarith
      · exact ht.2.le
    have hrec1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (derivative H).eval 1 =
        ((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) * H.eval 1 := by
      have h := Chebyshev.iterate_derivative_T_eval_one_recurrence (R := ℝ) d (k + 1)
      have hH'1 : (derivative H).eval 1 = (derivative^[k + 2] (Chebyshev.T ℝ d)).eval 1 := by
        simp only [H, ← Function.iterate_succ_apply']
      rw [hH'1]
      simpa only [H, Int.cast_natCast] using h
    have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    have hdk1_pos : (0 : ℝ) ≤ (d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : k + 1 ≤ d)
      nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hmul := mul_le_mul_of_nonneg_right hlog_ge hHt_pos.le
    rw [div_mul_cancel₀ _ hHt_pos.ne'] at hmul
    have hH'1_div : (derivative H).eval 1 / H.eval 1 =
        ((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) / (2 * (k : ℝ) + 3) := by
      rw [div_eq_div_iff hH1_pos.ne' h2k3_pos.ne']
      push_cast at hrec1 ⊢
      linarith only [hrec1]
    have h2H'1 : 2 * (derivative H).eval 1 / H.eval 1 * H.eval t =
        2 * (((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) / (2 * (k : ℝ) + 3)) * H.eval t := by
      rw [mul_div_assoc, hH'1_div]
    rw [h2H'1] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul h2k1_pos.le
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hcoef : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * (2 / (2 * (k : ℝ) + 3)) := by
      rw [mul_div_assoc', one_le_div h2k3_pos]
      linarith only [hk1R]
    have hfinal : ((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) * H.eval t ≤
        (2 * (k : ℝ) + 1) * (2 * (((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) / (2 * (k : ℝ) + 3)) *
          H.eval t) := by
      have : (2 * (k : ℝ) + 1) * (2 * (((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) / (2 * (k : ℝ) + 3)) *
          H.eval t) =
          ((2 * (k : ℝ) + 1) * (2 / (2 * (k : ℝ) + 3))) *
            (((d : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) * H.eval t) := by ring
      rw [this]
      nlinarith only [hcoef, mul_nonneg hdk1_pos hHt_pos.le]
    have hassoc : (2 * (k : ℝ) + 1) * ((1 + t) * (derivative H).eval t) =
        (2 * (k : ℝ) + 1) * (1 + t) * (derivative H).eval t := by ring
    linarith only [hmul2, hfinal, hassoc]
  have hS1 : S.eval 1 = (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
    simp only [S, eval_mul, eval_C, eval_add, eval_sub, eval_one, eval_pow, eval_X, one_pow,
      sub_self, zero_mul, add_zero]
    rw [hH1_rec, inv_mul_cancel_left₀ hdk_pos.ne']
  exact hq_le_S.trans ((hS_mono ⟨hx_lo, hx_hi⟩ ⟨(hγ_mem _).2.le, le_rfl⟩ hx_hi).trans_eq hS1)

end Cslib.Analysis.MarkovBrothersHigher
