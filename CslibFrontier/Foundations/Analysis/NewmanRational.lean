/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newman Rational Approximation, Cleared-Integer Sign Polynomials, and Lower Bounds

This module formalizes rational and polynomial approximation bounds for `|x|` and `sgn(x)` on real
intervals, complementing the dyadic construction in
`CslibFrontier/Foundations/Algebra/Polynomial/DyadicSignProduct.lean`:

1. **Real and cleared-`ℤ[X]` Newman rational approximation of `|x|`
   (`newmanNodePoly`, `newmanAbsNum`, `newmanAbsDen`, `newmanAbsRat`, `newmanAbs_props`,
   `abs_sub_newmanAbsRat_le`, `newmanIntNodePoly`, `newmanIntAbsNum`, `newmanIntAbsDen`,
   `abs_sub_newmanIntAbsRat_le`):**
   Uniform `3 * exp (-√n)` error on `[-1, 1]` for all `n ≥ 4`, both with real nodes `exp (-k / √n)`
   and with cleared integer polynomials (`r = Nat.sqrt n + 1`) carrying explicit coefficient bounds.
2. **Cleared-`ℤ[X]` Newman–BRS rational approximation of `sgn(x)`
   (`newmanIntSignNodePoly`, `newmanIntSignNum`, `newmanIntSignDen`,
   `abs_sign_sub_intSignRat_le`):**
   Uniform `(7 / 2) * exp (-d / (2 * m))` error on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]` with global
   denominator positivity, coefficient bounds, and range envelopes on `[-1, 1]`.
3. **Matching Newman and Zolotarev–Gonchar rational lower bounds
   (`exp_neg_seven_sqrt_le_sup_abs_sub_rat`, `exp_neg_eleven_le_sup_sign_sub_rat`):**
   Discrete geometric root-exclusion over `ℂ` (via left-half-plane Hurwitz root factorization)
   proves Newman's `[Newman1964]` `(1 / 2) * exp (-7 * √n)` bound for `|x|` (sharpening `9` to `7`)
   and `exp (-11 * d / m)` for `sgn(x)` allowing poles in `(-2 ^ (-m), 2 ^ (-m))` and outside
   `[-1, 1]` while requiring `q.eval x ≠ 0` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`.
4. **Bernstein–de la Vallée Poussin polynomial lower bound on `|x|`
   (`inv_linear_le_sup_abs_sub_poly`):**
   Discrete Fejér–de la Vallée Poussin quadrature proves `1 / (2 * π * (2 * n + 3))` for every
   degree-`≤ n` polynomial on `[-1, 1]`.

## References

* [D. J. Newman, *Rational approximation to `|x|`*][Newman1964] (locator not verified against
  primary text)
* [R. Beigel, N. Reingold, D. Spielman, *`PP` is closed under
  intersection*][BeigelReingoldSpielman1995] (locator not verified against primary text)
* S. Bernstein, *Sur la meilleure approximation de `|x|` par des polynômes de degrés donnés*,
  *Acta Math.* 37 (1913), 1–57 (locator not verified against primary text)
* Ch. de la Vallée Poussin, *Leçons sur l'approximation des fonctions d'une variable réelle*, 1919
  (locator not verified against primary text)
* A. A. Gonchar, *Zolotarev problems connected with rational functions*, *Mat. Sb.* 78 (1969)
  (locator not verified against primary text)
-/

public section

namespace Cslib.Analysis.Newman

open Finset Polynomial

/-! ### 1. Shared polynomial, parity, coefficient, and geometric contraction helpers -/

private theorem sum_Ico_one (n : ℕ) : ∑ k ∈ Ico 1 n, k = n * (n - 1) / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : range (m + 1) = insert 0 (Ico 1 (m + 1)) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    have h := Finset.sum_range_id (m + 1)
    rw [h1, Finset.sum_insert (by simp), zero_add] at h
    exact h

private theorem eval_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (x : R) :
    (p.comp (-X)).eval x = p.eval (-x) := by
  simp [Polynomial.eval_comp]

private theorem coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (j : ℕ) :
    (p.comp (-X)).coeff j = (-1 : R) ^ j * p.coeff j := by
  rw [← neg_one_mul, ← C_1, ← C_neg, comp_C_mul_X_coeff, mul_comm]

private theorem natDegree_comp_neg_X_le {R : Type*} [CommRing R] (p : R[X]) :
    (p.comp (-X)).natDegree ≤ p.natDegree := by
  calc (p.comp (-X)).natDegree ≤ p.natDegree * (-X : R[X]).natDegree := Polynomial.natDegree_comp_le
    _ ≤ p.natDegree * 1 :=
        Nat.mul_le_mul_left _ (by rw [Polynomial.natDegree_neg]; exact Polynomial.natDegree_X_le)
    _ = p.natDegree := mul_one _

private theorem natDegree_linear_prod_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a b : ι → R) :
    (∏ k ∈ s, (C (a k) * X + C (b k))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    have hlin : (C (a k) * X + C (b k)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_mul_le).trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private theorem coeff_nonneg_linear_prod {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {ι : Type*} (s : Finset ι) (a b : ι → R)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) :
    ∀ j : ℕ, 0 ≤ (∏ k ∈ s, (C (a k) * X + C (b k))).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert k s hk ih =>
    intro j
    rw [Finset.prod_insert hk]
    have ha_k : 0 ≤ a k := ha k (mem_insert_self k s)
    have hb_k : 0 ≤ b k := hb k (mem_insert_self k s)
    have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    set q := ∏ i ∈ s, (C (a i) * X + C (b i))
    have hmul : (C (a k) * X + C (b k)) * q = C (a k) * (X * q) + C (b k) * q := by ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have h1 : 0 ≤ (X * q).coeff j := by
      cases j with
      | zero => simp
      | succ m => rw [Polynomial.coeff_X_mul]; exact ih' m
    exact add_nonneg (mul_nonneg ha_k h1) (mul_nonneg hb_k (ih' j))

private theorem eval_add_comp_neg_X_ge {p : ℝ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (x : ℝ) :
    2 * p.coeff 0 ≤ (p + p.comp (-X)).eval x := by
  rw [Polynomial.eval_add, eval_comp_neg_X, Polynomial.eval_eq_sum_range,
    Polynomial.eval_eq_sum_range, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ range (p.natDegree + 1),
      0 ≤ p.coeff j * x ^ j + p.coeff j * (-x) ^ j := by
    intro j _
    rw [← mul_add]
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.neg_pow]
      exact mul_nonneg (hp j) (by linarith [hj.pow_nonneg x])
    · rw [hj.neg_pow, add_neg_cancel, mul_zero]
  have h0 : 0 ∈ range (p.natDegree + 1) := mem_range.mpr (Nat.succ_pos _)
  have hge := Finset.single_le_sum hterm h0
  simpa [two_mul] using hge

private theorem eval_X_mul_sub_comp_neg_X_nonneg {p : ℝ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (x : ℝ) :
    0 ≤ (X * (p - p.comp (-X))).eval x := by
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, eval_comp_neg_X,
    Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have hfactor : x * (p.coeff j * x ^ j - p.coeff j * (-x) ^ j) =
      p.coeff j * (x * (x ^ j - (-x) ^ j)) := by ring
  rw [hfactor]
  rcases Nat.even_or_odd j with hj | hj
  · rw [hj.neg_pow, sub_self, mul_zero, mul_zero]
  · rw [hj.neg_pow, sub_neg_eq_add]
    have hpow : x * (x ^ j + x ^ j) = 2 * x ^ (j + 1) := by rw [pow_succ']; ring
    rw [hpow]
    have hev : Even (j + 1) := hj.add_one
    exact mul_nonneg (hp j) (mul_nonneg (by norm_num) (hev.pow_nonneg x))

private theorem coeff_natAbs_le_eval_one {p : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    (p.coeff j).natAbs ≤ (p.eval 1).natAbs := by
  by_cases hj : j < p.natDegree + 1
  · have hev : p.eval 1 = ∑ i ∈ range (p.natDegree + 1), p.coeff i := by
      rw [Polynomial.eval_eq_sum_range]
      simp
    have hle : p.coeff j ≤ p.eval 1 := by
      rw [hev]
      exact Finset.single_le_sum (fun i _ => hp i) (mem_range.mpr hj)
    have h0 : 0 ≤ p.coeff j := hp j
    have h1 : 0 ≤ p.eval 1 := h0.trans hle
    omega
  · have h0 : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]

private theorem coeff_natAbs_add_sub_comp_neg_X {p : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    ((p + p.comp (-X)).coeff j).natAbs ≤ 2 * (p.eval 1).natAbs ∧
    ((p - p.comp (-X)).coeff j).natAbs ≤ 2 * (p.eval 1).natAbs ∧
    ((X * (p - p.comp (-X))).coeff j).natAbs ≤ 2 * (p.eval 1).natAbs := by
  have h1 : ∀ k, ((p + p.comp (-X)).coeff k).natAbs ≤ 2 * (p.eval 1).natAbs := fun k => by
    rw [Polynomial.coeff_add, coeff_comp_neg_X]
    have hk := coeff_natAbs_le_eval_one hp k
    have hneg : ((-1 : ℤ) ^ k * p.coeff k).natAbs = (p.coeff k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; simp
    exact (Int.natAbs_add_le _ _).trans (by omega)
  have h2 : ∀ k, ((p - p.comp (-X)).coeff k).natAbs ≤ 2 * (p.eval 1).natAbs := fun k => by
    rw [Polynomial.coeff_sub, coeff_comp_neg_X]
    have hk := coeff_natAbs_le_eval_one hp k
    have hneg : ((-1 : ℤ) ^ k * p.coeff k).natAbs = (p.coeff k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; simp
    have hsub : (p.coeff k - (-1 : ℤ) ^ k * p.coeff k).natAbs ≤
        (p.coeff k).natAbs + ((-1 : ℤ) ^ k * p.coeff k).natAbs := by
      rw [sub_eq_add_neg]
      exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])
    omega
  refine ⟨h1 j, h2 j, ?_⟩
  cases j with
  | zero => simp
  | succ k => rw [Polynomial.coeff_X_mul]; exact h2 k

/-- Elementary inequality `(1 - t) / (1 + t) ≤ exp (-2 * t)` for `t ∈ [0, 1]`. -/
private theorem one_sub_div_one_add_le_exp_neg_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) / (1 + t) ≤ Real.exp (-2 * t) := by
  have hden : 0 < 1 + t := by linarith
  rw [div_le_iff₀ hden]
  have hkey : (1 - t) * Real.exp (2 * t) ≤ 1 + t := by
    let f : ℝ → ℝ := fun u => (1 + u) - (1 - u) * Real.exp (2 * u)
    have hderiv : ∀ u : ℝ, HasDerivAt f (1 - (1 - 2 * u) * Real.exp (2 * u)) u := fun u => by
      have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id u).const_add 1
      have h2 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := (hasDerivAt_id u).const_sub 1
      have hmul : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun v : ℝ => Real.exp (2 * v)) (Real.exp (2 * u) * 2) u := hmul.exp
      have hprod := h2.mul h3
      convert h1.sub hprod using 1
      ring
    have hmono : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u).deriv]
      by_cases hu2 : 1 - 2 * u ≤ 0
      · have hmul : (1 - 2 * u) * Real.exp (2 * u) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hu2 (Real.exp_pos _).le
        linarith
      · push Not at hu2
        have hexp := Real.add_one_le_exp (-2 * u)
        have hmul : (1 - 2 * u) * Real.exp (2 * u) ≤ Real.exp (-2 * u) * Real.exp (2 * u) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        rw [← Real.exp_add, show -2 * u + 2 * u = 0 by ring, Real.exp_zero] at hmul
        linarith
    have hf0 : f 0 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    simp only [f, add_zero, sub_zero, mul_zero, Real.exp_zero, mul_one, sub_self] at hf0
    linarith
  have hmul : (1 - t) * Real.exp (2 * t) * Real.exp (-2 * t) ≤
      (1 + t) * Real.exp (-2 * t) := mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
  rw [mul_assoc, ← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith

/-- Geometric interval partition: every `x ∈ (q ^ (N - 1), 1]` lies in `(q ^ s, q ^ (s - 1)]`
for some `s ∈ Ico 1 N`. -/
private theorem exists_Ico_pow_bracket {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ {N : ℕ}, 2 ≤ N → q ^ (N - 1) < x → x ≤ 1 →
      ∃ s ∈ Ico 1 N, q ^ s < x ∧ x ≤ q ^ (s - 1)
  | 0, hN, _, _ => by omega
  | 1, hN, _, _ => by omega
  | 2, _, hx0, hx1 => ⟨1, by simp, by simpa using hx0, by simpa using hx1⟩
  | m + 3, _, hx0, hx1 => by
    by_cases hgt : q ^ (m + 1) < x
    · obtain ⟨s, hs, hs1, hs2⟩ :=
        exists_Ico_pow_bracket hq0 hq1 (N := m + 2) (by omega) hgt hx1
      exact ⟨s, mem_Ico.mpr ⟨(mem_Ico.mp hs).left, by have := (mem_Ico.mp hs).right; omega⟩,
        hs1, hs2⟩
    · exact ⟨m + 2, mem_Ico.mpr ⟨by omega, by omega⟩, by simpa using hx0, le_of_not_gt hgt⟩

private theorem abs_prod_sub_comm {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∏ k ∈ s, (f k - g k)| = |∏ k ∈ s, (g k - f k)| := by
  have hneg : ∏ k ∈ s, (f k - g k) = (-1 : ℝ) ^ s.card * ∏ k ∈ s, (g k - f k) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => by ring
  rw [hneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem one_sub_pred_div {r : ℕ} (hr : 1 ≤ r) :
    1 - ((r - 1 : ℕ) : ℝ) / (r : ℝ) = 1 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [Nat.cast_sub hr, Nat.cast_one]
  field_simp [hr_pos.ne']
  ring

private theorem two_mul_rat_geom_eq {r N : ℕ} (hr : 2 ≤ r) :
    let q : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
    2 * q * (1 - q ^ N) / (1 - q) = 2 * ((r - 1 : ℕ) : ℝ) * (1 - q ^ N) := by
  intro q
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq_div : q / (1 - q) = ((r - 1 : ℕ) : ℝ) := by
    dsimp only [q]
    rw [one_sub_pred_div (by omega)]
    field_simp [hr_pos.ne']
  rw [show 2 * q * (1 - q ^ N) / (1 - q) = 2 * (q / (1 - q)) * (1 - q ^ N) by ring, hq_div]

private theorem newman_Ico_sum_geom_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s < N) :
    q * (1 - q ^ (N - 1)) / (1 - q) ≤
      (∑ k ∈ Ico 1 s, q ^ (s - k)) + ∑ k ∈ Ico s N, q ^ (k - s + 1) := by
  have hsum1 : ∑ k ∈ Ico 1 s, q ^ (s - k) = ∑ j ∈ Ico 1 s, q ^ j := by
    refine Finset.sum_bij (fun k _ => s - k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have h1 := (mem_Ico.mp hk).left
      have h2 := (mem_Ico.mp hk).right
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (mem_Ico.mp hk₁).right
      have h2 := (mem_Ico.mp hk₂).right
      omega
    · intro j hj
      have h1 := (mem_Ico.mp hj).left
      have h2 := (mem_Ico.mp hj).right
      exact ⟨s - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum_ge : ∑ j ∈ Ico 1 N, q ^ j ≤
      (∑ k ∈ Ico 1 s, q ^ (s - k)) + ∑ k ∈ Ico s N, q ^ (k - s + 1) := by
    rw [← Finset.Ico_union_Ico_eq_Ico hs1 hsN.le,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 s N), hsum1]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
    have hsk : s ≤ k := (mem_Ico.mp hk).left
    exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hgeom : ∑ j ∈ Ico 1 N, q ^ j = q * (1 - q ^ (N - 1)) / (1 - q) := by
    have hshift : ∑ j ∈ Ico 1 N, q ^ j = q * ∑ j ∈ range (N - 1), q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have h1 := (mem_Ico.mp hj).left
        have h2 := (mem_Ico.mp hj).right
        exact mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (mem_Ico.mp hj₁).left
        have h2 := (mem_Ico.mp hj₂).left
        omega
      · intro j hj
        have hj' := mem_range.mp hj
        exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj1 : 1 ≤ j := (mem_Ico.mp hj).left
        conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ, mul_comm]
    rw [hshift, geom_sum_eq hq1.ne]
    have h1q : 1 - q ≠ 0 := by linarith
    have hq1' : q - 1 ≠ 0 := by linarith
    field_simp [h1q, hq1']
    ring
  rwa [hgeom] at hsum_ge

/-- Core geometric product contraction bound for `∏ k ∈ Ico 1 N, |x - q^k| / (x + q^k)`. -/
private theorem newman_Ico_ratio_le {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 2 ≤ N)
    (hx0 : q ^ (N - 1) < x) (hx1 : x ≤ 1) :
    |∏ k ∈ Ico 1 N, (x - q ^ k)| / (∏ k ∈ Ico 1 N, (x + q ^ k)) ≤
      Real.exp (-2 * q * (1 - q ^ (N - 1)) / (1 - q)) := by
  have hx_pos : 0 < x := lt_trans (pow_pos hq0 _) hx0
  obtain ⟨s, hs, hqs_lt, hx_le⟩ := exists_Ico_pow_bracket hq0 hq1 hN hx0 hx1
  have hs1 : 1 ≤ s := (mem_Ico.mp hs).left
  have hsN : s < N := (mem_Ico.mp hs).right
  rw [Finset.abs_prod, ← Finset.prod_div_distrib, ← Finset.Ico_union_Ico_eq_Ico hs1 hsN.le,
    Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 1 s N)]
  have hleft : ∏ k ∈ Ico 1 s, (|x - q ^ k| / (x + q ^ k)) ≤
      ∏ k ∈ Ico 1 s, Real.exp (-2 * q ^ (s - k)) := by
    refine Finset.prod_le_prod₀
      (fun k _ => div_nonneg (abs_nonneg _) (by positivity)) fun k hk => ?_
    have hks : k < s := (mem_Ico.mp hk).right
    have hxq : x ≤ q ^ k := hx_le.trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega))
    have ht0 : 0 ≤ x / q ^ k := div_nonneg hx_pos.le (pow_pos hq0 k).le
    have ht1 : x / q ^ k ≤ 1 := (div_le_one (pow_pos hq0 k)).mpr hxq
    have hrewrite : |x - q ^ k| / (x + q ^ k) = (1 - x / q ^ k) / (1 + x / q ^ k) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxq), neg_sub]
      field_simp [(pow_pos hq0 k).ne']
      ring
    rw [hrewrite]
    refine (one_sub_div_one_add_le_exp_neg_two ht0 ht1).trans (Real.exp_le_exp.mpr ?_)
    have hlower : q ^ (s - k) ≤ x / q ^ k := by
      rw [le_div_iff₀ (pow_pos hq0 k), ← pow_add, Nat.sub_add_cancel hks.le]
      exact hqs_lt.le
    linarith
  have hright : ∏ k ∈ Ico s N, (|x - q ^ k| / (x + q ^ k)) ≤
      ∏ k ∈ Ico s N, Real.exp (-2 * q ^ (k - s + 1)) := by
    refine Finset.prod_le_prod₀
      (fun k _ => div_nonneg (abs_nonneg _) (by positivity)) fun k hk => ?_
    have hsk : s ≤ k := (mem_Ico.mp hk).left
    have hq_lt : q ^ k < x := (pow_le_pow_of_le_one hq0.le hq1.le hsk).trans_lt hqs_lt
    have ht0 : 0 ≤ q ^ k / x := div_nonneg (pow_pos hq0 k).le hx_pos.le
    have ht1 : q ^ k / x ≤ 1 := (div_le_one hx_pos).mpr hq_lt.le
    have hrewrite : |x - q ^ k| / (x + q ^ k) = (1 - q ^ k / x) / (1 + q ^ k / x) := by
      rw [abs_of_pos (sub_pos.mpr hq_lt)]
      field_simp [hx_pos.ne']
    rw [hrewrite]
    refine (one_sub_div_one_add_le_exp_neg_two ht0 ht1).trans (Real.exp_le_exp.mpr ?_)
    have hlower : q ^ (k - s + 1) ≤ q ^ k / x := by
      rw [le_div_iff₀ hx_pos]
      calc q ^ (k - s + 1) * x ≤ q ^ (k - s + 1) * q ^ (s - 1) :=
            mul_le_mul_of_nonneg_left hx_le (pow_pos hq0 _).le
        _ = q ^ k := by
            rw [← pow_add]
            congr 1
            omega
    linarith
  have hprod_le : (∏ k ∈ Ico 1 s, (|x - q ^ k| / (x + q ^ k))) *
      (∏ k ∈ Ico s N, (|x - q ^ k| / (x + q ^ k))) ≤
      Real.exp (-2 * ((∑ k ∈ Ico 1 s, q ^ (s - k)) + ∑ k ∈ Ico s N, q ^ (k - s + 1))) := by
    have hmul := mul_le_mul hleft hright
      (Finset.prod_nonneg fun k _ => div_nonneg (abs_nonneg _) (by positivity))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    refine hmul.trans_eq ?_
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum,
      ← mul_add]
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have hsum_ge := newman_Ico_sum_geom_ge hq0 hq1 hs1 hsN
  have hre : -2 * q * (1 - q ^ (N - 1)) / (1 - q) = -2 * (q * (1 - q ^ (N - 1)) / (1 - q)) := by
    ring
  rw [hre]
  linarith

/-! ### 2. Real and cleared-integer Newman rational approximation of `|x|` -/

/-- Newman node polynomial `∏ k ∈ Ico 1 n, (X + C (ξ ^ k))`. -/
@[expose] noncomputable def newmanNodePoly (n : ℕ) (ξ : ℝ) : ℝ[X] :=
  ∏ k ∈ Ico 1 n, (X + C (ξ ^ k))

/-- Even degree-`≤ n` numerator `X * (p(X) - p(-X))` for `|x|`. -/
@[expose] noncomputable def newmanAbsNum (n : ℕ) (ξ : ℝ) : ℝ[X] :=
  X * (newmanNodePoly n ξ - (newmanNodePoly n ξ).comp (-X))

/-- Even degree-`≤ n` denominator `p(X) + p(-X)`, strictly positive on `ℝ` for `0 < ξ`. -/
@[expose] noncomputable def newmanAbsDen (n : ℕ) (ξ : ℝ) : ℝ[X] :=
  newmanNodePoly n ξ + (newmanNodePoly n ξ).comp (-X)

/-- Newman's rational approximant to `|x|` at `ξ = exp (-1 / √n)`. -/
@[expose] noncomputable def newmanAbsRat (n : ℕ) (x : ℝ) : ℝ :=
  let ξ := Real.exp (-1 / Real.sqrt n)
  (newmanAbsNum n ξ).eval x / (newmanAbsDen n ξ).eval x

/-- Degree bounds, global floor `2 * ξ ^ (n * (n - 1) / 2)`, nonnegativity, and parity. -/
theorem newmanAbs_props (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    (newmanAbsNum n ξ).natDegree ≤ n ∧ (newmanAbsDen n ξ).natDegree ≤ n ∧
    (∀ x : ℝ, 2 * ξ ^ (n * (n - 1) / 2) ≤ (newmanAbsDen n ξ).eval x) ∧
    (∀ x : ℝ, 0 < (newmanAbsDen n ξ).eval x) ∧
    (∀ x : ℝ, 0 ≤ (newmanAbsNum n ξ).eval x) ∧
    (∀ x : ℝ, (newmanAbsNum n ξ).eval (-x) = (newmanAbsNum n ξ).eval x) ∧
    (∀ x : ℝ, (newmanAbsDen n ξ).eval (-x) = (newmanAbsDen n ξ).eval x) := by
  have hp_eq : newmanNodePoly n ξ = ∏ k ∈ Ico 1 n, (C (1 : ℝ) * X + C (ξ ^ k)) := by
    simp [newmanNodePoly]
  have hp_deg : (newmanNodePoly n ξ).natDegree ≤ (Ico 1 n).card := by
    rw [hp_eq]; exact natDegree_linear_prod_le _ _ _
  have hcard : (Ico 1 n).card = n - 1 := by simp
  have hdeg_den : (newmanAbsDen n ξ).natDegree ≤ n := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hp_deg.trans (by omega)
    · exact (natDegree_comp_neg_X_le _).trans (hp_deg.trans (by omega))
  have hdeg_num : (newmanAbsNum n ξ).natDegree ≤ n := by
    cases n with
    | zero =>
      simp [newmanAbsNum, newmanNodePoly]
    | succ m =>
      have hsub :
          (newmanNodePoly (m + 1) ξ - (newmanNodePoly (m + 1) ξ).comp (-X)).natDegree ≤ m := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact hp_deg.trans (by simp)
        · exact (natDegree_comp_neg_X_le _).trans (hp_deg.trans (by simp))
      exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
  have hp_coeff : ∀ j, 0 ≤ (newmanNodePoly n ξ).coeff j := by
    rw [hp_eq]
    exact coeff_nonneg_linear_prod (Ico 1 n) (fun _ => 1) (fun k => ξ ^ k)
      (fun _ _ => by norm_num) (fun k _ => (pow_pos hξ k).le)
  have hp_c0 : (newmanNodePoly n ξ).coeff 0 = ξ ^ (n * (n - 1) / 2) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, newmanNodePoly, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [Finset.prod_pow_eq_pow_sum, sum_Ico_one]
  have hfloor : ∀ x : ℝ, 2 * ξ ^ (n * (n - 1) / 2) ≤ (newmanAbsDen n ξ).eval x := fun x => by
    rw [← hp_c0]; exact eval_add_comp_neg_X_ge hp_coeff x
  have hpos : ∀ x : ℝ, 0 < (newmanAbsDen n ξ).eval x := fun x =>
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hξ _)) (hfloor x)
  have hnonneg : ∀ x : ℝ, 0 ≤ (newmanAbsNum n ξ).eval x :=
    eval_X_mul_sub_comp_neg_X_nonneg hp_coeff
  have hev_num : ∀ x : ℝ, (newmanAbsNum n ξ).eval (-x) = (newmanAbsNum n ξ).eval x := fun x => by
    simp only [newmanAbsNum, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      eval_comp_neg_X, neg_neg]; ring
  have hev_den : ∀ x : ℝ, (newmanAbsDen n ξ).eval (-x) = (newmanAbsDen n ξ).eval x := fun x => by
    simp only [newmanAbsDen, Polynomial.eval_add, eval_comp_neg_X, neg_neg]; ring
  exact ⟨hdeg_num, hdeg_den, hfloor, hpos, hnonneg, hev_num, hev_den⟩

private theorem eval_newmanNodePoly_pos_neg (n : ℕ) {q x : ℝ} (hq0 : 0 < q) (hx0 : 0 ≤ x) :
    (newmanNodePoly n q).eval x = ∏ k ∈ Ico 1 n, (x + q ^ k) ∧
    (newmanNodePoly n q).eval (-x) = ∏ k ∈ Ico 1 n, (q ^ k - x) ∧
    0 < (newmanNodePoly n q).eval x := by
  have hpx : (newmanNodePoly n q).eval x = ∏ k ∈ Ico 1 n, (x + q ^ k) := by
    simp [newmanNodePoly, Polynomial.eval_prod]
  have hpneg : (newmanNodePoly n q).eval (-x) = ∏ k ∈ Ico 1 n, (q ^ k - x) := by
    simp only [newmanNodePoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_congr rfl fun _ _ => by ring
  refine ⟨hpx, hpneg, ?_⟩
  rw [hpx]
  exact Finset.prod_pos fun k _ => add_pos_of_nonneg_of_pos hx0 (pow_pos hq0 k)

private theorem newmanAbs_error_small {n : ℕ} {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 ≤ x) (hsmall : x ≤ q ^ (n - 1)) :
    |x - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x| ≤ q ^ (n - 1) := by
  set p := newmanNodePoly n q
  obtain ⟨hpx, hpneg, hpx_pos⟩ := eval_newmanNodePoly_pos_neg n hq0 hx0
  have hpneg_nonneg : 0 ≤ p.eval (-x) := by
    rw [hpneg]
    refine Finset.prod_nonneg fun k hk => ?_
    have hk_le : k ≤ n - 1 := by
      have := (mem_Ico.mp hk).right
      omega
    linarith [pow_le_pow_of_le_one hq0.le hq1.le hk_le]
  have hpneg_le : p.eval (-x) ≤ p.eval x := by
    rw [hpneg, hpx]
    refine Finset.prod_le_prod₀ (fun k hk => ?_) fun k _ => by linarith
    have hk_le : k ≤ n - 1 := by
      have := (mem_Ico.mp hk).right
      omega
    linarith [pow_le_pow_of_le_one hq0.le hq1.le hk_le]
  have hden_eq : (newmanAbsDen n q).eval x = p.eval x + p.eval (-x) := by
    simp [newmanAbsDen, p]
  have hnum_eq : (newmanAbsNum n q).eval x = x * (p.eval x - p.eval (-x)) := by
    simp [newmanAbsNum, p]
  have hden_pos : 0 < p.eval x + p.eval (-x) := by linarith
  have herr : x - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x =
      2 * x * p.eval (-x) / (p.eval x + p.eval (-x)) := by
    rw [hnum_eq, hden_eq]
    field_simp [hden_pos.ne']
    ring
  rw [herr, abs_of_nonneg (by positivity)]
  have hfrac_le : 2 * p.eval (-x) / (p.eval x + p.eval (-x)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc 2 * x * p.eval (-x) / (p.eval x + p.eval (-x))
      = x * (2 * p.eval (-x) / (p.eval x + p.eval (-x))) := by ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left hfrac_le hx0
    _ = x := mul_one x
    _ ≤ q ^ (n - 1) := hsmall

/-- Generic error bound for `|x - x * (p(x) - p(-x)) / (p(x) + p(-x))|` on `[-1, 1]`
when `p(X) = ∏ k ∈ Ico 1 n, (X + C (q ^ k))` and `q ∈ (0, 1)`. -/
private theorem newmanAbs_error_of_q {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hhead : q ^ (n - 1) ≤ 3 * Real.exp (-Real.sqrt n))
    (hgeom : Real.sqrt n ≤ 2 * q * (1 - q ^ (n - 1)) / (1 - q))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x|) - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x| ≤
      3 * Real.exp (-Real.sqrt n) := by
  wlog hx0 : 0 ≤ x generalizing x
  · have hx' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.right], by linarith [hx.left]⟩
    have hprops := newmanAbs_props n hq0
    have h := this hx' (by linarith)
    rwa [abs_neg, hprops.2.2.2.2.2.1 x, hprops.2.2.2.2.2.2 x] at h
  rw [abs_of_nonneg hx0]
  by_cases hsmall : x ≤ q ^ (n - 1)
  · exact (newmanAbs_error_small hq0 hq1 hx0 hsmall).trans hhead
  push Not at hsmall
  set p := newmanNodePoly n q
  obtain ⟨hpx, hpneg, hpx_pos⟩ := eval_newmanNodePoly_pos_neg n hq0 hx0
  change 0 < p.eval x at hpx_pos
  set ρ := |p.eval (-x)| / p.eval x
  have hρ_le_exp : ρ ≤ Real.exp (-Real.sqrt n) := by
    have hρ_eq : ρ = |∏ k ∈ Ico 1 n, (x - q ^ k)| / (∏ k ∈ Ico 1 n, (x + q ^ k)) := by
      dsimp only [ρ]
      rw [hpneg, hpx, abs_prod_sub_comm]
    rw [hρ_eq]
    refine (newman_Ico_ratio_le hq0 hq1 (by omega) hsmall hx.right).trans (Real.exp_le_exp.mpr ?_)
    have hre : -2 * q * (1 - q ^ (n - 1)) / (1 - q) = -(2 * q * (1 - q ^ (n - 1)) / (1 - q)) := by
      ring
    rw [hre]
    linarith
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hρ_le_third : ρ ≤ 1 / 3 := by
    refine hρ_le_exp.trans ((Real.exp_le_exp.mpr (by linarith : -Real.sqrt n ≤ -2)).trans ?_)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
  have h1 : |p.eval (-x)| = ρ * p.eval x := (div_eq_iff hpx_pos.ne').mp rfl
  have hden_ge : (1 - ρ) * p.eval x ≤ p.eval x + p.eval (-x) := by
    have h2 : -(ρ * p.eval x) ≤ p.eval (-x) := by
      rw [← h1]
      exact neg_abs_le _
    linarith
  have hden_pos : 0 < p.eval x + p.eval (-x) :=
    lt_of_lt_of_le (mul_pos (by linarith) hpx_pos) hden_ge
  have herr : |x - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x| =
      2 * x * |p.eval (-x)| / (p.eval x + p.eval (-x)) := by
    have heq : x - (newmanAbsNum n q).eval x / (newmanAbsDen n q).eval x =
        2 * x * p.eval (-x) / (p.eval x + p.eval (-x)) := by
      have hden_eq : (newmanAbsDen n q).eval x = p.eval x + p.eval (-x) := by
        simp [newmanAbsDen, p]
      have hnum_eq : (newmanAbsNum n q).eval x = x * (p.eval x - p.eval (-x)) := by
        simp [newmanAbsNum, p]
      rw [hnum_eq, hden_eq]
      field_simp [hden_pos.ne']
      ring
    rw [heq, abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hx0, abs_of_pos hden_pos]
  rw [herr]
  have hnum_le : 2 * x * |p.eval (-x)| ≤ 2 * (ρ * p.eval x) := by
    rw [h1]
    nlinarith [hx.right, mul_nonneg (div_nonneg (abs_nonneg (p.eval (-x))) hpx_pos.le) hpx_pos.le]
  calc 2 * x * |p.eval (-x)| / (p.eval x + p.eval (-x))
      ≤ 2 * (ρ * p.eval x) / ((1 - ρ) * p.eval x) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos (by linarith) hpx_pos) hden_ge
    _ = 2 * ρ / (1 - ρ) := by field_simp [hpx_pos.ne']
    _ ≤ 2 * ρ / (2 / 3) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 3 * ρ := by ring
    _ ≤ 3 * Real.exp (-Real.sqrt n) := by linarith

/-- Uniform `3 * exp (-√n)` rational approximation of `|x|` on `[-1, 1]` for all `4 ≤ n`. -/
theorem abs_sub_newmanAbsRat_le {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x|) - newmanAbsRat n x| ≤ 3 * Real.exp (-Real.sqrt n) := by
  dsimp only [newmanAbsRat]
  set s := Real.sqrt n
  have hs2 : (2 : ℝ) ≤ s := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hs_pos : 0 < s := by linarith
  set u := 1 / s
  have hu_pos : 0 < u := div_pos one_pos hs_pos
  have hu_half : u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2
  set q := Real.exp (-1 / s)
  have hq_eq : q = Real.exp (-u) := by
    dsimp only [q, u]
    congr 1
    ring
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq_eq]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hqn1 : q ^ (n - 1) = Real.exp (u - s) := by
    rw [hq_eq, ← Real.exp_natCast_mul]
    congr 1
    have hn_eq : ((n - 1 : ℕ) : ℝ) = s ^ 2 - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hn_eq]
    dsimp only [u]
    field_simp [hs_pos.ne']
    ring
  have hhead : q ^ (n - 1) ≤ 3 * Real.exp (-s) := by
    rw [hqn1, sub_eq_add_neg, Real.exp_add]
    have heu : Real.exp u ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith : u ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
    exact mul_le_mul_of_nonneg_right heu (Real.exp_pos _).le
  have hgeom : s ≤ 2 * q * (1 - q ^ (n - 1)) / (1 - q) := by
    have hq_lb : (1 - u / 2) / (1 + u / 2) ≤ q := by
      rw [hq_eq]
      have h := one_sub_div_one_add_le_exp_neg_two (t := u / 2) (by linarith) (by linarith)
      simpa [show -2 * (u / 2) = -u by ring] using h
    have hq_ratio : s - 1 / 2 ≤ q / (1 - q) := by
      have hden : 0 < 1 + u / 2 := by linarith
      have h1 : 1 - q ≤ u / (1 + u / 2) := by
        have h2 : 1 - (1 - u / 2) / (1 + u / 2) = u / (1 + u / 2) := by
          field_simp [hden.ne']
          ring
        linarith
      have hmul : (s - 1 / 2) * (1 - q) ≤ q := by
        calc (s - 1 / 2) * (1 - q)
            ≤ (s - 1 / 2) * (u / (1 + u / 2)) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (1 - u / 2) / (1 + u / 2) := by
              dsimp only [u]
              field_simp [hs_pos.ne', hden.ne']
          _ ≤ q := hq_lb
      exact (le_div_iff₀ (by linarith)).mpr hmul
    have htail : q ^ (n - 1) ≤ 1 / 3 := by
      rw [hqn1]
      have h1 : Real.exp (u - s) ≤ Real.exp (-3 / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (3 : ℝ) ≤ Real.exp (3 / 2) := by
        have hsq : Real.exp (3 / 2) = (Real.exp (3 / 4)) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          norm_num
        have h34 : 7 / 4 ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
        nlinarith [sq_nonneg (Real.exp (3 / 4) - 7 / 4)]
      refine h1.trans ?_
      rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    have h1 : (3 / 2 : ℝ) * s ≤ 2 * (q / (1 - q)) := by linarith
    have h2 : 2 * q * (1 - q ^ (n - 1)) / (1 - q) = 2 * (q / (1 - q)) * (1 - q ^ (n - 1)) := by
      ring
    rw [h2]
    calc s = (3 / 2 * s) * (2 / 3) := by ring
      _ ≤ (2 * (q / (1 - q))) * (1 - q ^ (n - 1)) :=
          mul_le_mul h1 (by linarith) (by norm_num) (by linarith)
  exact newmanAbs_error_of_q hn hq0 hq1 hhead hgeom hx

/-- Cleared-integer node polynomial
`∏ k ∈ Ico 1 n, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))`. -/
@[expose] noncomputable def newmanIntNodePoly (n r : ℕ) : ℤ[X] :=
  ∏ k ∈ Ico 1 n, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))

/-- Cleared-integer degree-`≤ n` numerator for `|x|` at `r = Nat.sqrt n + 1`. -/
@[expose] noncomputable def newmanIntAbsNum (n : ℕ) : ℤ[X] :=
  let p := newmanIntNodePoly n (Nat.sqrt n + 1)
  X * (p - p.comp (-X))

/-- Cleared-integer degree-`≤ n` denominator for `|x|` at `r = Nat.sqrt n + 1`. -/
@[expose] noncomputable def newmanIntAbsDen (n : ℕ) : ℤ[X] :=
  let p := newmanIntNodePoly n (Nat.sqrt n + 1)
  p + p.comp (-X)

private theorem newmanIntAbs_deg_coeff {n : ℕ} (hn : 4 ≤ n) :
    (newmanIntAbsNum n).natDegree ≤ n ∧ (newmanIntAbsDen n).natDegree ≤ n ∧
    (∀ j : ℕ, ((newmanIntAbsNum n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntAbsDen n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)) := by
  set r := Nat.sqrt n + 1
  set p := newmanIntNodePoly n r
  have hp_deg : p.natDegree ≤ n - 1 := by
    have h := natDegree_linear_prod_le (Ico 1 n)
      (fun k => (r : ℤ) ^ k) (fun k => ((r - 1 : ℕ) : ℤ) ^ k)
    simpa [p, newmanIntNodePoly] using h
  have hdeg_den : (newmanIntAbsDen n).natDegree ≤ n :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (hp_deg.trans (by omega))
        ((natDegree_comp_neg_X_le _).trans (hp_deg.trans (by omega))))
  have hdeg_num : (newmanIntAbsNum n).natDegree ≤ n := by
    have hsub : (p - p.comp (-X)).natDegree ≤ n - 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hp_deg ((natDegree_comp_neg_X_le _).trans hp_deg))
    exact (Polynomial.natDegree_mul_le).trans
      ((Nat.add_le_add Polynomial.natDegree_X_le hsub).trans (by omega))
  have hp_coeff_nonneg : ∀ j, 0 ≤ p.coeff j :=
    coeff_nonneg_linear_prod (Ico 1 n) (fun k => (r : ℤ) ^ k) (fun k => ((r - 1 : ℕ) : ℤ) ^ k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg r) k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg (r - 1)) k)
  have hp_eval1 : (p.eval 1).natAbs ≤ 2 ^ (n - 1) * r ^ (n * (n - 1) / 2) := by
    have hev : p.eval 1 = ∏ k ∈ Ico 1 n, (((r : ℕ) ^ k + (r - 1) ^ k : ℕ) : ℤ) := by
      simp [p, newmanIntNodePoly, Polynomial.eval_prod]
    rw [hev, ← Nat.cast_prod, Int.natAbs_natCast]
    calc ∏ k ∈ Ico 1 n, (r ^ k + (r - 1) ^ k)
        ≤ ∏ k ∈ Ico 1 n, (2 * r ^ k) := Finset.prod_le_prod fun k _ => by
          have hle : (r - 1) ^ k ≤ r ^ k := Nat.pow_le_pow_left (by omega) k
          omega
      _ = (∏ _k ∈ Ico 1 n, 2) * ∏ k ∈ Ico 1 n, r ^ k := Finset.prod_mul_distrib
      _ = 2 ^ (n - 1) * r ^ (n * (n - 1) / 2) := by
          rw [Finset.prod_const, Nat.card_Ico, Finset.prod_pow_eq_pow_sum, sum_Ico_one]
  have h2pow : 2 * (2 ^ (n - 1) * r ^ (n * (n - 1) / 2)) = 2 ^ n * r ^ (n * (n - 1) / 2) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  refine ⟨hdeg_num, hdeg_den, fun j => ?_, fun j => ?_⟩
  · exact (coeff_natAbs_add_sub_comp_neg_X hp_coeff_nonneg j).right.right.trans
      (by rw [← h2pow]; exact Nat.mul_le_mul_left 2 hp_eval1)
  · exact (coeff_natAbs_add_sub_comp_neg_X hp_coeff_nonneg j).left.trans
      (by rw [← h2pow]; exact Nat.mul_le_mul_left 2 hp_eval1)

private theorem newmanIntAbs_map_eval (n : ℕ) :
    let r := Nat.sqrt n + 1
    let q : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
    (∀ x : ℝ, ((newmanIntAbsNum n).map (algebraMap ℤ ℝ)).eval x =
      (r : ℝ) ^ (n * (n - 1) / 2) * (newmanAbsNum n q).eval x) ∧
    (∀ x : ℝ, ((newmanIntAbsDen n).map (algebraMap ℤ ℝ)).eval x =
      (r : ℝ) ^ (n * (n - 1) / 2) * (newmanAbsDen n q).eval x) := by
  intro r q
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  set p := newmanIntNodePoly n r
  have hmap_p : ∀ y : ℝ, (p.map (algebraMap ℤ ℝ)).eval y =
      (r : ℝ) ^ (n * (n - 1) / 2) * (newmanNodePoly n q).eval y := fun y => by
    have hmp : p.map (algebraMap ℤ ℝ) =
        ∏ k ∈ Ico 1 n, (C ((r : ℝ) ^ k) * X + C (((r - 1 : ℕ) : ℝ) ^ k)) := by
      simp [p, newmanIntNodePoly, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_X]
    rw [hmp, newmanNodePoly, Polynomial.eval_prod, Polynomial.eval_prod, ← sum_Ico_one n,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, q,
      div_pow]
    field_simp [(pow_pos hr_pos k).ne']
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 : ((newmanIntAbsNum n).map (algebraMap ℤ ℝ)).eval x =
        x * ((p.map (algebraMap ℤ ℝ)).eval x - (p.map (algebraMap ℤ ℝ)).eval (-x)) := by
      dsimp only [newmanIntAbsNum]
      change ((X * (p - p.comp (-X))).map (algebraMap ℤ ℝ)).eval x = _
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_neg,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
        eval_comp_neg_X]
    rw [h1, hmap_p x, hmap_p (-x)]
    simp only [newmanAbsNum, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      eval_comp_neg_X]
    ring
  · have h1 : ((newmanIntAbsDen n).map (algebraMap ℤ ℝ)).eval x =
        (p.map (algebraMap ℤ ℝ)).eval x + (p.map (algebraMap ℤ ℝ)).eval (-x) := by
      dsimp only [newmanIntAbsDen]
      change ((p + p.comp (-X)).map (algebraMap ℤ ℝ)).eval x = _
      rw [Polynomial.map_add, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
        Polynomial.eval_add, eval_comp_neg_X]
    rw [h1, hmap_p x, hmap_p (-x)]
    simp only [newmanAbsDen, Polynomial.eval_add, eval_comp_neg_X]
    ring

private theorem newmanIntAbs_q_exp_le {n : ℕ} (hn : 4 ≤ n) :
    let r := Nat.sqrt n + 1
    let q : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
    0 < q ∧ q < 1 ∧ q ^ (n - 1) ≤ Real.exp (1 - Real.sqrt n) := by
  intro r q
  have hsqrt_ge2 : 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq0 : 0 < q := div_pos (by exact_mod_cast (show 0 < r - 1 by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (show r - 1 < r by omega))
  refine ⟨hq0, hq1, ?_⟩
  set s := Real.sqrt n
  have hr_sub_le_s : ((r - 1 : ℕ) : ℝ) ≤ s := by
    have hle : (r - 1) ^ 2 ≤ n := by
      rw [show r - 1 = Nat.sqrt n by omega, sq]
      exact Nat.sqrt_le n
    exact (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hle)
  have hq_le_exp : q ≤ Real.exp (-(1 / (r : ℝ))) := by
    have hq1' : q = -(1 / (r : ℝ)) + 1 := by
      have hsub := one_sub_pred_div (show 1 ≤ r by omega)
      dsimp only [q]
      linarith
    rw [hq1']
    exact Real.add_one_le_exp _
  calc q ^ (n - 1) ≤ (Real.exp (-(1 / (r : ℝ)))) ^ (n - 1) :=
        pow_le_pow_left₀ hq0.le hq_le_exp _
    _ = Real.exp (-(((n - 1 : ℕ) : ℝ) / (r : ℝ))) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
    _ ≤ Real.exp (1 - s) := by
        apply Real.exp_le_exp.mpr
        rw [neg_le, neg_sub, le_div_iff₀ hr_pos]
        have hn1 : ((n - 1 : ℕ) : ℝ) = s ^ 2 - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hr_cast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          ring
        have hs1 : (1 : ℝ) ≤ s := by
          rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
        rw [hn1]
        nlinarith

private theorem newmanIntAbs_q_bounds {n : ℕ} (hn : 4 ≤ n) :
    let r := Nat.sqrt n + 1
    let q : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
    0 < q ∧ q < 1 ∧ q ^ (n - 1) ≤ 3 * Real.exp (-Real.sqrt n) ∧
      Real.sqrt n ≤ 2 * q * (1 - q ^ (n - 1)) / (1 - q) := by
  intro r q
  have hsqrt_ge2 : 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨hq0, hq1, hq_exp⟩ := newmanIntAbs_q_exp_le hn
  set s := Real.sqrt n
  have hr_gt_s : s < (r : ℝ) := by
    have hlt : n < r ^ 2 := by
      have := Nat.lt_succ_sqrt n
      dsimp only [r]
      nlinarith
    exact (Real.sqrt_lt' hr_pos).mpr (by exact_mod_cast hlt)
  have hhead : q ^ (n - 1) ≤ 3 * Real.exp (-s) := by
    refine hq_exp.trans ?_
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  refine ⟨hq0, hq1, hhead, ?_⟩
  rw [two_mul_rat_geom_eq (show 2 ≤ r by omega)]
  change s ≤ 2 * ((r - 1 : ℕ) : ℝ) * (1 - q ^ (n - 1))
  by_cases hn4 : n = 4
  · subst hn4
    have hsq2 : Nat.sqrt 4 = 2 :=
      Nat.eq_of_le_of_lt_succ (Nat.le_sqrt.mpr (by decide)) (Nat.sqrt_lt.mpr (by decide))
    have hr_eq : r = 3 := by
      dsimp only [r]
      omega
    have hs_eq : s = 2 := by
      dsimp only [s]
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hq_eq : q = 2 / 3 := by
      dsimp only [q]
      rw [hr_eq]
      norm_num
    rw [hs_eq, hr_eq, hq_eq]
    norm_num
  have htail : q ^ (n - 1) ≤ 1 / 4 := by
    by_cases hn9 : n < 9
    · have hsq2 : Nat.sqrt n = 2 := Nat.eq_of_le_of_lt_succ (Nat.le_sqrt.mpr (by omega))
        (Nat.sqrt_lt.mpr (by omega))
      have hr_eq : r = 3 := by omega
      have hq_eq : q = 2 / 3 := by
        dsimp only [q]
        rw [hr_eq]
        norm_num
      rw [hq_eq]
      calc (2 / 3 : ℝ) ^ (n - 1) ≤ (2 / 3 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ 1 / 4 := by norm_num
    · have hs3 : (3 : ℝ) ≤ s := by
        rw [show (3 : ℝ) = Real.sqrt 9 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show 9 ≤ n by omega))
      refine hq_exp.trans ((Real.exp_le_exp.mpr (by linarith : 1 - s ≤ -2)).trans ?_)
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        nlinarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
  have hr_cast : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    ring
  cast_nlinarith [hr_gt_s, htail, hr_cast, show 2 ≤ r - 1 by omega]

/-- Cleared-`ℤ[X]` Newman rational approximation of `|x|` with `3 * exp (-√n)` error and explicit
degree and coefficient bounds for all `4 ≤ n`. -/
theorem abs_sub_newmanIntAbsRat_le {n : ℕ} (hn : 4 ≤ n) :
    (newmanIntAbsNum n).natDegree ≤ n ∧ (newmanIntAbsDen n).natDegree ≤ n ∧
    (∀ j : ℕ, ((newmanIntAbsNum n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntAbsDen n).coeff j).natAbs ≤
      2 ^ n * (Nat.sqrt n + 1) ^ (n * (n - 1) / 2)) ∧
    (∀ x : ℝ, 0 < ((newmanIntAbsDen n).map (algebraMap ℤ ℝ)).eval x) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x|) - ((newmanIntAbsNum n).map (algebraMap ℤ ℝ)).eval x /
        ((newmanIntAbsDen n).map (algebraMap ℤ ℝ)).eval x| ≤
        3 * Real.exp (-Real.sqrt n)) := by
  obtain ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den⟩ := newmanIntAbs_deg_coeff hn
  obtain ⟨hmap_num, hmap_den⟩ := newmanIntAbs_map_eval n
  obtain ⟨hq0, hq1, hhead, hgeom⟩ := newmanIntAbs_q_bounds hn
  have hr_pos : (0 : ℝ) < (Nat.sqrt n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (Nat.sqrt n)
  have hscale_pos : (0 : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ (n * (n - 1) / 2) := pow_pos hr_pos _
  refine ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den, fun x => ?_, fun x hx => ?_⟩
  · rw [hmap_den x]
    exact mul_pos hscale_pos ((newmanAbs_props n hq0).2.2.2.1 x)
  · rw [hmap_num x, hmap_den x, mul_div_mul_left _ _ hscale_pos.ne']
    exact newmanAbs_error_of_q hn hq0 hq1 hhead hgeom hx

/-! ### 3. Cleared-integer Newman–BRS rational approximation of `sgn(x)` -/

/-- Cleared-integer sign node polynomial
`∏ k ∈ range d, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))` at `r = d / m`. -/
@[expose] noncomputable def newmanIntSignNodePoly (m d : ℕ) : ℤ[X] :=
  let r := d / m
  ∏ k ∈ range d, (C ((r : ℤ) ^ k) * X + C (((r - 1 : ℕ) : ℤ) ^ k))

/-- Odd cleared-integer numerator for `sgn(x)` on `[-1, -2 ^ (-m)] ∪ [2 ^ (-m), 1]`. -/
@[expose] noncomputable def newmanIntSignNum (m d : ℕ) : ℤ[X] :=
  if d < 2 * m then 0 else newmanIntSignNodePoly m d - (newmanIntSignNodePoly m d).comp (-X)

/-- Even cleared-integer denominator for `sgn(x)`, strictly positive on `ℝ`. -/
@[expose] noncomputable def newmanIntSignDen (m d : ℕ) : ℤ[X] :=
  if d < 2 * m then 1 else newmanIntSignNodePoly m d + (newmanIntSignNodePoly m d).comp (-X)

private noncomputable def newmanSignBasePoly (m d : ℕ) : ℝ[X] :=
  ∏ k ∈ range d, (X + C ((((d / m - 1 : ℕ) : ℝ) / ((d / m : ℕ) : ℝ)) ^ k))

private theorem abs_sign_sub_intSignRat_le_small {m d : ℕ} (hm : 1 ≤ m) (hdm : d < 2 * m) :
    let P := (newmanIntSignNum m d).map (algebraMap ℤ ℝ)
    let Q := (newmanIntSignDen m d).map (algebraMap ℤ ℝ)
    (newmanIntSignNum m d).natDegree ≤ d ∧ (newmanIntSignDen m d).natDegree ≤ d ∧
    (∀ j : ℕ, ((newmanIntSignNum m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntSignDen m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) ∧
    (∀ x : ℝ, 0 < Q.eval x) ∧ (∀ x : ℝ, P.eval (-x) = -P.eval x ∧ Q.eval (-x) = Q.eval x) ∧
    (2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      2 * (((d / m - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤ Q.eval x ∧
      |P.eval x| ≤ 2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m) ∧
      Q.eval x ≤ 2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)) ∧
    (∀ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) →
      |(SignType.sign x : ℝ) - P.eval x / Q.eval x| ≤
        (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ)))) := by
  intro P Q
  have hP : newmanIntSignNum m d = 0 := by simp [newmanIntSignNum, hdm]
  have hQ : newmanIntSignDen m d = 1 := by simp [newmanIntSignDen, hdm]
  have hPm : P = 0 := by simp [P, hP]
  have hQm : Q = 1 := by simp [Q, hQ]
  refine ⟨by simp [hP], by simp [hQ], fun j => by simp [hP], fun j => ?_,
    fun x => by simp [hQm], fun x => by simp [hPm, hQm], fun h => by omega, fun x hx => ?_⟩
  · have h1 : (1 : ℕ) ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : (1 : ℕ) ≤ (max (d / m) 1) ^ (d * (d - 1) / 2) := Nat.one_le_pow _ _ (by omega)
    have h3 : ((1 : ℤ[X]).coeff j).natAbs ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    rw [hQ]
    exact h3.trans (by nlinarith)
  · rw [hPm, hQm]
    simp only [Polynomial.eval_zero, Polynomial.eval_one, zero_div, sub_zero]
    have hne0 : x ≠ 0 := by
      intro h0
      subst h0
      simp only [abs_zero] at hx
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      linarith [hx.left]
    have hsgn : |(SignType.sign x : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · rw [sign_neg hneg, SignType.coe_neg_one, abs_neg, abs_one]
      · rw [sign_pos hpos, SignType.coe_one, abs_one]
    rw [hsgn]
    have hratio : -(1 : ℝ) ≤ -(d : ℝ) / (2 * (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
      cast_linarith [hdm]
    have hexp : Real.exp (-1) ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := Real.exp_le_exp.mpr hratio
    have h1 : (1 : ℝ) ≤ (7 / 2 : ℝ) * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    linarith

private theorem newmanIntSign_deg_coeff {m d : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    (newmanIntSignNum m d).natDegree ≤ d ∧ (newmanIntSignDen m d).natDegree ≤ d ∧
    (∀ j : ℕ, ((newmanIntSignNum m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntSignDen m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) := by
  have hdm : ¬ d < 2 * m := by omega
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_max : max r 1 = r := Nat.max_eq_left (by omega)
  set p := newmanIntSignNodePoly m d
  have hP_def : newmanIntSignNum m d = p - p.comp (-X) := by simp [newmanIntSignNum, hdm, p]
  have hQ_def : newmanIntSignDen m d = p + p.comp (-X) := by simp [newmanIntSignDen, hdm, p]
  have hp_deg : p.natDegree ≤ d := by
    have h := natDegree_linear_prod_le (range d)
      (fun k => (r : ℤ) ^ k) (fun k => ((r - 1 : ℕ) : ℤ) ^ k)
    simpa [p, newmanIntSignNodePoly, r] using h
  have hdeg_num : (newmanIntSignNum m d).natDegree ≤ d := by
    rw [hP_def]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hp_deg ((natDegree_comp_neg_X_le _).trans hp_deg))
  have hdeg_den : (newmanIntSignDen m d).natDegree ≤ d := by
    rw [hQ_def]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le hp_deg ((natDegree_comp_neg_X_le _).trans hp_deg))
  have hp_coeff_nonneg : ∀ j, 0 ≤ p.coeff j :=
    coeff_nonneg_linear_prod (range d) (fun k => (r : ℤ) ^ k) (fun k => ((r - 1 : ℕ) : ℤ) ^ k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg r) k)
      (fun k _ => pow_nonneg (Nat.cast_nonneg (r - 1)) k)
  have hp_eval1 : (p.eval 1).natAbs ≤ 2 ^ d * r ^ (d * (d - 1) / 2) := by
    have hev : p.eval 1 = ∏ k ∈ range d, (((r : ℕ) ^ k + (r - 1) ^ k : ℕ) : ℤ) := by
      simp [p, newmanIntSignNodePoly, r, Polynomial.eval_prod]
    rw [hev, ← Nat.cast_prod, Int.natAbs_natCast]
    calc ∏ k ∈ range d, (r ^ k + (r - 1) ^ k)
        ≤ ∏ k ∈ range d, (2 * r ^ k) := Finset.prod_le_prod fun k _ => by
          have hle : (r - 1) ^ k ≤ r ^ k := Nat.pow_le_pow_left (by omega) k
          omega
      _ = (∏ _k ∈ range d, 2) * ∏ k ∈ range d, r ^ k := Finset.prod_mul_distrib
      _ = 2 ^ d * r ^ (d * (d - 1) / 2) := by
          rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  have h2pow : 2 * (2 ^ d * r ^ (d * (d - 1) / 2)) = 2 ^ (d + 1) * r ^ (d * (d - 1) / 2) := by
    rw [← mul_assoc, ← pow_succ']
  refine ⟨hdeg_num, hdeg_den, fun j => ?_, fun j => ?_⟩
  · rw [hP_def, hr_max, ← h2pow]
    exact (coeff_natAbs_add_sub_comp_neg_X hp_coeff_nonneg j).right.left.trans
      (Nat.mul_le_mul_left 2 hp_eval1)
  · rw [hQ_def, hr_max, ← h2pow]
    exact (coeff_natAbs_add_sub_comp_neg_X hp_coeff_nonneg j).left.trans
      (Nat.mul_le_mul_left 2 hp_eval1)

private theorem newmanIntSign_map_eval {m d : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    let P := (newmanIntSignNum m d).map (algebraMap ℤ ℝ)
    let Q := (newmanIntSignDen m d).map (algebraMap ℤ ℝ)
    let p₀ := newmanSignBasePoly m d
    (∀ x : ℝ, P.eval x =
      ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * (p₀.eval x - p₀.eval (-x))) ∧
    (∀ x : ℝ, Q.eval x =
      ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * (p₀.eval x + p₀.eval (-x))) := by
  intro P Q p₀
  have hdm : ¬ d < 2 * m := by omega
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  set p := newmanIntSignNodePoly m d
  have hP_def : newmanIntSignNum m d = p - p.comp (-X) := by simp [newmanIntSignNum, hdm, p]
  have hQ_def : newmanIntSignDen m d = p + p.comp (-X) := by simp [newmanIntSignDen, hdm, p]
  have hmap_p : ∀ y : ℝ, (p.map (algebraMap ℤ ℝ)).eval y =
      (r : ℝ) ^ (d * (d - 1) / 2) * p₀.eval y := fun y => by
    have hmp : p.map (algebraMap ℤ ℝ) =
        ∏ k ∈ range d, (C ((r : ℝ) ^ k) * X + C (((r - 1 : ℕ) : ℝ) ^ k)) := by
      dsimp only [p, newmanIntSignNodePoly]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X]
      simp only [eq_intCast, Int.cast_pow, Int.cast_natCast, r]
    rw [hmp, Polynomial.eval_prod, show p₀.eval y =
      ∏ k ∈ range d, (y + (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ k) by
        simp [p₀, newmanSignBasePoly, Polynomial.eval_prod, r],
      ← Finset.sum_range_id d, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      div_pow]
    field_simp [(pow_pos hr_pos k).ne']
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 : P.eval x =
        (p.map (algebraMap ℤ ℝ)).eval x - (p.map (algebraMap ℤ ℝ)).eval (-x) := by
      simp [P, hP_def, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_neg,
        Polynomial.map_X]
    rw [h1, hmap_p x, hmap_p (-x)]
    ring
  · have h1 : Q.eval x =
        (p.map (algebraMap ℤ ℝ)).eval x + (p.map (algebraMap ℤ ℝ)).eval (-x) := by
      simp [Q, hQ_def, Polynomial.map_add, Polynomial.map_comp, Polynomial.map_neg,
        Polynomial.map_X]
    rw [h1, hmap_p x, hmap_p (-x)]
    ring

private theorem newmanIntSign_env {m d : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    let P := (newmanIntSignNum m d).map (algebraMap ℤ ℝ)
    let Q := (newmanIntSignDen m d).map (algebraMap ℤ ℝ)
    (∀ x : ℝ, 2 * (((d / m - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤ Q.eval x) ∧
    (∀ x : ℝ, 0 < Q.eval x) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |P.eval x| ≤ 2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m) ∧
      Q.eval x ≤ 2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)) := by
  intro P Q
  set r := d / m
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set q : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
  have hq0 : 0 < q := div_pos (by exact_mod_cast (show 0 < r - 1 by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (show r - 1 < r by omega))
  set p₀ := newmanSignBasePoly m d
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  have hscale_pos : (0 : ℝ) < (r : ℝ) ^ (d * (d - 1) / 2) := pow_pos hr_pos _
  have hp₀_coeff : ∀ j, 0 ≤ p₀.coeff j := by
    have heq : p₀ = ∏ k ∈ range d, (C (1 : ℝ) * X + C (q ^ k)) := by
      simp [p₀, newmanSignBasePoly, q, r]
    rw [heq]
    exact coeff_nonneg_linear_prod (range d) (fun _ => 1) (fun k => q ^ k)
      (fun _ _ => by norm_num) (fun k _ => (pow_pos hq0 k).le)
  have hp₀_c0 : p₀.coeff 0 = q ^ (d * (d - 1) / 2) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [p₀, newmanSignBasePoly, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  have hQ_floor : ∀ x : ℝ, 2 * (((r - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤ Q.eval x := fun x => by
    have h1 := eval_add_comp_neg_X_ge hp₀_coeff x
    rw [Polynomial.eval_add, eval_comp_neg_X, hp₀_c0] at h1
    rw [hQ_eval]
    have hmul : (r : ℝ) ^ (d * (d - 1) / 2) * (2 * q ^ (d * (d - 1) / 2)) =
        2 * (((r - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) := by
      dsimp only [q]
      rw [div_pow]
      field_simp [hscale_pos.ne']
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left h1 hscale_pos.le
  have hQ_pos : ∀ x : ℝ, 0 < Q.eval x := fun x =>
    lt_of_lt_of_le
      (mul_pos (by norm_num) (pow_pos (by exact_mod_cast (show 0 < r - 1 by omega)) _))
      (hQ_floor x)
  have hp₀_ub : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p₀.eval x| ≤ Real.exp ((d : ℝ) / m) := fun x hx => by
    have habs : |x| ≤ 1 := abs_le.mpr hx
    have h1 : |p₀.eval x| ≤ ∏ k ∈ range d, (1 + q ^ k) := by
      simp only [p₀, newmanSignBasePoly, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
      exact (abs_add_le x (q ^ k)).trans (by rw [abs_of_pos (pow_pos hq0 k)]; linarith)
    have h2 : ∏ k ∈ range d, (1 + q ^ k) ≤ ∏ k ∈ range d, Real.exp (q ^ k) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by
        linarith [Real.add_one_le_exp (q ^ k)]
    refine (h1.trans h2).trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ k ∈ range d, q ^ k ≤ (r : ℝ) := by
      rw [geom_sum_eq hq1.ne]
      have h1q : 1 - q = 1 / (r : ℝ) := one_sub_pred_div (by omega)
      have heq : (q ^ d - 1) / (q - 1) = (1 - q ^ d) * (r : ℝ) := by
        have hne1 : q - 1 ≠ 0 := by linarith
        have hne2 : 1 - q ≠ 0 := by linarith
        have hswap : (q ^ d - 1) / (q - 1) = (1 - q ^ d) / (1 - q) := by
          field_simp [hne1, hne2]
          ring
        rw [hswap, h1q]
        field_simp [hr_pos.ne']
      rw [heq]
      nlinarith [pow_pos hq0 d]
    exact hsum.trans ((le_div_iff₀ hm_pos).mpr (by exact_mod_cast Nat.div_mul_le_self d m))
  refine ⟨hQ_floor, hQ_pos, fun x hx => ?_⟩
  have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.right], by linarith [hx.left]⟩
  have hpx_ub := hp₀_ub x hx
  have hpnx_ub := hp₀_ub (-x) hnx
  refine ⟨?_, ?_⟩
  · rw [hP_eval, abs_mul, abs_of_pos hscale_pos]
    have htri : |p₀.eval x - p₀.eval (-x)| ≤ 2 * Real.exp ((d : ℝ) / m) :=
      (abs_sub _ _).trans (by linarith)
    nlinarith
  · rw [hQ_eval]
    have htri : p₀.eval x + p₀.eval (-x) ≤ 2 * Real.exp ((d : ℝ) / m) := by
      linarith [le_abs_self (p₀.eval x), le_abs_self (p₀.eval (-x))]
    nlinarith

private theorem newmanIntSign_q_bounds {m d : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ d) :
    let r := d / m
    let q : ℝ := ((r - 1 : ℕ) : ℝ) / (r : ℝ)
    0 < q ∧ q < 1 ∧ q ^ (d - 1) ≤ 1 / (2 : ℝ) ^ m ∧
      (d : ℝ) / (2 * (m : ℝ)) ≤ 2 * q * (1 - q ^ (d - 1)) / (1 - q) := by
  intro r q
  have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq0 : 0 < q := div_pos (by exact_mod_cast (show 0 < r - 1 by omega)) hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (show r - 1 < r by omega))
  have hq_tail : q ^ (d - 1) ≤ 1 / (2 : ℝ) ^ m := by
    have hrm : (r - 1) * m ≤ d - 1 := by
      have h1 : r * m ≤ d := Nat.div_mul_le_self d m
      have h2 : (r - 1) * m + m = r * m := by
        calc (r - 1) * m + m = ((r - 1) + 1) * m := by ring
          _ = r * m := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hbern : (2 : ℝ) ≤ (q⁻¹) ^ (r - 1) := by
      have hqi : q⁻¹ = 1 + 1 / ((r - 1 : ℕ) : ℝ) := by
        dsimp only [q]
        rw [inv_div, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith [hr2]
        field_simp [hr1_pos.ne']
        ring
      rw [hqi]
      have h1 := one_add_mul_le_pow
        (by linarith [show (0 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ) by positivity] :
          (-2 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ)) (r - 1)
      have hmul : ((r - 1 : ℕ) : ℝ) * (1 / ((r - 1 : ℕ) : ℝ)) = 1 := by
        have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r - 1 ≠ 0 by omega)
        field_simp [hr1_ne]
      linarith
    have h2m_le : (2 : ℝ) ^ m ≤ (q⁻¹) ^ (d - 1) := by
      calc (2 : ℝ) ^ m ≤ ((q⁻¹) ^ (r - 1)) ^ m := pow_le_pow_left₀ (by norm_num) hbern m
        _ = (q⁻¹) ^ ((r - 1) * m) := (pow_mul _ _ _).symm
        _ ≤ (q⁻¹) ^ (d - 1) :=
            pow_le_pow_right₀ (by rw [one_le_inv₀ hq0]; exact hq1.le) hrm
    rw [one_div]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) h2m_le
    rwa [inv_pow, inv_inv] at hinv
  refine ⟨hq0, hq1, hq_tail, ?_⟩
  rw [two_mul_rat_geom_eq hr2]
  change (d : ℝ) / (2 * (m : ℝ)) ≤ 2 * ((r - 1 : ℕ) : ℝ) * (1 - q ^ (d - 1))
  have hd_lt : d < (r + 1) * m := by
    have h1 := Nat.lt_div_mul_add (a := d) (b := m) (by omega)
    dsimp only [r]
    linarith
  have hd_lt_r : (d : ℝ) < ((r : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hd_lt
  have hdm_lt : (d : ℝ) / (2 * (m : ℝ)) < ((r : ℝ) + 1) / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases hr3 : 3 ≤ r
  · have hq_half : q ^ (d - 1) ≤ 1 / 2 := by
      refine hq_tail.trans ?_
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) (by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
        simpa using this)
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hr1_cast]
    cast_nlinarith [hr3, hq_half, hdm_lt]
  · have hr_eq2 : r = 2 := by omega
    have hr1_eq : ((r - 1 : ℕ) : ℝ) = 1 := by
      rw [hr_eq2]
      norm_num
    rw [hr1_eq, mul_one]
    by_cases hm2 : 2 ≤ m
    · have hq_qtr : q ^ (d - 1) ≤ 1 / 4 := by
        refine hq_tail.trans ?_
        rw [one_div, one_div]
        exact inv_anti₀ (by norm_num) (by
          have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
          norm_num at this
          exact this)
      have hr_r : (r : ℝ) = 2 := by exact_mod_cast hr_eq2
      rw [hr_r] at hdm_lt
      linarith
    · have hm1 : m = 1 := by omega
      have hd2 : d = 2 := by
        have hlt3 : d < 3 := by
          calc d < (r + 1) * m := hd_lt
            _ = (2 + 1) * 1 := by rw [hr_eq2, hm1]
            _ = 3 := by norm_num
        omega
      have hq_eq : q = 1 / 2 := by
        dsimp only [q]
        rw [hr_eq2]
        norm_num
      rw [hm1, hd2, hq_eq]
      norm_num

private theorem newmanIntSign_ratio_le {m d : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ d) {x : ℝ}
    (hx_pos : 0 < x) (hx_ge : 1 / (2 : ℝ) ^ m ≤ x) (hx_le : x ≤ 1) :
    |(newmanSignBasePoly m d).eval (-x)| / (newmanSignBasePoly m d).eval x ≤
      Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
  set p₀ := newmanSignBasePoly m d
  set q : ℝ := (((d / m) - 1 : ℕ) : ℝ) / ((d / m : ℕ) : ℝ)
  obtain ⟨hq0, hq1, hq_tail, hgeom⟩ := newmanIntSign_q_bounds hm h2m
  have hrange : range d = insert 0 (Ico 1 d) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have h0not : (0 : ℕ) ∉ Ico 1 d := by simp
  have hp0_neg : p₀.eval (-x) = (1 - x) * ∏ k ∈ Ico 1 d, (q ^ k - x) := by
    simp only [p₀, newmanSignBasePoly, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [hrange, Finset.prod_insert h0not, pow_zero]
    congr 1
    · ring
    · exact Finset.prod_congr rfl fun _ _ => by ring
  have hp0_pos : p₀.eval x = (x + 1) * ∏ k ∈ Ico 1 d, (x + q ^ k) := by
    simp only [p₀, newmanSignBasePoly, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [hrange, Finset.prod_insert h0not, pow_zero]
  by_cases hxeq : x = q ^ (d - 1)
  · have hzero : p₀.eval (-x) = 0 := by
      rw [hp0_neg]
      have hmem : d - 1 ∈ Ico 1 d := mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.prod_eq_zero hmem (by rw [hxeq, sub_self]), mul_zero]
    simp only [hzero, abs_zero, zero_div]
    exact (Real.exp_pos _).le
  · have hx_gt : q ^ (d - 1) < x := lt_of_le_of_ne (hq_tail.trans hx_ge) (Ne.symm hxeq)
    have hfac0 : |1 - x| / (x + 1) ≤ 1 := by
      rw [div_le_one (by linarith), abs_of_nonneg (by linarith)]
      linarith
    have hρ_split : |p₀.eval (-x)| / p₀.eval x = (|1 - x| / (x + 1)) *
        (|∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k))) := by
      rw [hp0_neg, hp0_pos, abs_mul, mul_div_mul_comm, abs_prod_sub_comm]
    rw [hρ_split]
    have hico_le := newman_Ico_ratio_le hq0 hq1 (by omega) hx_gt hx_le
    have hico_nonneg : 0 ≤ |∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k)) :=
      div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun k _ => by positivity)
    calc (|1 - x| / (x + 1)) *
          (|∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k)))
        ≤ 1 * (|∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k))) :=
          mul_le_mul_of_nonneg_right hfac0 hico_nonneg
      _ = |∏ k ∈ Ico 1 d, (x - q ^ k)| / (∏ k ∈ Ico 1 d, (x + q ^ k)) := one_mul _
      _ ≤ Real.exp (-2 * q * (1 - q ^ (d - 1)) / (1 - q)) := hico_le
      _ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hre : -2 * q * (1 - q ^ (d - 1)) / (1 - q) =
              -(2 * q * (1 - q ^ (d - 1)) / (1 - q)) := by ring
          rw [hre, neg_div]
          linarith

private theorem newmanIntSign_error_pos {m d : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ d) {x : ℝ}
    (hx_pos : 0 < x) (hx_ge : 1 / (2 : ℝ) ^ m ≤ x) (hx_le : x ≤ 1) :
    let P := (newmanIntSignNum m d).map (algebraMap ℤ ℝ)
    let Q := (newmanIntSignDen m d).map (algebraMap ℤ ℝ)
    |(SignType.sign x : ℝ) - P.eval x / Q.eval x| ≤
      (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by
  intro P Q
  have hr_pos : (0 : ℝ) < (d / m : ℕ) := by
    have : 2 ≤ d / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact_mod_cast (show 0 < d / m by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set p₀ := newmanSignBasePoly m d
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  obtain ⟨_, hQ_pos, _⟩ := newmanIntSign_env hm h2m
  obtain ⟨hq0, _, _, _⟩ := newmanIntSign_q_bounds hm h2m
  have hscale_pos : (0 : ℝ) < ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) := pow_pos hr_pos _
  rw [sign_pos hx_pos, SignType.coe_one, hP_eval x, hQ_eval x, mul_div_mul_left _ _ hscale_pos.ne']
  have hpx_pos : 0 < p₀.eval x := by
    simp only [p₀, newmanSignBasePoly, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_pos fun k _ => add_pos hx_pos (pow_pos hq0 k)
  have hden_pos : 0 < p₀.eval x + p₀.eval (-x) := by
    have h := hQ_pos x
    rw [hQ_eval x] at h
    exact (mul_pos_iff_of_pos_left hscale_pos).mp h
  set ρ := |p₀.eval (-x)| / p₀.eval x
  have hρ_le : ρ ≤ Real.exp (-(d : ℝ) / (2 * (m : ℝ))) :=
    newmanIntSign_ratio_le hm h2m hx_pos hx_ge hx_le
  have hρ_le_einv : ρ ≤ Real.exp (-1) := by
    refine hρ_le.trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    cast_linarith [h2m]
  have hρ_le_37 : ρ ≤ 3 / 7 := by
    refine hρ_le_einv.trans ?_
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have h1 : |p₀.eval (-x)| = ρ * p₀.eval x := (div_eq_iff hpx_pos.ne').mp rfl
  have hden_ge : (1 - ρ) * p₀.eval x ≤ p₀.eval x + p₀.eval (-x) := by
    linarith [neg_abs_le (p₀.eval (-x))]
  have herr : |1 - (p₀.eval x - p₀.eval (-x)) / (p₀.eval x + p₀.eval (-x))| =
      2 * |p₀.eval (-x)| / (p₀.eval x + p₀.eval (-x)) := by
    have heq : 1 - (p₀.eval x - p₀.eval (-x)) / (p₀.eval x + p₀.eval (-x)) =
        2 * p₀.eval (-x) / (p₀.eval x + p₀.eval (-x)) := by
      field_simp [hden_pos.ne']
      ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hden_pos]
  rw [herr]
  calc 2 * |p₀.eval (-x)| / (p₀.eval x + p₀.eval (-x))
      ≤ 2 * (ρ * p₀.eval x) / ((1 - ρ) * p₀.eval x) := by
        rw [h1]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) hpx_pos) hden_ge
    _ = 2 * ρ / (1 - ρ) := by field_simp [hpx_pos.ne']
    _ ≤ 2 * ρ / (4 / 7) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = (7 / 2 : ℝ) * ρ := by ring
    _ ≤ (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ))) := by linarith

/-- Cleared-`ℤ[X]` Newman–BRS rational approximation of `sgn(x)` with `(7 / 2) * exp (-d / (2 * m))`
error, degree and coefficient bounds, strict positivity, parity, and range envelopes on `[-1, 1]`.
-/
theorem abs_sign_sub_intSignRat_le {m d : ℕ} (hm : 1 ≤ m) :
    let P := (newmanIntSignNum m d).map (algebraMap ℤ ℝ)
    let Q := (newmanIntSignDen m d).map (algebraMap ℤ ℝ)
    (newmanIntSignNum m d).natDegree ≤ d ∧ (newmanIntSignDen m d).natDegree ≤ d ∧
    (∀ j : ℕ, ((newmanIntSignNum m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) ∧
    (∀ j : ℕ, ((newmanIntSignDen m d).coeff j).natAbs ≤
      2 ^ (d + 1) * (max (d / m) 1) ^ (d * (d - 1) / 2)) ∧
    (∀ x : ℝ, 0 < Q.eval x) ∧ (∀ x : ℝ, P.eval (-x) = -P.eval x ∧ Q.eval (-x) = Q.eval x) ∧
    (2 * m ≤ d → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      2 * (((d / m - 1 : ℕ) : ℝ) ^ (d * (d - 1) / 2)) ≤ Q.eval x ∧
      |P.eval x| ≤ 2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m) ∧
      Q.eval x ≤ 2 * ((d / m : ℕ) : ℝ) ^ (d * (d - 1) / 2) * Real.exp ((d : ℝ) / m)) ∧
    (∀ x : ℝ, (1 / (2 : ℝ) ^ m ≤ |x| ∧ |x| ≤ 1) →
      |(SignType.sign x : ℝ) - P.eval x / Q.eval x| ≤
        (7 / 2 : ℝ) * Real.exp (-(d : ℝ) / (2 * (m : ℝ)))) := by
  intro P Q
  by_cases hdm : d < 2 * m
  · exact abs_sign_sub_intSignRat_le_small hm hdm
  have h2m : 2 * m ≤ d := by omega
  obtain ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den⟩ := newmanIntSign_deg_coeff hm h2m
  obtain ⟨hP_eval, hQ_eval⟩ := newmanIntSign_map_eval hm h2m
  obtain ⟨hQ_floor, hQ_pos, hPQ_ub⟩ := newmanIntSign_env hm h2m
  have hparity : ∀ x : ℝ, P.eval (-x) = -P.eval x ∧ Q.eval (-x) = Q.eval x := fun x => by
    rw [hP_eval (-x), hP_eval x, hQ_eval (-x), hQ_eval x, neg_neg]
    exact ⟨by ring, by ring⟩
  refine ⟨hdeg_num, hdeg_den, hcoeff_num, hcoeff_den, hQ_pos, hparity,
    fun _ x hx => ⟨hQ_floor x, (hPQ_ub x hx).left, (hPQ_ub x hx).right⟩, fun x hx => ?_⟩
  wlog hx_pos : 0 < x generalizing x
  · have hne0 : x ≠ 0 := by
      intro h0
      subst h0
      simp only [abs_zero] at hx
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      linarith [hx.left]
    have hx_neg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx_pos) hne0
    have hnx := this (x := -x) (by rwa [abs_neg]) (by linarith)
    have hsgn_neg : (SignType.sign (-x) : ℝ) = -(SignType.sign x : ℝ) := by
      rw [Left.sign_neg, SignType.coe_neg]
    rw [hsgn_neg, (hparity x).left, (hparity x).right] at hnx
    have heq : |-(SignType.sign x : ℝ) - -P.eval x / Q.eval x| =
        |(SignType.sign x : ℝ) - P.eval x / Q.eval x| := by
      rw [← abs_neg]
      congr 1
      ring
    rwa [heq] at hnx
  have hx_ge : 1 / (2 : ℝ) ^ m ≤ x := by
    have h := hx.left
    rwa [abs_of_pos hx_pos] at h
  have hx_le : x ≤ 1 := by
    have h := hx.right
    rwa [abs_of_pos hx_pos] at h
  exact newmanIntSign_error_pos hm h2m hx_pos hx_ge hx_le

/-! ### 4. Newman and Zolotarev–Gonchar rational lower bounds via Hurwitz root-exclusion -/

private theorem log_factorial_ge (K : ℕ) (hK : 1 ≤ K) :
    (K : ℝ) * Real.log K - (K : ℝ) + 1 ≤ ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hstep : (m : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
      have hrhs : (m : ℝ) * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) - 1) = 1 := by
        push_cast
        field_simp [hm_pos.ne']
        ring
      rwa [hrhs] at hmul
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hstep
    cast_linarith [hstep, ih]

private theorem hurwitzKernel_nonneg {h : ℝ} (hh0 : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1)) := by
  have hk_pos : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast (show 0 < k by omega)) hh0
  have hexp : 1 < Real.exp ((k : ℝ) * h) := Real.one_lt_exp_iff.mpr hk_pos
  apply Real.log_nonneg
  rw [one_le_div (by linarith)]
  linarith

private theorem hurwitz_single_side_small_le {h : ℝ} (hh0 : 0 < h) {K : ℕ} (hK1 : 1 ≤ K)
    (hKh_le : (K : ℝ) * h ≤ 1) :
    h * ∑ k ∈ Icc 1 K, Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1)) ≤
      2 * Real.log 2 + 1 := by
  have hterm1 : ∀ k ∈ Icc 1 K,
      Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1)) ≤
        2 * Real.log 2 - Real.log h - Real.log (k : ℝ) := fun k hk => by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).left
    have hkK : k ≤ K := (mem_Icc.mp hk).right
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have ht_pos : 0 < (k : ℝ) * h := mul_pos hk_pos hh0
    have ht_le1 : (k : ℝ) * h ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) hh0.le).trans hKh_le
    have hden_ge : (k : ℝ) * h ≤ Real.exp ((k : ℝ) * h) - 1 := by
      linarith [Real.add_one_le_exp ((k : ℝ) * h)]
    have hnum_le : Real.exp ((k : ℝ) * h) + 1 ≤ 4 := by
      have h1 : Real.exp ((k : ℝ) * h) ≤ Real.exp 1 := Real.exp_le_exp.mpr ht_le1
      linarith [Real.exp_one_lt_d9]
    have hfrac : (Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1) ≤
        4 / ((k : ℝ) * h) :=
      div_le_div₀ (by norm_num) hnum_le ht_pos hden_ge
    have hpos_lhs : 0 < (Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1) :=
      div_pos (by positivity) (by linarith)
    refine (Real.log_le_log hpos_lhs hfrac).trans_eq ?_
    rw [Real.log_div (by norm_num) ht_pos.ne', Real.log_mul hk_pos.ne' hh0.ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hsum1 : ∑ k ∈ Icc 1 K,
        Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1)) ≤
      (K : ℝ) * (2 * Real.log 2 - Real.log h) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
    calc ∑ k ∈ Icc 1 K, Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1))
        ≤ ∑ k ∈ Icc 1 K, (2 * Real.log 2 - Real.log h - Real.log (k : ℝ)) :=
          Finset.sum_le_sum hterm1
      _ = (∑ _k ∈ Icc 1 K, (2 * Real.log 2 - Real.log h)) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) :=
          Finset.sum_sub_distrib _ _
      _ = (K : ℝ) * (2 * Real.log 2 - Real.log h) - ∑ k ∈ Icc 1 K, Real.log (k : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
  have hfac := log_factorial_ge K hK1
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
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
    Real.log ((Real.exp t + 1) / (Real.exp t - 1)) ≤ (54 / 17 : ℝ) * Real.exp (-t) := by
  have hexp_gt1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr (by linarith)
  have hlog_le : Real.log ((Real.exp t + 1) / (Real.exp t - 1)) ≤ 2 / (Real.exp t - 1) := by
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : 0 < Real.exp t + 1) (by linarith : 0 < Real.exp t - 1))
    have h2 : (Real.exp t + 1) / (Real.exp t - 1) - 1 = 2 / (Real.exp t - 1) := by
      field_simp [show Real.exp t - 1 ≠ 0 by linarith]
      ring
    rwa [h2] at h1
  refine hlog_le.trans ?_
  have heneg : Real.exp (-t) ≤ 10 / 27 := by
    calc Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 10 / 27 := by
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
  have hden_ge : (17 / 27 : ℝ) * Real.exp t ≤ Real.exp t - 1 := by
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hle := mul_le_mul_of_nonneg_left heneg (Real.exp_pos t).le
    linarith
  have h2div : 2 / (Real.exp t - 1) ≤ 2 / ((17 / 27 : ℝ) * Real.exp t) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
  refine h2div.trans_eq ?_
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']
  ring

private theorem hurwitz_single_side_tail_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) {K M : ℕ}
    (hK1h_gt : 1 < ((K : ℝ) + 1) * h) :
    h * ∑ k ∈ (Icc 1 M).filter (fun k => K < k),
        Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1)) ≤ 6 / 5 := by
  have hsum_le : ∑ k ∈ (Icc 1 M).filter (fun k => K < k),
        Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1)) ≤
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
  have hden_pos : 0 < 1 - Real.exp (-h) := by
    have : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hgeom : ∑ j ∈ range (M + 1), (Real.exp (-h)) ^ j ≤ 1 / (1 - Real.exp (-h)) := by
    have hexp_lt1 : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [geom_sum_eq hexp_lt1.ne]
    have h1 : (Real.exp (-h) ^ (M + 1) - 1) / (Real.exp (-h) - 1) =
        (1 - Real.exp (-h) ^ (M + 1)) / (1 - Real.exp (-h)) := by
      field_simp [show Real.exp (-h) - 1 ≠ 0 by linarith, hden_pos.ne']
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos (Real.exp_pos (-h)) (M + 1)]) hden_pos.le
  have hdiv_h : h / (1 - Real.exp (-h)) ≤ 101 / 100 := by
    have h1sub : h / (1 + h) ≤ 1 - Real.exp (-h) := by
      have h2 : Real.exp (-h) ≤ 1 / (1 + h) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp h])
      have h3 : 1 - 1 / (1 + h) = h / (1 + h) := by
        rw [one_sub_div (by linarith)]
        ring
      linarith
    calc h / (1 - Real.exp (-h)) ≤ h / (h / (1 + h)) :=
          div_le_div_of_nonneg_left hh0.le (by positivity) h1sub
      _ = 1 + h := by field_simp [hh0.ne', show (1 + h : ℝ) ≠ 0 by linarith]
      _ ≤ 101 / 100 := by linarith
  have heK1 : Real.exp (-(((K + 1 : ℕ) : ℝ) * h)) ≤ 1 / (2718 / 1000 : ℝ) := by
    refine (Real.exp_le_exp.mpr (show -(((K + 1 : ℕ) : ℝ) * h) ≤ -1 by
      cast_linarith [hK1h_gt])).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2718 / 1000) (by linarith [Real.exp_one_gt_d9])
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
  have hstep1 := mul_le_mul_of_nonneg_left
    (hsum_le.trans (mul_le_mul_of_nonneg_left hsub_shift (by norm_num))) hh0.le
  have hstep2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos (-(((K + 1 : ℕ) : ℝ) * h))).le)
      (by norm_num : (0 : ℝ) ≤ 54 / 17)) hh0.le
  exact (hstep1.trans hstep2).trans hcomb

private theorem hurwitz_single_side_sum_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (M : ℕ) :
    h * ∑ k ∈ Icc 1 M, Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1)) ≤
      36 / 10 := by
  let g : ℕ → ℝ := fun k =>
    Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1))
  change h * ∑ k ∈ Icc 1 M, g k ≤ 36 / 10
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
  have hpart1 : h * ∑ k ∈ (Icc 1 M).filter (· ≤ K), g k ≤ 2 * Real.log 2 + 1 :=
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k hk _ => hurwitzKernel_nonneg hh0 (mem_Icc.mp hk).left)) hh0.le).trans
      (hurwitz_single_side_small_le hh0 (by omega) hKh_le)
  have hpart2 : h * ∑ k ∈ (Icc 1 M).filter (fun k => K < k), g k ≤ 6 / 5 :=
    hurwitz_single_side_tail_le hh0 hh1 hK1h_gt
  linarith [Real.log_two_lt_d9]

private noncomputable def hurwitzBadIdx (δ h r : ℝ) : Finset ℕ :=
  let j₀ := if r < δ then 0 else Nat.floor (Real.log (r / δ) / h)
  {j₀, j₀ + 1}

private theorem card_hurwitzBadIdx_le (δ h r : ℝ) : (hurwitzBadIdx δ h r).card ≤ 2 := by
  dsimp only [hurwitzBadIdx]
  exact (Finset.card_insert_le _ _).trans (by simp)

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

private theorem hurwitz_single_root_ptwise {δ h r : ℝ} (hδ : 0 < δ) (hh0 : 0 < h) (hr : 0 < r)
    {j : ℕ} (hj_not : j ∉ hurwitzBadIdx δ h r) :
    let j₀ := if r < δ then 0 else Nat.floor (Real.log (r / δ) / h)
    let x := δ * Real.exp ((j : ℝ) * h)
    x ≠ r ∧
    (j < j₀ →
      Real.log ((x + r) / |x - r|) ≤
        Real.log ((Real.exp (((j₀ - j : ℕ) : ℝ) * h) + 1) /
          (Real.exp (((j₀ - j : ℕ) : ℝ) * h) - 1))) ∧
    (j₀ + 2 ≤ j →
      Real.log ((x + r) / |x - r|) ≤
        Real.log ((Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) + 1) /
          (Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) - 1))) := by
  intro j₀ x
  have hj_ne0 : j ≠ j₀ := fun heq => hj_not (by simp [hurwitzBadIdx, j₀, heq])
  have hj_ne1 : j ≠ j₀ + 1 := fun heq => hj_not (by simp [hurwitzBadIdx, j₀, heq])
  have hx_pos : 0 < x := mul_pos hδ (Real.exp_pos _)
  by_cases hrd : r < δ
  · have hj0_eq : j₀ = 0 := by simp [j₀, hrd]
    have hgt : r < x := by
      have : (1 : ℝ) ≤ Real.exp ((j : ℝ) * h) := Real.one_le_exp (by positivity)
      dsimp only [x]
      nlinarith
    refine ⟨hgt.ne', fun h => by omega, fun hge => ?_⟩
    have hratio : Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) ≤ x / r := by
      rw [le_div_iff₀ hr]
      have h1 : Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) ≤ Real.exp ((j : ℝ) * h) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show j - j₀ - 1 ≤ j by omega)) hh0.le)
      dsimp only [x]
      nlinarith [Real.exp_pos (((j - j₀ - 1 : ℕ) : ℝ) * h)]
    have hexp1 : 1 < Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) :=
      Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast (show 0 < j - j₀ - 1 by omega)) hh0)
    exact log_add_div_abs_sub_le_of_ratio hr hexp1 hgt hratio
  · push Not at hrd
    have hj0_eq : j₀ = Nat.floor (Real.log (r / δ) / h) := by simp [j₀, not_lt.mpr hrd]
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
    rcases (show j < j₀ ∨ j₀ + 2 ≤ j by omega) with hlt | hge
    · have hxj_lt : x < r := by
        have h1 : x < δ * Real.exp ((j₀ : ℝ) * h) := mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hh0)) hδ
        linarith
      refine ⟨hxj_lt.ne, fun _ => ?_, fun h => by omega⟩
      have hratio : Real.exp (((j₀ - j : ℕ) : ℝ) * h) ≤ r / x := by
        rw [le_div_iff₀ hx_pos]
        calc Real.exp (((j₀ - j : ℕ) : ℝ) * h) * x
            = δ * (Real.exp (((j₀ - j : ℕ) : ℝ) * h) * Real.exp ((j : ℝ) * h)) := by
              dsimp only [x]
              ring
          _ = δ * Real.exp ((j₀ : ℝ) * h) := by
              rw [← Real.exp_add, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hlt.le]
          _ ≤ r := hxj0_le
      have hexp1 : 1 < Real.exp (((j₀ - j : ℕ) : ℝ) * h) :=
        Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast (show 0 < j₀ - j by omega)) hh0)
      rw [add_comm x r, abs_sub_comm x r]
      exact log_add_div_abs_sub_le_of_ratio hx_pos hexp1 hxj_lt hratio
    · have hr_lt : r < x := by
        have h1 : δ * Real.exp (((j₀ + 1 : ℕ) : ℝ) * h) < x := mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr
            (mul_lt_mul_of_pos_right (by exact_mod_cast (show j₀ + 1 < j by omega)) hh0)) hδ
        linarith
      refine ⟨hr_lt.ne', fun h => by omega, fun _ => ?_⟩
      have hratio : Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) ≤ x / r := by
        rw [le_div_iff₀ hr]
        calc Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) * r
            ≤ Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) *
                (δ * Real.exp (((j₀ + 1 : ℕ) : ℝ) * h)) :=
              mul_le_mul_of_nonneg_left hr_lt_xj1.le (Real.exp_pos _).le
          _ = δ * (Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) *
                Real.exp (((j₀ + 1 : ℕ) : ℝ) * h)) := by ring
          _ = x := by
              dsimp only [x]
              rw [← Real.exp_add, ← add_mul, ← Nat.cast_add,
                show j - j₀ - 1 + (j₀ + 1) = j by omega]
      have hexp1 : 1 < Real.exp (((j - j₀ - 1 : ℕ) : ℝ) * h) :=
        Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast (show 0 < j - j₀ - 1 by omega)) hh0)
      exact log_add_div_abs_sub_le_of_ratio hr hexp1 hr_lt hratio

private theorem hurwitz_sum_le_of_inj_bound {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100)
    {T : Finset ℕ} {f : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℕ}
    (hpt : ∀ j ∈ T, f j ≤ Real.log ((Real.exp ((φ j : ℝ) * h) + 1) /
      (Real.exp ((φ j : ℝ) * h) - 1)))
    (hinj : Set.InjOn φ T) (himg : ∀ j ∈ T, φ j ∈ Icc 1 B) :
    h * ∑ j ∈ T, f j ≤ 36 / 10 := by
  let g : ℕ → ℝ := fun k =>
    Real.log ((Real.exp ((k : ℝ) * h) + 1) / (Real.exp ((k : ℝ) * h) - 1))
  have h1 : ∑ j ∈ T, f j ≤ ∑ j ∈ T, g (φ j) := Finset.sum_le_sum hpt
  have h2 : ∑ j ∈ T, g (φ j) = ∑ k ∈ T.image φ, g k := (Finset.sum_image hinj).symm
  have hsub : T.image φ ⊆ Icc 1 B := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    exact himg j hj
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k hk _ => hurwitzKernel_nonneg hh0 (mem_Icc.mp hk).left)
  exact (mul_le_mul_of_nonneg_left ((h1.trans_eq h2).trans h3) hh0.le).trans
    (hurwitz_single_side_sum_le hh0 hh1 B)

private theorem hurwitz_single_root_sum_le {δ h r : ℝ} (hδ : 0 < δ) (hh0 : 0 < h)
    (hh1 : h ≤ 1 / 100) (hr : 0 < r) {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ (range M) \ hurwitzBadIdx δ h r) :
    (∀ j ∈ S, δ * Real.exp ((j : ℝ) * h) ≠ r) ∧
    h * ∑ j ∈ S, Real.log ((δ * Real.exp ((j : ℝ) * h) + r) /
      |δ * Real.exp ((j : ℝ) * h) - r|) ≤ 72 / 10 := by
  set j₀ := if r < δ then 0 else Nat.floor (Real.log (r / δ) / h)
  have hpt : ∀ j ∈ S, _ := fun j hj =>
    hurwitz_single_root_ptwise hδ hh0 hr (Finset.mem_sdiff.mp (hS hj)).right
  refine ⟨fun j hj => (hpt j hj).left, ?_⟩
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
  have hS_disj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [S_L, S_R, mem_filter] at h1 h2
    omega
  have hL : h * ∑ j ∈ S_L, Real.log ((δ * Real.exp ((j : ℝ) * h) + r) /
      |δ * Real.exp ((j : ℝ) * h) - r|) ≤ 36 / 10 :=
    hurwitz_sum_le_of_inj_bound hh0 hh1 (B := max M j₀)
      (fun j hj => (hpt j (mem_filter.mp hj).left).right.left (mem_filter.mp hj).right)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have hlt1 : j₁ < j₀ := (mem_filter.mp hj₁).right
        have hlt2 : j₂ < j₀ := (mem_filter.mp hj₂).right
        omega)
      (fun j hj => by
        have hlt : j < j₀ := (mem_filter.mp hj).right
        exact mem_Icc.mpr ⟨by omega, by omega⟩)
  have hR : h * ∑ j ∈ S_R, Real.log ((δ * Real.exp ((j : ℝ) * h) + r) /
      |δ * Real.exp ((j : ℝ) * h) - r|) ≤ 36 / 10 :=
    hurwitz_sum_le_of_inj_bound hh0 hh1 (B := M)
      (fun j hj => (hpt j (mem_filter.mp hj).left).right.right (mem_filter.mp hj).right)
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
      have h4 : 0 ≤ 4 * x * (-α.re) * α.im ^ 2 := by
        have : 0 < -α.re := by linarith
        positivity
      nlinarith
    have hratio : ‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖ ≤ (x + (-α.re)) / |x - (-α.re)| := by
      have hnonneg : 0 ≤ (x + (-α.re)) / |x - (-α.re)| := div_nonneg (by linarith) habs_pos.le
      nlinarith [sq_nonneg (‖(x : ℂ) - α‖ / ‖((-x : ℝ) : ℂ) - α‖ -
        (x + (-α.re)) / |x - (-α.re)|)]
    exact Real.log_le_log (div_pos hp1 hp2) hratio
  · simp only [hre, ↓reduceIte]
    have hre0 : 0 ≤ α.re := not_lt.mp hre
    have hle_sq : ‖(x : ℂ) - α‖ ^ 2 ≤ ‖((-x : ℝ) : ℂ) - α‖ ^ 2 := by
      rw [hsq_pos, hsq_neg]
      nlinarith
    have hle : ‖(x : ℂ) - α‖ ≤ ‖((-x : ℝ) : ℂ) - α‖ := by nlinarith
    exact Real.log_nonpos (div_nonneg hp1.le hp2.le) ((div_le_one hp2).mpr hle)

private theorem hurwitz_complex_factor_bound {H : ℝ[X]} (hH : H ≠ 0) {x : ℝ} (hx : 0 < x)
    (hHx : H.eval x ≠ 0)
    (hAvoid : ∀ α ∈ (H.map (algebraMap ℝ ℂ)).roots, α.re < 0 → x ≠ -α.re) :
    H.eval (-x) ≠ 0 ∧
    Real.log (|H.eval x| / |H.eval (-x)|) ≤
      (((H.map (algebraMap ℝ ℂ)).roots.filter (fun α : ℂ => α.re < 0)).map
        fun α => Real.log ((x + (-α.re)) / |x - (-α.re)|)).sum := by
  classical
  set Hc : ℂ[X] := H.map (algebraMap ℝ ℂ)
  have hHc_ne : Hc ≠ 0 := fun h0 =>
    hH (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa [Hc] using h0))
  have hsplits : Hc.Splits := IsAlgClosed.splits Hc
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
    | empty => intro _ _ _; simp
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
    (hx_mem : ∀ j ∈ range M, δ * Real.exp ((j : ℝ) * h) ∈ Set.Icc δ 1)
    (hH_pos : ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0)
    (hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x|) :
    let negRoots := (H.map (algebraMap ℝ ℂ)).roots.filter (fun α : ℂ => α.re < 0)
    let S_good := (range M) \ negRoots.toFinset.biUnion (fun α => hurwitzBadIdx δ h (-α.re))
    h * ∑ j ∈ S_good, f (δ * Real.exp ((j : ℝ) * h)) ≤ (H.natDegree : ℝ) * (72 / 10) := by
  classical
  intro negRoots S_good
  set Hc : ℂ[X] := H.map (algebraMap ℝ ℂ)
  let x : ℕ → ℝ := fun j => δ * Real.exp ((j : ℝ) * h)
  have hdeg_roots : negRoots.card ≤ H.natDegree := by
    have hHc_deg : Hc.natDegree = H.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective H
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((Polynomial.card_roots' Hc).trans_eq hHc_deg)
  have hsub_root : ∀ α ∈ negRoots, S_good ⊆ (range M) \ hurwitzBadIdx δ h (-α.re) :=
    fun α hα k hk => by
      rw [Finset.mem_sdiff] at hk ⊢
      refine ⟨hk.left, fun hmem => hk.right ?_⟩
      exact Finset.mem_biUnion.mpr ⟨α, Multiset.mem_toFinset.mpr hα, hmem⟩
  have hpt : ∀ j ∈ S_good,
      f (x j) ≤ (negRoots.map fun α => Real.log ((x j + (-α.re)) / |x j - (-α.re)|)).sum := by
    intro j hj
    have hj_Icc := hx_mem j (Finset.mem_sdiff.mp hj).left
    have hHx : H.eval (x j) ≠ 0 := hH_pos (x j) hj_Icc
    have hAvoid_j : ∀ α ∈ Hc.roots, α.re < 0 → x j ≠ -α.re := fun α hα hre =>
      (hurwitz_single_root_sum_le hδ0 hh0 hh1 (by linarith)
        (hsub_root α (Multiset.mem_filter.mpr ⟨hα, hre⟩))).left j hj
    have hfac := hurwitz_complex_factor_bound hH (mul_pos hδ0 (Real.exp_pos _)) hHx hAvoid_j
    have hHneg_pos : 0 < |H.eval (-(x j))| := abs_pos.mpr hfac.left
    have hexp_le : Real.exp (f (x j)) ≤ |H.eval (x j)| / |H.eval (-(x j))| := by
      rw [le_div_iff₀ hHneg_pos]
      have hmul := mul_le_mul_of_nonneg_left (hH_rat (x j) hj_Icc) (Real.exp_pos (f (x j))).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    have hlog_f : f (x j) ≤ Real.log (|H.eval (x j)| / |H.eval (-(x j))|) := by
      rw [← Real.log_exp (f (x j))]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    exact hlog_f.trans hfac.right
  have hswap : ∀ s : Multiset ℂ,
      ∑ j ∈ S_good, (s.map fun α => Real.log ((x j + (-α.re)) / |x j - (-α.re)|)).sum =
        (s.map fun α => ∑ j ∈ S_good, Real.log ((x j + (-α.re)) / |x j - (-α.re)|)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  have hms_le : ∀ s : Multiset ℂ, (∀ α ∈ s, α ∈ negRoots) →
      h * (s.map fun α => ∑ j ∈ S_good, Real.log ((x j + (-α.re)) / |x j - (-α.re)|)).sum ≤
        (s.card : ℝ) * (72 / 10) := fun s => by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons α s ih =>
      intro hs
      have hα_neg : α ∈ negRoots := hs α (Multiset.mem_cons_self α s)
      have hre : α.re < 0 := (Multiset.mem_filter.mp hα_neg).right
      have hroot := (hurwitz_single_root_sum_le hδ0 hh0 hh1 (by linarith)
        (hsub_root α hα_neg)).right
      have ih' := ih (fun β hβ => hs β (Multiset.mem_cons_of_mem hβ))
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Multiset.card_cons]
      cast_linarith [hroot, ih']
  calc h * ∑ j ∈ S_good, f (x j)
      ≤ h * ∑ j ∈ S_good,
          (negRoots.map fun α => Real.log ((x j + (-α.re)) / |x j - (-α.re)|)).sum :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hh0.le
    _ = h * (negRoots.map fun α =>
          ∑ j ∈ S_good, Real.log ((x j + (-α.re)) / |x j - (-α.re)|)).sum := by rw [hswap]
    _ ≤ (negRoots.card : ℝ) * (72 / 10) := hms_le negRoots (fun _ h => h)
    _ ≤ (H.natDegree : ℝ) * (72 / 10) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_roots) (by norm_num)

/-- Master discrete Hurwitz bound: if `H ≠ 0` satisfies `|H(-x)| ≤ exp (-f x) * |H(x)|` on `[δ, 1]`
with `0 ≤ f x ≤ C_f`, then `h * ∑ j ∈ range M, f (δ * exp (j * h))` is bounded by
`2 * H.natDegree * h * C_f + (72 / 10) * H.natDegree` for any `0 < h ≤ 1 / 100`. -/
private theorem hurwitz_discrete_bound {H : ℝ[X]} (hH : H ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ} {C_f : ℝ}
    (hf_nonneg : ∀ x ∈ Set.Icc δ 1, 0 ≤ f x)
    (hf_ub : ∀ x ∈ Set.Icc δ 1, f x ≤ C_f)
    (hH_pos : ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0)
    (hH_rat : ∀ x ∈ Set.Icc δ 1, |H.eval (-x)| ≤ Real.exp (-f x) * |H.eval x|)
    (hh1 : Real.log (1 / δ) / (M : ℝ) ≤ 1 / 100) :
    let h := Real.log (1 / δ) / (M : ℝ)
    h * ∑ j ∈ range M, f (δ * Real.exp ((j : ℝ) * h)) ≤
      2 * (H.natDegree : ℝ) * h * C_f + (H.natDegree : ℝ) * (72 / 10) := by
  classical
  intro h
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hh0 : 0 < h := div_pos hlog_pos hM_pos
  have hC_nonneg : 0 ≤ C_f := (hf_nonneg δ ⟨le_rfl, hδ1.le⟩).trans (hf_ub δ ⟨le_rfl, hδ1.le⟩)
  let x : ℕ → ℝ := fun j => δ * Real.exp ((j : ℝ) * h)
  have hx_mem : ∀ j ∈ range M, x j ∈ Set.Icc δ 1 := fun j hj => by
    have hj_lt : j < M := mem_range.mp hj
    dsimp only [x]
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
      calc δ * Real.exp ((j : ℝ) * h) ≤ δ * Real.exp (Real.log (1 / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hδ0.le
        _ = δ * (1 / δ) := by rw [Real.exp_log (one_div_pos.mpr hδ0)]
        _ = 1 := mul_one_div_cancel hδ0.ne'
  set Hc : ℂ[X] := H.map (algebraMap ℝ ℂ)
  set negRoots := Hc.roots.filter (fun α : ℂ => α.re < 0)
  have hdeg_roots : negRoots.card ≤ H.natDegree := by
    have hHc_deg : Hc.natDegree = H.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective H
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((Polynomial.card_roots' Hc).trans_eq hHc_deg)
  set S_bad : Finset ℕ := negRoots.toFinset.biUnion (fun α => hurwitzBadIdx δ h (-α.re))
  set S_good : Finset ℕ := (range M) \ S_bad
  have hS_bad_card : S_bad.card ≤ 2 * H.natDegree := by
    calc S_bad.card
        ≤ ∑ α ∈ negRoots.toFinset, (hurwitzBadIdx δ h (-α.re)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ negRoots.toFinset, 2 := Finset.sum_le_sum fun α _ => card_hurwitzBadIdx_le _ _ _
      _ = negRoots.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ negRoots.card * 2 := Nat.mul_le_mul_right 2 (Multiset.toFinset_card_le _)
      _ ≤ H.natDegree * 2 := Nat.mul_le_mul_right 2 hdeg_roots
      _ = 2 * H.natDegree := mul_comm _ _
  have hsplit : ∑ j ∈ range M, f (x j) =
      (∑ j ∈ S_good, f (x j)) + ∑ j ∈ (range M) ∩ S_bad, f (x j) := by
    dsimp only [S_good]
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hsplit, mul_add]
  have hbad_sum : h * ∑ j ∈ (range M) ∩ S_bad, f (x j) ≤ 2 * (H.natDegree : ℝ) * h * C_f := by
    have h1 : ∑ j ∈ (range M) ∩ S_bad, f (x j) ≤ (((range M) ∩ S_bad).card : ℝ) * C_f := by
      calc ∑ j ∈ (range M) ∩ S_bad, f (x j)
          ≤ ∑ _j ∈ (range M) ∩ S_bad, C_f :=
            Finset.sum_le_sum fun j hj => hf_ub (x j) (hx_mem j (Finset.mem_inter.mp hj).left)
        _ = (((range M) ∩ S_bad).card : ℝ) * C_f := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((range M) ∩ S_bad).card ≤ 2 * H.natDegree :=
      (Finset.card_le_card Finset.inter_subset_right).trans hS_bad_card
    have h2 : (((range M) ∩ S_bad).card : ℝ) * C_f ≤ (2 * (H.natDegree : ℝ)) * C_f :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hC_nonneg
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hh0.le
    linarith
  have hgood_sum := hurwitz_good_sum_le hH hδ0 hh0 hh1 hx_mem hH_pos hH_rat
  linarith

private theorem div_le_inv_hundred_of_ceil_le {L : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hle : Nat.ceil (100 * L) ≤ M) :
    L / (M : ℝ) ≤ 1 / 100 := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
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

private theorem newman_symm_poly_props {n : ℕ} {p q : ℝ[X]} {ε : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hq0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval x ≠ 0)
    (hε_pos : 0 < ε) (hδ1 : 2 * ε < 1)
    (hall : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x|) - p.eval x / q.eval x| < ε) :
    let H : ℝ[X] := (p * q.comp (-X) + p.comp (-X) * q) + X * (C (2 : ℝ) * (q * q.comp (-X)))
    H ≠ 0 ∧ H.natDegree ≤ 2 * n + 1 ∧
      ∀ x ∈ Set.Icc (2 * ε) 1, 0 < H.eval x ∧ |H.eval (-x)| ≤ (2 * ε / x) * |H.eval x| := by
  intro H
  set A : ℝ[X] := p * q.comp (-X) + p.comp (-X) * q
  set B : ℝ[X] := C (2 : ℝ) * (q * q.comp (-X))
  have hH_eq : H = A + X * B := rfl
  have hH_deg : H.natDegree ≤ 2 * n + 1 := by
    have hA_deg : A.natDegree ≤ 2 * n := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans
          ((Nat.add_le_add hp ((natDegree_comp_neg_X_le q).trans hq)).trans (by omega))
      · exact (Polynomial.natDegree_mul_le).trans
          ((Nat.add_le_add ((natDegree_comp_neg_X_le p).trans hp) hq).trans (by omega))
    have hB_deg : B.natDegree ≤ 2 * n := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add hq ((natDegree_comp_neg_X_le q).trans hq)).trans (by omega))
    have hXB_deg : (X * B).natDegree ≤ 2 * n + 1 :=
      (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add Polynomial.natDegree_X_le hB_deg).trans (by omega))
    rw [hH_eq]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) hXB_deg)
  have hH_props : ∀ x ∈ Set.Icc (2 * ε) 1,
      0 < H.eval x ∧ |H.eval (-x)| ≤ (2 * ε / x) * |H.eval x| := fun x hx => by
    have hx_pos : 0 < x := by linarith [hx.left]
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.left], hx.right⟩
    have hnx_Icc : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.right], by linarith [hx.left]⟩
    have hB_pos : 0 < B.eval x := by
      simp only [B, Polynomial.eval_mul, Polynomial.eval_C, eval_comp_neg_X]
      linarith [eval_mul_eval_neg_pos_of_ne_zero hq0 hx_Icc]
    have hratio : A.eval x / B.eval x =
        (p.eval x / q.eval x + p.eval (-x) / q.eval (-x)) / 2 := by
      simp only [A, B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_comp_neg_X]
      field_simp [hq0 x hx_Icc, hq0 (-x) hnx_Icc]
    have herr : |x - A.eval x / B.eval x| < ε := by
      have h1 : |x - p.eval x / q.eval x| < ε := by
        have := hall x hx_Icc
        rwa [abs_of_pos hx_pos] at this
      have h2 : |x - p.eval (-x) / q.eval (-x)| < ε := by
        have := hall (-x) hnx_Icc
        rwa [abs_neg, abs_of_pos hx_pos] at this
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
    have hHx_eq : H.eval x = B.eval x * (A.eval x / B.eval x + x) := by
      rw [hH_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      field_simp [hB_pos.ne']
    have hHnx_eq : H.eval (-x) = B.eval x * (A.eval x / B.eval x - x) := by
      rw [hH_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hA_ev, hB_ev]
      field_simp [hB_pos.ne']
      ring
    have hlower : x < A.eval x / B.eval x + x := by
      have h1 : x - ε < A.eval x / B.eval x := by linarith [(abs_lt.mp herr).right]
      linarith [hx.left]
    have hHx_pos : 0 < H.eval x := by
      rw [hHx_eq]
      exact mul_pos hB_pos (by linarith)
    refine ⟨hHx_pos, ?_⟩
    rw [abs_of_pos hHx_pos, hHnx_eq, abs_mul, abs_of_pos hB_pos, abs_sub_comm, hHx_eq]
    refine (mul_le_mul_of_nonneg_left herr.le hB_pos.le).trans ?_
    have h4 : ε * x ≤ (2 * ε) * (A.eval x / B.eval x + x) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hx_pos]
    nlinarith
  have hH_ne : H ≠ 0 := by
    intro h0
    have := (hH_props 1 ⟨hδ1.le, le_rfl⟩).left
    simp [h0] at this
  exact ⟨hH_ne, hH_deg, hH_props⟩

private theorem sum_range_cast_real {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ range M, (j : ℝ) = ((M : ℝ) * ((M : ℝ) - 1)) / 2 := by
  have hnat := Finset.sum_range_id M
  have hev : Even (M * (M - 1)) := by
    rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (t + t - 1), by rw [ht]; ring⟩
    · refine ⟨(2 * t + 1) * t, ?_⟩
      rw [ht, show 2 * t + 1 - 1 = 2 * t by omega]
      ring
  obtain ⟨u, hu⟩ := hev
  have hcast : ∑ j ∈ range M, (j : ℝ) = ((∑ j ∈ range M, j : ℕ) : ℝ) := by simp
  rw [hcast, hnat, show M * (M - 1) / 2 = u by omega]
  have hu_r : 2 * (u : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
    rw [← hM1, ← Nat.cast_mul, ← show 2 * u = M * (M - 1) by omega]
    push_cast
    ring
  linarith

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
  set ε := (1 / 2 : ℝ) * Real.exp (-7 * Real.sqrt n)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hε_pos : 0 < ε := by positivity
  set δ := 2 * ε
  have hδ_eq : δ = Real.exp (-7 * Real.sqrt n) := by
    dsimp only [δ, ε]
    ring
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ_eq]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  set H : ℝ[X] := (p * q.comp (-X) + p.comp (-X) * q) + X * (C (2 : ℝ) * (q * q.comp (-X)))
  obtain ⟨hH_ne, hH_deg, hH_props⟩ := newman_symm_poly_props hp hq hq0 hε_pos hδ1 hall
  set L := Real.log (1 / δ)
  have hL_eq : L = 7 * Real.sqrt n := by
    dsimp only [L]
    rw [hδ_eq, one_div, ← Real.exp_neg, Real.log_exp]
    ring
  set M := Nat.ceil (100 * L) + 4 * (2 * n + 1) * Nat.ceil (L ^ 2) + 100
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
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
  have hmain := hurwitz_discrete_bound hH_ne hδ0 hδ1 hM_ge1 hf_nonneg hf_ub
    (fun x hx => (hH_props x hx).left.ne') hH_rat hh1
  set h := L / (M : ℝ)
  have hLHS : h * ∑ j ∈ range M, f (δ * Real.exp ((j : ℝ) * h)) =
      (L ^ 2 / 2) * (1 - 1 / (M : ℝ)) := by
    have hf_val : ∀ j ∈ range M, f (δ * Real.exp ((j : ℝ) * h)) = (j : ℝ) * h := fun j _ => by
      dsimp only [f]
      rw [mul_div_cancel_left₀ _ hδ0.ne', Real.log_exp]
    rw [Finset.sum_congr rfl hf_val, ← Finset.sum_mul, sum_range_cast_real hM_ge1]
    dsimp only [h]
    field_simp [hM_pos.ne']
  dsimp only at hmain
  change h * ∑ j ∈ range M, f (δ * Real.exp ((j : ℝ) * h)) ≤
    2 * (H.natDegree : ℝ) * h * L + (H.natDegree : ℝ) * (72 / 10) at hmain
  rw [hLHS] at hmain
  have hL2 : L ^ 2 = 49 * (n : ℝ) := by
    rw [hL_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
  have hM_ge_quad : (4 * (2 * (n : ℝ) + 1)) * L ^ 2 ≤ (M : ℝ) := by
    have hceil : L ^ 2 ≤ (Nat.ceil (L ^ 2) : ℝ) := Nat.le_ceil _
    have hle : 4 * (2 * n + 1) * Nat.ceil (L ^ 2) ≤ M := by omega
    cast_nlinarith [hceil, hle]
  have hrem1 : (L ^ 2 / 2) * (1 / (M : ℝ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ hM_pos]
    cast_nlinarith [hM_ge_quad, hn]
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
  have h1_mem : 1 / (2 : ℝ) ^ m ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 1 := by
    rw [abs_one]
    exact ⟨(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)), le_rfl⟩
  have hneg1_mem : 1 / (2 : ℝ) ^ m ≤ |(-1 : ℝ)| ∧ |(-1 : ℝ)| ≤ 1 := by
    simpa [abs_neg] using h1_mem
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

private theorem zolotarev_poly_props {d : ℕ} {δ ε : ℝ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε_lt1 : ε < 1)
    (hq0 : ∀ x : ℝ, (δ ≤ |x| ∧ |x| ≤ 1) → q.eval x ≠ 0)
    (hall : ∀ x : ℝ, (δ ≤ |x| ∧ |x| ≤ 1) → |(SignType.sign x : ℝ) - p.eval x / q.eval x| < ε) :
    let H : ℝ[X] := (q + p) * (q - p).comp (-X)
    H ≠ 0 ∧ H.natDegree ≤ 2 * d ∧
      ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0 ∧ |H.eval (-x)| ≤ ε ^ 2 * |H.eval x| := by
  intro H
  have hH_deg : H.natDegree ≤ 2 * d := by
    have h1 : (q + p).natDegree ≤ d := (Polynomial.natDegree_add_le _ _).trans (max_le hq hp)
    have h2 : ((q - p).comp (-X)).natDegree ≤ d :=
      (natDegree_comp_neg_X_le _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le hq hp))
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hH_props : ∀ x ∈ Set.Icc δ 1, H.eval x ≠ 0 ∧ |H.eval (-x)| ≤ ε ^ 2 * |H.eval x| :=
    fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le hδ0 hx.left
      have hx_dom : δ ≤ |x| ∧ |x| ≤ 1 := by
        rw [abs_of_pos hx_pos]
        exact hx
      have hnx_dom : δ ≤ |-x| ∧ |-x| ≤ 1 := by rwa [abs_neg]
      have hqx := hq0 x hx_dom
      have hqnx := hq0 (-x) hnx_dom
      have hqx_pos : 0 < |q.eval x| := abs_pos.mpr hqx
      have hqnx_pos : 0 < |q.eval (-x)| := abs_pos.mpr hqnx
      have herr_pos : |1 - p.eval x / q.eval x| < ε := by
        have := hall x hx_dom
        rwa [sign_pos hx_pos, SignType.coe_one] at this
      have herr_neg : |-1 - p.eval (-x) / q.eval (-x)| < ε := by
        have := hall (-x) hnx_dom
        rwa [sign_neg (neg_lt_zero.mpr hx_pos), SignType.coe_neg_one] at this
      have hqp_sub : |q.eval x - p.eval x| < ε * |q.eval x| := by
        have h1 : |q.eval x - p.eval x| = |1 - p.eval x / q.eval x| * |q.eval x| := by
          rw [← abs_mul]
          congr 1
          field_simp [hqx]
        rw [h1]
        exact mul_lt_mul_of_pos_right herr_pos hqx_pos
      have hqp_add : (2 - ε) * |q.eval x| < |q.eval x + p.eval x| := by
        have h1 : |q.eval x + p.eval x| = |1 + p.eval x / q.eval x| * |q.eval x| := by
          rw [← abs_mul]
          congr 1
          field_simp [hqx]
        have h2 : 2 - ε < |1 + p.eval x / q.eval x| := by
          have := (abs_lt.mp herr_pos).right
          rw [abs_of_pos (by linarith)]
          linarith
        rw [h1]
        exact mul_lt_mul_of_pos_right h2 hqx_pos
      have hqpn_add : |q.eval (-x) + p.eval (-x)| < ε * |q.eval (-x)| := by
        have h1 : |q.eval (-x) + p.eval (-x)| =
            |-1 - p.eval (-x) / q.eval (-x)| * |q.eval (-x)| := by
          rw [← abs_mul, ← abs_neg ((-1 - p.eval (-x) / q.eval (-x)) * q.eval (-x))]
          congr 1
          field_simp [hqnx]
          ring
        rw [h1]
        exact mul_lt_mul_of_pos_right herr_neg hqnx_pos
      have hqpn_sub : (2 - ε) * |q.eval (-x)| < |q.eval (-x) - p.eval (-x)| := by
        have h1 : |q.eval (-x) - p.eval (-x)| =
            |1 - p.eval (-x) / q.eval (-x)| * |q.eval (-x)| := by
          rw [← abs_mul]
          congr 1
          field_simp [hqnx]
        have h2 : 2 - ε < |1 - p.eval (-x) / q.eval (-x)| := by
          have := (abs_lt.mp herr_neg).left
          rw [abs_of_pos (by linarith)]
          linarith
        rw [h1]
        exact mul_lt_mul_of_pos_right h2 hqnx_pos
      have hHx_abs : |H.eval x| = |q.eval x + p.eval x| * |q.eval (-x) - p.eval (-x)| := by
        simp only [H, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          eval_comp_neg_X, abs_mul]
      have hHnx_abs : |H.eval (-x)| = |q.eval (-x) + p.eval (-x)| * |q.eval x - p.eval x| := by
        simp only [H, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          eval_comp_neg_X, neg_neg, abs_mul]
      have hHx_lb : (2 - ε) ^ 2 * (|q.eval x| * |q.eval (-x)|) < |H.eval x| := by
        rw [hHx_abs]
        have hmul := mul_lt_mul'' hqp_add hqpn_sub (mul_nonneg (by linarith) hqx_pos.le)
          (mul_nonneg (by linarith) hqnx_pos.le)
        linarith
      refine ⟨abs_pos.mp (lt_of_le_of_lt (by positivity) hHx_lb), ?_⟩
      have hHnx_ub : |H.eval (-x)| < ε ^ 2 * (|q.eval x| * |q.eval (-x)|) := by
        rw [hHnx_abs]
        have hmul := mul_lt_mul'' hqpn_add hqp_sub (abs_nonneg _) (abs_nonneg _)
        linarith
      have h1lt2e : (1 : ℝ) < (2 - ε) ^ 2 := by nlinarith
      have hqq_le : |q.eval x| * |q.eval (-x)| ≤ |H.eval x| := by
        nlinarith [mul_pos hqx_pos hqnx_pos]
      nlinarith [sq_nonneg ε]
  have hH_ne : H ≠ 0 := by
    intro h0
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
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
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
  set H : ℝ[X] := (q + p) * (q - p).comp (-X)
  obtain ⟨hH_ne, hH_deg, hH_props⟩ :=
    zolotarev_poly_props hp hq hδ0 hδ1 hε_lt1 hq0 hall
  set L := Real.log (1 / δ)
  have hL_eq : L = (m : ℝ) * Real.log 2 := by
    dsimp only [L, δ]
    rw [one_div_one_div, Real.log_pow]
  have hL_pos : 0 < L := by
    rw [hL_eq]
    exact mul_pos hm_pos (by linarith [Real.log_two_gt_d9])
  set C_f := 22 * (d : ℝ) / (m : ℝ)
  have hC_pos : 0 < C_f := by positivity
  set M := Nat.ceil (100 * L) + Nat.ceil (10 * (2 * d : ℝ) * L * C_f) + 100
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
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
  dsimp only at hmain
  change (L / (M : ℝ)) * ∑ _j ∈ range M, C_f ≤
    2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f + (H.natDegree : ℝ) * (72 / 10) at hmain
  rw [hLHS] at hmain
  have hrem : 2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f ≤ 1 / 5 := by
    have h1 : 10 * (2 * (d : ℝ)) * L * C_f ≤ (M : ℝ) := by
      have ha : 10 * (2 * (d : ℝ)) * L * C_f ≤
          (Nat.ceil (10 * (2 * (d : ℝ)) * L * C_f) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (10 * (2 * (d : ℝ)) * L * C_f) ≤ M := by omega
      cast_linarith [ha, hle]
    have hre : 2 * (H.natDegree : ℝ) * (L / (M : ℝ)) * C_f =
        (2 * (H.natDegree : ℝ) * L * C_f) / (M : ℝ) := by ring
    rw [hre, div_le_iff₀ hM_pos]
    cast_nlinarith [h1, hH_deg]
  have hlog2 := Real.log_two_gt_d9
  cast_nlinarith [hmain, hrem, hH_deg, hd1, hlog2]

/-! ### 5. Bernstein–de la Vallée Poussin polynomial lower bound on `|x|` -/

private noncomputable def fejerKernel (K : ℕ) (φ : ℝ) : ℝ :=
  1 + 2 * ∑ m ∈ Ico 1 K, (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * φ)

private theorem sum_cos_sub_eq_fejer (K : ℕ) (φ : ℝ) :
    ∑ a ∈ range K, ∑ b ∈ range K, Real.cos (((a : ℝ) - (b : ℝ)) * φ) =
      (K : ℝ) + 2 * ∑ m ∈ Ico 1 K, ((K - m : ℕ) : ℝ) * Real.cos ((m : ℝ) * φ) := by
  have hdiag : ∀ a ∈ range K,
      ∑ b ∈ range K, Real.cos (((a : ℝ) - (b : ℝ)) * φ) =
        1 + (∑ b ∈ (range K).filter (· < a), Real.cos (((a : ℝ) - (b : ℝ)) * φ)) +
          ∑ b ∈ (range K).filter (a < ·), Real.cos (((a : ℝ) - (b : ℝ)) * φ) := by
    intro a ha
    have hpart : range K = insert a ((range K).filter (· < a) ∪ (range K).filter (a < ·)) := by
      ext b
      simp only [mem_range, mem_insert, mem_union, mem_filter]
      have haK : a < K := mem_range.mp ha
      omega
    have hnot : a ∉ (range K).filter (· < a) ∪ (range K).filter (a < ·) := by simp
    have hdisj : Disjoint ((range K).filter (· < a)) ((range K).filter (a < ·)) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      simp only [mem_filter] at h1 h2
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnot, Finset.sum_union hdisj, sub_self, zero_mul, Real.cos_zero,
      add_assoc]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsym : ∑ a ∈ range K, ∑ b ∈ (range K).filter (a < ·),
        Real.cos (((a : ℝ) - (b : ℝ)) * φ) =
      ∑ a ∈ range K, ∑ b ∈ (range K).filter (· < a),
        Real.cos (((a : ℝ) - (b : ℝ)) * φ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.snd, p.fst⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_range, mem_filter] at hp ⊢
      exact ⟨hp.right.left, hp.left, hp.right.right⟩
    · intro p₁ _ p₂ _ heq
      cases p₁
      cases p₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      ext <;> simp [heq.left, heq.right]
    · intro q hq
      simp only [mem_sigma, mem_range, mem_filter] at hq
      refine ⟨⟨q.snd, q.fst⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_range, mem_filter]
      exact ⟨hq.right.left, hq.left, hq.right.right⟩
    · intro p _
      dsimp only
      rw [← Real.cos_neg]
      congr 1
      ring
  have hlower : ∑ a ∈ range K, ∑ b ∈ (range K).filter (· < a),
        Real.cos (((a : ℝ) - (b : ℝ)) * φ) =
      ∑ m ∈ Ico 1 K, ((K - m : ℕ) : ℝ) * Real.cos ((m : ℝ) * φ) := by
    have h1 : ∑ m ∈ Ico 1 K, ((K - m : ℕ) : ℝ) * Real.cos ((m : ℝ) * φ) =
        ∑ m ∈ Ico 1 K, ∑ _b ∈ range (K - m), Real.cos ((m : ℝ) * φ) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.fst - p.snd, p.snd⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_range, mem_filter, mem_Ico] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [mem_sigma, mem_range, mem_filter] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      have hb : b₁ = b₂ := heq.right
      have ha : a₁ = a₂ := by omega
      subst ha
      subst hb
      rfl
    · intro q hq
      rcases q with ⟨m, b⟩
      simp only [mem_sigma, mem_Ico, mem_range] at hq
      refine ⟨⟨m + b, b⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_range, mem_filter]
        omega
      · simp only [Sigma.mk.injEq, heq_eq_eq]
        exact ⟨by omega, trivial⟩
    · intro p hp
      simp only [mem_sigma, mem_range, mem_filter] at hp
      dsimp only
      rw [Nat.cast_sub hp.right.right.le]
  rw [hsym, hlower]
  ring

private theorem fejerKernel_nonneg {K : ℕ} (hK : 1 ≤ K) (φ : ℝ) :
    0 ≤ fejerKernel K φ := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  suffices hmul : (K : ℝ) * fejerKernel K φ =
      (∑ j ∈ range K, Real.cos ((j : ℝ) * φ)) ^ 2 +
        (∑ j ∈ range K, Real.sin ((j : ℝ) * φ)) ^ 2 by
    have hsq : 0 ≤ (K : ℝ) * fejerKernel K φ := by
      rw [hmul]
      positivity
    exact nonneg_of_mul_nonneg_right hsq hK_pos
  have hexp :
      (∑ j ∈ range K, Real.cos ((j : ℝ) * φ)) ^ 2 +
        (∑ j ∈ range K, Real.sin ((j : ℝ) * φ)) ^ 2 =
      ∑ a ∈ range K, ∑ b ∈ range K, Real.cos (((a : ℝ) - (b : ℝ)) * φ) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sub_mul, Real.cos_sub]
  rw [hexp, sum_cos_sub_eq_fejer]
  dsimp only [fejerKernel]
  rw [mul_add, mul_one, ← mul_assoc, mul_comm (K : ℝ) 2, mul_assoc, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmK : m ≤ K := (mem_Ico.mp hm).right.le
  rw [Nat.cast_sub hmK]
  field_simp [hK_pos.ne']

private noncomputable def vpKernel (M : ℕ) (θ : ℝ) : ℝ :=
  2 * fejerKernel (2 * M) (2 * θ - Real.pi) - fejerKernel M (2 * θ - Real.pi)

private theorem vpKernel_expand {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) :
    vpKernel M θ = 1 +
      2 * (∑ m ∈ Ico 1 M, (-1 : ℝ) ^ m * Real.cos (2 * (m : ℝ) * θ)) +
      2 * (∑ m ∈ Ico M (2 * M),
        (-1 : ℝ) ^ m * (2 - (m : ℝ) / (M : ℝ)) * Real.cos (2 * (m : ℝ) * θ)) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hcos_shift : ∀ m : ℕ,
      Real.cos ((m : ℝ) * (2 * θ - Real.pi)) = (-1 : ℝ) ^ m * Real.cos (2 * (m : ℝ) * θ) := by
    intro m
    rw [mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero]
    ring_nf
  dsimp only [vpKernel, fejerKernel]
  rw [← Finset.Ico_union_Ico_eq_Ico hM (by omega : M ≤ 2 * M),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 M (2 * M))]
  have hsimp1 : ∀ m ∈ Ico 1 M,
      2 * (2 * ((1 - (m : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.cos ((m : ℝ) * (2 * θ - Real.pi)))) -
        2 * ((1 - (m : ℝ) / (M : ℝ)) * Real.cos ((m : ℝ) * (2 * θ - Real.pi))) =
      2 * ((-1 : ℝ) ^ m * Real.cos (2 * (m : ℝ) * θ)) := fun m _ => by
    rw [hcos_shift m]
    push_cast
    field_simp [hM_pos.ne']
    ring
  have hsimp2 : ∀ m ∈ Ico M (2 * M),
      2 * (2 * ((1 - (m : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.cos ((m : ℝ) * (2 * θ - Real.pi)))) =
      2 * ((-1 : ℝ) ^ m * (2 - (m : ℝ) / (M : ℝ)) * Real.cos (2 * (m : ℝ) * θ)) := fun m _ => by
    rw [hcos_shift m]
    push_cast
    field_simp [hM_pos.ne']
  have hlin : 2 * (1 + 2 * ((∑ m ∈ Ico 1 M, (1 - (m : ℝ) / ((2 * M : ℕ) : ℝ)) *
        Real.cos ((m : ℝ) * (2 * θ - Real.pi))) +
      ∑ m ∈ Ico M (2 * M), (1 - (m : ℝ) / ((2 * M : ℕ) : ℝ)) *
        Real.cos ((m : ℝ) * (2 * θ - Real.pi)))) -
      (1 + 2 * ∑ m ∈ Ico 1 M, (1 - (m : ℝ) / (M : ℝ)) * Real.cos ((m : ℝ) * (2 * θ - Real.pi))) =
      1 + (∑ m ∈ Ico 1 M,
        (2 * (2 * ((1 - (m : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.cos ((m : ℝ) * (2 * θ - Real.pi)))) -
          2 * ((1 - (m : ℝ) / (M : ℝ)) * Real.cos ((m : ℝ) * (2 * θ - Real.pi))))) +
      ∑ m ∈ Ico M (2 * M),
        2 * (2 * ((1 - (m : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.cos ((m : ℝ) * (2 * θ - Real.pi)))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hlin, Finset.sum_congr rfl hsimp1, Finset.sum_congr rfl hsimp2,
    ← Finset.mul_sum, ← Finset.mul_sum]

private theorem mul_vpKernel_expand {M : ℕ} (hM : 1 ≤ M) (c θ : ℝ) :
    c * vpKernel M θ = c +
      (∑ m ∈ Ico 1 M, (2 * (-1 : ℝ) ^ m) * (c * Real.cos (2 * (m : ℝ) * θ))) +
      ∑ m ∈ Ico M (2 * M),
        (2 * (-1 : ℝ) ^ m * (2 - (m : ℝ) / (M : ℝ))) * (c * Real.cos (2 * (m : ℝ) * θ)) := by
  rw [vpKernel_expand hM, mul_add, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def midAngle (L j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / (4 * (L : ℝ))

private theorem sum_cos_midpoint_telescope (N : ℕ) (α : ℝ) (hsin : Real.sin (α / 2) ≠ 0) :
    ∑ j ∈ range N, Real.cos ((2 * (j : ℝ) + 1) * (α / 2)) =
      Real.sin ((N : ℝ) * α) / (2 * Real.sin (α / 2)) := by
  have hden : 2 * Real.sin (α / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin
  rw [eq_div_iff hden, Finset.sum_mul]
  have hterm : ∀ j : ℕ, Real.cos ((2 * (j : ℝ) + 1) * (α / 2)) * (2 * Real.sin (α / 2)) =
      Real.sin (((j + 1 : ℕ) : ℝ) * α) - Real.sin ((j : ℝ) * α) := fun j => by
    have h1 := Real.sin_add ((j : ℝ) * α + α / 2) (α / 2)
    have h2 := Real.sin_sub ((j : ℝ) * α + α / 2) (α / 2)
    have ha : (j : ℝ) * α + α / 2 + α / 2 = ((j + 1 : ℕ) : ℝ) * α := by
      push_cast
      ring
    have hb : (j : ℝ) * α + α / 2 - α / 2 = (j : ℝ) * α := by ring
    have hc : (j : ℝ) * α + α / 2 = (2 * (j : ℝ) + 1) * (α / 2) := by ring
    rw [ha, hc] at h1
    rw [hb, hc] at h2
    linarith
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun j : ℕ => Real.sin ((j : ℝ) * α)) N, Nat.cast_zero, zero_mul,
    Real.sin_zero, sub_zero]

private theorem sum_midpoint_cos_mul_eq {L N : ℕ} {c : ℝ} (hL : 1 ≤ L) (hc0 : 0 < c)
    (hc_lt : c < 4 * (L : ℝ)) :
    ∑ j ∈ range N, Real.cos (c * midAngle L j) =
      Real.sin ((N : ℝ) * (c * Real.pi / (2 * (L : ℝ)))) /
        (2 * Real.sin (c * Real.pi / (4 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set α := c * Real.pi / (2 * (L : ℝ))
  have hα_half : α / 2 = c * Real.pi / (4 * (L : ℝ)) := by
    dsimp only [α]
    ring
  have hα_pos : 0 < α / 2 := by
    rw [hα_half]
    positivity
  have hα_lt : α / 2 < Real.pi := by
    rw [hα_half, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (α / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).ne'
  have heq : ∀ j ∈ range N, Real.cos (c * midAngle L j) = Real.cos ((2 * (j : ℝ) + 1) * (α / 2)) :=
    fun j _ => by
      congr 1
      rw [hα_half]
      dsimp only [midAngle]
      ring
  rw [Finset.sum_congr rfl heq, sum_cos_midpoint_telescope N α hsin_ne, hα_half]

private theorem sum_midpoint_cos_even_zero {L r : ℕ} (hr1 : 1 ≤ r) (hrL : r < 2 * L) :
    ∑ j ∈ range (2 * L), Real.cos (2 * (r : ℝ) * midAngle L j) = 0 := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [sum_midpoint_cos_mul_eq (by omega) (by positivity) (by cast_linarith [hrL])]
  have hsin0 : Real.sin (((2 * L : ℕ) : ℝ) * (2 * (r : ℝ) * Real.pi / (2 * (L : ℝ)))) = 0 := by
    have hmul : ((2 * L : ℕ) : ℝ) * (2 * (r : ℝ) * Real.pi / (2 * (L : ℝ))) =
        ((2 * r : ℕ) : ℝ) * Real.pi := by
      push_cast
      field_simp [hL_pos.ne']
    rw [hmul, Real.sin_nat_mul_pi]
  rw [hsin0, zero_div]

private theorem sum_midpoint_fejer_eq {L K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ 2 * L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), fejerKernel K (2 * midAngle L j - Real.pi) = 1 := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hcos_shift : ∀ m : ℕ, ∀ j : ℕ,
      Real.cos ((m : ℝ) * (2 * midAngle L j - Real.pi)) =
        (-1 : ℝ) ^ m * Real.cos (2 * (m : ℝ) * midAngle L j) := fun m j => by
    rw [mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero]
    ring_nf
  simp only [fejerKernel]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∑ m ∈ Ico 1 K, ∑ j ∈ range (2 * L),
      (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * (2 * midAngle L j - Real.pi)) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Ico.mp hm).left
    have hmK : m < K := (mem_Ico.mp hm).right
    have heq : ∀ j ∈ range (2 * L),
        (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * (2 * midAngle L j - Real.pi)) =
          ((1 - (m : ℝ) / (K : ℝ)) * (-1 : ℝ) ^ m) * Real.cos (2 * (m : ℝ) * midAngle L j) := by
      intro j _
      rw [hcos_shift m j]
      ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, sum_midpoint_cos_even_zero hm1 (by omega),
      mul_zero]
  rw [hzero, mul_zero, add_zero]
  push_cast
  field_simp [hL_pos.ne']

private theorem sum_midpoint_cos_orth {L M k r : ℕ} (hk : k < M) (hr : r < 2 * M)
    (hML : 2 * M ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (r : ℝ) * midAngle L j) =
      if k = r then (if k = 0 then 1 else 1 / 2) else 0 := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hprod : ∀ j ∈ range (2 * L),
      Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (r : ℝ) * midAngle L j) =
        (Real.cos (2 * ((k + r : ℕ) : ℝ) * midAngle L j) +
          Real.cos (2 * ((if k ≤ r then r - k else k - r : ℕ) : ℝ) * midAngle L j)) / 2 := by
    intro j _
    have h1 := Real.cos_add (2 * (k : ℝ) * midAngle L j) (2 * (r : ℝ) * midAngle L j)
    have h2 := Real.cos_sub (2 * (k : ℝ) * midAngle L j) (2 * (r : ℝ) * midAngle L j)
    have hadd : 2 * (k : ℝ) * midAngle L j + 2 * (r : ℝ) * midAngle L j =
        2 * ((k + r : ℕ) : ℝ) * midAngle L j := by
      push_cast
      ring
    rw [hadd] at h1
    by_cases hkr : k ≤ r
    · simp only [hkr, ↓reduceIte]
      have hsub : Real.cos (2 * (k : ℝ) * midAngle L j - 2 * (r : ℝ) * midAngle L j) =
          Real.cos (2 * ((r - k : ℕ) : ℝ) * midAngle L j) := by
        rw [← Real.cos_neg]
        congr 1
        rw [Nat.cast_sub hkr]
        ring
      rw [hsub] at h2
      linarith
    · simp only [hkr, ↓reduceIte]
      have hsub : 2 * (k : ℝ) * midAngle L j - 2 * (r : ℝ) * midAngle L j =
          2 * ((k - r : ℕ) : ℝ) * midAngle L j := by
        rw [Nat.cast_sub (by omega)]
        ring
      rw [hsub] at h2
      linarith
  rw [Finset.sum_congr rfl hprod, ← Finset.sum_div, Finset.sum_add_distrib]
  have hsum1 : ∑ j ∈ range (2 * L), Real.cos (2 * ((k + r : ℕ) : ℝ) * midAngle L j) =
      if k + r = 0 then (2 * (L : ℝ)) else 0 := by
    split_ifs with h0
    · rw [h0]
      simp
    · exact sum_midpoint_cos_even_zero (by omega) (by omega)
  have hsum2 : ∑ j ∈ range (2 * L),
        Real.cos (2 * ((if k ≤ r then r - k else k - r : ℕ) : ℝ) * midAngle L j) =
      if k = r then (2 * (L : ℝ)) else 0 := by
    by_cases hkr : k = r
    · subst hkr
      simp
    · simp only [hkr, ↓reduceIte]
      by_cases hle : k ≤ r
      · simp only [hle, ↓reduceIte]
        exact sum_midpoint_cos_even_zero (by omega) (by omega)
      · simp only [hle, ↓reduceIte]
        exact sum_midpoint_cos_even_zero (by omega) (by omega)
  rw [hsum1, hsum2]
  by_cases hkr : k = r
  · subst hkr
    by_cases hk0 : k = 0
    · subst hk0
      simp only [add_zero, ↓reduceIte]
      field_simp [hL_pos.ne']
      ring
    · have hne0 : ¬ k + k = 0 := by omega
      simp only [hne0, ↓reduceIte, hk0]
      field_simp [hL_pos.ne']
      ring
  · have hne0 : ¬ k + r = 0 := by omega
    simp only [hne0, hkr, ↓reduceIte, add_zero, zero_div, mul_zero]

private theorem sum_midpoint_cos_mul_vp {L M k : ℕ} (hM : 1 ≤ M) (hk : k < M) (hML : 2 * M ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        Real.cos (2 * (k : ℝ) * midAngle L j) * vpKernel M (midAngle L j) = (-1 : ℝ) ^ k := by
  simp_rw [mul_vpKernel_expand hM]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  have hterm0 : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), Real.cos (2 * (k : ℝ) * midAngle L j) =
      if k = 0 then 1 else 0 := by
    have h0 := sum_midpoint_cos_orth (L := L) (M := M) (k := k) (r := 0) hk (by omega) hML
    by_cases hk0 : k = 0
    · subst hk0
      simpa using h0
    · simpa [hk0] using h0
  have hterm1 : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), ∑ m ∈ Ico 1 M,
        (2 * (-1 : ℝ) ^ m) *
          (Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j)) =
      if k = 0 then 0 else (-1 : ℝ) ^ k := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hinner : ∀ m ∈ Ico 1 M,
        (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), (2 * (-1 : ℝ) ^ m) *
            (Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j)) =
          if k = m then (-1 : ℝ) ^ m else 0 := fun m hm => by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (2 * (L : ℝ))), mul_assoc,
        sum_midpoint_cos_orth hk (by have := (mem_Ico.mp hm).right; omega) hML]
      have hm1 : 1 ≤ m := (mem_Ico.mp hm).left
      by_cases hkm : k = m
      · subst hkm
        have hne : ¬ k = 0 := by omega
        simp only [hne, ↓reduceIte]
        ring
      · simp [hkm]
    rw [Finset.sum_congr rfl hinner]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Ico.mp hm).left
      simp [show ¬ 0 = m by omega]
    · simp only [hk0, ↓reduceIte]
      have hk_mem : k ∈ Ico 1 M := mem_Ico.mpr ⟨by omega, hk⟩
      rw [Finset.sum_eq_single k (fun m _ hne => by simp [Ne.symm hne])
        (fun h => absurd hk_mem h)]
      simp
  have hterm2 : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), ∑ m ∈ Ico M (2 * M),
        (2 * (-1 : ℝ) ^ m * (2 - (m : ℝ) / (M : ℝ))) *
          (Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j)) = 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (2 * (L : ℝ))), mul_assoc,
      sum_midpoint_cos_orth hk (mem_Ico.mp hm).right hML]
    have hmM : M ≤ m := (mem_Ico.mp hm).left
    simp [show ¬ k = m by omega]
  rw [hterm0, hterm1, hterm2]
  split_ifs with hk0
  · subst hk0
    simp
  · ring

private theorem even_pow_cos_expansion (k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ θ : ℝ,
      (Real.cos θ) ^ (2 * k) = ∑ r ∈ range (k + 1), c r * Real.cos (2 * (r : ℝ) * θ) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun θ => by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    have hcos2 : ∀ θ : ℝ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := fun θ => by
      have := Real.cos_two_mul θ
      linarith
    have hstep : ∀ r : ℕ, ∃ a : ℕ → ℝ, ∀ θ : ℝ,
        Real.cos (2 * (r : ℝ) * θ) * ((1 + Real.cos (2 * θ)) / 2) =
          ∑ j ∈ range (r + 2), a j * Real.cos (2 * (j : ℝ) * θ) := fun r => by
      cases r with
      | zero =>
        refine ⟨fun j => if j = 0 then 1 / 2 else if j = 1 then 1 / 2 else 0, fun θ => ?_⟩
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        simp
        ring
      | succ s =>
        refine ⟨fun j =>
          if j = s then 1 / 4 else if j = s + 1 then 1 / 2 else if j = s + 2 then 1 / 4 else 0,
          fun θ => ?_⟩
        have hsum : ∑ j ∈ range (s + 3),
            (if j = s then (1 / 4 : ℝ) else if j = s + 1 then 1 / 2
              else if j = s + 2 then 1 / 4 else 0) * Real.cos (2 * (j : ℝ) * θ) =
            (1 / 4) * Real.cos (2 * (s : ℝ) * θ) +
            (1 / 2) * Real.cos (2 * ((s + 1 : ℕ) : ℝ) * θ) +
            (1 / 4) * Real.cos (2 * ((s + 2 : ℕ) : ℝ) * θ) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          have h0 : ∑ j ∈ range s,
              (if j = s then (1 / 4 : ℝ) else if j = s + 1 then 1 / 2
                else if j = s + 2 then 1 / 4 else 0) * Real.cos (2 * (j : ℝ) * θ) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hlt : j < s := mem_range.mp hj
            simp [show j ≠ s by omega, show j ≠ s + 1 by omega, show j ≠ s + 2 by omega]
          rw [h0, zero_add]
          simp only [↓reduceIte, show s + 1 ≠ s by omega, show s + 2 ≠ s by omega,
            show s + 2 ≠ s + 1 by omega]
        rw [hsum]
        have h1 := Real.cos_add (2 * ((s + 1 : ℕ) : ℝ) * θ) (2 * θ)
        have h2 := Real.cos_sub (2 * ((s + 1 : ℕ) : ℝ) * θ) (2 * θ)
        have ha : 2 * ((s + 1 : ℕ) : ℝ) * θ + 2 * θ = 2 * ((s + 2 : ℕ) : ℝ) * θ := by
          push_cast
          ring
        have hb : 2 * ((s + 1 : ℕ) : ℝ) * θ - 2 * θ = 2 * (s : ℝ) * θ := by
          push_cast
          ring
        rw [ha] at h1
        rw [hb] at h2
        linarith
    choose A hA using hstep
    refine ⟨fun j => ∑ r ∈ range (m + 1), if j < r + 2 then c r * A r j else 0, fun θ => ?_⟩
    have hpow : Real.cos θ ^ (2 * (m + 1)) = Real.cos θ ^ (2 * m) * Real.cos θ ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow, hc θ, hcos2 θ, Finset.sum_mul]
    have hterm : ∀ r ∈ range (m + 1),
        c r * Real.cos (2 * (r : ℝ) * θ) * ((1 + Real.cos (2 * θ)) / 2) =
          ∑ j ∈ range (m + 2),
            (if j < r + 2 then c r * A r j else 0) * Real.cos (2 * (j : ℝ) * θ) := fun r hr => by
      rw [mul_assoc, hA r θ, Finset.mul_sum]
      have hsub : range (r + 2) ⊆ range (m + 2) :=
        Finset.range_mono (by have := mem_range.mp hr; omega)
      rw [← Finset.sum_subset hsub (fun j _ hjnot => by
        have hge : ¬ j < r + 2 := fun h => hjnot (mem_range.mpr h)
        simp [hge])]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mem_range.mp hj, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]

private theorem sum_midpoint_even_poly_mul_vp {L n : ℕ} {q : ℝ[X]}
    (heven : q.comp (-X) = q) (hdeg : q.natDegree ≤ n) (hL : 2 * (n / 2 + 1) ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        q.eval (Real.cos (midAngle L j)) * vpKernel (n / 2 + 1) (midAngle L j) = q.eval 0 := by
  set M := n / 2 + 1
  have hM : 1 ≤ M := by omega
  have hodd_zero : ∀ k : ℕ, Odd k → q.coeff k = 0 := fun k hk => by
    have h1 := congrArg (fun r => r.coeff k) heven
    rw [coeff_comp_neg_X, hk.neg_one_pow] at h1
    linarith
  have hq_even_sum : ∀ x : ℝ, q.eval x = ∑ k ∈ range M, q.coeff (2 * k) * x ^ (2 * k) := fun x => by
    rw [Polynomial.eval_eq_sum_range' (show q.natDegree < 2 * M by omega)]
    have hsplit : range (2 * M) =
        (range M).image (2 * ·) ∪ (range M).image (fun k => 2 * k + 1) := by
      ext j
      simp only [mem_range, mem_union, mem_image]
      constructor
      · intro hj
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Or.inl ⟨t, by omega, by omega⟩
        · exact Or.inr ⟨t, by omega, by omega⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> omega
    have hdisj : Disjoint ((range M).image (2 * ·)) ((range M).image (fun k => 2 * k + 1)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨a, _, rfl⟩ := h1
      obtain ⟨b, _, hab⟩ := h2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => by omega),
      Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hodd_sum : ∑ k ∈ range M, q.coeff (2 * k + 1) * x ^ (2 * k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hodd_zero (2 * k + 1) ⟨k, rfl⟩, zero_mul]
    rw [hodd_sum, add_zero]
  have hbasis : ∀ k < M,
      (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          Real.cos (midAngle L j) ^ (2 * k) * vpKernel M (midAngle L j) =
        (0 : ℝ) ^ (2 * k) := fun k hk => by
    obtain ⟨c, hc⟩ := even_pow_cos_expansion k
    have h0 : (0 : ℝ) ^ (2 * k) = ∑ r ∈ range (k + 1), c r * (-1 : ℝ) ^ r := by
      have h := hc (Real.pi / 2)
      rw [Real.cos_pi_div_two] at h
      rw [h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show 2 * (r : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]
    rw [h0]
    simp_rw [hc]
    have hswap : ∑ j ∈ range (2 * L),
          (∑ r ∈ range (k + 1), c r * Real.cos (2 * (r : ℝ) * midAngle L j)) *
            vpKernel M (midAngle L j) =
        ∑ r ∈ range (k + 1), c r * ∑ j ∈ range (2 * L),
          Real.cos (2 * (r : ℝ) * midAngle L j) * vpKernel M (midAngle L j) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← mul_assoc, mul_comm (1 / (2 * (L : ℝ))), mul_assoc,
      sum_midpoint_cos_mul_vp hM (by have := mem_range.mp hr; omega) hL]
  rw [hq_even_sum 0]
  simp_rw [hq_even_sum]
  have hswap : ∑ j ∈ range (2 * L),
        (∑ k ∈ range M, q.coeff (2 * k) * Real.cos (midAngle L j) ^ (2 * k)) *
          vpKernel M (midAngle L j) =
      ∑ k ∈ range M, q.coeff (2 * k) * ∑ j ∈ range (2 * L),
        Real.cos (midAngle L j) ^ (2 * k) * vpKernel M (midAngle L j) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← mul_assoc, mul_comm (1 / (2 * (L : ℝ))), mul_assoc, hbasis k (mem_range.mp hk)]

private theorem sum_midpoint_abs_cos_symm {L m : ℕ} (hL : 1 ≤ L) :
    ∑ j ∈ range (2 * L), |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j) =
      2 * ∑ j ∈ range L, Real.cos (midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsplit : range (2 * L) = range L ∪ Ico L (2 * L) := by
    ext j
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range L) (Ico L (2 * L)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [mem_range, mem_Ico] at h1 h2
    omega
  have hcos_pos : ∀ j ∈ range L, |Real.cos (midAngle L j)| = Real.cos (midAngle L j) := by
    intro j hj
    have hjL : j < L := mem_range.mp hj
    apply abs_of_pos
    apply Real.cos_pos_of_mem_Ioo
    dsimp only [midAngle]
    constructor
    · have hpos : 0 < (2 * (j : ℝ) + 1) * Real.pi / (4 * (L : ℝ)) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      cast_nlinarith [Real.pi_pos, hjL]
  have hright_eq : ∑ j ∈ Ico L (2 * L),
        |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j) =
      ∑ j ∈ range L, |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j) := by
    refine Finset.sum_bij (fun j _ => 2 * L - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      have h1 := (mem_Ico.mp hj).left
      have h2 := (mem_Ico.mp hj).right
      exact mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (mem_Ico.mp hj₁).right
      have h2 := (mem_Ico.mp hj₂).right
      omega
    · intro j hj
      have hjL := mem_range.mp hj
      exact ⟨2 * L - 1 - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hreflect : midAngle L (2 * L - 1 - j) = Real.pi - midAngle L j := by
        dsimp only [midAngle]
        have hj2L : j ≤ 2 * L - 1 := by
          have := (mem_Ico.mp hj).right
          omega
        rw [Nat.cast_sub hj2L, Nat.cast_sub (by omega : 1 ≤ 2 * L)]
        push_cast
        field_simp [hL_pos.ne']
        ring
      rw [hreflect, Real.cos_pi_sub, abs_neg, mul_sub, Real.cos_sub,
        show 2 * (m : ℝ) * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero, pow_mul, neg_one_sq,
        one_pow, one_mul]
  rw [hsplit, Finset.sum_union hdisj, hright_eq, ← two_mul]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [hcos_pos j hj]

private theorem sum_midpoint_odd_cos_eq {L r : ℕ} (hrL : r < L) :
    ∑ j ∈ range L, Real.cos ((2 * (r : ℝ) + 1) * midAngle L j) =
      (-1 : ℝ) ^ r / (2 * Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [sum_midpoint_cos_mul_eq (by omega) (by positivity) (by cast_linarith [hrL])]
  have hsin_val : Real.sin ((L : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (2 * (L : ℝ)))) =
      (-1 : ℝ) ^ r := by
    have hmul : (L : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (2 * (L : ℝ))) =
        (r : ℝ) * Real.pi + Real.pi / 2 := by
      field_simp [hL_pos.ne']
    rw [hmul, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  rw [hsin_val]

private theorem sum_midpoint_abs_cos_mul_cos {L m : ℕ} (hL : 1 ≤ L) (hmL : m < L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j) =
      (1 / (4 * (L : ℝ))) *
        ((-1 : ℝ) ^ m / Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * (L : ℝ))) +
          if m = 0 then 1 / Real.sin (Real.pi / (4 * (L : ℝ)))
          else (-1 : ℝ) ^ (m - 1) /
            Real.sin ((2 * ((m - 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (L : ℝ)))) := by
  rw [sum_midpoint_abs_cos_symm hL]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, pow_zero, zero_add,
      one_mul, ↓reduceIte]
    have h0 := sum_midpoint_odd_cos_eq (L := L) (r := 0) (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero] at h0
    rw [h0]
    ring
  | succ s =>
    have hne : ¬ s + 1 = 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have hprod : ∀ j ∈ range L,
        Real.cos (midAngle L j) * Real.cos (2 * ((s + 1 : ℕ) : ℝ) * midAngle L j) =
          (Real.cos ((2 * ((s + 1 : ℕ) : ℝ) + 1) * midAngle L j) +
            Real.cos ((2 * (s : ℝ) + 1) * midAngle L j)) / 2 := fun j _ => by
      have h1 := Real.cos_add (2 * ((s + 1 : ℕ) : ℝ) * midAngle L j) (midAngle L j)
      have h2 := Real.cos_sub (2 * ((s + 1 : ℕ) : ℝ) * midAngle L j) (midAngle L j)
      have ha : 2 * ((s + 1 : ℕ) : ℝ) * midAngle L j + midAngle L j =
          (2 * ((s + 1 : ℕ) : ℝ) + 1) * midAngle L j := by ring
      have hb : 2 * ((s + 1 : ℕ) : ℝ) * midAngle L j - midAngle L j =
          (2 * (s : ℝ) + 1) * midAngle L j := by
        push_cast
        ring
      rw [ha] at h1
      rw [hb] at h2
      linarith
    rw [Finset.sum_congr rfl hprod, ← Finset.sum_div, Finset.sum_add_distrib,
      sum_midpoint_odd_cos_eq hmL, sum_midpoint_odd_cos_eq (by omega)]
    ring

private theorem tendsto_odd_dirichlet (r : ℕ) :
    Filter.Tendsto
      (fun L : ℕ =>
        (1 / (4 * (L : ℝ))) *
          ((-1 : ℝ) ^ r / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (L : ℝ)))))
      Filter.atTop
      (nhds ((-1 : ℝ) ^ r / ((2 * (r : ℝ) + 1) * Real.pi))) := by
  set c := (2 * (r : ℝ) + 1) * Real.pi
  have hc_pos : 0 < c := mul_pos (by positivity) Real.pi_pos
  have hderiv : Filter.Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    rw [Real.cos_zero] at h
    simpa [slope_def_field, Real.sin_zero, div_eq_inv_mul] using h
  have ht_tendsto : Filter.Tendsto (fun L : ℕ => c / (4 * (L : ℝ)))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Filter.Tendsto (fun L : ℕ => (4 : ℝ) * (L : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h1
    · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      exact Set.mem_compl_singleton_iff.mpr (div_pos hc_pos (by positivity)).ne'
  have hcomp := hderiv.comp ht_tendsto
  have hinv := (hcomp.inv₀ one_ne_zero).const_mul ((-1 : ℝ) ^ r / c)
  have hlim : (-1 : ℝ) ^ r / c * (1 : ℝ)⁻¹ = (-1 : ℝ) ^ r / c := by ring
  rw [hlim] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  dsimp only [Function.comp_apply]
  field_simp [hc_pos.ne', hL_pos.ne']

private theorem tendsto_midpoint_abs_cos_mul_cos (m : ℕ) :
    Filter.Tendsto
      (fun L : ℕ => (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j))
      Filter.atTop
      (nhds (if m = 0 then 2 / Real.pi
        else (2 / Real.pi) * ((-1 : ℝ) ^ (m + 1) / (4 * (m : ℝ) ^ 2 - 1)))) := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, ↓reduceIte]
    have h0 := (tendsto_odd_dirichlet 0).add (tendsto_odd_dirichlet 0)
    have hlim : (-1 : ℝ) ^ 0 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) +
        (-1 : ℝ) ^ 0 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) = 2 / Real.pi := by
      simp
      ring
    rw [hlim] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have heq := sum_midpoint_abs_cos_mul_cos (L := L) (m := 0) hL (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, pow_zero, zero_add,
      one_mul, ↓reduceIte] at heq ⊢
    rw [heq]
    ring
  | succ s =>
    have hne : ¬ s + 1 = 0 := by omega
    simp only [hne, ↓reduceIte]
    have hsum := (tendsto_odd_dirichlet (s + 1)).add (tendsto_odd_dirichlet s)
    have hlim : (-1 : ℝ) ^ (s + 1) / ((2 * ((s + 1 : ℕ) : ℝ) + 1) * Real.pi) +
        (-1 : ℝ) ^ s / ((2 * (s : ℝ) + 1) * Real.pi) =
        (2 / Real.pi) * ((-1 : ℝ) ^ (s + 1 + 1) / (4 * ((s + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
      have h1 : (2 * ((s : ℝ) + 1) + 1) ≠ 0 := by positivity
      have h2 : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hp1 : (-1 : ℝ) ^ (s + 1) = -((-1 : ℝ) ^ s) := by
        rw [pow_succ]
        ring
      have hp2 : (-1 : ℝ) ^ (s + 1 + 1) = (-1 : ℝ) ^ s := by
        rw [pow_succ, pow_succ]
        ring
      rw [hp1, hp2]
      push_cast
      have hfac : 4 * ((s : ℝ) + 1) ^ 2 - 1 = (2 * ((s : ℝ) + 1) + 1) * (2 * (s : ℝ) + 1) := by
        ring
      rw [hfac]
      field_simp [h1, h2, hpi]
      ring
    rw [hlim] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (s + 2)] with L hL
    have heq := sum_midpoint_abs_cos_mul_cos (L := L) (m := s + 1) (by omega) (by omega)
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel] at heq
    rw [heq]
    ring

private theorem vp_midpoint_l1_le_three {L M : ℕ} (hM : 1 ≤ M) (hL : 2 * M ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), |vpKernel M (midAngle L j)| ≤ 3 := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hpt : ∀ j ∈ range (2 * L),
      |vpKernel M (midAngle L j)| ≤
        2 * fejerKernel (2 * M) (2 * midAngle L j - Real.pi) +
          fejerKernel M (2 * midAngle L j - Real.pi) := fun j _ => by
    dsimp only [vpKernel]
    have h1 := fejerKernel_nonneg (by omega : 1 ≤ 2 * M) (2 * midAngle L j - Real.pi)
    have h2 := fejerKernel_nonneg hM (2 * midAngle L j - Real.pi)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by linarith), abs_of_nonneg h2])
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)))
  rw [mul_add, ← mul_assoc, mul_comm (1 / (2 * (L : ℝ))) 2, mul_assoc,
    sum_midpoint_fejer_eq (by omega) (by omega), sum_midpoint_fejer_eq hM (by omega)] at hmul
  linarith

private theorem tendsto_midpoint_abs_cos_mul_vp {M : ℕ} (hM : 1 ≤ M) :
    Filter.Tendsto
      (fun L : ℕ => (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        |Real.cos (midAngle L j)| * vpKernel M (midAngle L j))
      Filter.atTop
      (nhds ((2 / Real.pi) *
        (1 - (∑ m ∈ Ico 1 M, 2 / (4 * (m : ℝ) ^ 2 - 1)) -
          ∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1)))) := by
  have hneg1 : ∀ m : ℕ, (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := fun m => by
    rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have h0 : Filter.Tendsto
      (fun L : ℕ => (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), |Real.cos (midAngle L j)|)
      Filter.atTop (nhds (2 / Real.pi)) := by
    simpa using tendsto_midpoint_abs_cos_mul_cos 0
  have hsum_t : ∀ (s : Finset ℕ) (w : ℕ → ℝ), (∀ m ∈ s, m ≠ 0) →
      Filter.Tendsto
        (fun L : ℕ => ∑ m ∈ s, (w m * (-1 : ℝ) ^ m) *
          ((1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
            |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j)))
        Filter.atTop
        (nhds (-(2 / Real.pi) * ∑ m ∈ s, w m / (4 * (m : ℝ) ^ 2 - 1))) := fun s w hs => by
    have hfin := tendsto_finsetSum s fun m hm => by
      have htm := tendsto_midpoint_abs_cos_mul_cos m
      simp only [hs m hm, ↓reduceIte] at htm
      exact htm.const_mul (w m * (-1 : ℝ) ^ m)
    have hlim : ∑ m ∈ s, (w m * (-1 : ℝ) ^ m) *
          ((2 / Real.pi) * ((-1 : ℝ) ^ (m + 1) / (4 * (m : ℝ) ^ 2 - 1))) =
        -(2 / Real.pi) * ∑ m ∈ s, w m / (4 * (m : ℝ) ^ 2 - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      calc (w m * (-1 : ℝ) ^ m) * ((2 / Real.pi) * ((-1 : ℝ) ^ (m + 1) / (4 * (m : ℝ) ^ 2 - 1)))
          = (2 / Real.pi) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) * (w m / (4 * (m : ℝ) ^ 2 - 1)) :=
            by ring
        _ = -(2 / Real.pi) * (w m / (4 * (m : ℝ) ^ 2 - 1)) := by
            rw [hneg1 m]
            ring
    rwa [hlim] at hfin
  have h1 := hsum_t (Ico 1 M) (fun _ => 2) (fun m hm => by have := (mem_Ico.mp hm).left; omega)
  have h2 := hsum_t (Ico M (2 * M)) (fun m => 2 * (2 - (m : ℝ) / (M : ℝ)))
    (fun m hm => by have := (mem_Ico.mp hm).left; omega)
  have hcomb := (h0.add h1).add h2
  have hlim_eq : 2 / Real.pi +
      -(2 / Real.pi) * (∑ m ∈ Ico 1 M, 2 / (4 * (m : ℝ) ^ 2 - 1)) +
      -(2 / Real.pi) * (∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1)) =
      (2 / Real.pi) * (1 - (∑ m ∈ Ico 1 M, 2 / (4 * (m : ℝ) ^ 2 - 1)) -
        ∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1)) := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L _
  symm
  simp_rw [mul_vpKernel_expand hM]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  congr 1
  · congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by
      rw [← Finset.mul_sum]
      ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by
      rw [← Finset.mul_sum]
      ring

private theorem sum_two_div_four_sq_sub_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Ico 1 K, (2 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) = 1 - 1 / (2 * (K : ℝ) - 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top hr, ih]
    have h1 : 2 * (r : ℝ) - 1 ≠ 0 := (show (0 : ℝ) < 2 * (r : ℝ) - 1 by cast_linarith [hr]).ne'
    have h2 : 2 * (r : ℝ) + 1 ≠ 0 := (show (0 : ℝ) < 2 * (r : ℝ) + 1 by cast_linarith [hr]).ne'
    push_cast
    have hfac1 : 4 * (r : ℝ) ^ 2 - 1 = (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1) := by ring
    have hfac2 : 2 * ((r : ℝ) + 1) - 1 = 2 * (r : ℝ) + 1 := by ring
    rw [hfac1, hfac2]
    field_simp [h1, h2]
    ring

private theorem vp_limVal_ge_four_eps (n : ℕ) :
    let M := n / 2 + 1
    4 * (1 / (2 * Real.pi * (2 * (n : ℝ) + 3))) ≤
      (2 / Real.pi) *
        (1 - (∑ m ∈ Ico 1 M, 2 / (4 * (m : ℝ) ^ 2 - 1)) -
          ∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1)) := by
  intro M
  have hM : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h2M := sum_two_div_four_sq_sub_one (K := 2 * M) (by omega)
  rw [← Finset.Ico_union_Ico_eq_Ico hM (by omega : M ≤ 2 * M),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 M (2 * M))] at h2M
  have hdom : ∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1) ≤
      ∑ m ∈ Ico M (2 * M), 2 / (4 * (m : ℝ) ^ 2 - 1) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hmM : M ≤ m := (mem_Ico.mp hm).left
    have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by cast_nlinarith [show 1 ≤ m by omega]
    have hle1 : 2 - (m : ℝ) / (M : ℝ) ≤ 1 := by
      have : 1 ≤ (m : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (by exact_mod_cast hmM)
      linarith
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hinner_ge : 1 / (2 * ((2 * M : ℕ) : ℝ) - 1) ≤
      1 - (∑ m ∈ Ico 1 M, 2 / (4 * (m : ℝ) ^ 2 - 1)) -
        ∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1) := by linarith
  have h4M_le : 2 * ((2 * M : ℕ) : ℝ) - 1 ≤ 2 * (n : ℝ) + 3 := by
    have hnat : 4 * M - 1 ≤ 2 * n + 3 := by
      dsimp only [M]
      omega
    have hnat_r : ((4 * M - 1 : ℕ) : ℝ) ≤ (2 * n + 3 : ℕ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * M)] at hnat_r
    cast_linarith [hnat_r]
  have h4M_pos : 0 < 2 * ((2 * M : ℕ) : ℝ) - 1 := by cast_linarith [hM]
  have hfrac : 1 / (2 * (n : ℝ) + 3) ≤ 1 / (2 * ((2 * M : ℕ) : ℝ) - 1) :=
    one_div_le_one_div_of_le h4M_pos h4M_le
  have h4e : 4 * (1 / (2 * Real.pi * (2 * (n : ℝ) + 3))) =
      (2 / Real.pi) * (1 / (2 * (n : ℝ) + 3)) := by
    field_simp [Real.pi_pos.ne', show (2 * (n : ℝ) + 3) ≠ 0 by positivity]
    ring
  rw [h4e]
  exact mul_le_mul_of_nonneg_left (hfrac.trans hinner_ge) (by positivity)

/-- Bernstein–de la Vallée Poussin polynomial approximation lower bound `1 / (2π(2n + 3))` on `|x|`.
-/
theorem inv_linear_le_sup_abs_sub_poly (n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      1 / (2 * Real.pi * (2 * (n : ℝ) + 3)) ≤ |(|x|) - p.eval x| := by
  by_contra hall
  push Not at hall
  set ε := 1 / (2 * Real.pi * (2 * (n : ℝ) + 3))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    positivity
  let q : ℝ[X] := C (1 / 2 : ℝ) * (p + p.comp (-X))
  have hq_even : q.comp (-X) = q := by
    dsimp only [q]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.comp_assoc]
    have hneg : ((-X : ℝ[X]).comp (-X)) = X := by simp
    rw [hneg, Polynomial.comp_X, add_comm]
  have hq_deg : q.natDegree ≤ n := by
    dsimp only [q]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hp ((natDegree_comp_neg_X_le p).trans hp))
  have hq_err : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x|) - q.eval x| < ε := fun x hx => by
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.right], by linarith [hx.left]⟩
    have h1 := hall x hx
    have h2 := hall (-x) hnx
    rw [abs_neg] at h2
    have hev : q.eval x = (p.eval x + p.eval (-x)) / 2 := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, eval_comp_neg_X]
      ring
    rw [hev]
    have hsplit : |x| - (p.eval x + p.eval (-x)) / 2 =
        ((|x| - p.eval x) + (|x| - p.eval (-x))) / 2 := by ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (|x| - p.eval x) (|x| - p.eval (-x))]
  have hq0_lt : |q.eval 0| < ε := by
    simpa using hq_err 0 ⟨by norm_num, by norm_num⟩
  set M := n / 2 + 1
  have hM : 1 ≤ M := by omega
  let A : ℕ → ℝ := fun L =>
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
      |Real.cos (midAngle L j)| * vpKernel M (midAngle L j)
  have hA_ub : ∀ L : ℕ, 2 * M ≤ L → A L ≤ 3 * ε + |q.eval 0| := fun L hL => by
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hrep := sum_midpoint_even_poly_mul_vp hq_even hq_deg hL
    have hdiff : A L - q.eval 0 = (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        (|Real.cos (midAngle L j)| - q.eval (Real.cos (midAngle L j))) *
          vpKernel M (midAngle L j) := by
      dsimp only [A]
      rw [← hrep, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hvp_l1 := vp_midpoint_l1_le_three hM hL
    have hdiff_le : |A L - q.eval 0| ≤ 3 * ε := by
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (L : ℝ)))]
      have h1 : |∑ j ∈ range (2 * L),
            (|Real.cos (midAngle L j)| - q.eval (Real.cos (midAngle L j))) *
              vpKernel M (midAngle L j)| ≤
          ∑ j ∈ range (2 * L), ε * |vpKernel M (midAngle L j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hq_err _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).le (abs_nonneg _)
      rw [← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)))
      have hre : (1 / (2 * (L : ℝ))) * (ε * ∑ j ∈ range (2 * L), |vpKernel M (midAngle L j)|) =
          ε * ((1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), |vpKernel M (midAngle L j)|) := by ring
      rw [hre] at h2
      nlinarith
    linarith [le_abs_self (A L - q.eval 0), le_abs_self (q.eval 0)]
  have hlim_le := le_of_tendsto (tendsto_midpoint_abs_cos_mul_vp hM)
    (Filter.eventually_atTop.mpr ⟨2 * M, hA_ub⟩)
  have hlim_ge := vp_limVal_ge_four_eps n
  linarith

end Cslib.Analysis.Newman
