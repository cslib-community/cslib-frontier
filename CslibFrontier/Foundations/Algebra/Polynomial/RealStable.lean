/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
public import CslibFrontier.Foundations.Combinatorics.VanDerWaerden
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real-Stable Multivariate Polynomials and Bivariate Logarithmic Derivatives

Implements polynomial Hurwitz's theorem on the upper half-plane, preservation of
`MvPolynomial.IsRealStable` under `1 + ∂_k`, and bivariate logarithmic-derivative monotonicity along
positive rays for multivariate real-stable polynomials.

## Main definitions

* `Cslib.RealStable.mvLine`: univariate specialization of `MvPolynomial` along one coordinate.

## Main results

* `Cslib.RealStable.polynomial_hurwitz_upperHalf`: univariate complex Hurwitz theorem.
* `Cslib.RealStable.isRealRooted_of_upperHalf_ne_zero`: zero-freeness on `ℋ` implies real-rooted.
* `Cslib.RealStable.mvLine_upperHalf_ne_zero`: nonzero coordinate slice of real-stable polynomial
  is zero-free on `ℋ`.
* `Cslib.RealStable.isRealStable_one_add_pderiv`: `1 + ∂_k` preserves `MvPolynomial.IsRealStable`.
* `Cslib.RealStable.biv_logDeriv_im_nonpos`, `Cslib.RealStable.biv_logDeriv_antitone`:
  logarithmic-derivative imaginary-part and ray-monotonicity bounds.
-/

public section

namespace Cslib.RealStable

open Finset Filter Metric Topology Polynomial MvPolynomial Complex
open scoped BigOperators

section HurwitzAndRealRooted

private theorem poly_eval_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast; rfl

theorem aeval_ofReal_eq {N : ℕ} (f : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    MvPolynomial.aeval (fun i => (x i : ℂ)) f = ((MvPolynomial.eval x f : ℝ) : ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h => simp [h]

private theorem uniform_poly_tendsto {P_n : ℕ → Polynomial ℂ} {P : Polynomial ℂ}
    {D : ℕ} (hdeg : ∀ k, (P_n k).natDegree ≤ D) (hPdeg : P.natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun k => (P_n k).coeff i) atTop (𝓝 (P.coeff i)))
    (w₀ : ℂ) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ z ∈ closedBall w₀ r, ‖(P_n k).eval z - P.eval z‖ < δ := by
  let R : ℝ := ‖w₀‖ + r + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [norm_nonneg w₀]
  let B := ((D + 1 : ℕ) : ℝ) * R ^ D
  have hB : 0 < B := by positivity
  have hev_i : ∀ᶠ k in atTop, ∀ i ∈ range (D + 1), ‖(P_n k).coeff i - P.coeff i‖ < δ / B :=
    (Filter.eventually_all_finset (range (D + 1))).mpr fun i _ => by
      simpa only [dist_eq_norm] using (tendsto_iff_norm_sub_tendsto_zero.mp (hcoeff i)).eventually
        (gt_mem_nhds (div_pos hδ hB))
  filter_upwards [hev_i] with k hk z hz
  have hzR : ‖z‖ ≤ R := by
    have hm : ‖z - w₀‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    exact (norm_le_norm_add_norm_sub' z w₀).trans (by dsimp only [R]; linarith)
  have hdiff : (P_n k).eval z - P.eval z =
      ∑ i ∈ range (D + 1), ((P_n k).coeff i - P.coeff i) * z ^ i := by
    rw [← eval_sub, eval_eq_sum_range' (lt_of_le_of_lt ((natDegree_sub_le _ _).trans
      (max_le (hdeg k) hPdeg)) (Nat.lt_succ_self D))]
    exact sum_congr rfl fun i _ => by rw [coeff_sub]
  rw [hdiff]
  have hbound : ‖∑ i ∈ range (D + 1), ((P_n k).coeff i - P.coeff i) * z ^ i‖ <
      ∑ _i ∈ range (D + 1), (δ / B) * R ^ D :=
    (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos D)⟩
      fun i hi => by
        rw [norm_mul, norm_pow]
        have hlt : ‖(P_n k).coeff i - P.coeff i‖ < δ / B := hk i hi
        have hpow : ‖z‖ ^ i ≤ R ^ D := (pow_le_pow_left₀ (norm_nonneg _) hzR i).trans
          (pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp (mem_range.mp hi)))
        exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hlt (pow_pos (by linarith) D)))
  have hB_eq : ((D + 1 : ℕ) : ℝ) * ((δ / B) * R ^ D) = δ := by
    dsimp only [B]; field_simp [hB.ne']
  exact hbound.trans_le (by rw [Finset.sum_const, card_range, nsmul_eq_mul, hB_eq])

private theorem hurwitz_radius_pos {P : Polynomial ℂ} (hP : P ≠ 0) {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ r : ℝ, 0 < r ∧ r ≤ w₀.im / 2 ∧ ∀ z ∈ sphere w₀ r, P.eval z ≠ 0 := by
  classical
  let S := P.roots.toFinset.erase w₀
  let r₀ : ℝ := if h : S.Nonempty then (S.inf' h fun z => dist z w₀) / 2 else 1
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with h
    · obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_inf' h fun z => dist z w₀
      rw [hzeq]; exact half_pos (dist_pos.mpr (Finset.ne_of_mem_erase hz))
    · exact one_pos
  refine ⟨min (w₀.im / 2) r₀, lt_min (half_pos hw₀) hr₀, min_le_left _ _, fun z hz hPz => ?_⟩
  have hzne : z ≠ w₀ := fun heq => by
    have hr := lt_min (half_pos hw₀) hr₀
    rw [mem_sphere_iff_norm, heq, sub_self, norm_zero] at hz; linarith
  have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzne, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hP).mpr hPz)⟩
  have hne : S.Nonempty := ⟨z, hzS⟩
  have hle : S.inf' hne (fun u => dist u w₀) ≤ dist z w₀ := Finset.inf'_le _ hzS
  have hrm : min (w₀.im / 2) r₀ ≤ r₀ := min_le_right _ _
  have hdz : dist z w₀ = min (w₀.im / 2) r₀ := mem_sphere.mp hz
  dsimp only [r₀] at hrm hdz; rw [dite_eq_left hne] at hrm hdz
  have hmin : dist z w₀ ≤ (S.inf' hne fun u => dist u w₀) / 2 := hdz.trans_le hrm
  linarith [dist_pos.mpr hzne, hle, hmin]

/-- **Polynomial Hurwitz's theorem** on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem polynomial_hurwitz_upperHalf {P_n : ℕ → Polynomial ℂ} {P : Polynomial ℂ}
    (hP : P ≠ 0) (hdeg : ∃ D, ∀ k, (P_n k).natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun k => (P_n k).coeff i) atTop (𝓝 (P.coeff i)))
    (hzero : ∀ k z, 0 < z.im → (P_n k).eval z ≠ 0) :
    ∀ z, 0 < z.im → P.eval z ≠ 0 := by
  intro w₀ hw₀im hPw₀
  obtain ⟨D₀, hdeg₀⟩ := hdeg
  obtain ⟨r, hr, hrim, hPsph⟩ := hurwitz_radius_pos hP hw₀im
  have hsp_ne : (sphere w₀ r).Nonempty :=
    ⟨w₀ + (r : ℂ), by simp [mem_sphere_iff_norm, abs_of_pos hr]⟩
  obtain ⟨z_min, hz_min_sp, hz_min⟩ := (isCompact_sphere w₀ r).exists_isMinOn hsp_ne
    (P.continuous.norm.continuousOn)
  have hδ : 0 < ‖P.eval z_min‖ := norm_pos_iff.mpr (hPsph z_min hz_min_sp)
  obtain ⟨k, hk⟩ := ((uniform_poly_tendsto (D := max D₀ P.natDegree)
    (fun k => (hdeg₀ k).trans (le_max_left _ _)) (le_max_right _ _) hcoeff w₀ hr.le
    (half_pos hδ)).exists)
  have hPn_ne : ∀ z ∈ closedBall w₀ r, (P_n k).eval z ≠ 0 := fun z hz => hzero k z (by
    have hdz : |w₀.im - z.im| ≤ dist w₀ z :=
      (Complex.abs_im_le_norm (w₀ - z)).trans_eq (by rw [← dist_eq_norm])
    have hm := mem_closedBall.mp hz; rw [dist_comm] at hm
    linarith [(abs_le.mp (hdz.trans (hm.trans hrim))).2])
  let f : ℂ → ℂ := fun z => ((P_n k).eval z)⁻¹
  have hdiff : DiffContOnCl ℂ f (ball w₀ r) := by
    refine ⟨fun z hz => ((P_n k).differentiableAt.inv
      (hPn_ne z (ball_subset_closedBall hz))).differentiableWithinAt, ?_⟩
    rw [closure_ball w₀ hr.ne']
    exact (P_n k).continuous.continuousOn.inv₀ hPn_ne
  have hfront : ∀ z ∈ frontier (ball w₀ r), ‖f z‖ ≤ (‖P.eval z_min‖ / 2)⁻¹ := fun z hz => by
    have hzs : z ∈ sphere w₀ r := frontier_ball_subset_sphere hz
    have h1 := hk z (sphere_subset_closedBall hzs)
    rw [norm_sub_rev] at h1
    have h2 : ‖P.eval z_min‖ / 2 < ‖(P_n k).eval z‖ := by
      have hm := hz_min hzs
      change ‖P.eval z_min‖ ≤ ‖P.eval z‖ at hm
      have htri : ‖P.eval z‖ ≤ ‖P.eval z - (P_n k).eval z‖ + ‖(P_n k).eval z‖ := by
        calc ‖P.eval z‖ = ‖(P.eval z - (P_n k).eval z) + (P_n k).eval z‖ := by ring_nf
          _ ≤ ‖P.eval z - (P_n k).eval z‖ + ‖(P_n k).eval z‖ := norm_add_le _ _
      linarith
    dsimp only [f]; rw [norm_inv]
    exact inv_anti₀ (half_pos hδ) h2.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront
    (subset_closure (mem_ball_self hr))
  dsimp only [f] at hmax; rw [norm_inv] at hmax
  have hw0_lt : ‖(P_n k).eval w₀‖ < ‖P.eval z_min‖ / 2 := by
    simpa [hPw₀] using hk w₀ (mem_closedBall_self hr.le)
  have hw0_pos : 0 < ‖(P_n k).eval w₀‖ := norm_pos_iff.mpr (hPn_ne w₀ (mem_closedBall_self hr.le))
  have := (inv_le_inv₀ hw0_pos (half_pos hδ)).mp hmax
  linarith

/-- Any nonzero real polynomial with no roots in the upper half-plane splits completely over `ℝ`. -/
theorem isRealRooted_of_upperHalf_ne_zero {q : Polynomial ℝ} (hq : q.Monic)
    (hzero : ∀ z : ℂ, 0 < z.im → (q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    Cslib.InterlacingFamilies.IsRealRooted q := by
  refine ⟨hq, ?_⟩
  suffices h : ∀ (n : ℕ) (p : Polynomial ℝ), p ≠ 0 → p.natDegree = n →
      (∀ z : ℂ, 0 < z.im → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) → p.roots.card = n from
    h q.natDegree q hq.ne_zero rfl hzero
  intro n
  induction n with
  | zero =>
    intro p _ hdeg _
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]; simp
  | succ n ih =>
    intro p hp0 hdeg hpz
    have hpC : (p.map (algebraMap ℝ ℂ)) ≠ 0 := Polynomial.map_ne_zero hp0
    have hdegC : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hpC,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdegC
    have hzim_le : z.im ≤ 0 := by
      by_contra hlt; push Not at hlt; exact hpz z hlt hz
    have hconj : (p.map (algebraMap ℝ ℂ)).eval (star z) = 0 := by
      have hstar : (p.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
          starRingEnd ℂ ((p.map (algebraMap ℝ ℂ)).eval z) := by
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using Polynomial.aeval_conj p z
      change (p.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0
      rw [hstar, show (p.map (algebraMap ℝ ℂ)).eval z = 0 from hz, map_zero]
    have hzim_ge : 0 ≤ z.im := by
      by_contra hlt; push Not at hlt
      exact hpz (star z) (by simp; linarith) hconj
    have hzeq : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (le_antisymm hzim_le hzim_ge)
    have hr : p.IsRoot z.re := by
      apply (algebraMap ℝ ℂ).injective
      rw [map_zero, Complex.coe_algebraMap, ← poly_eval_ofReal p z.re, ← hzeq]
      exact hz
    obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hp₁0 : p₁ ≠ 0 := right_ne_zero_of_mul (hp₁ ▸ hp0)
    have hp₁deg : p₁.natDegree = n := by
      have hd := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z.re) hp₁0
      rw [← hp₁, hdeg, Polynomial.natDegree_X_sub_C] at hd; omega
    have hp₁z : ∀ w : ℂ, 0 < w.im → (p₁.map (algebraMap ℝ ℂ)).eval w ≠ 0 := fun w hw h0 =>
      hpz w hw (by rw [hp₁, Polynomial.map_mul, Polynomial.eval_mul, h0, mul_zero])
    rw [hp₁, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero z.re) hp₁0),
      Multiset.card_add, Polynomial.roots_X_sub_C, Multiset.card_singleton, ih p₁ hp₁0 hp₁deg hp₁z,
      add_comm]

end HurwitzAndRealRooted

section LineAndDerivative

/-- Univariate specialization of `p : MvPolynomial (Fin N) R` along coordinate `k` at `u`. -/
@[expose] noncomputable def mvLine {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) (k : Fin N) (u : Fin N → R) : Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = k then Polynomial.X else Polynomial.C (u j)) p

theorem eval_mvLine {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) (k : Fin N) (u : Fin N → R) (t : R) :
    (mvLine p k u).eval t = MvPolynomial.eval (Function.update u k t) p := by
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p j h =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, map_mul, MvPolynomial.eval_X, h]
    by_cases hjk : j = k <;> simp [hjk, Function.update]

theorem derivative_mvLine {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) (k : Fin N) (u : Fin N → R) :
    (mvLine p k u).derivative = mvLine (MvPolynomial.pderiv k p) k u := by
  classical
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, derivative_add, map_add, map_add, hp, hq]
  | mul_X p j h =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', derivative_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, map_mul,
      MvPolynomial.eval₂Hom_X', h]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]

theorem map_mvLine {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (p : MvPolynomial (Fin N) R) (k : Fin N) (u : Fin N → R) :
    (mvLine p k u).map φ = mvLine (MvPolynomial.map φ p) k (fun j => φ (u j)) := by
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, map_add, hp, hq]
  | mul_X p j h =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_mul, map_mul,
      MvPolynomial.map_X, map_mul, MvPolynomial.eval₂Hom_X', h]
    by_cases hjk : j = k <;> simp [hjk]

private theorem eval_map_eq_aeval {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (z : Fin N → ℂ) :
    MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) = MvPolynomial.aeval z p := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]

theorem mvLine_eq_sum_monomial {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) (k : Fin N) (u : Fin N → R) :
    mvLine p k u = ∑ m ∈ p.support,
      Polynomial.C (p.coeff m * ∏ j ∈ Finset.univ.erase k, u j ^ m j) * Polynomial.X ^ m k := by
  conv_lhs => rw [mvLine, p.as_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
    ← MvPolynomial.coe_eval₂Hom]
  change Polynomial.C (p.coeff m) * _ = _
  dsimp only [Finsupp.prod]
  rw [map_prod]
  have hprod : (∏ x ∈ m.support, (MvPolynomial.eval₂Hom Polynomial.C
      (fun j => if j = k then Polynomial.X else Polynomial.C (u j)) (MvPolynomial.X x ^ m x))) =
      Polynomial.X ^ m k * ∏ j ∈ Finset.univ.erase k, Polynomial.C (u j ^ m j) := by
    simp only [map_pow, MvPolynomial.eval₂Hom_X']
    by_cases hmk : k ∈ m.support
    · have hu : m.support = insert k (m.support.erase k) := (Finset.insert_erase hmk).symm
      conv_lhs => rw [hu, prod_insert (Finset.notMem_erase k _)]
      rw [ite_eq_left rfl]; congr 1
      have hne (x : Fin N) (hx : x ∈ m.support.erase k) :
          (if x = k then Polynomial.X else Polynomial.C (u x)) ^ m x =
            Polynomial.C (u x) ^ m x := by
        rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
      rw [prod_congr rfl hne]
      exact Finset.prod_subset (f := fun x : Fin N => Polynomial.C (u x) ^ m x)
        (Finset.erase_subset_erase k (Finset.subset_univ m.support)) fun j hj1 hj2 => by
          have hj0 : m j = 0 := Finsupp.notMem_support_iff.mp fun hm =>
            hj2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj1).1, hm⟩)
          rw [hj0, pow_zero]
    · have h0 : m k = 0 := Finsupp.notMem_support_iff.mp hmk
      rw [h0, pow_zero, one_mul]
      have hne (x : Fin N) (hx : x ∈ m.support) :
          (if x = k then Polynomial.X else Polynomial.C (u x)) ^ m x =
            Polynomial.C (u x) ^ m x := by
        rw [ite_eq_right (fun h : x = k => hmk (h ▸ hx))]
      rw [prod_congr rfl hne]
      exact Finset.prod_subset (f := fun x : Fin N => Polynomial.C (u x) ^ m x)
        (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hmk⟩) fun j _ hj => by
          have hj0 : m j = 0 := Finsupp.notMem_support_iff.mp hj
          rw [hj0, pow_zero]
  rw [hprod, ← map_prod, mul_comm (Polynomial.X ^ m k), ← mul_assoc, ← map_mul]

private theorem natDegree_mvLine_le {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) (k : Fin N) (u : Fin N → R) :
    (mvLine p k u).natDegree ≤ p.support.sup fun m => m k := by
  rw [mvLine_eq_sum_monomial]
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
      (Finset.le_sup (f := fun m => m k) hm)))

private theorem tendsto_coeff_mvLine {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (k : Fin N)
    (u_n : ℕ → Fin N → ℂ) (u : Fin N → ℂ)
    (hu : ∀ j, Tendsto (fun n => u_n n j) atTop (𝓝 (u j))) (i : ℕ) :
    Tendsto (fun n => (mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k (u_n n)).coeff i)
      atTop (𝓝 ((mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u).coeff i)) := by
  have heq (v : Fin N → ℂ) : (mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k v).coeff i =
      ∑ m ∈ (MvPolynomial.map (algebraMap ℝ ℂ) p).support,
        if m k = i then
          (MvPolynomial.map (algebraMap ℝ ℂ) p).coeff m * ∏ j ∈ Finset.univ.erase k, v j ^ m j
        else 0 := by
    rw [mvLine_eq_sum_monomial]
    change (Polynomial.lcoeff ℂ i) _ = _
    rw [map_sum]
    exact sum_congr rfl fun m _ => by
      change (Polynomial.C _ * Polynomial.X ^ m k).coeff i = _
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m k = i
      · simp [hm]
      · simp [hm, Ne.symm hm]
  simp_rw [heq]
  refine tendsto_finsetSum _ fun m _ => ?_
  split_ifs with h
  · exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => (hu j).pow _)
  · exact tendsto_const_nhds

/-- Univariate specialization along `k` of a real-stable polynomial is nonzero on `ℋ`
whenever it is not identically zero. -/
theorem mvLine_upperHalf_ne_zero {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    (k : Fin N) (u : Fin N → ℝ) (hpu : mvLine p k u ≠ 0) :
    ∀ z : ℂ, 0 < z.im → ((mvLine p k u).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rcases hp with rfl | hp_uh
  · exact absurd (by simp [mvLine]) hpu
  let pC := MvPolynomial.map (algebraMap ℝ ℂ) p
  let u_n : ℕ → Fin N → ℂ := fun n j => (u j : ℂ) + ((n + 1 : ℝ)⁻¹ : ℂ) * Complex.I
  have hPne : (mvLine p k u).map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hpu
  have hdeg : ∃ D, ∀ n, (mvLine pC k (u_n n)).natDegree ≤ D :=
    ⟨pC.support.sup fun m => m k, fun n => natDegree_mvLine_le pC k (u_n n)⟩
  have hcoeff : ∀ i, Tendsto (fun n => (mvLine pC k (u_n n)).coeff i) atTop
      (𝓝 (((mvLine p k u).map (algebraMap ℝ ℂ)).coeff i)) := fun i => by
    rw [map_mvLine]
    refine tendsto_coeff_mvLine p k u_n (fun j => (u j : ℂ)) (fun j => ?_) i
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹ : ℂ)) atTop (𝓝 0) := by
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop))
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero] using h1
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := (u j : ℂ))).add (hinv.mul (tendsto_const_nhds (x := Complex.I)))
  have hzero : ∀ n (z : ℂ), 0 < z.im → (mvLine pC k (u_n n)).eval z ≠ 0 := fun n z hz => by
    rw [eval_mvLine]; change MvPolynomial.eval _ pC ≠ 0; rw [eval_map_eq_aeval]
    refine hp_uh _ fun j => ?_
    by_cases hjk : j = k
    · subst hjk; simpa using hz
    · rw [Function.update_of_ne hjk]
      dsimp only [u_n]; rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, ← Complex.ofReal_inv,
        Complex.ofReal_re]
      positivity
  exact polynomial_hurwitz_upperHalf hPne hdeg hcoeff hzero

private theorem im_multiset_sum (m : Multiset ℂ) : m.sum.im = (m.map Complex.im).sum :=
  Multiset.induction_on m (by simp) fun a m ih => by simp [ih]

/-- Logarithmic derivative of a split polynomial `P` equals `∑_{ζ ∈ P.roots} (z - ζ)⁻¹`. -/
theorem poly_logDeriv_eq_sum_inv {K : Type*} [Field K] (P : Polynomial K)
    (hsplit : P.roots.card = P.natDegree) (hP : P ≠ 0) {z : K} (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = (P.roots.map fun ζ => (z - ζ)⁻¹).sum := by
  have hsp : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun ζ => Polynomial.X - Polynomial.C ζ).prod :=
    ((Polynomial.splits_iff_card_roots).mpr hsplit).eq_prod_roots
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hprod : ∀ m : Multiset K,
      (m.map fun ζ => Polynomial.X - Polynomial.C ζ).prod.eval z ≠ 0 →
      (m.map fun ζ => Polynomial.X - Polynomial.C ζ).prod.derivative.eval z /
        (m.map fun ζ => Polynomial.X - Polynomial.C ζ).prod.eval z =
        (m.map fun ζ => (z - ζ)⁻¹).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons a m ih =>
      intro hnz
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hnz
      have ha0 : z - a ≠ 0 := left_ne_zero_of_mul hnz
      have hm0 : (m.map fun ζ => Polynomial.X - Polynomial.C ζ).prod.eval z ≠ 0 :=
        right_ne_zero_of_mul hnz
      have he := ih (by simpa using hm0)
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Multiset.sum_cons]
      have hsub : (m.map fun ζ => Polynomial.X - Polynomial.C ζ).prod.derivative.eval z =
          (m.map fun ζ => (z - ζ)⁻¹).sum *
            (m.map fun ζ => Polynomial.X - Polynomial.C ζ).prod.eval z :=
        (div_eq_iff hm0).mp he
      rw [hsub]; field_simp [ha0, hm0]
  have hnz_prod : (P.roots.map fun ζ => Polynomial.X - Polynomial.C ζ).prod.eval z ≠ 0 := by
    intro h0; apply hz; conv_lhs => rw [hsp]
    rw [Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero]
  have hp := hprod P.roots hnz_prod
  conv_lhs => rw [hsp, Polynomial.derivative_C_mul, Polynomial.eval_C_mul, Polynomial.eval_C_mul,
    mul_div_mul_left _ _ hlc]
  exact hp

private theorem inv_sub_im_eq (z ζ : ℂ) :
    ((z - ζ)⁻¹).im = -(z.im - ζ.im) / Complex.normSq (z - ζ) := by
  rw [Complex.inv_im, Complex.sub_im, neg_div]

private theorem mvLineC_roots_im_nonpos {N : ℕ} {p : MvPolynomial (Fin N) ℝ}
    (hp : ∀ z : Fin N → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z p ≠ 0)
    (k : Fin N) (z : Fin N → ℂ) (hz : ∀ i, 0 < (z i).im) :
    let P := mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k z
    P ≠ 0 ∧ P.eval (z k) ≠ 0 ∧ ∀ ζ ∈ P.roots, ζ.im ≤ 0 := by
  intro P
  have hev : P.eval (z k) = MvPolynomial.aeval z p := by
    dsimp only [P]; rw [eval_mvLine, Function.update_eq_self, eval_map_eq_aeval]
  have hnz : P.eval (z k) ≠ 0 := hev ▸ hp z hz
  refine ⟨fun h0 : P = 0 => hnz (by rw [h0, Polynomial.eval_zero]), hnz, fun ζ hζ => ?_⟩
  by_contra hlt; push Not at hlt
  have hz' : ∀ i, 0 < (Function.update z k ζ i).im := fun i => by
    by_cases hik : i = k
    · subst hik; simpa using hlt
    · simpa [Function.update, hik] using hz i
  exact hp _ hz' (by rw [← eval_map_eq_aeval, ← eval_mvLine]; exact (Polynomial.mem_roots
    (fun h0 : P = 0 => hnz (by rw [h0, Polynomial.eval_zero]))).mp hζ)

/-- The differential operator `1 + ∂_k` preserves `MvPolynomial.IsRealStable`. -/
theorem isRealStable_one_add_pderiv {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    (k : Fin N) : (p + MvPolynomial.pderiv k p).IsRealStable := by
  rcases hp with rfl | hp_uh
  · left; simp
  by_cases h0 : p + MvPolynomial.pderiv k p = 0
  · exact Or.inl h0
  refine Or.inr fun z hz hzero => ?_
  let P := mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k z
  obtain ⟨hP0, hPzk, hPim⟩ := mvLineC_roots_im_nonpos hp_uh k z hz
  have hder : MvPolynomial.aeval z (p + MvPolynomial.pderiv k p) =
      P.eval (z k) + P.derivative.eval (z k) := by
    rw [← eval_map_eq_aeval, map_add, MvPolynomial.eval_add,
      show MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv k p) =
        MvPolynomial.pderiv k (MvPolynomial.map (algebraMap ℝ ℂ) p) from
          MvPolynomial.pderiv_map.symm,
      derivative_mvLine, eval_mvLine, eval_mvLine, Function.update_eq_self]
  rw [hzero] at hder
  by_cases hrt : P.roots = 0
  · have hPdeg : P.natDegree = 0 := by
      have hsp := (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits P)
      rw [← hsp, hrt, Multiset.card_zero]
    have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
    rw [hP_eq, Polynomial.derivative_C, Polynomial.eval_zero, add_zero] at hder
    exact hPzk (by change P.eval (z k) = 0; rw [hP_eq]; exact hder.symm)
  · have hsum_im : (P.derivative.eval (z k) / P.eval (z k)).im < 0 := by
      rw [poly_logDeriv_eq_sum_inv P (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P))
        hP0 hPzk, im_multiset_sum]
      obtain ⟨ζ₀, hζ₀⟩ := Multiset.exists_mem_of_ne_zero hrt
      have hneg (ζ : ℂ) (hζ : ζ ∈ P.roots) : ((z k - ζ)⁻¹).im < 0 := by
        rw [inv_sub_im_eq, neg_div, neg_lt_zero]
        have hnz : z k - ζ ≠ 0 := fun h => by
          have := congrArg Complex.im h; simp at this; linarith [hz k, hPim ζ hζ]
        exact div_pos (by linarith [hz k, hPim ζ hζ]) (Complex.normSq_pos.mpr hnz)
      have hmem : ((z k - ζ₀)⁻¹).im ∈ (P.roots.map fun x : ℂ => ((z k - x)⁻¹).im) :=
        Multiset.mem_map.mpr ⟨ζ₀, hζ₀, rfl⟩
      obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hmem
      have hmap_eq : (P.roots.map fun ζ => (z k - ζ)⁻¹).map Complex.im =
          P.roots.map fun x => ((z k - x)⁻¹).im := by rw [Multiset.map_map, Function.comp_def]
      rw [hmap_eq, hm', Multiset.sum_cons]
      have hm'_le : m'.sum ≤ 0 := Multiset.sum_nonneg (α := ℝᵒᵈ) fun y hy => by
        obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp (hm' ▸ Multiset.mem_cons_of_mem hy)
        exact (hneg ζ hζ).le
      linarith [hneg ζ₀ hζ₀]
    have hdiv_eq : P.derivative.eval (z k) / P.eval (z k) = -1 := by
      rw [div_eq_iff hPzk]; linear_combination -hder
    rw [hdiv_eq] at hsum_im; simp at hsum_im

theorem biv_logDeriv_im_nonpos {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    {k j : Fin N} (hkj : k ≠ j) (u : Fin N → ℝ) (hq0 : mvLine p j u ≠ 0) :
    ∀ z : ℂ, 0 < z.im →
      (((mvLine (MvPolynomial.pderiv k p) j u).map (algebraMap ℝ ℂ)).eval z /
        ((mvLine p j u).map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := by
  intro z hz
  rcases hp with rfl | hp_uh
  · exact absurd (by simp [mvLine]) hq0
  let qC := (mvLine p j u).map (algebraMap ℝ ℂ)
  let rC := (mvLine (MvPolynomial.pderiv k p) j u).map (algebraMap ℝ ℂ)
  let pC := MvPolynomial.map (algebraMap ℝ ℂ) p
  let v_n : ℕ → Fin N → ℂ := fun n i =>
    if i = j then z else (u i : ℂ) + ((n + 1 : ℝ)⁻¹ : ℂ) * Complex.I
  let u_z : Fin N → ℂ := Function.update (fun i => (u i : ℂ)) j z
  let P := mvLine pC k u_z
  have hqC_uh : qC.eval z ≠ 0 := mvLine_upperHalf_ne_zero (Or.inr hp_uh) j u hq0 z hz
  have hPzk : P.eval (u k : ℂ) = qC.eval z := by
    dsimp only [P, pC, qC]; rw [map_mvLine, eval_mvLine, eval_mvLine]
    refine congrArg (fun v => MvPolynomial.eval v pC) (funext fun i => ?_)
    by_cases hik : i = k
    · subst hik; rw [Function.update_self, Function.update_of_ne hkj, Complex.coe_algebraMap]
    · rw [Function.update_of_ne hik]; by_cases hij : i = j <;> simp [u_z, Function.update, hij]
  have hPne : P ≠ 0 := fun h0 => hqC_uh (by rw [← hPzk, h0, Polynomial.eval_zero])
  have hvn_lim (l : Fin N) : Tendsto (fun n => v_n n l) atTop (𝓝 (u_z l)) := by
    by_cases hlj : l = j
    · subst hlj; simp [v_n, u_z]
    · simpa [v_n, u_z, Function.update, hlj] using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
            tendsto_natCast_atTop_atTop))).mul tendsto_const_nhds)
  have hPuh : ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0 := by
    refine polynomial_hurwitz_upperHalf hPne
      ⟨pC.support.sup fun m => m k, fun n => natDegree_mvLine_le pC k (v_n n)⟩
      (fun i => tendsto_coeff_mvLine p k v_n u_z hvn_lim i) fun n w hw => ?_
    rw [eval_mvLine]; change MvPolynomial.eval _ pC ≠ 0; rw [eval_map_eq_aeval]
    refine hp_uh _ fun l => ?_
    by_cases hlk : l = k
    · subst hlk; simpa using hw
    · by_cases hlj : l = j
      · subst hlj; simp [v_n, Function.update, hlk, hz]
      · rw [Function.update_of_ne hlk]; dsimp only [v_n]
        rw [ite_eq_right hlj, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, ← Complex.ofReal_inv,
          Complex.ofReal_re]
        positivity
  have hPder : P.derivative.eval (u k : ℂ) = rC.eval z := by
    dsimp only [P, pC, rC]; rw [derivative_mvLine, map_mvLine, eval_mvLine, eval_mvLine]
    rw [MvPolynomial.pderiv_map]
    refine congrArg (fun v => MvPolynomial.eval v _) (funext fun i => ?_)
    by_cases hik : i = k
    · subst hik; rw [Function.update_self, Function.update_of_ne hkj, Complex.coe_algebraMap]
    · rw [Function.update_of_ne hik]; by_cases hij : i = j <;> simp [u_z, Function.update, hij]
  rw [← hPder, ← hPzk, poly_logDeriv_eq_sum_inv P
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)) hPne (hPzk ▸ hqC_uh),
    im_multiset_sum]
  refine Multiset.sum_nonneg (α := ℝᵒᵈ) fun y hy => ?_
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hw
  have hζ_im : ζ.im ≤ 0 := by
    by_contra hgt; push Not at hgt; exact hPuh ζ hgt ((Polynomial.mem_roots hPne).mp hζ)
  rw [inv_sub_im_eq, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_nonpos_of_nonpos_of_nonneg hζ_im (Complex.normSq_nonneg _)

/-- Bivariate logarithmic-derivative monotonicity along a coordinate ray. -/
theorem biv_logDeriv_antitone {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    {k j : Fin N} (hkj : k ≠ j) (u : Fin N → ℝ)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < MvPolynomial.eval (Function.update u j t) p) :
    AntitoneOn (fun t : ℝ =>
      MvPolynomial.eval (Function.update u j t) (MvPolynomial.pderiv k p) /
        MvPolynomial.eval (Function.update u j t) p) (Set.Ici 0) := by
  let q := mvLine p j u; let r := mvLine (MvPolynomial.pderiv k p) j u
  let qC := q.map (algebraMap ℝ ℂ); let rC := r.map (algebraMap ℝ ℂ)
  have hqpos (t : ℝ) (ht : 0 ≤ t) : 0 < q.eval t := by
    simpa only [q, eval_mvLine] using hpos t ht
  have hq0 : q ≠ 0 := fun h => by have := hqpos 0 le_rfl; simp [h] at this
  have him_le := biv_logDeriv_im_nonpos hp hkj u hq0
  have hfn_eq (t : ℝ) : MvPolynomial.eval (Function.update u j t) (MvPolynomial.pderiv k p) /
      MvPolynomial.eval (Function.update u j t) p = r.eval t / q.eval t := by
    simp only [r, q, eval_mvLine]
  simp_rw [hfn_eq]
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (r.continuous.continuousOn.div q.continuous.continuousOn fun t ht => (hqpos t ht).ne')
    (fun t ht => (r.differentiableAt.div q.differentiableAt
      (hqpos t (interior_subset ht)).ne').differentiableWithinAt) fun t₀ ht₀ => ?_
  have hq0t : q.eval t₀ ≠ 0 := (hqpos t₀ (interior_subset ht₀)).ne'
  let d₀ := (r.derivative.eval t₀ * q.eval t₀ - r.eval t₀ * q.derivative.eval t₀) / q.eval t₀ ^ 2
  have hd_ℝ : HasDerivAt (fun t : ℝ => r.eval t / q.eval t) d₀ t₀ :=
    (r.hasDerivAt t₀).div (q.hasDerivAt t₀) hq0t
  let f : ℂ → ℂ := fun z => rC.eval z / qC.eval z
  let γ : ℝ → ℂ := fun s => (t₀ : ℂ) + (s : ℂ) * Complex.I
  have hγ0 : γ 0 = (t₀ : ℂ) := by simp [γ]
  have hd_ℂ : HasDerivAt f (d₀ : ℂ) (γ 0) := by
    rw [hγ0]
    have hqC0 : qC.eval (t₀ : ℂ) ≠ 0 := by
      dsimp only [qC]; rw [poly_eval_ofReal]; exact Complex.ofReal_ne_zero.mpr hq0t
    have h := (rC.hasDerivAt (t₀ : ℂ)).div (qC.hasDerivAt (t₀ : ℂ)) hqC0
    convert h using 1
    dsimp only [d₀, rC, qC]; rw [Polynomial.derivative_map, Polynomial.derivative_map]
    rw [poly_eval_ofReal r.derivative, poly_eval_ofReal q, poly_eval_ofReal r,
      poly_eval_ofReal q.derivative]
    push_cast; rfl
  rw [hd_ℝ.deriv]
  have hpath : HasDerivAt γ Complex.I 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) 0 :=
      (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
    simpa only [γ, zero_add, one_mul] using (hasDerivAt_const (0 : ℝ) (t₀ : ℂ)).fun_add h1
  have hcomp : HasDerivAt (fun s : ℝ => (f (γ s)).im) d₀ 0 := by
    have h0 := (Complex.imCLM.hasFDerivAt.comp (0 : ℝ)
      ((hd_ℂ.hasFDerivAt.restrictScalars ℝ).comp (0 : ℝ) hpath.hasFDerivAt)).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul] using h0
  have hnonpos : ∀ᶠ (s : ℝ) in 𝓝[>] (0 : ℝ), s⁻¹ * (f (γ s)).im ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hγim : 0 < (γ s).im := by
      dsimp only [γ]; rw [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hs).le (him_le _ hγim)
  have him0 : (f (γ 0)).im = 0 := by
    rw [hγ0]; dsimp only [f, rC, qC]
    rw [poly_eval_ofReal r, poly_eval_ofReal q, ← Complex.ofReal_div, Complex.ofReal_im]
  have htend : Tendsto (fun s : ℝ => s⁻¹ * (f (γ s)).im) (𝓝[>] (0 : ℝ)) (𝓝 d₀) := by
    simpa [slope_def_field, him0] using hcomp.tendsto_slope_zero_right
  exact le_of_tendsto htend hnonpos

end LineAndDerivative

end Cslib.RealStable
