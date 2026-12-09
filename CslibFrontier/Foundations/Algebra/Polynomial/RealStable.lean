/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real-Stable Multivariate Polynomials and Bivariate Logarithmic Derivatives

Defines `MvPolynomial.IsRealStable` and provides the shared univariate upper half-plane core:
bounded-degree polynomial Hurwitz's theorem along an arbitrary nontrivial filter, real splitting
from upper half-plane zero-freeness, univariate Gauss–Lucas, coordinate-slice stability via
`mvLine`, preservation of `MvPolynomial.IsRealStable` under `1 + c ∂_k`, and bivariate
logarithmic-derivative monotonicity along positive rays.

## Main definitions

* `MvPolynomial.IsRealStable`: real stability of a real multivariate polynomial (either `0` or
  zero-free on the product of open upper half-planes `{z : ℂ | 0 < z.im}`).
* `Cslib.RealStable.mvLine`: univariate specialization of `MvPolynomial` along one coordinate.

## Main results

* `Cslib.RealStable.polynomial_hurwitz_upperHalf`: bounded-degree univariate complex Hurwitz lemma
  on the open upper half-plane along a nontrivial filter.
* `Cslib.RealStable.splits_of_upperHalf_ne_zero`: zero-freeness on `ℋ` implies `Polynomial.Splits`
  over `ℝ`.
* `Cslib.RealStable.gaussLucas_upperHalf`: univariate Gauss–Lucas lemma on `ℋ`.
* `Cslib.RealStable.mvLine_upperHalf_ne_zero`: nonzero coordinate slice of a real-stable polynomial
  is zero-free on `ℋ`.
* `Cslib.RealStable.isRealStable_add_mul_pderiv`: `1 + c ∂_k` preserves `MvPolynomial.IsRealStable`
  for every `c : ℝ`.
* `Cslib.RealStable.biv_logDeriv_im_nonpos`, `Cslib.RealStable.biv_logDeriv_antitone`:
  logarithmic-derivative imaginary-part and ray-monotonicity bounds.
-/

public section

namespace MvPolynomial

/-- A real multivariate polynomial `p` is *real-stable* if either `p = 0` or `p` has no zeros with
all coordinates in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
@[expose] def IsRealStable {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  p = 0 ∨ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z p ≠ 0

end MvPolynomial

namespace Cslib.RealStable

open Finset Filter Metric Topology Polynomial MvPolynomial Complex
open scoped BigOperators

section HurwitzAndRealRooted

private theorem poly_eval_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast
  rfl

/-- Evaluating a real multivariate polynomial at real coordinates cast to `ℂ` equals the cast of
its real evaluation. -/
theorem aeval_ofReal_eq {σ : Type*} (f : MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.aeval (fun i => (x i : ℂ)) f = ((MvPolynomial.eval x f : ℝ) : ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h => simp [h]

private theorem uniform_poly_tendsto {α : Type*} {l : Filter α}
    {P : α → Polynomial ℂ} {P₀ : Polynomial ℂ} {D : ℕ}
    (hdeg : ∀ᶠ a in l, (P a).natDegree ≤ D) (hP₀deg : P₀.natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (P₀.coeff i)))
    (w₀ : ℂ) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∀ᶠ a in l, ∀ z ∈ closedBall w₀ r, ‖(P a).eval z - P₀.eval z‖ < δ := by
  let R : ℝ := ‖w₀‖ + r + 1
  have hR1 : 1 ≤ R := by
    dsimp only [R]
    linarith [norm_nonneg w₀]
  let B := ((D + 1 : ℕ) : ℝ) * R ^ D
  have hB : 0 < B := by positivity
  have hev_i : ∀ᶠ a in l, ∀ i ∈ range (D + 1), ‖(P a).coeff i - P₀.coeff i‖ < δ / B :=
    (Filter.eventually_all_finset (range (D + 1))).mpr fun i _ => by
      simpa only [dist_eq_norm] using (tendsto_iff_norm_sub_tendsto_zero.mp (hcoeff i)).eventually
        (gt_mem_nhds (div_pos hδ hB))
  filter_upwards [hdeg, hev_i] with a ha_deg ha_coeff z hz
  have hzR : ‖z‖ ≤ R := by
    have hm : ‖z - w₀‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    exact (norm_le_norm_add_norm_sub' z w₀).trans (by dsimp only [R]; linarith)
  have hdiff : (P a).eval z - P₀.eval z =
      ∑ i ∈ range (D + 1), ((P a).coeff i - P₀.coeff i) * z ^ i := by
    rw [← eval_sub, eval_eq_sum_range' (lt_of_le_of_lt ((natDegree_sub_le _ _).trans
      (max_le ha_deg hP₀deg)) (Nat.lt_succ_self D))]
    exact sum_congr rfl fun i _ => by rw [coeff_sub]
  rw [hdiff]
  have hbound : ‖∑ i ∈ range (D + 1), ((P a).coeff i - P₀.coeff i) * z ^ i‖ <
      ∑ _i ∈ range (D + 1), (δ / B) * R ^ D :=
    (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos D)⟩
      fun i hi => by
        rw [norm_mul, norm_pow]
        have hlt : ‖(P a).coeff i - P₀.coeff i‖ < δ / B := ha_coeff i hi
        have hpow : ‖z‖ ^ i ≤ R ^ D := (pow_le_pow_left₀ (norm_nonneg _) hzR i).trans
          (pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp (mem_range.mp hi)))
        exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hlt (pow_pos (by linarith) D)))
  have hB_eq : ((D + 1 : ℕ) : ℝ) * ((δ / B) * R ^ D) = δ := by
    dsimp only [B]
    field_simp [hB.ne']
  exact hbound.trans_le (by rw [Finset.sum_const, card_range, nsmul_eq_mul, hB_eq])

private theorem hurwitz_radius_pos {P : Polynomial ℂ} (hP : P ≠ 0) {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ r ∈ Set.Ioo (0 : ℝ) w₀.im, ∀ z ∈ sphere w₀ r, P.eval z ≠ 0 := by
  let bad : Set ℝ := (fun a : ℂ => dist a w₀) '' (P.roots.toFinset : Set ℂ)
  obtain ⟨r, hr_mem, hr_nbad⟩ :=
    ((Set.Ioo_infinite hw₀).sdiff ((Finset.finite_toSet _).image _ : bad.Finite)).nonempty
  refine ⟨r, hr_mem, fun z hz hzero => hr_nbad ⟨z, ?_, mem_sphere.mp hz⟩⟩
  exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hzero))

/-- **Polynomial Hurwitz's theorem** on the open upper half-plane `{z : ℂ | 0 < z.im}`: if a
family `P` of complex polynomials of eventually bounded degree has no zeros in the open upper
half-plane and converges coefficientwise along a nontrivial filter `l` to a nonzero polynomial
`P₀`, then `P₀` has no zeros in the open upper half-plane. -/
theorem polynomial_hurwitz_upperHalf {α : Type*} {l : Filter α} [l.NeBot]
    {P : α → Polynomial ℂ} {P₀ : Polynomial ℂ} {D : ℕ}
    (hP₀ : P₀ ≠ 0) (hdeg : ∀ᶠ a in l, (P a).natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (P₀.coeff i)))
    (hzero : ∀ᶠ a in l, ∀ z : ℂ, 0 < z.im → (P a).eval z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → P₀.eval z ≠ 0 := by
  intro w₀ hw₀im hPw₀
  obtain ⟨r, ⟨hr, hrim⟩, hPsph⟩ := hurwitz_radius_pos hP₀ hw₀im
  have hsp_ne : (sphere w₀ r).Nonempty :=
    ⟨w₀ + (r : ℂ), by simp [mem_sphere_iff_norm, abs_of_pos hr]⟩
  obtain ⟨z_min, hz_min_sp, hz_min⟩ := (isCompact_sphere w₀ r).exists_isMinOn hsp_ne
    P₀.continuous.norm.continuousOn
  have hδ : 0 < ‖P₀.eval z_min‖ := norm_pos_iff.mpr (hPsph z_min hz_min_sp)
  have hunif := uniform_poly_tendsto (D := max D P₀.natDegree)
    (hdeg.mono fun _ ha => ha.trans (le_max_left _ _)) (le_max_right _ _)
    hcoeff w₀ hr.le (half_pos hδ)
  obtain ⟨a, ha, ha_zero⟩ := (hunif.and hzero).exists
  have hPa_ne : ∀ z ∈ closedBall w₀ r, (P a).eval z ≠ 0 := fun z hz => ha_zero z (by
    have hdz : |w₀.im - z.im| ≤ dist w₀ z :=
      (Complex.abs_im_le_norm (w₀ - z)).trans_eq (dist_eq_norm _ _).symm
    have hm : dist w₀ z ≤ r := dist_comm z w₀ ▸ mem_closedBall.mp hz
    linarith [(abs_le.mp (hdz.trans hm)).2])
  let f : ℂ → ℂ := fun z => ((P a).eval z)⁻¹
  have hdiff : DiffContOnCl ℂ f (ball w₀ r) := by
    refine ⟨fun z hz => ((P a).differentiableAt.inv
      (hPa_ne z (ball_subset_closedBall hz))).differentiableWithinAt, ?_⟩
    rw [closure_ball w₀ hr.ne']
    exact (P a).continuous.continuousOn.inv₀ hPa_ne
  have hfront : ∀ z ∈ frontier (ball w₀ r), ‖f z‖ ≤ (‖P₀.eval z_min‖ / 2)⁻¹ := fun z hz => by
    have hzs : z ∈ sphere w₀ r := frontier_ball_subset_sphere hz
    have h1 := ha z (sphere_subset_closedBall hzs)
    rw [norm_sub_rev] at h1
    have hm : ‖P₀.eval z_min‖ ≤ ‖P₀.eval z‖ := hz_min hzs
    have htri := norm_sub_norm_le (P₀.eval z) ((P a).eval z)
    dsimp only [f]
    rw [norm_inv]
    exact inv_anti₀ (half_pos hδ) (by linarith)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront
    (subset_closure (mem_ball_self hr))
  dsimp only [f] at hmax
  rw [norm_inv] at hmax
  have hw0_lt : ‖(P a).eval w₀‖ < ‖P₀.eval z_min‖ / 2 := by
    simpa [hPw₀] using ha w₀ (mem_closedBall_self hr.le)
  have hw0_pos : 0 < ‖(P a).eval w₀‖ := norm_pos_iff.mpr (hPa_ne w₀ (mem_closedBall_self hr.le))
  linarith [(inv_le_inv₀ hw0_pos (half_pos hδ)).mp hmax]

/-- Any real polynomial with no complex roots in the open upper half-plane splits over `ℝ`. -/
theorem splits_of_upperHalf_ne_zero {q : Polynomial ℝ}
    (hzero : ∀ z : ℂ, 0 < z.im → (q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    q.Splits := by
  set qC : Polynomial ℂ := q.map (algebraMap ℝ ℂ)
  have hqC : qC ≠ 0 := fun h => hzero Complex.I (by simp) (by simp [qC, h])
  refine Polynomial.Splits.of_splits_map_of_injective Complex.ofReal_injective
    (IsAlgClosed.splits qC) fun r hr => ?_
  have hr0 : qC.eval r = 0 := (Polynomial.mem_roots hqC).mp hr
  have hle : r.im ≤ 0 := not_lt.mp fun hpos => hzero r hpos hr0
  have hge : 0 ≤ r.im := not_lt.mp fun hneg => by
    have hconj : qC.eval (starRingEnd ℂ r) = starRingEnd ℂ (qC.eval r) := by
      simpa [qC, Polynomial.eval_map, Polynomial.aeval_def] using Polynomial.aeval_conj q r
    rw [hr0, map_zero] at hconj
    exact hzero (starRingEnd ℂ r) (by simpa using hneg) hconj
  exact ⟨r.re, Complex.ext rfl (by simp [le_antisymm hle hge])⟩

private theorem im_multiset_sum (m : Multiset ℂ) : m.sum.im = (m.map Complex.im).sum :=
  Multiset.induction_on m (by simp) fun _ _ ih => by simp [ih]

private theorem logDeriv_im_neg_of_upperHalf_ne_zero {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) (hd : f.derivative ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    (f.derivative.eval z / f.eval z).im < 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hd Polynomial.derivative_zero
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hroots_ne : f.roots ≠ 0 := fun h0 => by
    have heq := hsplits.eq_prod_roots
    simp only [h0, Multiset.map_zero, Multiset.prod_zero, mul_one] at heq
    exact hd (by rw [heq, Polynomial.derivative_C])
  rw [hsplits.eval_derivative_div_eval_of_ne_zero (hf z hz), im_multiset_sum, Multiset.map_map]
  have hterm : ∀ r ∈ f.roots, (1 / (z - r)).im < 0 := fun r hr => by
    have hrim : r.im ≤ 0 :=
      not_lt.mp fun hpos => hf r hpos ((Polynomial.mem_roots hf0).mp hr)
    have hsub_im : 0 < (z - r).im := by
      rw [Complex.sub_im]
      linarith
    have hnsq : 0 < Complex.normSq (z - r) := Complex.normSq_pos.mpr fun h => by
      rw [h, Complex.zero_im] at hsub_im
      exact lt_irrefl 0 hsub_im
    rw [one_div, Complex.inv_im, neg_div]
    exact neg_neg_of_pos (div_pos hsub_im hnsq)
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hr₀
  rw [hm, Multiset.map_cons, Multiset.sum_cons]
  have hm_le : (m.map (Complex.im ∘ fun r => 1 / (z - r))).sum ≤ 0 :=
    Multiset.sum_nonneg (α := ℝᵒᵈ) fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact (hterm r (hm ▸ Multiset.mem_cons_of_mem hr)).le
  exact add_neg_of_neg_of_nonpos (hterm r₀ hr₀) hm_le

/-- Univariate Gauss–Lucas lemma on the open upper half-plane: if `f : Polynomial ℂ` has no zeros
with strictly positive imaginary part and `f.derivative ≠ 0`, then `f.derivative` also has no zeros
with strictly positive imaginary part. -/
theorem gaussLucas_upperHalf {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) (hd : f.derivative ≠ 0)
    {z : ℂ} (hz : 0 < z.im) : f.derivative.eval z ≠ 0 := fun hdz => by
  have him := logDeriv_im_neg_of_upperHalf_ne_zero hf hd hz
  rw [hdz, zero_div, Complex.zero_im] at him
  exact lt_irrefl 0 him

end HurwitzAndRealRooted

section LineAndDerivative

/-- Univariate specialization of `p : MvPolynomial σ R` along coordinate `k` at `u`. -/
@[expose] noncomputable def mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) : Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = k then Polynomial.X else Polynomial.C (u j)) p

/-- Evaluating `mvLine p k u` at `t` evaluates `p` at `Function.update u k t`. -/
theorem eval_mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) (t : R) :
    (mvLine p k u).eval t = MvPolynomial.eval (Function.update u k t) p := by
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p j h =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, map_mul, MvPolynomial.eval_X, h]
    by_cases hjk : j = k <;> simp [hjk, Function.update]

/-- The univariate derivative of `mvLine p k u` is the coordinate slice of `pderiv k p`. -/
theorem derivative_mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).derivative = mvLine (MvPolynomial.pderiv k p) k u := by
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, derivative_add, map_add, map_add, hp, hq]
  | mul_X p j h =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', derivative_mul, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, MvPolynomial.eval₂Hom_X', h]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk, MvPolynomial.pderiv_X_of_ne hjk]

private theorem map_mvLine {R S σ : Type*} [CommRing R] [CommRing S] [DecidableEq σ] (φ : R →+* S)
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).map φ = mvLine (MvPolynomial.map φ p) k (fun j => φ (u j)) := by
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, map_add, hp, hq]
  | mul_X p j h =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_mul, map_mul,
      MvPolynomial.map_X, map_mul, MvPolynomial.eval₂Hom_X', h]
    by_cases hjk : j = k <;> simp [hjk]

private theorem eval_map_eq_aeval {σ : Type*} (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) = MvPolynomial.aeval z p := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private theorem mvLine_eq_sum_monomial {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    mvLine p k u = ∑ m ∈ p.support,
      Polynomial.C (p.coeff m * ∏ j ∈ m.support.erase k, u j ^ m j) * Polynomial.X ^ m k := by
  conv_lhs => rw [mvLine, p.as_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  simp only [map_pow, MvPolynomial.eval₂Hom_X']
  have herase : ∏ x ∈ m.support.erase k,
      (if x = k then Polynomial.X else Polynomial.C (u x)) ^ m x =
      Polynomial.C (∏ j ∈ m.support.erase k, u j ^ m j) := by
    rw [map_prod]
    refine prod_congr rfl fun x hx => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hx), map_pow]
  by_cases hmk : k ∈ m.support
  · rw [← Finset.mul_prod_erase m.support _ hmk, ite_eq_left rfl, herase, map_mul]
    ring
  · conv_lhs => rw [← Finset.erase_eq_of_notMem hmk]
    rw [herase, Finsupp.notMem_support_iff.mp hmk, pow_zero, mul_one, map_mul]

private theorem natDegree_mvLine_le {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).natDegree ≤ p.support.sup fun m => m k := by
  rw [mvLine_eq_sum_monomial]
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
      (Finset.le_sup (f := fun m => m k) hm)))

private theorem tendsto_coeff_mvLine {α σ : Type*} [DecidableEq σ] {l : Filter α}
    (p : MvPolynomial σ ℂ) (k : σ) (u_a : α → σ → ℂ) (u : σ → ℂ)
    (hu : ∀ j, Tendsto (fun a => u_a a j) l (𝓝 (u j))) (i : ℕ) :
    Tendsto (fun a => (mvLine p k (u_a a)).coeff i) l (𝓝 ((mvLine p k u).coeff i)) := by
  have heq (v : σ → ℂ) : (mvLine p k v).coeff i =
      ∑ m ∈ p.support,
        if m k = i then p.coeff m * ∏ j ∈ m.support.erase k, v j ^ m j else 0 := by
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
  split_ifs
  · exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => (hu j).pow _)
  · exact tendsto_const_nhds

private theorem mvLineC_upperHalf_ne_zero {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : p.IsRealStable) (k : σ) (u : σ → ℂ) (hu : ∀ i, 0 ≤ (u i).im)
    (hpu : mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u ≠ 0) :
    ∀ w : ℂ, 0 < w.im → (mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u).eval w ≠ 0 := by
  rcases hp with rfl | hp_uh
  · exact absurd (by simp [mvLine]) hpu
  let pC := MvPolynomial.map (algebraMap ℝ ℂ) p
  let uε : ℝ → σ → ℂ := fun ε j => u j + (ε : ℂ) * Complex.I
  have hdeg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (mvLine pC k (uε ε)).natDegree ≤ pC.support.sup fun m => m k :=
    Filter.Eventually.of_forall fun ε => natDegree_mvLine_le pC k (uε ε)
  have hcoeff : ∀ i, Tendsto (fun ε => (mvLine pC k (uε ε)).coeff i) (𝓝[>] (0 : ℝ))
      (𝓝 ((mvLine pC k u).coeff i)) := fun i => by
    refine tendsto_coeff_mvLine pC k uε u (fun j => ?_) i
    have hof : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [uε] using (tendsto_const_nhds (x := u j)).add (hof.mul_const Complex.I)
  have hzero : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ w : ℂ, 0 < w.im → (mvLine pC k (uε ε)).eval w ≠ 0 :=
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) w hw => by
      rw [eval_mvLine, eval_map_eq_aeval]
      refine hp_uh _ fun j => ?_
      by_cases hjk : j = k
      · subst hjk
        simpa using hw
      · rw [Function.update_of_ne hjk]
        dsimp only [uε]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        linarith [hu j]
  exact polynomial_hurwitz_upperHalf hpu hdeg hcoeff hzero

/-- Univariate specialization along `k` of a real-stable polynomial is nonzero on `ℋ`
whenever it is not identically zero. -/
theorem mvLine_upperHalf_ne_zero {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : p.IsRealStable) (k : σ) (u : σ → ℝ) (hpu : mvLine p k u ≠ 0) :
    ∀ z : ℂ, 0 < z.im → ((mvLine p k u).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  have hPne : (mvLine p k u).map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hpu
  rw [map_mvLine] at hPne ⊢
  exact mvLineC_upperHalf_ne_zero hp k _ (fun _ => by simp) hPne

/-- The differential operator `1 + c ∂_k` preserves `MvPolynomial.IsRealStable` for all `c : ℝ`. -/
theorem isRealStable_add_mul_pderiv {σ : Type*} {p : MvPolynomial σ ℝ} (hp : p.IsRealStable)
    (k : σ) (c : ℝ) : (p + MvPolynomial.C c * MvPolynomial.pderiv k p).IsRealStable := by
  classical
  rcases hp with rfl | hp_uh
  · left
    simp
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, zero_mul, add_zero]
    exact Or.inr hp_uh
  refine Or.inr fun z hz hzero => ?_
  let P := mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k z
  have hP_uh : ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0 := fun w hw => by
    dsimp only [P]
    rw [eval_mvLine, eval_map_eq_aeval]
    refine hp_uh _ fun i => ?_
    by_cases hik : i = k
    · subst hik
      simpa using hw
    · simpa [hik] using hz i
  have hPzk : P.eval (z k) = MvPolynomial.aeval z p := by
    dsimp only [P]
    rw [eval_mvLine, Function.update_eq_self, eval_map_eq_aeval]
  have hPder : P.derivative.eval (z k) = MvPolynomial.aeval z (MvPolynomial.pderiv k p) := by
    dsimp only [P]
    rw [derivative_mvLine, eval_mvLine, Function.update_eq_self, MvPolynomial.pderiv_map,
      eval_map_eq_aeval]
  have hsum : P.eval (z k) + (c : ℂ) * P.derivative.eval (z k) = 0 := by
    rw [hPzk, hPder]
    simpa [map_add, map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap] using hzero
  by_cases hd : P.derivative = 0
  · rw [hd, Polynomial.eval_zero, mul_zero, add_zero] at hsum
    exact hP_uh (z k) (hz k) hsum
  · have hdiv : (1 : ℂ) + (c : ℂ) * (P.derivative.eval (z k) / P.eval (z k)) = 0 := by
      have h := congrArg (· / P.eval (z k)) hsum
      rwa [zero_div, add_div, div_self (hP_uh (z k) (hz k)), mul_div_assoc] at h
    have him := congrArg Complex.im hdiv
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero, Complex.zero_im] at him
    exact mul_ne_zero hc (logDeriv_im_neg_of_upperHalf_ne_zero hP_uh hd (hz k)).ne him

/-- For a real-stable polynomial `p` and distinct coordinates `k ≠ j`, the logarithmic derivative
`∂_k p / p` along a nonzero slice in coordinate `j` has nonpositive imaginary part on `ℋ`. -/
theorem biv_logDeriv_im_nonpos {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    {k j : Fin N} (hkj : k ≠ j) (u : Fin N → ℝ) (hq0 : mvLine p j u ≠ 0) :
    ∀ z : ℂ, 0 < z.im →
      (((mvLine (MvPolynomial.pderiv k p) j u).map (algebraMap ℝ ℂ)).eval z /
        ((mvLine p j u).map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := by
  intro z hz
  let qC := (mvLine p j u).map (algebraMap ℝ ℂ)
  let rC := (mvLine (MvPolynomial.pderiv k p) j u).map (algebraMap ℝ ℂ)
  let pC := MvPolynomial.map (algebraMap ℝ ℂ) p
  let u_z : Fin N → ℂ := Function.update (fun i => (u i : ℂ)) j z
  let P := mvLine pC k u_z
  have hupd : Function.update u_z k (u k : ℂ) = u_z :=
    Function.update_eq_self_iff.mpr (by simp [u_z, Function.update_of_ne hkj])
  have hqC_uh : qC.eval z ≠ 0 := mvLine_upperHalf_ne_zero hp j u hq0 z hz
  have hPzk : P.eval (u k : ℂ) = qC.eval z := by
    dsimp only [P, pC, qC]
    rw [map_mvLine, eval_mvLine, eval_mvLine, hupd]
    rfl
  have hPne : P ≠ 0 := fun h0 => hqC_uh (by rw [← hPzk, h0, Polynomial.eval_zero])
  have hPuh : ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0 :=
    mvLineC_upperHalf_ne_zero hp k u_z (fun l => by
      by_cases hlj : l = j
      · subst hlj
        simpa [u_z] using hz.le
      · simp [u_z, hlj]) hPne
  have hPder : P.derivative.eval (u k : ℂ) = rC.eval z := by
    dsimp only [P, pC, rC]
    rw [derivative_mvLine, map_mvLine, eval_mvLine, eval_mvLine, MvPolynomial.pderiv_map, hupd]
    rfl
  rw [← hPder, ← hPzk, (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero (hPzk ▸ hqC_uh),
    im_multiset_sum]
  refine Multiset.sum_nonneg (α := ℝᵒᵈ) fun y hy => ?_
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hw
  have hζ_im : ζ.im ≤ 0 :=
    not_lt.mp fun hgt => hPuh ζ hgt ((Polynomial.mem_roots hPne).mp hζ)
  rw [one_div, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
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
