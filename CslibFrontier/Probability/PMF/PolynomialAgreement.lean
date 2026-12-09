/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.IntegralDomain

/-!
# Agreement of polynomials at a uniform point

The univariate and bivariate Schwartz–Zippel lemmas in probability form:

* Two distinct univariate polynomials of degree at most `d` over a finite integral domain `R` agree
  at a uniformly random point with probability at most `d / |R|`
  (`Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq`).
* A nonzero bivariate polynomial `P : R[X][X]` over a finite integral domain `R` with outer degree
  at most `d₂` and leading coefficient of inner degree at most `d₁` vanishes at a uniformly random
  pair `(x, y) : R × R` with probability at most `(d₁ + d₂) / |R|`
  (`Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_prod_eval₂_eq_zero_le`).

* If at least one of `k + 1` polynomials over a finite integral domain `R` is not divisible by
  `g : R[X]`, their random-power combination `∑ i, C (v ^ i) * p i` is divisible by `g` at a
  uniformly random `v : R` with probability at most `k / |R|`
  (`Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_dvd_sum_pow_le`).

## Main results

* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq`: a set of points at which
  two distinct polynomials of degree at most `d` agree has uniform probability at most `d / |R|`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_prod_eval₂_eq_zero_le`: a set of pairs at
  which a nonzero bivariate polynomial `P : R[X][X]` of degree bounds `(d₁, d₂)` vanishes has
  uniform probability at most `(d₁ + d₂) / |R|`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_dvd_sum_pow_le`: if at least one of
  `k + 1` polynomials is not divisible by `g : R[X]`, their random-power combination
  `∑ i, C (v ^ i) * p i` is divisible by `g` with uniform probability at most `k / |R|`.
-/

public section

namespace Cslib.Probability.PMF

open Polynomial
open scoped ENNReal

/-- **Univariate Schwartz–Zippel, probability form.** Two distinct polynomials `p` and `q` of
degree at most `d` over a finite integral domain agree on at most `d` points, so a uniformly random
point lies in a set `S` of agreement points with probability at most `d / |R|`. -/
theorem toOuterMeasure_uniformOfFintype_le_of_eval_eq {R : Type*} [CommRing R] [IsDomain R]
    [Fintype R] {p q : R[X]} {d : ℕ} (hne : p ≠ q) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    {S : Set R} (hS : ∀ t ∈ S, p.eval t = q.eval t) :
    (PMF.uniformOfFintype R).toOuterMeasure S ≤ (d : ℝ≥0∞) / Fintype.card R := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  gcongr
  have hcard : (Finset.univ.filter (· ∈ S)).card ≤ max p.natDegree q.natDegree :=
    not_lt.mp fun hlt => hne <| eq_of_natDegree_lt_card_of_eval_eq' p q _
      (fun t ht => hS t (Finset.mem_filter.mp ht).2) hlt
  exact_mod_cast hcard.trans (max_le hp hq)

private theorem card_filter_eval_eq_zero_le {R : Type*} [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] {p : R[X]} (hp : p ≠ 0) :
    (Finset.univ.filter fun x : R => p.eval x = 0).card ≤ p.natDegree := by
  have hsub : (Finset.univ.filter fun x : R => p.eval x = 0) ⊆ p.roots.toFinset := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))

private theorem card_filter_eval₂_eq_zero_le {R : Type*} [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] {P : R[X][X]} {d₁ d₂ : ℕ} (hP : P ≠ 0) (h₂ : P.natDegree ≤ d₂)
    (h₁ : P.leadingCoeff.natDegree ≤ d₁) :
    (Finset.univ.filter fun p : R × R => P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0).card ≤
      (d₁ + d₂) * Fintype.card R := by
  have hsum_eq :
      (Finset.univ.filter fun p : R × R => P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0).card =
        ∑ x : R, (Finset.univ.filter fun y : R =>
          (P.map (Polynomial.evalRingHom x)).eval y = 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun y _ => by rw [Polynomial.eval_map]
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : R => P.leadingCoeff.eval x = 0), Nat.add_mul]
  refine Nat.add_le_add ?_ ?_
  · calc _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : R => P.leadingCoeff.eval x = 0),
            Fintype.card R := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
      _ ≤ d₁ * Fintype.card R := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_filter_eval_eq_zero_le
            (Polynomial.leadingCoeff_ne_zero.mpr hP)).trans h₁)
  · calc _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : R => ¬ P.leadingCoeff.eval x = 0), d₂ :=
          Finset.sum_le_sum fun x hx => by
            have hPx : P.map (Polynomial.evalRingHom x) ≠ 0 := fun h0 => by
              have hc := congrArg (fun q : R[X] => q.coeff P.natDegree) h0
              rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
              exact (Finset.mem_filter.mp hx).2 hc
            exact (card_filter_eval_eq_zero_le hPx).trans (Polynomial.natDegree_map_le.trans h₂)
      _ ≤ d₂ * Fintype.card R := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)

/-- **Bivariate Schwartz–Zippel, probability form.** A nonzero bivariate polynomial `P : R[X][X]`
over a finite integral domain with outer degree at most `d₂` and leading coefficient of inner
degree at most `d₁` vanishes on at most `(d₁ + d₂) * |R|` pairs, so a uniformly random pair lies
in a vanishing set `S` with probability at most `(d₁ + d₂) / |R|`. -/
theorem toOuterMeasure_uniformOfFintype_prod_eval₂_eq_zero_le {R : Type*} [CommRing R]
    [IsDomain R] [Fintype R] {P : R[X][X]} {d₁ d₂ : ℕ} (hP : P ≠ 0) (h₂ : P.natDegree ≤ d₂)
    (h₁ : P.leadingCoeff.natDegree ≤ d₁) {S : Set (R × R)}
    (hS : ∀ p ∈ S, P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0) :
    (PMF.uniformOfFintype (R × R)).toOuterMeasure S ≤ ((d₁ + d₂ : ℕ) : ℝ≥0∞) / Fintype.card R := by
  classical
  have hsub : (Finset.univ.filter (· ∈ S)) ⊆
      Finset.univ.filter fun p : R × R => P.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0 :=
    fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, hS p (Finset.mem_filter.mp hp).2⟩
  have hcard : (Finset.univ.filter (· ∈ S)).card ≤ (d₁ + d₂) * Fintype.card R :=
    (Finset.card_le_card hsub).trans (card_filter_eval₂_eq_zero_le hP h₂ h₁)
  refine toOuterMeasure_uniformOfFintype_le_div (P := (· ∈ S)) Fintype.card_pos ?_
  rw [Fintype.card_prod, ← mul_assoc, mul_comm (Fintype.card R)]
  exact Nat.mul_le_mul_right _ hcard

/-- **Random-power divisibility aggregation**: over a finite integral domain `R`, if at least one
of `p 0, …, p k : R[X]` is not divisible by `g : R[X]`, then the random-power linear combination
`∑ i : Fin (k + 1), C (v ^ i.val) * p i` is divisible by `g` with probability at most `k / |R|`
over uniform `v : R`. -/
theorem toOuterMeasure_uniformOfFintype_dvd_sum_pow_le {R : Type*} [CommRing R] [IsDomain R]
    [Fintype R] {k : ℕ} {g : R[X]} (p : Fin (k + 1) → R[X])
    (hbad : ∃ i : Fin (k + 1), ¬ (g ∣ p i)) :
    (PMF.uniformOfFintype R).toOuterMeasure
        {v : R | g ∣ ∑ i : Fin (k + 1), C (v ^ i.val) * p i} ≤
      (k : ℝ≥0∞) / Fintype.card R := by
  classical
  let : Field R := Fintype.fieldOfDomain R
  obtain ⟨i₀, hi₀⟩ := hbad
  have hrem_ne : p i₀ % g ≠ 0 := mt EuclideanDomain.mod_eq_zero.mp hi₀
  have hex : ∃ j : ℕ, (p i₀ % g).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hrem_ne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hex
  let Rpoly : R[X] := ∑ i : Fin (k + 1), C ((p i % g).coeff j) * X ^ i.val
  have hR_ne : Rpoly ≠ 0 := fun h0 => by
    have hc : (lcoeff R i₀.val) Rpoly = 0 := by rw [h0, map_zero]
    simp only [Rpoly, map_sum, lcoeff_apply, coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single i₀] at hc
    · exact hj (by simpa using hc)
    · intro i _ hne
      simp [Fin.val_inj.ne.mpr hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hR_deg : Rpoly.natDegree ≤ k :=
    (natDegree_sum_le _ _).trans <| Finset.sup_le fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
  refine toOuterMeasure_uniformOfFintype_le_of_eval_eq hR_ne hR_deg (by simp) fun v hv => ?_
  let S : R[X] := ∑ i : Fin (k + 1), C (v ^ i.val) * (p i % g)
  have hdecomp : ∑ i : Fin (k + 1), C (v ^ i.val) * p i =
      S + g * ∑ i : Fin (k + 1), C (v ^ i.val) * (p i / g) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := EuclideanDomain.div_add_mod (p i) g
    calc C (v ^ i.val) * p i
        = C (v ^ i.val) * (g * (p i / g) + p i % g) := by rw [hi]
      _ = C (v ^ i.val) * (p i % g) + g * (C (v ^ i.val) * (p i / g)) := by ring
  have hS_dvd : g ∣ S := by
    have hv' : g ∣ ∑ i : Fin (k + 1), C (v ^ i.val) * p i := hv
    rw [hdecomp] at hv'
    exact (dvd_add_left (dvd_mul_right g _)).mp hv'
  have hS0 : S = 0 := by
    by_cases hg : g = 0
    · exact zero_dvd_iff.mp (hg ▸ hS_dvd)
    · have hS_deg : S.degree < g.degree := by
        refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hg))]
        intro i _
        rw [C_mul']
        exact (degree_smul_le _ _).trans_lt (Polynomial.degree_mod_lt (p i) hg)
      by_contra hS
      exact not_le_of_gt hS_deg (Polynomial.degree_le_of_dvd hS_dvd hS)
  have hc : (lcoeff R j) S = 0 := by rw [hS0, map_zero]
  simp only [S, map_sum, lcoeff_apply, coeff_C_mul] at hc
  rw [eval_zero]
  change (evalRingHom v) Rpoly = 0
  simp only [Rpoly, map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
  simpa only [mul_comm] using hc

end Cslib.Probability.PMF
