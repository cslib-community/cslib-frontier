/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate (Mathlib, directional preprocessing and multivariate Hensel lifting)

public import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateImplicitRoot

import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Directional Preprocessing and Multivariate Power-Series Factorization

This module establishes directional affine preprocessing of multivariate polynomials, UFD
irreducible power/product decompositions, existence of valid preprocessing parameters preserving
degree, separability, and coprimality, and multivariate Hensel lifting with linear factorization
$P_h(x, y) = \prod_{\alpha \in Z} (y - \varphi_\alpha(x))$ in $(L\llbracket x \rrbracket)[y]$
inside `namespace Cslib.RingTheory.PowerSeries`.

## Main definitions

* `Cslib.RingTheory.PowerSeries.lineShiftAlgEquiv`, `Cslib.RingTheory.PowerSeries.preprocPoly`,
  `Cslib.RingTheory.PowerSeries.unpreprocPoly`, `Cslib.RingTheory.PowerSeries.specZeroPoly`:
  directional shear, preprocessing $f(x + a y + b)$, left inverse $P(x - b, 0)$, and
  specialization $P(0, y)$.
* `Cslib.RingTheory.PowerSeries.mvPolyToPowerSeriesPoly`,
  `Cslib.RingTheory.PowerSeries.mvHenselRoot`: embedding into $(L\llbracket x \rrbracket)[Y]$ and
  lifted formal power-series root $\varphi_\alpha(x)$.

## Main results

* `Cslib.RingTheory.PowerSeries.exists_pow_mul_not_dvd_of_irreducible`,
  `Cslib.RingTheory.PowerSeries.exists_prod_irreducible_of_ne_zero`,
  `Cslib.RingTheory.PowerSeries.exists_pderiv_ne_zero_of_natCast_ne_zero`,
  `Cslib.RingTheory.PowerSeries.exists_pderiv_ne_zero_of_irreducible_isAlgClosed`: irreducible
  decompositions and nonvanishing partial derivatives.
* `Cslib.RingTheory.PowerSeries.exists_valid_preproc_finset`,
  `Cslib.RingTheory.PowerSeries.exists_valid_preproc_infinite`: quantitative and infinite-field
  valid preprocessing parameters.
* `Cslib.RingTheory.PowerSeries.existsUnique_mvPowerSeries_root`,
  `Cslib.RingTheory.PowerSeries.prod_X_sub_C_mvHenselRoot`,
  `Cslib.RingTheory.PowerSeries.mvPoly_taylor_factor_pow`,
  `Cslib.RingTheory.PowerSeries.pderiv_hasseDeriv_at_mvHenselRoot`: multivariate Hensel
  factorization and exact multiplicity reduction via Hasse derivatives.

## References

* [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013].
* [E. Kaltofen, *Polynomial-time reductions from multivariate to bi- and univariate integral
  polynomial factorization*][Kaltofen1985].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset MvPolynomial

/-! ### Directional affine preprocessing and specialization at $x = 0$ -/

section Preprocessing

/-- Invertible directional shear `x_i ↦ x_i + a_i * y`, `y ↦ y`. -/
noncomputable def lineShiftAlgEquiv {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom
    (aeval (Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (a i) * X (Fin.last n)))
    (aeval (Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc - C (a i) * X (Fin.last n)))
    (algHom_ext fun k => Fin.lastCases (by simp) (fun i => by simp) k)
    (algHom_ext fun k => Fin.lastCases (by simp) (fun i => by simp) k)

/-- Directional affine preprocessing `f ↦ f(x + a * y + b)` from `n` to `n + 1` variables. -/
@[expose] noncomputable def preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  aeval fun i => X i.castSucc + C (a i) * X (Fin.last n) + C (b i)

/-- Left inverse `P(x, y) ↦ P(x - b, 0)` to `preprocPoly a b`. -/
@[expose] noncomputable def unpreprocPoly {R : Type*} [CommRing R] {n : ℕ} (b : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (Fin.lastCases 0 fun i => X i - C (b i))

/-- Univariate specialization `P(0, y) ∈ R[y]` of `P : MvPolynomial (Fin (n + 1)) R`. -/
@[expose] noncomputable def specZeroPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) : Polynomial R :=
  (lastVariableEquiv R n P).map MvPolynomial.constantCoeff

theorem preprocPoly_C {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) (c : R) :
    preprocPoly a b (C c) = C c := by simp [preprocPoly]

@[simp] theorem preprocPoly_X {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) (i : Fin n) :
    preprocPoly a b (X i) = X i.castSucc + C (a i) * X (Fin.last n) + C (b i) := by
  simp [preprocPoly]

@[simp] theorem coeff_specZeroPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    (specZeroPoly P).coeff k = MvPolynomial.constantCoeff ((lastVariableEquiv R n P).coeff k) := by
  simp [specZeroPoly]

theorem preprocPoly_eq_lineShift_shift {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) : preprocPoly a b f =
      lineShiftAlgEquiv a (MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b f)) := by
  have h : preprocPoly a b = (lineShiftAlgEquiv a).toAlgHom.comp
      ((MvPolynomial.rename Fin.castSucc).comp (MvPolynomial.shift b)) :=
    algHom_ext fun i => by simp [lineShiftAlgEquiv, MvPolynomial.shift, add_right_comm]
  exact AlgHom.congr_fun h f

@[simp] theorem unpreprocPoly_preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) : unpreprocPoly b (preprocPoly a b f) = f := by
  have h : (unpreprocPoly b).comp (preprocPoly a b) = AlgHom.id R (MvPolynomial (Fin n) R) :=
    algHom_ext fun i => by simp [unpreprocPoly]
  exact AlgHom.congr_fun h f

theorem preprocPoly_injective {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    Function.Injective (preprocPoly a b) :=
  Function.LeftInverse.injective (unpreprocPoly_preprocPoly a b)

theorem totalDegree_preprocPoly_le {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    (preprocPoly a b f).totalDegree ≤ f.totalDegree :=
  totalDegree_aeval_le (fun _ => by total_degree) f

theorem specZeroPoly_add {R : Type*} [CommSemiring R] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) R) :
    specZeroPoly (P + Q) = specZeroPoly P + specZeroPoly Q := by simp [specZeroPoly]

theorem specZeroPoly_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) R) :
    specZeroPoly (P * Q) = specZeroPoly P * specZeroPoly Q := by simp [specZeroPoly]

theorem specZeroPoly_pow {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    specZeroPoly (P ^ k) = specZeroPoly P ^ k := by simp [specZeroPoly]

theorem specZeroPoly_C {R : Type*} [CommSemiring R] {n : ℕ} (c : R) :
    specZeroPoly (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) R) = Polynomial.C c := by
  simp [specZeroPoly, lastVariableEquiv_C]

theorem specZeroPoly_eq_aeval {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) :
    specZeroPoly P = aeval (Fin.lastCases Polynomial.X fun _ => 0) P := by
  have h : (Polynomial.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial (Fin n) R →+* R)).comp
      (lastVariableEquiv R n).toRingHom =
      (aeval (Fin.lastCases (Polynomial.X : Polynomial R) fun _ => 0)).toRingHom :=
    ringHom_ext (fun c => by simp [lastVariableEquiv_C]) fun k =>
      Fin.lastCases (by simp [lastVariableEquiv_X_last])
        (fun i => by simp [lastVariableEquiv_X_castSucc]) k
  exact RingHom.congr_fun h P

theorem specZeroPoly_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (f : R →+* S) (P : MvPolynomial (Fin (n + 1)) R) :
    specZeroPoly (MvPolynomial.map f P) = (specZeroPoly P).map f := by
  rw [specZeroPoly_eq_aeval, specZeroPoly_eq_aeval]
  have h : (aeval (Fin.lastCases (Polynomial.X : Polynomial S) fun (_ : Fin n) => 0)).toRingHom.comp
      (MvPolynomial.map f) =
      (Polynomial.mapRingHom f).comp
        (aeval (Fin.lastCases (Polynomial.X : Polynomial R) fun (_ : Fin n) => 0)).toRingHom :=
    ringHom_ext (fun c => by simp) fun k =>
      Fin.lastCases (by simp) (fun i => by simp) k
  exact RingHom.congr_fun h P

theorem specZeroPoly_preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    specZeroPoly (preprocPoly a b f) =
      aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) f := by
  rw [specZeroPoly_eq_aeval, preprocPoly]
  have h := comp_aeval (R := R)
    (f := fun i : Fin n => X i.castSucc + C (a i) * X (Fin.last n) + C (b i))
    (aeval (Fin.lastCases (Polynomial.X : Polynomial R) fun _ => 0))
  simpa using DFunLike.congr_fun h f

/-- Directional chain rule for `preprocPoly`: differentiating `f(x + a y + b)` with respect to `y`
equals preprocessing the directional derivative `∑ i, a i * ∂_i f`. -/
theorem pderiv_last_preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (g : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv (Fin.last n) (preprocPoly a b g) =
      preprocPoly a b (∑ i : Fin n, C (a i) * pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [preprocPoly]
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, ← map_add]
    congr 1
    simp [mul_add, sum_add_distrib]
  | mul_X g₁ j ih =>
    have hC (r : R) : preprocPoly a b (C r) = C r := aeval_C _ r
    have hXj : MvPolynomial.pderiv (Fin.last n) (preprocPoly a b (X j)) = C (a j) := by
      simp [preprocPoly, pderiv_X, Derivation.leibniz]
    have hrhs : preprocPoly a b (∑ i : Fin n, C (a i) * pderiv i (g₁ * X j)) =
        C (a j) * preprocPoly a b g₁ +
          preprocPoly a b (X j) * preprocPoly a b (∑ i : Fin n, C (a i) * pderiv i g₁) := by
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, mul_add,
        sum_add_distrib, map_add, map_sum, map_mul, hC]
      have hs : (∑ x : Fin n, C (a x) *
          (preprocPoly a b g₁ * preprocPoly a b (if j = x then 1 else 0))) =
          C (a j) * preprocPoly a b g₁ := by
        rw [sum_eq_single j (fun k _ hkj => by simp [hkj.symm])
          (fun hnot => False.elim (hnot (mem_univ j)))]
        simp
      rw [hs]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hXj, ih, hrhs]
    ring

/-- Evaluating the `x`-coefficients of `preprocPoly a 0 g` at `b` recovers
`specZeroPoly (preprocPoly a b g)`. -/
theorem specZeroPoly_preprocPoly_eq_map_eval {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (g : MvPolynomial (Fin n) R) :
    specZeroPoly (preprocPoly a b g) =
      (lastVariableEquiv R n (preprocPoly a 0 g)).map (eval b) := by
  rw [specZeroPoly_preprocPoly]
  have hhom : (Polynomial.mapRingHom (eval b)).comp
      ((lastVariableEquiv R n).toRingHom.comp (preprocPoly a 0).toRingHom) =
      (aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).toRingHom :=
    ringHom_ext (fun c => by simp [lastVariableEquiv_C]) fun i => by
      simp [preprocPoly, lastVariableEquiv_X_castSucc, lastVariableEquiv_X_last, add_comm]
  exact (RingHom.congr_fun hhom g).symm

private theorem coeff_mul_of_natDegree_le {A : Type*} [Semiring A] {P Q : Polynomial A} {u v : ℕ}
    (hP : P.natDegree ≤ u) (hQ : Q.natDegree ≤ v) :
    (P * Q).coeff (u + v) = P.coeff u * Q.coeff v := by
  refine (Polynomial.coeff_mul P Q (u + v)).trans
    (Finset.sum_eq_single (u, v) (fun ab hab hne => ?_) (fun hnot => ?_))
  · have hab_eq := HasAntidiagonal.mem_antidiagonal.mp hab
    have hne' : ab.1 ≠ u ∨ ab.2 ≠ v := by rwa [ne_eq, Prod.ext_iff, not_and_or] at hne
    by_cases h1 : u < ab.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by omega : v < ab.2)), mul_zero]
  · exact False.elim (hnot (HasAntidiagonal.mem_antidiagonal.mpr rfl))

theorem coeff_last_preprocPoly_of_totalDegree_le {R : Type*} [CommRing R] {n m : ℕ}
    (a b : Fin n → R) {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ m) :
    (lastVariableEquiv R n (preprocPoly a b f)).coeff m =
      MvPolynomial.C (eval a (homogeneousComponent m f)) := by
  classical
  let factor (i : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
    Polynomial.C (X i + C (b i)) + Polynomial.C (C (a i)) * Polynomial.X
  have hfac_deg (i : Fin n) : (factor i).natDegree ≤ 1 := by
    dsimp only [factor]
    nat_degree
  have hfac_c1 (i : Fin n) : (factor i).coeff 1 = C (a i) := by simp [factor]
  have hpow (i : Fin n) (k : ℕ) :
      (factor i ^ k).natDegree ≤ k ∧ (factor i ^ k).coeff k = C (a i ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 (hfac_deg i)), ?_⟩
      rw [pow_succ, coeff_mul_of_natDegree_le ih.1 (hfac_deg i), ih.2, hfac_c1 i,
        pow_succ, map_mul]
  have hprod (s : Fin n →₀ ℕ) (t : Finset (Fin n)) :
      (∏ i ∈ t, factor i ^ s i).natDegree ≤ ∑ i ∈ t, s i ∧
        (∏ i ∈ t, factor i ^ s i).coeff (∑ i ∈ t, s i) = C (∏ i ∈ t, a i ^ s i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hit ih =>
      rw [prod_insert hit, sum_insert hit, prod_insert hit]
      exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hpow i (s i)).1 ih.1),
        by rw [coeff_mul_of_natDegree_le (hpow i (s i)).1 ih.1, (hpow i (s i)).2, ih.2, map_mul]⟩
  have hmon (s : Fin n →₀ ℕ) (hs : s ∈ f.support) :
      (lastVariableEquiv R n (preprocPoly a b (monomial s (f.coeff s)))).coeff m =
        if s.degree = m then C (f.coeff s * ∏ i ∈ s.support, a i ^ s i) else 0 := by
    have hdeg_s : s.degree ≤ m := (le_totalDegree hs).trans hf
    have hmap : lastVariableEquiv R n (preprocPoly a b (monomial s (f.coeff s))) =
        Polynomial.C (C (f.coeff s)) * ∏ i ∈ s.support, factor i ^ s i := by
      rw [preprocPoly, aeval_monomial, algebraMap_eq, map_mul, lastVariableEquiv_C, map_finsuppProd]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      dsimp only
      rw [map_pow]
      congr 1
      simp only [factor, map_add, map_mul, lastVariableEquiv_X_castSucc, lastVariableEquiv_C,
        lastVariableEquiv_X_last]
      ring
    rw [hmap, Polynomial.coeff_C_mul]
    have hp := hprod s s.support
    rw [← Finsupp.degree_apply] at hp
    split_ifs with heq
    · rw [← heq, hp.2, map_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (by omega)), mul_zero]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl fun s hs => hmon s hs]
  have hhom : eval a (homogeneousComponent m f) =
      ∑ s ∈ f.support, if s.degree = m then f.coeff s * ∏ i ∈ s.support, a i ^ s i else 0 := by
    rw [eval_eq]
    have hsub : (homogeneousComponent m f).support ⊆ f.support := fun s hs => by
      rw [mem_support_iff, coeff_homogeneousComponent] at hs
      by_contra hns
      rw [notMem_support_iff.mp hns, ite_self] at hs
      exact hs rfl
    rw [sum_subset hsub (fun s _ hns => by rw [notMem_support_iff.mp hns, zero_mul])]
    refine sum_congr rfl fun s _ => ?_
    rw [coeff_homogeneousComponent]
    split_ifs <;> simp
  rw [hhom, map_sum]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

end Preprocessing

/-! ### Positive-degree irreducible factorizations and nonvanishing derivatives -/

section IrreducibleDecomposition

private theorem isUnit_iff_totalDegree_eq_zero_of_ne_zero {σ F : Type*} [Field F]
    {p : MvPolynomial σ F} (hp0 : p ≠ 0) : IsUnit p ↔ p.totalDegree = 0 := by
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced]
  refine ⟨And.right, fun hd => ⟨?_, hd⟩⟩
  have hc : p.coeff 0 ≠ 0 := fun hc0 =>
    hp0 ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd).trans (by rw [hc0, map_zero]))
  exact hc.isUnit

/-- Exact multiplicity extraction for an irreducible factor `h` of `f ≠ 0`. -/
theorem exists_pow_mul_not_dvd_of_irreducible {F : Type*} [Field F] {n : ℕ}
    {h f : MvPolynomial (Fin n) F} (hh : Irreducible h) (hf0 : f ≠ 0) (hdvd : h ∣ f) :
    ∃ (e : ℕ) (q : MvPolynomial (Fin n) F),
      1 ≤ e ∧ e * h.totalDegree ≤ f.totalDegree ∧ q ≠ 0 ∧ ¬ h ∣ q ∧ f = h ^ e * q := by
  have hh0 : h ≠ 0 := hh.ne_zero
  have hh_deg : 1 ≤ h.totalDegree := by
    have hnu := hh.not_isUnit
    rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero hh0] at hnu
    omega
  suffices ∀ D (f : MvPolynomial (Fin n) F), f.totalDegree ≤ D → f ≠ 0 → h ∣ f →
      ∃ (e : ℕ) (q : MvPolynomial (Fin n) F),
        1 ≤ e ∧ e * h.totalDegree ≤ f.totalDegree ∧ q ≠ 0 ∧ ¬ h ∣ q ∧ f = h ^ e * q from
    this f.totalDegree f le_rfl hf0 hdvd
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro f hD hf0 hdvd
    obtain ⟨f₁, rfl⟩ := hdvd
    have hf₁0 : f₁ ≠ 0 := right_ne_zero_of_mul hf0
    have hdeg_mul : (h * f₁).totalDegree = h.totalDegree + f₁.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hh0 hf₁0
    by_cases hdvd₁ : h ∣ f₁
    · obtain ⟨e₁, q, he₁, hdeg₁, hq0, hndvd, rfl⟩ :=
        ih f₁.totalDegree (by omega) f₁ le_rfl hf₁0 hdvd₁
      refine ⟨e₁ + 1, q, by omega, ?_, hq0, hndvd, by ring⟩
      rw [hdeg_mul, Nat.succ_mul, add_comm]
      exact Nat.add_le_add_left hdeg₁ _
    · refine ⟨1, f₁, le_rfl, ?_, hf₁0, hdvd₁, by ring⟩
      rw [one_mul, hdeg_mul]
      omega

/-- Bounded-length decomposition of any `g ≠ 0` over a field into a nonzero scalar and at most
`g.totalDegree` positive-degree irreducible factors. -/
theorem exists_prod_irreducible_of_ne_zero {F : Type*} [Field F] {n : ℕ}
    {g : MvPolynomial (Fin n) F} (hg0 : g ≠ 0) :
    ∃ (c : F) (k : ℕ) (hs : Fin k → MvPolynomial (Fin n) F),
      c ≠ 0 ∧ k ≤ g.totalDegree ∧ g = C c * ∏ j : Fin k, hs j ∧
        ∀ j : Fin k, Irreducible (hs j) ∧ 1 ≤ (hs j).totalDegree ∧ hs j ∣ g := by
  suffices ∀ D (g : MvPolynomial (Fin n) F), g.totalDegree = D → g ≠ 0 →
      ∃ (c : F) (k : ℕ) (hs : Fin k → MvPolynomial (Fin n) F),
        c ≠ 0 ∧ k ≤ g.totalDegree ∧ g = C c * ∏ j : Fin k, hs j ∧
          ∀ j : Fin k, Irreducible (hs j) ∧ 1 ≤ (hs j).totalDegree ∧ hs j ∣ g from
    this g.totalDegree g rfl hg0
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro g hD hg0
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · have hgC : g = C (g.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD
      have hc0 : g.coeff 0 ≠ 0 := fun hc => hg0 (hgC.trans (by rw [hc, map_zero]))
      exact ⟨g.coeff 0, 0, Fin.elim0, hc0, Nat.zero_le _, by simp [← hgC], fun j => Fin.elim0 j⟩
    · have hnu : ¬ IsUnit g := by
        rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero hg0]
        omega
      by_cases hirr : Irreducible g
      · exact ⟨1, 1, fun _ => g, one_ne_zero, hD.symm ▸ hDpos, by simp,
          fun _ => ⟨hirr, hD.symm ▸ hDpos, dvd_rfl⟩⟩
      · rw [irreducible_iff, not_and_or] at hirr
        rcases hirr with hnu' | hfac
        · exact False.elim (hnu' hnu)
        · push Not at hfac
          obtain ⟨a, b, rfl, hna, hnb⟩ := hfac
          have ha0 : a ≠ 0 := left_ne_zero_of_mul hg0
          have hb0 : b ≠ 0 := right_ne_zero_of_mul hg0
          have hadeg : 1 ≤ a.totalDegree := by
            rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero ha0] at hna
            omega
          have hbdeg : 1 ≤ b.totalDegree := by
            rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero hb0] at hnb
            omega
          have hsum : (a * b).totalDegree = a.totalDegree + b.totalDegree :=
            MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
          obtain ⟨c₁, k₁, hs₁, hc₁, hk₁, ha_eq, hspec₁⟩ :=
            ih a.totalDegree (by omega) a rfl ha0
          obtain ⟨c₂, k₂, hs₂, hc₂, hk₂, hb_eq, hspec₂⟩ :=
            ih b.totalDegree (by omega) b rfl hb0
          refine ⟨c₁ * c₂, k₁ + k₂, Fin.append hs₁ hs₂, mul_ne_zero hc₁ hc₂, by omega, ?_, ?_⟩
          · rw [Fin.prod_univ_add]
            simp only [Fin.append_left, Fin.append_right]
            conv_lhs => rw [ha_eq, hb_eq]
            rw [map_mul]
            ring
          · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_)
            · rw [Fin.append_left]
              exact ⟨(hspec₁ j₁).1, (hspec₁ j₁).2.1, dvd_mul_of_dvd_left (hspec₁ j₁).2.2 b⟩
            · rw [Fin.append_right]
              exact ⟨(hspec₂ j₂).1, (hspec₂ j₂).2.1, dvd_mul_of_dvd_right (hspec₂ j₂).2.2 a⟩

/-- If `1 ≤ h.totalDegree` and positive integers up to `h.totalDegree` do not vanish in `F`, then
some partial derivative `pderiv i h` is nonzero. -/
private theorem coeff_pderiv_sub_single_one {R : Type*} [CommRing R] {n : ℕ}
    (h : MvPolynomial (Fin n) R) (s : Fin n →₀ ℕ) (i : Fin n) (hsi : 1 ≤ s i) :
    (pderiv i h).coeff (s - Finsupp.single i 1) = h.coeff s * (s i : R) := by
  let m₀ : Fin n →₀ ℕ := s - Finsupp.single i 1
  have hsplit : m₀ + Finsupp.single i 1 = s := by
    ext j
    rcases eq_or_ne j i with rfl | hji <;> simp [m₀, *, Nat.sub_add_cancel hsi]
  have h_nat : m₀ i + 1 = s i := by
    simpa using congrArg (fun u : Fin n →₀ ℕ => u i) hsplit
  rw [show s - Finsupp.single i 1 = m₀ from rfl, coeff_pderiv, hsplit, ← h_nat, Nat.cast_add,
    Nat.cast_one]

theorem exists_pderiv_ne_zero_of_natCast_ne_zero {F : Type*} [Field F] {n : ℕ}
    {h : MvPolynomial (Fin n) F} (hh1 : 1 ≤ h.totalDegree)
    (hchar : ∀ k, 1 ≤ k → k ≤ h.totalDegree → (k : F) ≠ 0) :
    ∃ i : Fin n, pderiv i h ≠ 0 := by
  classical
  have hh0 : h ≠ 0 := fun h0 => by simp [h0] at hh1
  obtain ⟨s, hs, hs_sup⟩ := exists_mem_eq_sup h.support (support_nonempty.mpr hh0)
    fun u => u.sum fun _ e => e
  have hs_deg : s.degree = h.totalDegree := hs_sup.symm
  have hs0 : s ≠ 0 := fun h0 => by
    simp [h0] at hs_deg
    omega
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
  have hsi1 : 1 ≤ s i := Nat.pos_of_ne_zero hi
  have hsi_le : s i ≤ h.totalDegree := by
    rw [← hs_deg, Finsupp.degree_apply]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  refine ⟨i, fun hp0 => ?_⟩
  have hc : (pderiv i h).coeff (s - Finsupp.single i 1) = 0 := by simp [hp0]
  rw [coeff_pderiv_sub_single_one h s i hsi1] at hc
  exact mul_ne_zero (mem_support_iff.mp hs) (hchar (s i) hsi1 hsi_le) hc

/-- Over an algebraically closed field `L`, every irreducible polynomial `h` has at least one
nonzero partial derivative. -/
theorem exists_pderiv_ne_zero_of_irreducible_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    {n : ℕ} {h : MvPolynomial (Fin n) L} (hh : Irreducible h) :
    ∃ i : Fin n, pderiv i h ≠ 0 := by
  classical
  have hh0 : h ≠ 0 := hh.ne_zero
  have hh1 : 1 ≤ h.totalDegree := by
    have hnu := hh.not_isUnit
    rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero hh0] at hnu
    omega
  obtain ⟨p, _⟩ := CharP.exists L
  rcases CharP.char_is_prime_or_zero L p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    by_contra! hall
    have hp_dvd : ∀ s ∈ h.support, ∀ i : Fin n, p ∣ s i := by
      intro s hs i
      rcases Nat.eq_zero_or_pos (s i) with h0 | hpos
      · rw [h0]
        exact dvd_zero p
      · have hc : (pderiv i h).coeff (s - Finsupp.single i 1) = 0 := by simp [hall i]
        rw [coeff_pderiv_sub_single_one h s i hpos] at hc
        exact (CharP.cast_eq_zero_iff L p (s i)).mp
          ((mul_eq_zero.mp hc).resolve_left (mem_support_iff.mp hs))
    choose root hroot using fun c : L => IsAlgClosed.exists_pow_nat_eq c hp.pos
    let g : MvPolynomial (Fin n) L :=
      ∑ s ∈ h.support, monomial (s.mapRange (· / p) (Nat.zero_div p)) (root (h.coeff s))
    have hgp : g ^ p = h := by
      rw [← MvPolynomial.map_frobenius_expand p]
      simp only [g, map_sum, expand_monomial, map_monomial, frobenius_def]
      conv_rhs => rw [← h.support_sum_monomial_coeff]
      refine sum_congr rfl fun s hs => ?_
      rw [hroot (h.coeff s)]
      exact congrArg (fun u => monomial u (h.coeff s))
        (Finsupp.ext fun i => by simp [Nat.mul_div_cancel' (hp_dvd s hs i)])
    have hp2 : 2 ≤ p := hp.two_le
    have hfac : h = g * g ^ (p - 1) := by
      rw [← hgp, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rcases hh.isUnit_or_isUnit hfac with hug | hugp
    · exact hh.not_isUnit (hgp ▸ hug.pow p)
    · exact hh.not_isUnit (hgp ▸ ((isUnit_pow_iff (by omega : p - 1 ≠ 0)).mp hugp).pow p)
  · have : CharZero L := CharP.charP_to_charZero L
    exact exists_pderiv_ne_zero_of_natCast_ne_zero hh1 fun k _ _ =>
      Nat.cast_ne_zero.mpr (by omega)

theorem totalDegree_pderiv_lt_of_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    {i : σ} (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨u, hu, hu_sup⟩ := exists_mem_eq_sup (pderiv i p).support (support_nonempty.mpr hp)
    fun v => v.sum fun _ e => e
  have hu_deg : u.degree = (pderiv i p).totalDegree := hu_sup.symm
  have hcu : (pderiv i p).coeff u ≠ 0 := mem_support_iff.mp hu
  rw [coeff_pderiv] at hcu
  have hle := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hcu))
  change (u + Finsupp.single i 1).degree ≤ p.totalDegree at hle
  rw [map_add, Finsupp.degree_single, hu_deg] at hle
  omega

end IrreducibleDecomposition

/-! ### Existence of valid directional preprocessing -/

section ValidPreprocessing

private theorem totalDegree_resultant_le {σ R : Type*} [CommRing R]
    (P Q : Polynomial (MvPolynomial σ R)) (d₁ d₂ e₁ e₂ : ℕ)
    (hP : ∀ i ≤ d₁, (P.coeff i).totalDegree ≤ e₁)
    (hQ : ∀ j ≤ d₂, (Q.coeff j).totalDegree ≤ e₂) :
    (Polynomial.resultant P Q d₁ d₂).totalDegree ≤ d₂ * e₁ + d₁ * e₂ := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine totalDegree_finsetSum_le fun π _ => ?_
  have hz (u : ℤˣ) (r : MvPolynomial σ R) : (u • r).totalDegree ≤ r.totalDegree := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  refine (hz (Equiv.Perm.sign π) _).trans ((totalDegree_finsetProd _ _).trans ?_)
  rw [Fin.sum_univ_add]
  have hleft : ∑ j₁ : Fin d₁,
      (Polynomial.sylvester P Q d₁ d₂ (π (Fin.castAdd d₂ j₁)) (Fin.castAdd d₂ j₁)).totalDegree ≤
      d₁ * e₂ :=
    (sum_le_sum fun j₁ _ => by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hmem
      · exact hQ _ (by omega)
      · simp).trans_eq (by simp)
  have hright : ∑ j₂ : Fin d₂,
      (Polynomial.sylvester P Q d₁ d₂ (π (Fin.natAdd d₁ j₂)) (Fin.natAdd d₁ j₂)).totalDegree ≤
      d₂ * e₁ :=
    (sum_le_sum fun j₂ _ => by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs with hmem
      · exact hP _ (by omega)
      · simp).trans_eq (by simp)
  omega

private theorem irreducible_C_polynomial {D : Type*} [CommRing D] [IsDomain D] {h : D}
    (hh : Irreducible h) : Irreducible (Polynomial.C h : Polynomial D) := by
  refine ⟨fun hu => hh.not_isUnit (Polynomial.isUnit_C.mp hu), fun A B hab => ?_⟩
  have hA0 : A ≠ 0 := fun h0 => by simp [h0, hh.ne_zero] at hab
  have hB0 : B ≠ 0 := fun h0 => by simp [h0, hh.ne_zero] at hab
  have hdeg := congrArg Polynomial.natDegree hab
  rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hA0 hB0] at hdeg
  rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : A.natDegree = 0),
    Polynomial.eq_C_of_natDegree_eq_zero (by omega : B.natDegree = 0)] at hab ⊢
  rw [← Polynomial.C_mul] at hab
  exact (hh.isUnit_or_isUnit (Polynomial.C_inj.mp hab)).imp
    Polynomial.isUnit_C.mpr Polynomial.isUnit_C.mpr

private theorem natDegree_map_eq_of_eval_leadingCoeff_ne_zero {A B : Type*} [Semiring A]
    [Semiring B] (φ : A →+* B) {p : Polynomial A} (h : φ p.leadingCoeff ≠ 0) :
    (p.map φ).natDegree = p.natDegree :=
  le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by
      rw [Polynomial.coeff_map]
      exact h))

private theorem monic_natDegree_C_inv_preprocPoly {F : Type*} [Field F] {n : ℕ}
    (a b : Fin n → F) {h : MvPolynomial (Fin n) F} {c_m : F}
    (hc_eq : c_m = eval a (homogeneousComponent h.totalDegree h)) (hc_m : c_m ≠ 0) :
    let P := C c_m⁻¹ * preprocPoly a b h
    (lastVariableEquiv F n P).Monic ∧ (lastVariableEquiv F n P).natDegree = h.totalDegree := by
  intro P
  set m := h.totalDegree
  have hdeg_le : (lastVariableEquiv F n P).natDegree ≤ m := by
    rw [natDegree_lastVariableEquiv]
    have hpre : (preprocPoly a b h).totalDegree ≤ m := totalDegree_preprocPoly_le a b h
    exact (degreeOf_le_totalDegree _ _).trans (by
      dsimp only [P]
      total_degree)
  have htop : (lastVariableEquiv F n P).coeff m = 1 := by
    dsimp only [P]
    rw [map_mul, lastVariableEquiv_C, Polynomial.coeff_C_mul,
      coeff_last_preprocPoly_of_totalDegree_le a b (le_rfl : h.totalDegree ≤ m),
      ← hc_eq, ← map_mul C, inv_mul_cancel₀ hc_m, map_one]
  have hdeg : (lastVariableEquiv F n P).natDegree = m :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [htop]
      exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

private theorem irreducible_C_inv_preprocPoly {F : Type*} [Field F] {n : ℕ}
    (a b : Fin n → F) {h : MvPolynomial (Fin n) F} (hh : Irreducible h)
    {c_m : F} (hc_m : c_m ≠ 0) : Irreducible (C c_m⁻¹ * preprocPoly a b h) := by
  rw [preprocPoly_eq_lineShift_shift]
  let σ_b : MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial (Fin n) F :=
    AlgEquiv.ofAlgHom (MvPolynomial.shift b) (MvPolynomial.shift (-b))
      (algHom_ext fun i => by simp [MvPolynomial.shift])
      (algHom_ext fun i => by simp [MvPolynomial.shift])
  have hshift_irr : Irreducible (MvPolynomial.shift b h) :=
    (MulEquiv.irreducible_iff σ_b.toMulEquiv).mpr hh
  have hren_eq : (lastVariableEquiv F n).symm (Polynomial.C (MvPolynomial.shift b h)) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b h) := by
    apply (lastVariableEquiv F n).injective
    rw [AlgEquiv.apply_symm_apply]
    have hhom : (lastVariableEquiv F n).toRingHom.comp
        (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin n) F →ₐ[F] _).toRingHom =
        Polynomial.C :=
      ringHom_ext (fun c => by simp) (fun i => by simp [lastVariableEquiv_X_castSucc])
    exact (RingHom.congr_fun hhom _).symm
  have hren_irr : Irreducible (MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b h) :
      MvPolynomial (Fin (n + 1)) F) := by
    rw [← hren_eq]
    exact (MulEquiv.irreducible_iff (lastVariableEquiv F n).symm.toMulEquiv).mpr
      (irreducible_C_polynomial hshift_irr)
  have hls_irr := (MulEquiv.irreducible_iff (lineShiftAlgEquiv a).toMulEquiv).mpr hren_irr
  exact (associated_unit_mul_left
    ((lineShiftAlgEquiv a) (MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b h)))
    (C c_m⁻¹) ((inv_ne_zero hc_m).isUnit.map C)).symm.irreducible hls_irr

private theorem resultant_ne_zero_of_isCoprime_map_fractionRing {R : Type*} [CommRing R]
    [IsDomain R] {p g : Polynomial R} (hp : p.Monic)
    (hcop : IsCoprime (p.map (algebraMap R (FractionRing R)))
      (g.map (algebraMap R (FractionRing R)))) :
    Polynomial.resultant p g ≠ 0 := by
  intro h0
  exact (Polynomial.resultant_eq_zero_iff.mp (by
    rw [hp.natDegree_map,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)),
      Polynomial.resultant_map_map, h0, map_zero])).2 hcop

private theorem isCoprime_map_of_eval_resultant_ne_zero {R F : Type*} [CommRing R] [Field F]
    (φ : R →+* F) {p g : Polynomial R} (hp : p.Monic) (hLg : φ g.leadingCoeff ≠ 0)
    (hRg : φ (Polynomial.resultant p g) ≠ 0) :
    IsCoprime (p.map φ) (g.map φ) := by
  by_contra hnot
  have hres0 := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (hp.map φ).ne_zero, hnot⟩
  rw [hp.natDegree_map, natDegree_map_eq_of_eval_leadingCoeff_ne_zero φ hLg,
    Polynomial.resultant_map_map] at hres0
  exact hRg hres0

/-- Quantitative existence of a non-degenerate direction `a : Fin n → F` in a finite subset `S`:
given an irreducible polynomial `h` of degree `m ≤ d` with some `pderiv i₀ h ≠ 0`, any `S` with
`d + 1 < #S` contains `a` with `c_m := eval a (homogeneousComponent m h) ≠ 0` and
`(lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a 0 h)).derivative ≠ 0`. -/
theorem exists_preproc_direction_finset {F : Type*} [Field F] {n d : ℕ}
    {h : MvPolynomial (Fin n) F} (hh : Irreducible h) (hd : h.totalDegree ≤ d)
    (hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0) (S : Finset F) (hS : d + 1 < #S) :
    ∃ a : Fin n → F, (∀ i, a i ∈ S) ∧
      let c_m := eval a (homogeneousComponent h.totalDegree h)
      c_m ≠ 0 ∧ (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a 0 h)).derivative ≠ 0 := by
  classical
  set m := h.totalDegree
  obtain ⟨i₀, hi₀⟩ := hpderiv
  have hdeg_pd : (pderiv i₀ h).totalDegree < #S :=
    (totalDegree_pderiv_lt_of_ne_zero hi₀).trans (hd.trans_lt (by omega))
  obtain ⟨x₀, -, hx₀⟩ := exists_eval_ne_zero_of_totalDegree_lt_card hi₀ hdeg_pd
  let P₁ : MvPolynomial (Fin n) F := homogeneousComponent m h
  have hP₁0 : P₁ ≠ 0 := by
    obtain ⟨u, hu, hu_sup⟩ := exists_mem_eq_sup h.support (support_nonempty.mpr hh.ne_zero)
      fun v => v.sum fun _ e => e
    intro h0
    have hc : P₁.coeff u = 0 := by simp [h0]
    rw [coeff_homogeneousComponent, ite_eq_left (show u.degree = m from hu_sup.symm)] at hc
    exact mem_support_iff.mp hu hc
  let P₂ : MvPolynomial (Fin n) F := ∑ i : Fin n, C (eval x₀ (pderiv i h)) * X i
  have hP₂0 : P₂ ≠ 0 := fun h0 => hx₀ (by
    simpa [P₂, Pi.single_apply] using congrArg (eval (Pi.single i₀ 1)) h0)
  have hP₁_deg : P₁.totalDegree ≤ m := (homogeneousComponent_isHomogeneous m h).totalDegree_le
  have hP₂_deg : P₂.totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => by total_degree
  have hP₁₂_deg : (P₁ * P₂).totalDegree < #S :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hP₁_deg hP₂_deg) |>.trans_lt (by omega)
  obtain ⟨a, haS, ha_ne⟩ :=
    exists_eval_ne_zero_of_totalDegree_lt_card (mul_ne_zero hP₁0 hP₂0) hP₁₂_deg
  rw [map_mul] at ha_ne
  refine ⟨a, haS, left_ne_zero_of_mul ha_ne, ?_⟩
  set c_m := eval a P₁
  have hc_m : c_m ≠ 0 := left_ne_zero_of_mul ha_ne
  have haP₂ : eval a P₂ ≠ 0 := right_ne_zero_of_mul ha_ne
  have hdir_ne : (∑ i : Fin n, C (a i) * pderiv i h) ≠ 0 := by
    intro h0
    apply haP₂
    have hev := congrArg (eval x₀) h0
    simp only [P₂, map_sum, map_mul, eval_C, eval_X, map_zero] at hev ⊢
    rw [← hev]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hder_eq : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a 0 h)).derivative =
      Polynomial.C (C c_m⁻¹) *
        lastVariableEquiv F n (preprocPoly a 0 (∑ i : Fin n, C (a i) * pderiv i h)) := by
    rw [map_mul, lastVariableEquiv_C, Polynomial.derivative_C_mul, ← Polynomial.hasseDeriv_one,
      ← lastVariableEquiv_polyHasseDerivLast, polyHasseDerivLast_one, pderiv_last_preprocPoly]
  rw [hder_eq]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero hc_m)))
    (fun h0 => hdir_ne (preprocPoly_injective a 0
      ((lastVariableEquiv F n).injective (by simpa using h0))))

/-- Quantitative existence of valid preprocessing parameters `(a, b)` in a finite subset `S`.
Given an irreducible polynomial `h` of degree `m ≤ d` with some `pderiv i₀ h ≠ 0` and a polynomial
`q ≠ 0` of degree `≤ D_q` with `¬ h ∣ q`, any subset `S : Finset F` of cardinality strictly greater
than `2 * d * (d + D_q) + d + D_q + 2` contains vectors `a, b : Fin n → F` such that
`P_h := C c_m⁻¹ * preprocPoly a b h` is monic of degree `m` in `y`, irreducible, and its
specialization `specZeroPoly P_h` is monic of degree `m`, separable, and coprime to
`specZeroPoly (preprocPoly a b q)`. -/
theorem exists_valid_preproc_finset {F : Type*} [Field F] {n d D_q : ℕ}
    {h q : MvPolynomial (Fin n) F} (hh : Irreducible h) (hd : h.totalDegree ≤ d)
    (hq0 : q ≠ 0) (hqd : q.totalDegree ≤ D_q) (hndvd : ¬ h ∣ q)
    (hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0)
    (S : Finset F) (hS : 2 * d * (d + D_q) + d + D_q + 2 < #S) :
    ∃ (a b : Fin n → F) (c_m : F),
      (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧
      c_m = eval a (homogeneousComponent h.totalDegree h) ∧ c_m ≠ 0 ∧
      let P_h := C c_m⁻¹ * preprocPoly a b h
      let P_q := preprocPoly a b q
      (lastVariableEquiv F n P_h).Monic ∧ (lastVariableEquiv F n P_h).natDegree = h.totalDegree ∧
      Irreducible P_h ∧ (specZeroPoly P_h).Monic ∧ (specZeroPoly P_h).natDegree = h.totalDegree ∧
      (specZeroPoly P_h).Separable ∧ specZeroPoly P_q ≠ 0 ∧
      IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) := by
  classical
  set m := h.totalDegree
  obtain ⟨a, haS, hc_m, hp_h_der_ne⟩ :=
    exists_preproc_direction_finset hh hd hpderiv S (by omega)
  set c_m := eval a (homogeneousComponent m h)
  let R_x := MvPolynomial (Fin n) F
  let K_x := FractionRing R_x
  let H₀ := C c_m⁻¹ * preprocPoly a 0 h
  let Q₀ := preprocPoly a 0 q
  let p_h : Polynomial R_x := lastVariableEquiv F n H₀
  let p_q : Polynomial R_x := lastVariableEquiv F n Q₀
  change p_h.derivative ≠ 0 at hp_h_der_ne
  have hQ₀_deg : Q₀.totalDegree ≤ D_q := (totalDegree_preprocPoly_le a 0 q).trans hqd
  have hp_h_mon : p_h.Monic := (monic_natDegree_C_inv_preprocPoly a 0 rfl hc_m).1
  have hp_h_deg : p_h.natDegree = m := (monic_natDegree_C_inv_preprocPoly a 0 rfl hc_m).2
  have hp_hK_irr : Irreducible (p_h.map (algebraMap R_x K_x)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hp_h_mon).mp
      ((MulEquiv.irreducible_iff (lastVariableEquiv F n).toMulEquiv).mpr
        (irreducible_C_inv_preprocPoly a 0 hh hc_m))
  have hp_q_ne : p_q ≠ 0 := fun h0 =>
    hq0 (preprocPoly_injective a 0
      ((lastVariableEquiv F n).injective (by simpa [p_q, Q₀] using h0)))
  have hcop_derK : IsCoprime (p_h.map (algebraMap R_x K_x))
      (p_h.derivative.map (algebraMap R_x K_x)) := by
    refine (Irreducible.coprime_iff_not_dvd hp_hK_irr).mpr fun hdvd => ?_
    have hderK_ne : p_h.derivative.map (algebraMap R_x K_x) ≠ 0 := fun h0 =>
      hp_h_der_ne (Polynomial.map_injective _ (IsFractionRing.injective R_x K_x)
        (by simpa using h0))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hderK_ne
    rw [hp_h_mon.natDegree_map,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_x K_x)] at hle
    have hlt := Polynomial.natDegree_derivative_lt (hp_h_deg.symm ▸
      (show m ≠ 0 from (isUnit_iff_totalDegree_eq_zero_of_ne_zero hh.ne_zero).not.mp hh.not_isUnit))
    omega
  have hcop_qK : IsCoprime (p_h.map (algebraMap R_x K_x)) (p_q.map (algebraMap R_x K_x)) := by
    refine (Irreducible.coprime_iff_not_dvd hp_hK_irr).mpr fun hdvdK => ?_
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hp_h_mon.map _),
      ← Polynomial.map_modByMonic _ hp_h_mon] at hdvdK
    obtain ⟨u, hu⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hp_h_mon).mp
      (Polynomial.map_injective _ (IsFractionRing.injective R_x K_x) (by simpa using hdvdK))
    have h2 := congrArg (fun w => unpreprocPoly 0 ((lastVariableEquiv F n).symm w)) hu
    simp only [p_q, p_h, Q₀, H₀, AlgEquiv.symm_apply_apply, map_mul, unpreprocPoly_preprocPoly,
      show unpreprocPoly 0 (C c_m⁻¹ : MvPolynomial (Fin (n + 1)) F) = C c_m⁻¹ by
        simp [unpreprocPoly]] at h2
    exact hndvd ⟨C c_m⁻¹ * unpreprocPoly 0 ((lastVariableEquiv F n).symm u),
      by linear_combination h2⟩
  have hp_h_coeff_deg (i : ℕ) : (p_h.coeff i).totalDegree ≤ d :=
    (totalDegree_coeff_lastVariableEquiv_le H₀ i).trans
      (((totalDegree_mul _ _).trans (by simpa using totalDegree_preprocPoly_le a 0 h)).trans hd)
  have hp_der_coeff_deg (j : ℕ) : (p_h.derivative.coeff j).totalDegree ≤ d := by
    rw [Polynomial.coeff_derivative, show ((j : R_x) + 1) = C ((j : F) + 1) by simp]
    have := hp_h_coeff_deg (j + 1)
    total_degree
  have hp_q_coeff_deg (j : ℕ) : (p_q.coeff j).totalDegree ≤ D_q :=
    (totalDegree_coeff_lastVariableEquiv_le Q₀ j).trans hQ₀_deg
  have hR₁_deg : (Polynomial.resultant p_h p_h.derivative).totalDegree ≤ 2 * d * d :=
    (totalDegree_resultant_le p_h p_h.derivative p_h.natDegree p_h.derivative.natDegree d d
      (fun i _ => hp_h_coeff_deg i) (fun j _ => hp_der_coeff_deg j)).trans
      (by nlinarith [hp_h_deg.le.trans hd,
        (Polynomial.natDegree_derivative_le p_h).trans (Nat.sub_le _ _)])
  have hR₂_deg : (Polynomial.resultant p_h p_q).totalDegree ≤ 2 * d * D_q :=
    (totalDegree_resultant_le p_h p_q p_h.natDegree p_q.natDegree d D_q
      (fun i _ => hp_h_coeff_deg i) (fun j _ => hp_q_coeff_deg j)).trans
      (by nlinarith [hp_h_deg.le.trans hd,
        (natDegree_lastVariableEquiv Q₀).symm ▸ (degreeOf_le_totalDegree _ _).trans hQ₀_deg])
  have hBad_ne : Polynomial.resultant p_h p_h.derivative * Polynomial.resultant p_h p_q *
      p_h.derivative.leadingCoeff * p_q.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (mul_ne_zero (resultant_ne_zero_of_isCoprime_map_fractionRing hp_h_mon hcop_derK)
        (resultant_ne_zero_of_isCoprime_map_fractionRing hp_h_mon hcop_qK))
      (Polynomial.leadingCoeff_ne_zero.mpr hp_h_der_ne))
      (Polynomial.leadingCoeff_ne_zero.mpr hp_q_ne)
  have hBad_deg : (Polynomial.resultant p_h p_h.derivative * Polynomial.resultant p_h p_q *
      p_h.derivative.leadingCoeff * p_q.leadingCoeff).totalDegree < #S := by
    have : (Polynomial.resultant p_h p_h.derivative * Polynomial.resultant p_h p_q *
        p_h.derivative.leadingCoeff * p_q.leadingCoeff).totalDegree ≤
        2 * d * d + 2 * d * D_q + d + D_q := by
      have : p_h.derivative.leadingCoeff.totalDegree ≤ d := hp_der_coeff_deg _
      have : p_q.leadingCoeff.totalDegree ≤ D_q := hp_q_coeff_deg _
      total_degree
    nlinarith
  obtain ⟨b, hbS, hb_ne⟩ := exists_eval_ne_zero_of_totalDegree_lt_card hBad_ne hBad_deg
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hb_ne
  obtain ⟨⟨⟨hbR₁, hbR₂⟩, hbL₁⟩, hbL₂⟩ := hb_ne
  refine ⟨a, b, c_m, haS, hbS, rfl, hc_m, ?_⟩
  have hspec_Ph : specZeroPoly (C c_m⁻¹ * preprocPoly a b h) = p_h.map (eval b) := by
    simp [specZeroPoly_mul, specZeroPoly_C, specZeroPoly_preprocPoly_eq_map_eval, p_h, H₀,
      lastVariableEquiv_C, Polynomial.map_mul]
  obtain ⟨hPh_mon, hPh_deg⟩ := monic_natDegree_C_inv_preprocPoly a b rfl hc_m
  exact ⟨hPh_mon, hPh_deg, irreducible_C_inv_preprocPoly a b hh hc_m,
    hspec_Ph ▸ hp_h_mon.map (eval b),
    by rw [hspec_Ph, hp_h_mon.natDegree_map, hp_h_deg],
    by rw [Polynomial.Separable, hspec_Ph, Polynomial.derivative_map]
       exact isCoprime_map_of_eval_resultant_ne_zero (eval b) hp_h_mon hbL₁ hbR₁,
    fun h0 => hbL₂ (by
      simpa [specZeroPoly_preprocPoly_eq_map_eval, p_q, Q₀] using
        congrArg (fun p => p.coeff p_q.natDegree) h0),
    hspec_Ph ▸ (specZeroPoly_preprocPoly_eq_map_eval a b q) ▸
      isCoprime_map_of_eval_resultant_ne_zero (eval b) hp_h_mon hbL₂ hbR₂⟩

/-- Infinite-field corollary of `exists_valid_preproc_finset` (independent of `q.totalDegree`). -/
theorem exists_valid_preproc_infinite {F : Type*} [Field F] [Infinite F] {n : ℕ}
    {h q : MvPolynomial (Fin n) F} (hh : Irreducible h) (hq0 : q ≠ 0) (hndvd : ¬ h ∣ q)
    (hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0) :
    ∃ (a b : Fin n → F) (c_m : F),
      c_m = eval a (homogeneousComponent h.totalDegree h) ∧ c_m ≠ 0 ∧
      let P_h := C c_m⁻¹ * preprocPoly a b h
      let P_q := preprocPoly a b q
      (lastVariableEquiv F n P_h).Monic ∧ (lastVariableEquiv F n P_h).natDegree = h.totalDegree ∧
      Irreducible P_h ∧ (specZeroPoly P_h).Monic ∧ (specZeroPoly P_h).natDegree = h.totalDegree ∧
      (specZeroPoly P_h).Separable ∧ specZeroPoly P_q ≠ 0 ∧
      IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) := by
  let B := 2 * h.totalDegree * (h.totalDegree + q.totalDegree) + h.totalDegree + q.totalDegree + 3
  let S := (range B).map (Infinite.natEmbedding F)
  obtain ⟨a, b, c_m, -, -, hrest⟩ :=
    exists_valid_preproc_finset hh le_rfl hq0 le_rfl hndvd hpderiv S (by simp [S, B])
  exact ⟨a, b, c_m, hrest⟩

end ValidPreprocessing

/-! ### Multivariate Hensel lifting and linear power-series factorization -/

section MultivariateHensel

/-- Embed `P : MvPolynomial (Fin (n + 1)) K` into `(MvPowerSeries (Fin n) L)[Y]`. -/
noncomputable def mvPolyToPowerSeriesPoly {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) : Polynomial (MvPowerSeries (Fin n) L) :=
  ((lastVariableEquiv K n P).map (MvPolynomial.map (algebraMap K L))).map
    MvPolynomial.coeToMvPowerSeries.ringHom

theorem eval_mvPolyToPowerSeriesPoly_eq_aeval {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (φ : MvPowerSeries (Fin n) L) :
    (mvPolyToPowerSeriesPoly (L := L) P).eval φ =
      aeval (Fin.lastCases φ MvPowerSeries.X) (MvPolynomial.map (algebraMap K L) P) := by
  let Φ₁ : MvPolynomial (Fin (n + 1)) K →+* MvPowerSeries (Fin n) L :=
    (Polynomial.evalRingHom φ).comp
      (((Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom).comp
        (Polynomial.mapRingHom (MvPolynomial.map (algebraMap K L)))).comp
          (lastVariableEquiv K n).toRingHom)
  let Φ₂ : MvPolynomial (Fin (n + 1)) K →+* MvPowerSeries (Fin n) L :=
    (aeval (Fin.lastCases φ MvPowerSeries.X) :
      MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
      (MvPolynomial.map (algebraMap K L))
  change Φ₁ P = Φ₂ P
  have hhom : Φ₁ = Φ₂ :=
    ringHom_ext (fun c => by simp [Φ₁, Φ₂, lastVariableEquiv_C, MvPowerSeries.algebraMap_apply])
      fun k => Fin.lastCases (by simp [Φ₁, Φ₂, lastVariableEquiv_X_last])
        (fun i => by simp [Φ₁, Φ₂, lastVariableEquiv_X_castSucc]) k
  exact RingHom.congr_fun hhom P

private theorem mvPowerSeries_sub_mem_pow_eval {L : Type*} [CommRing L] {n : ℕ}
    (G : Polynomial (MvPolynomial (Fin n) L)) {φ : MvPowerSeries (Fin n) L}
    {q : MvPolynomial (Fin n) L} {k : ℕ}
    (hagree : ∀ s : Fin n →₀ ℕ, s.degree ≤ k → MvPowerSeries.coeff s φ = q.coeff s)
    {s : Fin n →₀ ℕ} (hs : s.degree ≤ k) :
    MvPowerSeries.coeff s ((G.map MvPolynomial.coeToMvPowerSeries.ringHom).eval φ) =
      (G.eval q).coeff s := by
  have hpow (m : ℕ) : ∀ u : Fin n →₀ ℕ, u.degree ≤ k →
      MvPowerSeries.coeff u (φ ^ m) = ((q : MvPowerSeries (Fin n) L) ^ m).coeff u := by
    induction m with
    | zero =>
      intro u _
      simp
    | succ m ih =>
      intro u hu
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine sum_congr rfl fun ab hab => ?_
      have hdeg : ab.1.degree + ab.2.degree = u.degree := by
        rw [← map_add, HasAntidiagonal.mem_antidiagonal.mp hab]
      rw [ih ab.1 (by omega), hagree ab.2 (by omega), MvPolynomial.coeff_coe]
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    map_sum, coeff_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPowerSeries.coeff_mul,
    ← MvPolynomial.coeff_coe, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPowerSeries.coeff_mul]
  refine sum_congr rfl fun ab hab => ?_
  have hdeg : ab.1.degree + ab.2.degree = s.degree := by
    rw [← map_add, HasAntidiagonal.mem_antidiagonal.mp hab]
  rw [hpow m ab.2 (by omega)]

private theorem eval_ne_zero_of_isCoprime_eval_zero {L : Type*} [Field L]
    {A B : Polynomial L} (hcop : IsCoprime A B) {α : L} (hroot : A.eval α = 0) :
    B.eval α ≠ 0 := by
  intro hB0
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hB0
  exact Polynomial.not_isUnit_X_sub_C α
    (IsUnit.of_mul_eq_one (u * q₁ + v * q₂) (by
      rw [hq₂, hq₁] at huv
      linear_combination huv))

private theorem map_constantCoeff_mvPolyToPowerSeriesPoly {F L : Type*} [CommRing F] [CommRing L]
    [Algebra F L] {n : ℕ} (W : MvPolynomial (Fin (n + 1)) F) :
    (mvPolyToPowerSeriesPoly (L := L) W).map MvPowerSeries.constantCoeff =
      (specZeroPoly W).map (algebraMap F L) := by
  ext k
  simp only [mvPolyToPowerSeriesPoly, specZeroPoly, Polynomial.coeff_map,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, coeff_map,
    constantCoeff_eq]

private noncomputable def henselStep {L : Type*} [Field L] {n : ℕ} (c : L)
    (G : Polynomial (MvPolynomial (Fin n) L)) (q : MvPolynomial (Fin n) L) :
    MvPolynomial (Fin n) L :=
  q - C c⁻¹ * G.eval q

private noncomputable def henselApprox {L : Type*} [Field L] {n : ℕ} (c : L)
    (G : Polynomial (MvPolynomial (Fin n) L)) : ℕ → MvPolynomial (Fin n) L
  | 0 => 0
  | k + 1 => henselStep c G (henselApprox c G k)

private theorem henselStep_contr {L : Type*} [Field L] {n : ℕ} {c : L}
    {G : Polynomial (MvPolynomial (Fin n) L)}
    (h1_sub : 1 - C c⁻¹ * G.coeff 1 ∈ MvPolynomial.idealOfVars (Fin n) L)
    {q₁ q₂ : MvPolynomial (Fin n) L} (hq₁ : q₁ ∈ MvPolynomial.idealOfVars (Fin n) L)
    (hq₂ : q₂ ∈ MvPolynomial.idealOfVars (Fin n) L) {k : ℕ}
    (hdiff : q₁ - q₂ ∈ MvPolynomial.idealOfVars (Fin n) L ^ k) :
    henselStep c G q₁ - henselStep c G q₂ ∈ MvPolynomial.idealOfVars (Fin n) L ^ (k + 1) := by
  set I := MvPolynomial.idealOfVars (Fin n) L
  have hpow_diff : ∀ j ≥ 2, q₁ ^ j - q₂ ^ j ∈ I ^ (k + 1) := by
    intro j hj2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj1
      · rw [show q₁ ^ 2 - q₂ ^ 2 = (q₁ - q₂) * (q₁ + q₂) by ring, pow_succ]
        exact Submodule.mul_mem_mul hdiff (Submodule.add_mem I hq₁ hq₂)
      · rw [show q₁ ^ (j + 1) - q₂ ^ (j + 1) = q₁ * (q₁ ^ j - q₂ ^ j) + (q₁ - q₂) * q₂ ^ j by ring]
        refine Submodule.add_mem _ (Ideal.mul_mem_left _ q₁ (ih (by omega))) ?_
        rw [pow_succ]
        exact Submodule.mul_mem_mul hdiff (Ideal.pow_mem_of_mem I hq₂ j (by omega))
  have hsplit (q : MvPolynomial (Fin n) L) :
      ∑ j ∈ range (G.natDegree + 1), G.coeff j * q ^ j =
        G.coeff 0 + G.coeff 1 * q +
          ∑ j ∈ range (G.natDegree + 1) with 2 ≤ j, G.coeff j * q ^ j := by
    rcases eq_or_ne G.natDegree 0 with hd0 | hd0
    · rw [hd0]
      have hfil : ({j ∈ range 1 | 2 ≤ j} : Finset ℕ) = ∅ := by
        ext x
        simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
        omega
      rw [hfil, sum_empty, add_zero, sum_range_one, pow_zero, mul_one,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < 1), zero_mul, add_zero]
    · have hunion : range (G.natDegree + 1) =
          insert 0 (insert 1 ({j ∈ range (G.natDegree + 1) | 2 ≤ j})) := by
        ext j
        simp only [mem_range, mem_insert, mem_filter]
        omega
      conv_lhs => rw [hunion]
      rw [sum_insert (by
        simp only [mem_insert, mem_filter]
        omega),
        sum_insert (by
          simp only [mem_filter]
          omega)]
      ring
  have hdecomp : henselStep c G q₁ - henselStep c G q₂ =
      (1 - C c⁻¹ * G.coeff 1) * (q₁ - q₂) -
        C c⁻¹ * ∑ j ∈ range (G.natDegree + 1) with 2 ≤ j, G.coeff j * (q₁ ^ j - q₂ ^ j) := by
    simp only [henselStep, Polynomial.eval_eq_sum_range, hsplit q₁, hsplit q₂]
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  rw [hdecomp]
  refine Submodule.sub_mem _ (by
      rw [pow_succ']
      exact Submodule.mul_mem_mul h1_sub hdiff)
    (Ideal.mul_mem_left _ _ (Submodule.sum_mem _ fun j hj =>
      Ideal.mul_mem_left _ _ (hpow_diff j (mem_filter.mp hj).2)))

private theorem henselApprox_mem_idealOfVars {L : Type*} [Field L] {n : ℕ} {c : L}
    {G : Polynomial (MvPolynomial (Fin n) L)} (hG0 : G.coeff 0 ∈ MvPolynomial.idealOfVars (Fin n) L)
    (k : ℕ) : henselApprox c G k ∈ MvPolynomial.idealOfVars (Fin n) L := by
  set I := MvPolynomial.idealOfVars (Fin n) L
  induction k with
  | zero => exact Submodule.zero_mem I
  | succ k ih =>
    refine Submodule.sub_mem I ih (Ideal.mul_mem_left I _ ?_)
    rw [Polynomial.eval_eq_sum_range]
    refine Submodule.sum_mem I fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using hG0
    · exact Ideal.mul_mem_left I _ (Ideal.pow_mem_of_mem I ih j (Nat.pos_of_ne_zero hj0))

/-- Existence and uniqueness of multivariate Hensel power-series root lifting.
If `P : MvPolynomial (Fin (n + 1)) K` satisfies `((specZeroPoly P).map (algebraMap K L)).eval α = 0`
and `((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0`, then there exists a unique
`φ : MvPowerSeries (Fin n) L` with `constantCoeff φ = α` and
`(mvPolyToPowerSeriesPoly P).eval φ = 0`. -/
theorem existsUnique_mvPowerSeries_root {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) {α : L}
    (hroot0 : ((specZeroPoly P).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0) :
    ∃! φ : MvPowerSeries (Fin n) L,
      MvPowerSeries.constantCoeff φ = α ∧ (mvPolyToPowerSeriesPoly (L := L) P).eval φ = 0 := by
  classical
  let I := MvPolynomial.idealOfVars (Fin n) L
  let P_L := (lastVariableEquiv K n P).map (MvPolynomial.map (algebraMap K L))
  let G := Polynomial.taylor (C α) P_L
  have hspec_eq : (specZeroPoly P).map (algebraMap K L) = P_L.map MvPolynomial.constantCoeff := by
    ext k
    simp [specZeroPoly, P_L]
  have hcc_eval (R : Polynomial (MvPolynomial (Fin n) L)) :
      constantCoeff (R.eval (C α)) = (R.map MvPolynomial.constantCoeff).eval α := by
    rw [Polynomial.eval_map, ← Polynomial.eval₂_hom MvPolynomial.constantCoeff (C α)]
    simp
  have hG0 : G.coeff 0 ∈ I := by
    rw [mem_idealOfVars_iff_constantCoeff]
    simp only [G, Polynomial.taylor_coeff_zero, hcc_eval, ← hspec_eq, hroot0]
  set c : L := ((specZeroPoly P).map (algebraMap K L)).derivative.eval α
  have h1_sub : 1 - C c⁻¹ * G.coeff 1 ∈ I := by
    rw [mem_idealOfVars_iff_constantCoeff, map_sub, map_one, map_mul, constantCoeff_C,
      show constantCoeff (G.coeff 1) = c by
        simp only [G, c, Polynomial.taylor_coeff_one, hcc_eval, ← Polynomial.derivative_map,
          ← hspec_eq],
      inv_mul_cancel₀ hderiv0, sub_self]
  have happrox_diff : ∀ k, henselApprox c G (k + 1) - henselApprox c G k ∈ I ^ (k + 1) :=
    fun k => by
    induction k with
    | zero => simpa [henselApprox] using henselApprox_mem_idealOfVars (c := c) hG0 1
    | succ k ih =>
      exact henselStep_contr h1_sub (henselApprox_mem_idealOfVars hG0 (k + 1))
        (henselApprox_mem_idealOfVars hG0 k) ih
  have happrox_eval : ∀ k, G.eval (henselApprox c G k) ∈ I ^ (k + 1) := fun k => by
    have heq : G.eval (henselApprox c G k) =
        C c * -(henselApprox c G (k + 1) - henselApprox c G k) := by
      simp [henselApprox, henselStep, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hderiv0]
    exact heq ▸ Ideal.mul_mem_left _ _ (Submodule.neg_mem _ (happrox_diff k))
  have happrox_stable : ∀ {k m : ℕ}, k ≤ m →
      henselApprox c G m - henselApprox c G k ∈ I ^ (k + 1) := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [show henselApprox c G (m + 1) - henselApprox c G k =
        (henselApprox c G (m + 1) - henselApprox c G m) +
          (henselApprox c G m - henselApprox c G k) by ring]
      exact Submodule.add_mem _
        (Ideal.pow_le_pow_right (by omega : k + 1 ≤ m + 1) (happrox_diff m)) ih
  let ψ : MvPowerSeries (Fin n) L := fun s => (henselApprox c G s.degree).coeff s
  have hψ_agree (k : ℕ) (s : Fin n →₀ ℕ) (hs : s.degree ≤ k) :
      MvPowerSeries.coeff s ψ = (henselApprox c G k).coeff s := by
    have h0 := (mem_pow_idealOfVars_iff' _ _).mp (happrox_stable hs) s (Nat.lt_succ_self s.degree)
    change (henselApprox c G s.degree).coeff s = _
    exact (sub_eq_zero.mp (by simpa using h0)).symm
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hψ_agree 0 0 (by simp)]
    simp [henselApprox]
  have hψ_eval : (G.map MvPolynomial.coeToMvPowerSeries.ringHom).eval ψ = 0 := by
    ext s
    rw [MvPowerSeries.coeff_zero, mvPowerSeries_sub_mem_pow_eval G (hψ_agree s.degree) le_rfl]
    exact (mem_pow_idealOfVars_iff' _ _).mp (happrox_eval s.degree) s (Nat.lt_succ_self s.degree)
  have hshift_iff (φ : MvPowerSeries (Fin n) L) :
      (mvPolyToPowerSeriesPoly (L := L) P).eval φ = 0 ↔
        (G.map MvPolynomial.coeToMvPowerSeries.ringHom).eval (φ - MvPowerSeries.C α) = 0 := by
    rw [show G.map MvPolynomial.coeToMvPowerSeries.ringHom =
          Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) P) by
        simp [G, mvPolyToPowerSeriesPoly, P_L, Polynomial.map_taylor],
      Polynomial.taylor_eval, sub_add_cancel]
  refine ⟨ψ + MvPowerSeries.C α, ⟨by simp [hψ0], by rwa [hshift_iff, add_sub_cancel_right]⟩,
    fun φ ⟨hφ0, hφ_ev⟩ => ?_⟩
  set ψ' := φ - MvPowerSeries.C α
  have hψ'_ev : (G.map MvPolynomial.coeToMvPowerSeries.ringHom).eval ψ' = 0 :=
    (hshift_iff φ).mp hφ_ev
  have htrunc_I (k : ℕ) : MvPowerSeries.truncTotal (k + 1) ψ' ∈ I := by
    rw [mem_idealOfVars_iff_constantCoeff, constantCoeff_eq, MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left (by simp : (0 : Fin n →₀ ℕ).degree < k + 1),
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [ψ', hφ0]
  have htrunc_eq : ∀ k, MvPowerSeries.truncTotal (k + 1) ψ' - henselApprox c G k ∈ I ^ (k + 1) :=
    fun k => by
    induction k with
    | zero => simpa [henselApprox] using htrunc_I 0
    | succ k ih =>
      set q' := MvPowerSeries.truncTotal (k + 2) ψ'
      have hq'_q₀ : q' - MvPowerSeries.truncTotal (k + 1) ψ' ∈ I ^ (k + 1) :=
        (mem_pow_idealOfVars_iff' _ _).mpr fun s hs => by
          simp [q', MvPowerSeries.coeff_truncTotal_eq_ite, hs, Nat.lt_trans hs (Nat.lt_succ_self _)]
      have hstep_diff : henselStep c G q' - henselApprox c G (k + 1) ∈ I ^ (k + 2) :=
        henselStep_contr h1_sub (htrunc_I (k + 1)) (henselApprox_mem_idealOfVars hG0 k)
          (by simpa [sub_add_sub_cancel] using Submodule.add_mem _ hq'_q₀ ih)
      have hq'_step : q' - henselStep c G q' ∈ I ^ (k + 2) := by
        rw [show q' - henselStep c G q' = C c⁻¹ * G.eval q' by simp [henselStep]]
        refine Ideal.mul_mem_left _ _ ((mem_pow_idealOfVars_iff' _ _).mpr fun s hs => ?_)
        rw [← mvPowerSeries_sub_mem_pow_eval G (fun u hu => by
              rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_left (Nat.lt_succ_of_le hu)])
            (Nat.le_of_lt_succ hs), hψ'_ev, MvPowerSeries.coeff_zero]
      simpa [sub_add_sub_cancel] using Submodule.add_mem _ hq'_step hstep_diff
  have hψ'_eq : ψ' = ψ := by
    ext s
    have h0 := (mem_pow_idealOfVars_iff' _ _).mp (htrunc_eq s.degree) s (Nat.lt_succ_self s.degree)
    change MvPowerSeries.coeff s ψ' = (henselApprox c G s.degree).coeff s
    exact sub_eq_zero.mp (by simpa [MvPowerSeries.coeff_truncTotal_eq_ite] using h0)
  linear_combination hψ'_eq

/-- Canonical multivariate Hensel power-series root `φ_α(x) ∈ MvPowerSeries (Fin n) L` attached to
`P : MvPolynomial (Fin (n + 1)) K` and `α ∈ L`. -/
noncomputable def mvHenselRoot {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) (α : L) : MvPowerSeries (Fin n) L :=
  @dite _ (((specZeroPoly P).map (algebraMap K L)).eval α = 0 ∧
      ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0)
    (Classical.dec _)
    (fun h => (existsUnique_mvPowerSeries_root P h.1 h.2).choose)
    (fun _ => MvPowerSeries.C α)

theorem mvHenselRoot_spec {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) {α : L}
    (hroot0 : ((specZeroPoly P).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0) :
    MvPowerSeries.constantCoeff (mvHenselRoot P α) = α ∧
      (mvPolyToPowerSeriesPoly (L := L) P).eval (mvHenselRoot P α) = 0 := by
  unfold mvHenselRoot
  rw [dite_eq_left ⟨hroot0, hderiv0⟩]
  exact (existsUnique_mvPowerSeries_root P hroot0 hderiv0).choose_spec.1

theorem mvHenselRoot_unique {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) {α : L}
    (hroot0 : ((specZeroPoly P).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0)
    {φ : MvPowerSeries (Fin n) L} (hφ0 : MvPowerSeries.constantCoeff φ = α)
    (hφ_ev : (mvPolyToPowerSeriesPoly (L := L) P).eval φ = 0) :
    φ = mvHenselRoot P α := by
  unfold mvHenselRoot
  rw [dite_eq_left ⟨hroot0, hderiv0⟩]
  exact (existsUnique_mvPowerSeries_root P hroot0 hderiv0).choose_spec.2 φ ⟨hφ0, hφ_ev⟩

/-- Complete multivariate linear power-series factorization.
If `P : MvPolynomial (Fin (n + 1)) K` is monic in `y` (`(lastVariableEquiv K n P).Monic`) and
`specZeroPoly P` is separable over `K`, then over any algebraically closed extension `L` of `K`,
`mvPolyToPowerSeriesPoly P` factors in `(MvPowerSeries (Fin n) L)[Y]` as
`∏ α ∈ Z, (Y - C (mvHenselRoot P α))`, where `Z` is the root set of `specZeroPoly P` in `L`. -/
theorem prod_X_sub_C_mvHenselRoot {K L : Type*} [Field K] [Field L] [IsAlgClosed L] [Algebra K L]
    {n : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hmon : (lastVariableEquiv K n P).Monic) (hsep : (specZeroPoly P).Separable) :
    let Z := @Multiset.toFinset L (Classical.decEq L) ((specZeroPoly P).map (algebraMap K L)).roots
    mvPolyToPowerSeriesPoly (L := L) P =
      ∏ α ∈ Z, (Polynomial.X -
        Polynomial.C (mvHenselRoot P α) : Polynomial (MvPowerSeries (Fin n) L)) := by
  classical
  intro Z
  set f₀ := specZeroPoly P
  set f₀L := f₀.map (algebraMap K L)
  have hf₀_mon : f₀.Monic := hmon.map MvPolynomial.constantCoeff
  have hf₀L_mon : f₀L.Monic := hf₀_mon.map (algebraMap K L)
  have hf₀L_sep : f₀L.Separable := hsep.map
  have hF_mon : (mvPolyToPowerSeriesPoly (L := L) P).Monic :=
    (hmon.map (MvPolynomial.map (algebraMap K L))).map MvPolynomial.coeToMvPowerSeries.ringHom
  have hF_deg : (mvPolyToPowerSeriesPoly (L := L) P).natDegree =
      (lastVariableEquiv K n P).natDegree :=
    ((hmon.map (MvPolynomial.map (algebraMap K L))).natDegree_map
      MvPolynomial.coeToMvPowerSeries.ringHom).trans (hmon.natDegree_map _)
  have hf₀L_deg : f₀L.natDegree = (lastVariableEquiv K n P).natDegree :=
    (hf₀_mon.natDegree_map (algebraMap K L)).trans (hmon.natDegree_map MvPolynomial.constantCoeff)
  have hZ_card : Z.card = (lastVariableEquiv K n P).natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf₀L_sep),
      (IsAlgClosed.splits f₀L).natDegree_eq_card_roots.symm, hf₀L_deg]
  have hZ_spec : ∀ α ∈ Z, f₀L.eval α = 0 ∧ f₀L.derivative.eval α ≠ 0 := fun α hα =>
    let hev := (Polynomial.mem_roots hf₀L_mon.ne_zero).mp (Multiset.mem_toFinset.mp hα)
    ⟨hev, eval_ne_zero_of_isCoprime_eval_zero hf₀L_sep hev⟩
  have hdvd : ∀ S ⊆ Z,
      (∏ α ∈ S, (Polynomial.X - Polynomial.C (mvHenselRoot P α) :
        Polynomial (MvPowerSeries (Fin n) L))) ∣ mvPolyToPowerSeriesPoly (L := L) P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S hαS ih =>
      intro hSZ
      have hαZ : α ∈ Z := hSZ (mem_insert_self α S)
      have hS_sub : S ⊆ Z := fun x hx => hSZ (mem_insert_of_mem hx)
      obtain ⟨Q, hQ⟩ := ih hS_sub
      have hα_root := (mvHenselRoot_spec P (hZ_spec α hαZ).1 (hZ_spec α hαZ).2).2
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hα_root
      have hunit : IsUnit (∏ β ∈ S, (mvHenselRoot P α - mvHenselRoot P β)) := by
        refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun β hβ => ?_
        have hβZ : β ∈ Z := hS_sub hβ
        have hne : α ≠ β := fun heq => hαS (heq ▸ hβ)
        have hc_ne : MvPowerSeries.constantCoeff (mvHenselRoot P α - mvHenselRoot P β) ≠ 0 := by
          rw [map_sub, (mvHenselRoot_spec P (hZ_spec α hαZ).1 (hZ_spec α hαZ).2).1,
            (mvHenselRoot_spec P (hZ_spec β hβZ).1 (hZ_spec β hβZ).2).1]
          exact sub_ne_zero.mpr hne
        exact MvPowerSeries.isUnit_iff_constantCoeff.mpr hc_ne.isUnit
      have hprod_eq : (∏ j ∈ S,
          (Polynomial.X - Polynomial.C (mvHenselRoot P j)).eval (mvHenselRoot P α)) =
          ∏ β ∈ S, (mvHenselRoot P α - mvHenselRoot P β) :=
        prod_congr rfl fun _ _ => by simp
      rw [hprod_eq] at hα_root
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr (hunit.mul_right_eq_zero.mp hα_root)
      rw [prod_insert hαS, hQ, hR]
      exact ⟨R, by ring⟩
  obtain ⟨U, hU⟩ := hdvd Z Subset.rfl
  have hprod_mon : (∏ α ∈ Z, (Polynomial.X - Polynomial.C (mvHenselRoot P α) :
      Polynomial (MvPowerSeries (Fin n) L))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ α ∈ Z, (Polynomial.X - Polynomial.C (mvHenselRoot P α) :
      Polynomial (MvPowerSeries (Fin n) L))).natDegree = Z.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hU_ne : U ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hU
    exact hF_mon.ne_zero hU
  have hU_mon : U.Monic := by
    rw [Polynomial.Monic.def]
    calc U.leadingCoeff = 1 * U.leadingCoeff := (one_mul _).symm
      _ = (∏ α ∈ Z, (Polynomial.X - Polynomial.C (mvHenselRoot P α) :
            Polynomial (MvPowerSeries (Fin n) L))).leadingCoeff * U.leadingCoeff := by
          rw [hprod_mon.leadingCoeff]
      _ = (mvPolyToPowerSeriesPoly (L := L) P).leadingCoeff := by
          rw [← Polynomial.leadingCoeff_mul, ← hU]
      _ = 1 := hF_mon.leadingCoeff
  have hU_deg : U.natDegree = 0 := by
    have hd := hF_deg
    rw [hU, Polynomial.natDegree_mul hprod_mon.ne_zero hU_ne, hprod_deg, hZ_card] at hd
    omega
  rw [hU, Polynomial.eq_one_of_monic_natDegree_zero hU_mon hU_deg, mul_one]

/-- Exact power-series factorization of `P_f(x, w + α)` at a simple root `α` of `specZeroPoly P_h`
when `P_f = P_h ^ M * P_q`. -/
theorem mvPoly_taylor_factor_pow {F L : Type*} [Field F] [Field L] [Algebra F L] {n M : ℕ}
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ M * P_q)
    (hsep : (specZeroPoly P_h).Separable) (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    {α : L} (hroot0 : ((specZeroPoly P_h).map (algebraMap F L)).eval α = 0) :
    let ψ : MvPowerSeries (Fin n) L := mvHenselRoot P_h α - MvPowerSeries.C α
    let P_f_shift : MvPolynomial (Fin (n + 1)) L :=
      aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
        (MvPolynomial.map (algebraMap F L) P_f)
    ∃ Q : MvPowerSeries (Fin (n + 1)) L,
      MvPowerSeries.constantCoeff ψ = 0 ∧
      MvPowerSeries.constantCoeff Q =
        (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ M *
          ((specZeroPoly P_q).map (algebraMap F L)).eval α ∧
      MvPowerSeries.constantCoeff Q ≠ 0 ∧
      (P_f_shift : MvPowerSeries (Fin (n + 1)) L) =
        (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ M * Q := by
  intro ψ P_f_shift
  set h₀L := (specZeroPoly P_h).map (algebraMap F L)
  set q₀L := (specZeroPoly P_q).map (algebraMap F L)
  have hderiv0 : h₀L.derivative.eval α ≠ 0 :=
    eval_ne_zero_of_isCoprime_eval_zero hsep.map hroot0
  have hq0_ne : q₀L.eval α ≠ 0 :=
    eval_ne_zero_of_isCoprime_eval_zero (hcop.map (Polynomial.mapRingHom (algebraMap F L))) hroot0
  have hφ_spec := mvHenselRoot_spec P_h hroot0 hderiv0
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := by simp [ψ, hφ_spec.1]
  let S_poly : Polynomial (MvPowerSeries (Fin n) L) :=
    Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) P_h)
  have hS_root : S_poly.eval ψ = 0 := by
    simp only [S_poly, Polynomial.taylor_eval, ψ, sub_add_cancel, hφ_spec.2]
  obtain ⟨R_h, hR_h⟩ := Polynomial.dvd_iff_isRoot.mpr hS_root
  let emb : Polynomial (MvPowerSeries (Fin n) L) →+* MvPowerSeries (Fin (n + 1)) L :=
    Polynomial.eval₂RingHom
      (MvPowerSeries.rename Fin.castSucc : MvPowerSeries (Fin n) L →ₐ[L] _).toRingHom
      (MvPowerSeries.X (Fin.last n))
  have hemb_cc (U : Polynomial (MvPowerSeries (Fin n) L)) :
      MvPowerSeries.constantCoeff (emb U) = MvPowerSeries.constantCoeff (U.coeff 0) := by
    change MvPowerSeries.constantCoeff (U.eval₂ _ _) = _
    rw [Polynomial.eval₂_eq_sum_range, map_sum, sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow hj0, mul_zero]
    · intro hnot
      exact False.elim (hnot (mem_range.mpr (Nat.succ_pos _)))
  have hRh_cc : MvPowerSeries.constantCoeff (R_h.coeff 0) = h₀L.derivative.eval α := by
    have h1 := congrArg (fun p => MvPowerSeries.constantCoeff (p.coeff 1)) hR_h
    have hS1 : MvPowerSeries.constantCoeff (S_poly.coeff 1) = h₀L.derivative.eval α := by
      dsimp only [S_poly]
      rw [Polynomial.taylor_coeff_one]
      have hder_cc (W : Polynomial (MvPowerSeries (Fin n) L)) :
          MvPowerSeries.constantCoeff (W.derivative.eval (MvPowerSeries.C α)) =
            (W.map MvPowerSeries.constantCoeff).derivative.eval α := by
        rw [Polynomial.derivative_map, Polynomial.eval_map,
          ← Polynomial.eval₂_hom MvPowerSeries.constantCoeff (MvPowerSeries.C α)]
        simp
      rw [hder_cc, map_constantCoeff_mvPolyToPowerSeriesPoly]
    have hmul1 : ((Polynomial.X - Polynomial.C ψ) * R_h).coeff 1 =
        R_h.coeff 0 - ψ * R_h.coeff 1 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hS1, hmul1, map_sub, map_mul, hψ0, zero_mul, sub_zero] at h1
    exact h1.symm
  let S_q : Polynomial (MvPowerSeries (Fin n) L) :=
    Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) P_q)
  have hSq_cc : MvPowerSeries.constantCoeff (S_q.coeff 0) = q₀L.eval α := by
    dsimp only [S_q]
    rw [Polynomial.taylor_coeff_zero, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id,
      show MvPowerSeries.constantCoeff (MvPowerSeries.C α) = α by simp, ← Polynomial.eval_map,
      map_constantCoeff_mvPolyToPowerSeriesPoly]
  have hemb_shift (W : MvPolynomial (Fin (n + 1)) F) :
      ((aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
        (MvPolynomial.map (algebraMap F L) W)) : MvPowerSeries (Fin (n + 1)) L) =
      emb (Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) W)) := by
    let Ψ₁ : MvPolynomial (Fin (n + 1)) F →+* MvPowerSeries (Fin (n + 1)) L :=
      MvPolynomial.coeToMvPowerSeries.ringHom.comp
        ((aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map (algebraMap F L)))
    let Ψ₂ : MvPolynomial (Fin (n + 1)) F →+* MvPowerSeries (Fin (n + 1)) L :=
      emb.comp ((Polynomial.taylorAlgHom (MvPowerSeries.C α)).toRingHom.comp
        (((Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom).comp
          (Polynomial.mapRingHom (MvPolynomial.map (algebraMap F L)))).comp
          (lastVariableEquiv F n).toRingHom))
    change Ψ₁ W = Ψ₂ W
    have hhom : Ψ₁ = Ψ₂ := ringHom_ext
      (fun c => by simp [Ψ₁, Ψ₂, emb, lastVariableEquiv_C])
      fun k => Fin.lastCases (by simp [Ψ₁, Ψ₂, emb, lastVariableEquiv_X_last])
        (fun i => by simp [Ψ₁, Ψ₂, emb, lastVariableEquiv_X_castSucc]) k
    exact RingHom.congr_fun hhom W
  let Q : MvPowerSeries (Fin (n + 1)) L := emb (R_h ^ M * S_q)
  have hQ_cc : MvPowerSeries.constantCoeff Q = (h₀L.derivative.eval α) ^ M * q₀L.eval α := by
    simp only [Q, map_mul, map_pow, hemb_cc, hRh_cc, hSq_cc]
  refine ⟨Q, hψ0, hQ_cc, hQ_cc ▸ mul_ne_zero (pow_ne_zero M hderiv0) hq0_ne, ?_⟩
  have hPf : (P_f_shift : MvPowerSeries (Fin (n + 1)) L) = emb (S_poly ^ M * S_q) := by
    dsimp only [P_f_shift]
    rw [hemb_shift P_f, hfac, show mvPolyToPowerSeriesPoly (L := L) (P_h ^ M * P_q) =
      mvPolyToPowerSeriesPoly (L := L) P_h ^ M * mvPolyToPowerSeriesPoly (L := L) P_q by
        simp [mvPolyToPowerSeriesPoly, Polynomial.map_mul, Polynomial.map_pow],
      ← Polynomial.taylorAlgHom_apply, map_mul, map_pow]
    rfl
  rw [hPf, hR_h, mul_pow, mul_assoc, map_mul, map_pow,
    show emb (Polynomial.X - Polynomial.C ψ) =
      MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ by simp [emb]]

private theorem taylor_X_sub_C_pow_mul {R : Type*} [CommRing R] (a : R) (e : ℕ)
    (W : Polynomial R) :
    Polynomial.taylor a ((Polynomial.X - Polynomial.C a) ^ e * W) =
      Polynomial.X ^ e * Polynomial.taylor a W := by
  rw [← Polynomial.taylorAlgHom_apply, map_mul, map_pow]
  have hlin : Polynomial.taylorAlgHom a (Polynomial.X - Polynomial.C a) = Polynomial.X := by
    rw [Polynomial.taylorAlgHom_apply, map_sub, Polynomial.taylor_X, Polynomial.taylor_C,
      add_sub_cancel_right]
  rw [hlin, Polynomial.taylorAlgHom_apply]

/-- Exact multiplicity reduction via `(e - 1)`-th Hasse differentiation in `y`: if
`P_f = P_h ^ e * P_q` (`1 ≤ e`), then `H := polyHasseDerivLast (e - 1) P_f` still vanishes along
`mvHenselRoot P_h α`, while `((specZeroPoly H).map (algebraMap F L)).derivative.eval α` equals
`(e : L) * (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ e *
((specZeroPoly P_q).map (algebraMap F L)).eval α`. -/
theorem pderiv_hasseDeriv_at_mvHenselRoot {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n e : ℕ} (he1 : 1 ≤ e) {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable) (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    {α : L} (hroot0 : ((specZeroPoly P_h).map (algebraMap F L)).eval α = 0) :
    let H := polyHasseDerivLast (e - 1) P_f
    let ψ := mvHenselRoot P_h α - MvPowerSeries.C α
    let H_α := aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
      (MvPolynomial.map (algebraMap F L) H)
    MvPowerSeries.constantCoeff ψ = 0 ∧ aeval (Fin.lastCases ψ MvPowerSeries.X) H_α = 0 ∧
      constantCoeff (MvPolynomial.pderiv (Fin.last n) H_α) =
        ((specZeroPoly H).map (algebraMap F L)).derivative.eval α ∧
      ((specZeroPoly H).map (algebraMap F L)).derivative.eval α =
        (e : L) * (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ e *
          ((specZeroPoly P_q).map (algebraMap F L)).eval α := by
  intro H ψ H_α
  obtain ⟨Q, hψ0, _, _, _⟩ := mvPoly_taylor_factor_pow hfac hsep hcop hroot0
  have hspec_H : specZeroPoly H = Polynomial.hasseDeriv (e - 1) (specZeroPoly P_f) := by
    simp only [specZeroPoly, H, lastVariableEquiv_polyHasseDerivLast, Polynomial.hasseDeriv_map]
  have hder_val : ((specZeroPoly H).map (algebraMap F L)).derivative.eval α =
      (e : L) * (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ e *
        ((specZeroPoly P_q).map (algebraMap F L)).eval α := by
    rw [hspec_H, ← Polynomial.hasseDeriv_map, hfac, specZeroPoly_mul, specZeroPoly_pow,
      Polynomial.map_mul, Polynomial.map_pow]
    set h₀L := (specZeroPoly P_h).map (algebraMap F L)
    set q₀L := (specZeroPoly P_q).map (algebraMap F L)
    obtain ⟨u_h, hu_h⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
    have hu_h_val : u_h.eval α = h₀L.derivative.eval α := by
      have hd := congrArg (fun p => p.derivative.eval α) hu_h
      simpa [Polynomial.derivative_mul] using hd.symm
    have hcomp := LinearMap.congr_fun (Polynomial.hasseDeriv_comp 1 (e - 1)) (h₀L ^ e * q₀L)
    simp only [LinearMap.comp_apply, Polynomial.hasseDeriv_one', LinearMap.smul_apply,
      show 1 + (e - 1) = e by omega, Nat.choose_one_right] at hcomp
    rw [hcomp, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
      (Polynomial.taylor_coeff (r := α) (f := h₀L ^ e * q₀L) e).symm]
    conv_lhs => rw [hu_h, mul_pow, mul_assoc]
    rw [taylor_X_sub_C_pow_mul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.taylor_eval, zero_add, Polynomial.eval_mul,
      Polynomial.eval_pow, hu_h_val, mul_assoc]
  have hcc_pderiv : constantCoeff (MvPolynomial.pderiv (Fin.last n) H_α) =
      ((specZeroPoly H).map (algebraMap F L)).derivative.eval α := by
    have hp_aeval : ∀ G_L : MvPolynomial (Fin (n + 1)) L,
        MvPolynomial.pderiv (Fin.last n)
          (aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc) G_L) =
        aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
          (MvPolynomial.pderiv (Fin.last n) G_L) := by
      intro G_L
      induction G_L using MvPolynomial.induction_on with
      | C c => rw [aeval_C, algebraMap_eq, pderiv_C, map_zero]
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
      | mul_X p k ih =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_mul, map_mul, ih, aeval_X]
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [Fin.lastCases_last, map_add, pderiv_X_self, pderiv_C, add_zero, map_one]
        · rw [Fin.lastCases_castSucc, pderiv_X, Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
            map_zero, mul_zero]
    have hhom : MvPolynomial.constantCoeff.comp
        (aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom =
        (Polynomial.evalRingHom α).comp
          ((Polynomial.mapRingHom MvPolynomial.constantCoeff).comp
            (lastVariableEquiv L n).toRingHom) :=
      ringHom_ext (fun c => by simp [lastVariableEquiv_C]) fun k =>
        Fin.lastCases (by simp [lastVariableEquiv_X_last])
          (fun i => by simp [lastVariableEquiv_X_castSucc]) k
    rw [show H_α = aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
        (MvPolynomial.map (algebraMap F L) H) from rfl, hp_aeval]
    have h2 := RingHom.congr_fun hhom
      (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.map (algebraMap F L) H))
    change constantCoeff (aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc) _) =
      (specZeroPoly _).eval α at h2
    rw [h2, ← polyHasseDerivLast_one, specZeroPoly, lastVariableEquiv_polyHasseDerivLast,
      Polynomial.hasseDeriv_one, ← Polynomial.derivative_map]
    change (specZeroPoly (MvPolynomial.map (algebraMap F L) H)).derivative.eval α = _
    rw [specZeroPoly_map]
  have hH_root : aeval (Fin.lastCases ψ MvPowerSeries.X) H_α = 0 := by
    have hH_ps : (mvPolyToPowerSeriesPoly (L := L) H).eval (mvHenselRoot P_h α) = 0 := by
      have hH_eq : mvPolyToPowerSeriesPoly (L := L) H =
          Polynomial.hasseDeriv (e - 1) (mvPolyToPowerSeriesPoly (L := L) P_f) := by
        simp [mvPolyToPowerSeriesPoly, H, Polynomial.hasseDeriv_map]
      have hφ_spec := mvHenselRoot_spec P_h hroot0
        (eval_ne_zero_of_isCoprime_eval_zero hsep.map hroot0)
      obtain ⟨U_h, hU_h⟩ := Polynomial.dvd_iff_isRoot.mpr hφ_spec.2
      have hPf_poly : mvPolyToPowerSeriesPoly (L := L) P_f =
          (Polynomial.X - Polynomial.C (mvHenselRoot P_h α)) ^ e *
            (U_h ^ e * mvPolyToPowerSeriesPoly (L := L) P_q) := by
        simp only [mvPolyToPowerSeriesPoly, hfac, map_mul, map_pow, Polynomial.map_mul,
          Polynomial.map_pow]
        rw [show ((lastVariableEquiv F n P_h).map (MvPolynomial.map (algebraMap F L))).map
          MvPolynomial.coeToMvPowerSeries.ringHom = mvPolyToPowerSeriesPoly (L := L) P_h from rfl,
          hU_h, mul_pow, mul_assoc]
      rw [hH_eq, hPf_poly,
        (Polynomial.taylor_coeff (r := mvHenselRoot P_h α) (f := _) (e - 1)).symm,
        taylor_X_sub_C_pow_mul, Polynomial.coeff_X_pow_mul']
      exact ite_eq_right (by omega : ¬ e ≤ e - 1)
    have haev_eq : aeval (Fin.lastCases ψ MvPowerSeries.X) H_α =
        (mvPolyToPowerSeriesPoly (L := L) H).eval (mvHenselRoot P_h α) := by
      rw [eval_mvPolyToPowerSeriesPoly_eq_aeval]
      dsimp only [H_α]
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun i => by simp) k
      simp [ψ, MvPowerSeries.algebraMap_apply]
    rw [haev_eq, hH_ps]
  exact ⟨hψ0, hH_root, hcc_pderiv, hder_val⟩

end MultivariateHensel

section SanityChecks

private example {F : Type*} [Field F] :
    ∃! φ : MvPowerSeries (Fin 1) F,
      MvPowerSeries.constantCoeff φ = 0 ∧
        (mvPolyToPowerSeriesPoly (L := F)
          (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F)).eval φ = 0 := by
  have hspec :
      specZeroPoly (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) =
        Polynomial.X := by
    have hx1 : (1 : Fin 2) = Fin.last 1 := rfl
    have hx0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    dsimp only [specZeroPoly]
    rw [map_sub, hx1, MvPolynomial.lastVariableEquiv_X_last, hx0,
      MvPolynomial.lastVariableEquiv_X_castSucc, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, MvPolynomial.constantCoeff_X, map_zero, sub_zero]
  exact existsUnique_mvPowerSeries_root (K := F) (L := F)
    (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) (α := 0)
    (by simp [hspec]) (by simp [hspec])

private example {F : Type*} [Field F] [Infinite F] :
    ∃ (a b : Fin 1 → F) (c_m : F),
      c_m ≠ 0 ∧
      (specZeroPoly (MvPolynomial.C c_m⁻¹ *
        preprocPoly a b (MvPolynomial.X 0 : MvPolynomial (Fin 1) F))).Separable := by
  have hh : Irreducible (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) := by
    let e := (MvPolynomial.finSuccEquiv F 0).toMulEquiv
    have hX : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    exact (MulEquiv.irreducible_iff e).mp (hX ▸ Polynomial.irreducible_X)
  have hndvd : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) ∣ 1 :=
    fun hdvd ↦ hh.not_isUnit (isUnit_of_dvd_one hdvd)
  have hpd : ∃ i₀ : Fin 1, MvPolynomial.pderiv i₀ (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) ≠ 0 :=
    ⟨0, by simp⟩
  obtain ⟨a, b, c_m, -, hc, -, -, -, -, -, hsep, -, -⟩ :=
    exists_valid_preproc_infinite hh one_ne_zero hndvd hpd
  exact ⟨a, b, c_m, hc, hsep⟩

private example {F L : Type*} [Field F] [Field L] [IsAlgClosed L] [Algebra F L] :
    let P : MvPolynomial (Fin 2) F := MvPolynomial.X 1 - MvPolynomial.X 0
    let Z := @Multiset.toFinset L (Classical.decEq L) ((specZeroPoly P).map (algebraMap F L)).roots
    mvPolyToPowerSeriesPoly (L := L) P =
      ∏ α ∈ Z, (Polynomial.X -
        Polynomial.C (mvHenselRoot P α) : Polynomial (MvPowerSeries (Fin 1) L)) := by
  have hx1 : (1 : Fin 2) = Fin.last 1 := rfl
  have hx0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have hmon : (MvPolynomial.lastVariableEquiv F 1
      (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F)).Monic := by
    rw [map_sub, hx1, MvPolynomial.lastVariableEquiv_X_last, hx0,
      MvPolynomial.lastVariableEquiv_X_castSucc]
    exact Polynomial.monic_X_sub_C _
  have hsep : (specZeroPoly
      (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F)).Separable := by
    dsimp only [specZeroPoly]
    rw [map_sub, hx1, MvPolynomial.lastVariableEquiv_X_last, hx0,
      MvPolynomial.lastVariableEquiv_X_castSucc, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, MvPolynomial.constantCoeff_X, map_zero, sub_zero]
    exact Polynomial.separable_X
  exact prod_X_sub_C_mvHenselRoot hmon hsep

end SanityChecks

end Cslib.RingTheory.PowerSeries
