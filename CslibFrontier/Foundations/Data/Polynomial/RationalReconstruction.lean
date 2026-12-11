/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib / Cslib, Cauchy rational-function and Cauchy reconstruction)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rational-function and Cauchy reconstruction over fields and finite fields

Implements extended-Euclidean rational-function reconstruction (`Polynomial.PolyRat.reconstruct`)
over `F[X] / (M)` for an arbitrary field `F` (including finite fields such as `ZMod p`), together
with degree-based height and denominator bounds, modular uniqueness, completeness under
`N + D < M.natDegree`, and Cauchy rational-function interpolation (`Polynomial.PolyRat.cauchy`)
from evaluation points via `Lagrange.interpolate`.

## Main definitions

* `Polynomial.PolyRat`: documented fraction pair `{ num, den : F[X] }`.
* `Polynomial.PolyRat.height`: degree height `max num.natDegree den.natDegree`.
* `Polynomial.PolyRat.reconstruct`: extended-Euclidean rational-function reconstruction modulo
  `M : F[X]` with numerator degree bound `N` and denominator degree bound `D`.
* `Polynomial.PolyRat.cauchy`: Cauchy rational-function interpolation from evaluations on a finset
  `s : Finset F`.

## Main results

* `Polynomial.PolyRat.mul_eq_mul_of_dvd_sub_of_degree_lt`,
  `Polynomial.PolyRat.eq_of_isCoprime_of_monic`, `Polynomial.PolyRat.eq_of_dvd_sub_of_bounds`,
  `Polynomial.PolyRat.eq_of_dvd_sub_of_height_lt`: modular uniqueness under degree and height
  bounds.
* `Polynomial.PolyRat.reconstruct_eq_some`: soundness (monicity, degree/denominator bounds,
  coprimality, and modular congruence).
* `Polynomial.PolyRat.reconstruct_of_eq`: recovery of a reduced pair in the given residue class
  and degree bounds when its denominator is monic and coprime to `M` and `N + D < M.natDegree`.
* `Polynomial.PolyRat.cauchy_eq_some`, `Polynomial.PolyRat.cauchy_of_eq`: soundness and recovery
  for Cauchy rational-function interpolation at evaluations on `s : Finset F`.

## References

* [J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013], §§5.7–5.8
  (§5.7, p. 115 for rational function reconstruction; §5.8, p. 118 for Cauchy interpolation).
-/

public section

namespace Polynomial

open Finset

/-- A rational-function numerator-denominator pair `num / den` over `F[X]`. -/
@[ext]
structure PolyRat (F : Type*) [Semiring F] where
  /-- Numerator polynomial. -/
  num : F[X]
  /-- Denominator polynomial. -/
  den : F[X]

namespace PolyRat

noncomputable section

section HeightAndUniqueness

variable {F : Type*}

/-- Polynomial degree height `max num.natDegree den.natDegree`. -/
@[expose] def height [Semiring F] (p : PolyRat F) : ℕ :=
  max p.num.natDegree p.den.natDegree

theorem height_def [Semiring F] (p : PolyRat F) :
    p.height = max p.num.natDegree p.den.natDegree :=
  rfl

theorem natDegree_num_le_height [Semiring F] (p : PolyRat F) : p.num.natDegree ≤ p.height :=
  le_max_left _ _

theorem natDegree_den_le_height [Semiring F] (p : PolyRat F) : p.den.natDegree ≤ p.height :=
  le_max_right _ _

private theorem dvd_cross_of_same_residue [CommRing F] {M u : F[X]} {p q : PolyRat F} :
    M ∣ p.num - p.den * u → M ∣ q.num - q.den * u → M ∣ p.num * q.den - q.num * p.den := by
  simpa only [mul_one, mul_neg, ← sub_eq_add_neg, mul_comm p.den q.num] using
    (dvd_mul_sub_mul_mul_left_of_dvd (p := M) (a := p.num) (b := p.den) (c := q.num)
      (d := q.den) (x := 1) (y := -u))

/-- Cross-multiplication uniqueness modulo `M`: if `M ∣ p.num - p.den * u`,
`M ∣ q.num - q.den * u`, `(p.num.degree + q.den.degree < M.degree)`, and
`(q.num.degree + p.den.degree < M.degree)`, then `p.num * q.den = q.num * p.den`. -/
theorem mul_eq_mul_of_dvd_sub_of_degree_lt [Field F] {M u : F[X]} {p q : PolyRat F}
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u)
    (hdeg₁ : p.num.degree + q.den.degree < M.degree)
    (hdeg₂ : q.num.degree + p.den.degree < M.degree) :
    p.num * q.den = q.num * p.den := by
  refine sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_cross_of_same_residue hp hq) ?_)
  apply (degree_sub_le ..).trans_lt
  simpa only [degree_mul] using max_lt hdeg₁ hdeg₂

/-- Two reduced monic pairs with the same cross-product are equal. -/
theorem eq_of_isCoprime_of_monic [Field F] {p q : PolyRat F} (hmul : p.num * q.den = q.num * p.den)
    (hcp : IsCoprime p.num p.den) (hcq : IsCoprime q.num q.den) (hmp : p.den.Monic)
    (hmq : q.den.Monic) : p = q := by
  have hdvd1 : p.den ∣ q.den :=
    hcp.symm.dvd_of_dvd_mul_left ⟨q.num, by rw [hmul, mul_comm]⟩
  have hdvd2 : q.den ∣ p.den :=
    hcq.symm.dvd_of_dvd_mul_left ⟨p.num, by rw [← hmul, mul_comm]⟩
  have hden : p.den = q.den :=
    Polynomial.eq_of_monic_of_associated hmp hmq (associated_of_dvd_dvd hdvd1 hdvd2)
  have hnum : p.num = q.num := by
    rw [hden] at hmul
    exact mul_right_cancel₀ hmq.ne_zero hmul
  exact PolyRat.ext hnum hden

private theorem eq_of_dvd_sub_of_deg_bounds [Field F] {M u : F[X]} {Np Dp Nq Dq : ℕ}
    {p q : PolyRat F} (hMp : p.den.Monic) (hMq : q.den.Monic) (hcp : IsCoprime p.num p.den)
    (hcq : IsCoprime q.num q.den) (hpn : p.num.degree ≤ Np) (hqn : q.num.degree ≤ Nq)
    (hpd : p.den.natDegree ≤ Dp) (hqd : q.den.natDegree ≤ Dq)
    (h1 : Np + Dq < M.natDegree) (h2 : Nq + Dp < M.natDegree)
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u) : p = q := by
  have hM : M ≠ 0 := fun h0 => by simp [h0] at h1
  have hMdeg₁ : ((Np + Dq : ℕ) : WithBot ℕ) < M.degree := by
    rw [Polynomial.degree_eq_natDegree hM]
    exact WithBot.coe_lt_coe.mpr h1
  have hMdeg₂ : ((Nq + Dp : ℕ) : WithBot ℕ) < M.degree := by
    rw [Polynomial.degree_eq_natDegree hM]
    exact WithBot.coe_lt_coe.mpr h2
  have hpd' : p.den.degree ≤ Dp := by
    rw [Polynomial.degree_eq_natDegree hMp.ne_zero]
    exact WithBot.coe_le_coe.mpr hpd
  have hqd' : q.den.degree ≤ Dq := by
    rw [Polynomial.degree_eq_natDegree hMq.ne_zero]
    exact WithBot.coe_le_coe.mpr hqd
  have hlt₁ : p.num.degree + q.den.degree < M.degree :=
    lt_of_le_of_lt (add_le_add hpn hqd') (by simpa only [Nat.cast_add] using hMdeg₁)
  have hlt₂ : q.num.degree + p.den.degree < M.degree :=
    lt_of_le_of_lt (add_le_add hqn hpd') (by simpa only [Nat.cast_add] using hMdeg₂)
  exact eq_of_isCoprime_of_monic
    (mul_eq_mul_of_dvd_sub_of_degree_lt hp hq hlt₁ hlt₂) hcp hcq hMp hMq

/-- Modular uniqueness of reduced monic pairs under numerator/denominator degree bounds
`N + D < M.natDegree`. -/
theorem eq_of_dvd_sub_of_bounds [Field F] {M u : F[X]} {N D : ℕ} {p q : PolyRat F}
    (hMp : p.den.Monic) (hMq : q.den.Monic) (hcp : IsCoprime p.num p.den)
    (hcq : IsCoprime q.num q.den) (hpn : p.num.degree ≤ N) (hqn : q.num.degree ≤ N)
    (hpd : p.den.natDegree ≤ D) (hqd : q.den.natDegree ≤ D) (hMdeg : N + D < M.natDegree)
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u) : p = q :=
  eq_of_dvd_sub_of_deg_bounds hMp hMq hcp hcq hpn hqn hpd hqd hMdeg hMdeg hp hq

/-- Modular uniqueness of reduced monic pairs under `PolyRat.height`: if `M ∣ p.num - p.den * u`,
`M ∣ q.num - q.den * u`, and `p.height + q.height < M.natDegree`, then `p = q`. -/
theorem eq_of_dvd_sub_of_height_lt [Field F] {M u : F[X]} {p q : PolyRat F}
    (hMp : p.den.Monic) (hMq : q.den.Monic) (hcp : IsCoprime p.num p.den)
    (hcq : IsCoprime q.num q.den) (hMdeg : p.height + q.height < M.natDegree)
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u) : p = q := by
  have hpn : p.num.degree ≤ p.height :=
    le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr p.natDegree_num_le_height)
  have hqn : q.num.degree ≤ q.height :=
    le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr q.natDegree_num_le_height)
  exact eq_of_dvd_sub_of_deg_bounds hMp hMq hcp hcq hpn hqn p.natDegree_den_le_height
    q.natDegree_den_le_height hMdeg (by rw [add_comm]; exact hMdeg) hp hq

end HeightAndUniqueness

section EuclideanReconstruction

variable {F : Type*} [Field F]

private structure PolyEuclidState (F : Type*) [Field F] where
  r0 : F[X]
  t0 : F[X]
  r1 : F[X]
  t1 : F[X]

private lemma polyMeasure_mod_lt {r0 r1 : F[X]} (hr1 : r1 ≠ 0) :
    letI := Classical.decEq F
    (r0 % r1).natDegree + (if r0 % r1 = 0 then 0 else 1) <
      r1.natDegree + (if r1 = 0 then 0 else 1) := by
  classical
  have hdeg_lt := Polynomial.degree_mod_lt r0 hr1
  simp only [hr1, ↓reduceIte]
  by_cases hr2 : r0 % r1 = 0
  · simp only [hr2, Polynomial.natDegree_zero, ↓reduceIte, zero_add]
    exact Nat.succ_pos _
  · simp only [hr2, ↓reduceIte]
    have hnat : (r0 % r1).natDegree < r1.natDegree := Polynomial.natDegree_lt_natDegree hr2 hdeg_lt
    omega

open Classical in
private def polyLoop (N : ℕ) (r0 t0 r1 t1 : F[X]) : PolyEuclidState F :=
  if _h : (N : WithBot ℕ) < r1.degree then
    let q := r0 / r1
    let r2 := r0 % r1
    let t2 := t0 - q * t1
    polyLoop N r1 t1 r2 t2
  else
    ⟨r0, t0, r1, t1⟩
termination_by r1.natDegree + (if r1 = 0 then 0 else 1)
decreasing_by
  have hr1 : r1 ≠ 0 := fun h0 => by simp [h0] at _h
  have hlt := polyMeasure_mod_lt (r0 := r0) hr1
  simpa only [EuclideanDomain.mod_eq_zero] using hlt

private structure PolyStepInv (M u r0 t0 r1 t1 : F[X]) : Prop where
  r1_lt : r1.degree < r0.degree
  mod0 : M ∣ r0 - t0 * u
  mod1 : M ∣ r1 - t1 * u
  t_deg : t0.degree < t1.degree
  det : Associated (r0 * t1 - r1 * t0) M

private theorem polyStepInv_step {M u r0 t0 r1 t1 : F[X]} {N : ℕ}
    (hinv : PolyStepInv M u r0 t0 r1 t1) (hlt : (N : WithBot ℕ) < r1.degree) :
    PolyStepInv M u r1 t1 (r0 % r1) (t0 - (r0 / r1) * t1) := by
  have hr1_nz : r1 ≠ 0 := fun h0 => by simp [h0] at hlt
  have hmod_eq : r0 % r1 = r0 - r1 * (r0 / r1) := EuclideanDomain.mod_eq_sub_mul_div r0 r1
  have hq_pos : 0 < (r0 / r1).degree := by
    apply (WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hr1_nz)).mp
    simpa only [add_zero, degree_add_div hr1_nz hinv.r1_lt.le] using hinv.r1_lt
  have ht_mul : t1.degree < (r0 / r1 * t1).degree := by
    simpa only [degree_mul, zero_add] using
      WithBot.add_lt_add_right (ne_bot_of_gt hinv.t_deg) hq_pos
  have ht_next : t1.degree < (t0 - r0 / r1 * t1).degree := by
    rwa [degree_sub_eq_right_of_degree_lt (hinv.t_deg.trans ht_mul)]
  refine
    { r1_lt := Polynomial.degree_mod_lt r0 hr1_nz
      mod0 := hinv.mod1
      mod1 := ?_
      t_deg := ht_next
      det := ?_ }
  · rw [hmod_eq]
    have heq : r0 - r1 * (r0 / r1) - (t0 - (r0 / r1) * t1) * u =
        (r0 - t0 * u) - (r0 / r1) * (r1 - t1 * u) := by ring
    rw [heq]
    exact dvd_sub hinv.mod0 (dvd_mul_of_dvd_right hinv.mod1 _)
  · rw [hmod_eq, show r1 * (t0 - r0 / r1 * t1) - (r0 - r1 * (r0 / r1)) * t1 =
        -(r0 * t1 - r1 * t0) by ring, Associated.neg_left_iff]
    exact hinv.det

open Classical in
private theorem polyLoop_spec {M u r0 t0 r1 t1 : F[X]} {N : ℕ}
    (hinv : PolyStepInv M u r0 t0 r1 t1) :
    let st := polyLoop N r0 t0 r1 t1
    PolyStepInv M u st.r0 st.t0 st.r1 st.t1 ∧ st.r1.degree ≤ (N : WithBot ℕ) ∧
      ((N : WithBot ℕ) < r0.degree → (N : WithBot ℕ) < st.r0.degree) := by
  dsimp only
  rw [polyLoop]
  by_cases hlt : (N : WithBot ℕ) < r1.degree
  · simp only [hlt, ↓reduceDIte]
    have hinv' := polyStepInv_step hinv hlt
    have ih := polyLoop_spec (M := M) (u := u) (N := N) hinv'
    dsimp only at ih ⊢
    obtain ⟨hs, hle, hlast⟩ := ih
    exact ⟨hs, hle, fun _ => hlast hlt⟩
  · simp only [hlt, ↓reduceDIte]
    exact ⟨hinv, not_lt.mp hlt, id⟩
termination_by r1.natDegree + (if r1 = 0 then 0 else 1)
decreasing_by
  have hr1 : r1 ≠ 0 := fun h0 => by simp [h0] at hlt
  have hlt' := polyMeasure_mod_lt (r0 := r0) hr1
  simpa only [EuclideanDomain.mod_eq_zero] using hlt'

open Classical in
/-- Extended-Euclidean rational-function reconstruction over `F[X]` modulo `M`. Returns `some p`
with `p.den.Monic`, `p.num.degree ≤ N`, `p.den.natDegree ≤ D`, `IsCoprime p.num p.den`,
`IsCoprime p.den M`, and `M ∣ p.num - p.den * u`, when the Euclidean sequence meets the bounds. -/
def reconstruct (M u : F[X]) (N D : ℕ) : Option (PolyRat F) :=
  if M = 0 then none
  else
    let st := polyLoop N M 0 (u % M) 1
    if st.t1.natDegree ≤ D ∧ IsUnit (EuclideanDomain.gcd st.t1 M) then
      let c := st.t1.leadingCoeff⁻¹
      some ⟨Polynomial.C c * st.r1, Polynomial.C c * st.t1⟩
    else
      none

private theorem initial_polyStepInv {M : F[X]} (hM : M ≠ 0) (u : F[X]) :
    PolyStepInv M u M 0 (u % M) 1 := by
  refine
    { r1_lt := Polynomial.degree_mod_lt u hM
      mod0 := by simp
      mod1 := ?_
      t_deg := by simp
      det := by simp }
  rw [one_mul, EuclideanDomain.mod_eq_sub_mul_div u M, sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right M _)

open Classical in
/-- Soundness of `PolyRat.reconstruct`. -/
theorem reconstruct_eq_some {M u : F[X]} {N D : ℕ} {p : PolyRat F}
    (hp : reconstruct M u N D = some p) :
    M ≠ 0 ∧ p.den.Monic ∧ p.num.degree ≤ N ∧ p.den.natDegree ≤ D ∧
      IsCoprime p.num p.den ∧ IsCoprime p.den M ∧ M ∣ p.num - p.den * u := by
  rw [reconstruct] at hp
  by_cases hM : M = 0
  · simp [hM] at hp
  · simp only [hM, ↓reduceIte] at hp
    let st := polyLoop N M 0 (u % M) 1
    change (if st.t1.natDegree ≤ D ∧ IsUnit (EuclideanDomain.gcd st.t1 M) then
      some ⟨Polynomial.C st.t1.leadingCoeff⁻¹ * st.r1,
        Polynomial.C st.t1.leadingCoeff⁻¹ * st.t1⟩ else none) = some p at hp
    split_ifs at hp with hcond
    rcases hcond with ⟨htD, hgcd⟩
    have hpeq : (⟨Polynomial.C st.t1.leadingCoeff⁻¹ * st.r1,
        Polynomial.C st.t1.leadingCoeff⁻¹ * st.t1⟩ : PolyRat F) = p := Option.some.inj hp
    have hspec := polyLoop_spec (M := M) (u := u) (N := N) (initial_polyStepInv hM u)
    change PolyStepInv M u st.r0 st.t0 st.r1 st.t1 ∧ st.r1.degree ≤ (N : WithBot ℕ) ∧ _ at hspec
    rcases hspec with ⟨hinv, hrN, _⟩
    have hlc : st.t1.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (degree_ne_bot.mp (ne_bot_of_gt hinv.t_deg))
    have hc_ne := inv_ne_zero hlc
    have hCunit : IsUnit (Polynomial.C st.t1.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr (Ne.isUnit hc_ne)
    have hmonic : (Polynomial.C st.t1.leadingCoeff⁻¹ * st.t1).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit (Ne.isUnit hc_ne),
        inv_mul_cancel₀ hlc]
    have hcop_tM : IsCoprime st.t1 M := EuclideanDomain.gcd_isUnit_iff.mp hgcd
    have hcop_rt : IsCoprime st.r1 st.t1 := by
      apply IsRelPrime.isCoprime
      intro d hdr hdt
      exact hcop_tM.isUnit_of_dvd' hdt
        ((dvd_sub (dvd_mul_of_dvd_right hdt _) (dvd_mul_of_dvd_left hdr _)).trans hinv.det.dvd)
    rw [← hpeq]
    refine ⟨hM, hmonic, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_trans (Polynomial.degree_mul_le _ _) ?_
      simpa only [Polynomial.degree_C hc_ne, zero_add] using hrN
    · simpa only [Polynomial.natDegree_C_mul hc_ne] using htD
    · exact ((isCoprime_mul_unit_left_left hCunit st.r1
          (Polynomial.C st.t1.leadingCoeff⁻¹ * st.t1)).mpr
        ((isCoprime_mul_unit_left_left hCunit st.t1 st.r1).mpr hcop_rt.symm).symm)
    · exact (isCoprime_mul_unit_left_left hCunit _ _).mpr hcop_tM
    · simpa only [mul_sub, mul_assoc] using
        dvd_mul_of_dvd_right hinv.mod1 (Polynomial.C st.t1.leadingCoeff⁻¹)

open Classical in
/-- Completeness of `PolyRat.reconstruct`: recovers `some p` whenever `N + D < M.natDegree`,
`p.den.Monic`, `IsCoprime p.num p.den`, `IsCoprime p.den M`, `p.num.degree ≤ N`,
`p.den.natDegree ≤ D`, and `M ∣ p.num - p.den * u`. -/
theorem reconstruct_of_eq {M u : F[X]} {N D : ℕ} {p : PolyRat F}
    (hMp : p.den.Monic) (hcp : IsCoprime p.num p.den) (hcM : IsCoprime p.den M)
    (hpn : p.num.degree ≤ N) (hpd : p.den.natDegree ≤ D) (hMdeg : N + D < M.natDegree)
    (hmod : M ∣ p.num - p.den * u) : reconstruct M u N D = some p := by
  have hM : M ≠ 0 := fun h0 => by simp [h0] at hMdeg
  rw [reconstruct]
  simp only [hM, ↓reduceIte]
  let st := polyLoop N M 0 (u % M) 1
  change (if st.t1.natDegree ≤ D ∧ IsUnit (EuclideanDomain.gcd st.t1 M) then
    some ⟨Polynomial.C st.t1.leadingCoeff⁻¹ * st.r1,
      Polynomial.C st.t1.leadingCoeff⁻¹ * st.t1⟩ else none) = some p
  have hspec := polyLoop_spec (M := M) (u := u) (N := N) (initial_polyStepInv hM u)
  change PolyStepInv M u st.r0 st.t0 st.r1 st.t1 ∧ st.r1.degree ≤ (N : WithBot ℕ) ∧ _ at hspec
  obtain ⟨hinv, hrN, hprev⟩ := hspec
  have hMdeg' : (N : WithBot ℕ) + D < M.degree := by
    rw [degree_eq_natDegree hM]
    exact_mod_cast hMdeg
  have hN : (N : WithBot ℕ) < st.r0.degree := hprev (by
    rw [degree_eq_natDegree hM]
    exact_mod_cast (by omega : N < M.natDegree))
  -- The leading product of the determinant gives the full degree of the modulus.
  have hdet : st.r0.degree + st.t1.degree = M.degree := by
    have hlt : (st.r1 * st.t0).degree < (st.r0 * st.t1).degree := by
      rw [degree_mul, degree_mul]
      exact (add_le_add hinv.r1_lt.le (le_refl st.t0.degree)).trans_lt
        (WithBot.add_lt_add_left (ne_bot_of_gt hinv.r1_lt) hinv.t_deg)
    simpa only [degree_sub_eq_left_of_degree_lt hlt, degree_mul] using
      degree_eq_degree_of_associated hinv.det
  have hcross : p.num * st.t1 = st.r1 * p.den := by
    apply mul_eq_mul_of_dvd_sub_of_degree_lt (q := ⟨st.r1, st.t1⟩) hmod hinv.mod1
    · exact hdet ▸ WithBot.add_lt_add_right (ne_bot_of_gt hinv.t_deg) (hpn.trans_lt hN)
    · exact (add_le_add hrN (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hpd))).trans_lt
        hMdeg'
  -- The other row determines the common polynomial factor in the numerator and denominator.
  obtain ⟨y, hy⟩ := hinv.det.dvd.trans
    (dvd_cross_of_same_residue (p := ⟨st.r0, st.t0⟩) hinv.mod0 hmod)
  have hb_eq : p.den = y * st.t1 := by
    apply mul_left_cancel₀ (hinv.det.ne_zero_iff.mpr hM)
    calc
      _ = (st.r0 * p.den - p.num * st.t0) * st.t1 := by linear_combination st.t0 * hcross
      _ = _ := by rw [hy, mul_assoc]
  have ha_eq : p.num = y * st.r1 := by
    apply mul_right_cancel₀ (degree_ne_bot.mp (ne_bot_of_gt hinv.t_deg))
    rw [hcross, hb_eq]
    ring
  have hy_unit : IsUnit y := hcp.isUnit_of_dvd' ⟨_, ha_eq⟩ ⟨_, hb_eq⟩
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hy_unit
  have htD : st.t1.natDegree ≤ D := by simpa only [hb_eq, natDegree_C_mul hc.ne_zero] using hpd
  have hcop : IsCoprime st.t1 M := hcM.of_isCoprime_of_dvd_left ⟨C c, hb_eq.trans (mul_comm ..)⟩
  rw [ite_eq_left ⟨htD, EuclideanDomain.gcd_isUnit_iff.mpr hcop⟩]
  have hlead : c * st.t1.leadingCoeff = 1 := by
    simpa only [hb_eq, leadingCoeff_C_mul_of_isUnit hc] using hMp.leadingCoeff
  rw [inv_eq_of_mul_eq_one_left hlead, ← ha_eq, ← hb_eq]

end EuclideanReconstruction

section Cauchy

variable {F : Type*} [Field F]

open Classical in
/-- Cauchy rational-function interpolation from evaluations `vals : F → F` at nodes `s : Finset F`
via `Lagrange.interpolate` and `PolyRat.reconstruct`. -/
def cauchy (s : Finset F) (vals : F → F) (N D : ℕ) : Option (PolyRat F) :=
  reconstruct (∏ a ∈ s, (X - C a)) (Lagrange.interpolate s id vals) N D

private theorem dvd_prod_X_sub_C_iff {s : Finset F} {f : F[X]} :
    (∏ a ∈ s, (X - C a)) ∣ f ↔ ∀ a ∈ s, f.eval a = 0 := by
  simpa only [Lagrange.nodal_eq, id_eq] using
    (Lagrange.nodal_dvd_iff_eval_eq_zero (s := s) (v := id) (f := f)
      (fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij)))

open Classical in
private theorem isCoprime_prod_X_sub_C_iff {s : Finset F} {b : F[X]} :
    IsCoprime b (∏ a ∈ s, (X - C a)) ↔ ∀ a ∈ s, b.eval a ≠ 0 := by
  rw [IsCoprime.prod_right_iff]
  refine forall₂_congr fun a _ => ?_
  rw [isCoprime_comm, (irreducible_X_sub_C a).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot]

open Classical in
/-- Soundness of `PolyRat.cauchy`: any output `p` satisfies `p.den.Monic`, `p.num.degree ≤ N`,
`p.den.natDegree ≤ D`, `p.den.eval a ≠ 0` and `p.num.eval a / p.den.eval a = vals a` for all
`a ∈ s`. -/
theorem cauchy_eq_some {s : Finset F} {vals : F → F} {N D : ℕ} {p : PolyRat F}
    (hp : cauchy s vals N D = some p) :
    p.den.Monic ∧ p.num.degree ≤ N ∧ p.den.natDegree ≤ D ∧ IsCoprime p.num p.den ∧
      ∀ a ∈ s, p.den.eval a ≠ 0 ∧ p.num.eval a / p.den.eval a = vals a := by
  rcases reconstruct_eq_some hp with ⟨_, hmonic, hdegN, hdegD, hcop, hcM, hmod⟩
  refine ⟨hmonic, hdegN, hdegD, hcop, fun a ha => ?_⟩
  have hda : p.den.eval a ≠ 0 := isCoprime_prod_X_sub_C_iff.mp hcM a ha
  have hev := dvd_prod_X_sub_C_iff.mp hmod a ha
  have hlag : (Lagrange.interpolate s id vals).eval a = vals a :=
    Lagrange.eval_interpolate_at_node vals Function.injective_id.injOn ha
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero] at hev
  rw [hlag] at hev
  exact ⟨hda, by rw [hev, mul_div_cancel_left₀ _ hda]⟩

open Classical in
/-- Completeness of `PolyRat.cauchy`: if `N + D < s.card`, `p.den.Monic`, `IsCoprime p.num p.den`,
`p.num.degree ≤ N`, `p.den.natDegree ≤ D`, and `p.den.eval a ≠ 0` with
`p.num.eval a / p.den.eval a = vals a` on all `a ∈ s`, then `cauchy s vals N D = some p`. -/
theorem cauchy_of_eq {s : Finset F} {vals : F → F} {N D : ℕ} {p : PolyRat F}
    (hMp : p.den.Monic) (hcp : IsCoprime p.num p.den) (hpn : p.num.degree ≤ N)
    (hpd : p.den.natDegree ≤ D) (hs : N + D < s.card)
    (heval : ∀ a ∈ s, p.den.eval a ≠ 0 ∧ p.num.eval a / p.den.eval a = vals a) :
    cauchy s vals N D = some p := by
  have hcM : IsCoprime p.den (∏ a ∈ s, (X - C a)) :=
    isCoprime_prod_X_sub_C_iff.mpr fun a ha => (heval a ha).1
  have hmod : (∏ a ∈ s, (X - C a)) ∣ p.num - p.den * Lagrange.interpolate s id vals := by
    rw [dvd_prod_X_sub_C_iff]
    intro a ha
    rcases heval a ha with ⟨hda, hdiv⟩
    have hlag : (Lagrange.interpolate s id vals).eval a = vals a :=
      Lagrange.eval_interpolate_at_node vals Function.injective_id.injOn ha
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero]
    rw [hlag, mul_comm (p.den.eval a), ← div_eq_iff hda]
    exact hdiv
  have hdegM : (∏ a ∈ s, (X - C a)).natDegree = s.card := Lagrange.natDegree_nodal (v := id)
  exact reconstruct_of_eq hMp hcp hcM hpn hpd (hdegM ▸ hs) hmod

end Cauchy

end

end PolyRat

end Polynomial
