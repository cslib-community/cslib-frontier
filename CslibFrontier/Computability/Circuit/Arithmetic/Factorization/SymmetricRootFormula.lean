/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import Mathlib.RingTheory.Polynomial.Vieta
public import CslibFrontier.Foundations.Algebra.LargeChar
public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Andrews--Wigderson Symmetric Polynomials of Rational Root Evaluations

This module formalizes the constant-depth algebraic construction of Andrews and Wigderson inside
`namespace Cslib.Circuits.Arithmetic`: given polynomials $f, g, h$ with $\deg(f) = m$ and
$\deg(g), \deg(h) \le d$, constant-depth polynomial-size formulas and circuits compute a
numerator-denominator pair $(N_r, D_0)$ over the base field $\mathbb{F}$ (without taking the roots
$\alpha_i \in \overline{\mathbb{F}}$ as inputs) such that
$D_0 = f_m^{m d} \prod_{i=1}^m h(\alpha_i)$ and
$N_r = D_0 \cdot \mathrm{esymm}_r(g(\alpha_1)/h(\alpha_1), \dots, g(\alpha_m)/h(\alpha_m))$
whenever $(m! : \mathbb{F}) \neq 0$.

## Main definitions

* `Cslib.Circuits.Arithmetic.monicEsymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.esymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.psumToEsymmPoly`,
  `Cslib.Circuits.Arithmetic.awPhiPoly`: generating-function polynomials for power-sum and
  elementary symmetric conversions.
* `Cslib.Circuits.Arithmetic.awInputs`,
  `Cslib.Circuits.Arithmetic.awUniversalCost`,
  `Cslib.Circuits.Arithmetic.awUniversalFormula`,
  `Cslib.Circuits.Arithmetic.awGeneralFormula`,
  `Cslib.Circuits.Arithmetic.awGeneralCircuit`: universal and composed constant-depth
  realizations of Andrews--Wigderson rational root symmetric polynomials.

## Main results

* `Cslib.Circuits.Arithmetic.coeff_monicEsymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.coeff_esymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.coeff_psumToEsymmPoly`,
  `Cslib.Circuits.Arithmetic.coeff_awPhiPoly_map`: exact algebraic identities for power sums,
  elementary symmetric polynomials, and rational root evaluations.
* `Cslib.Circuits.Arithmetic.polynomial_awGeneralFormula`,
  `Cslib.Circuits.Arithmetic.polynomial_awGeneralCircuit`,
  `Cslib.Circuits.Arithmetic.productDepth_awGeneralFormula_le`,
  `Cslib.Circuits.Arithmetic.nodeCount_awGeneralFormula_le`,
  `Cslib.Circuits.Arithmetic.productDepth_awGeneralCircuit_le`,
  `Cslib.Circuits.Arithmetic.depth_awGeneralCircuit_le`,
  `Cslib.Circuits.Arithmetic.wireSize_awGeneralCircuit_le`: correctness and complexity bounds.

## References

* [R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra
  problems*][AndrewsWigderson2024].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Circuits

/-! ### Andrews--Wigderson symmetric polynomials of rational root evaluations -/

section AndrewsWigderson

private theorem sum_antidiagonal_eq_filter_succ {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f g : ℕ × ℕ → M) (hfg : ∀ uv ∈ antidiagonal d, f uv = g (uv.1, uv.2 + 1)) :
    ∑ uv ∈ antidiagonal d, f uv =
      ∑ ab ∈ antidiagonal (d + 1) with ab.1 < d + 1, g ab := by
  refine sum_bij (fun uv _ => (uv.1, uv.2 + 1)) ?_ ?_ ?_ hfg
  · intro uv huv
    have huv_eq := mem_antidiagonal.1 huv
    exact mem_filter.2 ⟨mem_antidiagonal.2 (by omega), by omega⟩
  · intro u _ v _ h
    exact Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)
  · intro ab hab
    obtain ⟨hab_eq, hab_lt⟩ := mem_filter.1 hab
    rw [mem_antidiagonal] at hab_eq
    exact ⟨(ab.1, ab.2 - 1), mem_antidiagonal.2 (by omega), Prod.ext rfl (by omega)⟩

private theorem coeff_prod_one_add_C_mul_X {R : Type*} [CommSemiring R] {m : ℕ}
    (γ : Fin m → R) (r : ℕ) :
    (∏ i : Fin m, (1 + Polynomial.C (γ i) * Polynomial.X)).coeff r =
      (univ.val.map γ).esymm r := by
  classical
  have hexp : ∏ i : Fin m, (1 + Polynomial.C (γ i) * Polynomial.X) =
      ∑ t ∈ (univ : Finset (Fin m)).powerset,
        Polynomial.C (∏ i ∈ t, γ i) * Polynomial.X ^ #t := by
    simp_rw [add_comm (1 : Polynomial R)]
    rw [prod_add]
    refine sum_congr rfl fun t _ => ?_
    simp only [prod_const_one, mul_one, prod_mul_distrib, map_prod, prod_const]
  rw [hexp, Polynomial.finsetSum_coeff, Finset.esymm_map_val]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp [mem_powersetCard, eq_comm]

private theorem newton_esymm_psum {R : Type*} [CommRing R] {m : ℕ} (β : Fin m → R) (n : ℕ) :
    ∑ ab ∈ antidiagonal n with ab.1 < n,
      (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2) =
      (-1) ^ (n + 1) * (n : R) * (univ.val.map β).esymm n := by
  have hid := congrArg (aeval β) (MvPolynomial.mul_esymm_eq_sum (Fin m) R n)
  have he (j : ℕ) : aeval β (MvPolynomial.esymm (Fin m) R j) = (univ.val.map β).esymm j := by
    rw [MvPolynomial.esymm_eq_sum_monomial, map_sum, Finset.esymm_map_val]
    refine sum_congr rfl fun t _ => ?_
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
    have hval_gen (s : Finset (Fin m)) (i : Fin m) :
        (∑ k ∈ s, Finsupp.single k (1 : ℕ)) i = if i ∈ s then 1 else 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
        rcases eq_or_ne i a with rfl | hia
        · simp [ha]
        · simp [hia, hia.symm]
    have hsupp : (∑ i ∈ t, Finsupp.single i 1).support = t := by
      ext i
      simp [hval_gen t]
    rw [hsupp]
    refine prod_congr rfl fun i hi => ?_
    rw [hval_gen t i, ite_eq_left hi, pow_one]
  have hp (k : ℕ) : aeval β (MvPolynomial.psum (Fin m) R k) = ∑ i : Fin m, β i ^ k := by
    simp [MvPolynomial.psum]
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, he, hp] at hid
  calc ∑ ab ∈ antidiagonal n with ab.1 < n,
        (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2)
      = (-1) ^ (n + 1) * ((-1) ^ (n + 1) * ∑ ab ∈ antidiagonal n with ab.1 < n,
          (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2)) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1) ^ (n + 1) * ((n : R) * (univ.val.map β).esymm n) := by rw [← hid]
    _ = (-1) ^ (n + 1) * (n : R) * (univ.val.map β).esymm n := by ring

private theorem coeff_pow_eq_zero_of_coeff_zero {R : Type*} [Semiring R] {E : Polynomial R}
    (hE0 : E.coeff 0 = 0) : ∀ (k r : ℕ), r < k → (E ^ k).coeff r = 0
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, r, hr => by
      rw [pow_succ, Polynomial.coeff_mul]
      refine sum_eq_zero fun uv huv => ?_
      have huv_eq := mem_antidiagonal.1 huv
      rcases eq_or_ne uv.2 0 with hv0 | hv0
      · rw [hv0, hE0, mul_zero]
      · rw [coeff_pow_eq_zero_of_coeff_zero hE0 k uv.1 (by omega), zero_mul]

/-- Generating polynomial `-A'(t) * ∑_{ℓ < k} E(t)^ℓ` converting monic elementary symmetric values
`e_1, …, e_m` into the `k`-th power sum at coefficient `k - 1`. -/
noncomputable def monicEsymmToPsumPoly {R : Type*} [CommRing R] (m : ℕ) (e : ℕ → R) (k : ℕ) :
    Polynomial R :=
  let E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  let A : Polynomial R := 1 - E
  (-A.derivative) * ∑ ℓ ∈ range k, E ^ ℓ

/-- Cleared-denominator generating polynomial converting general degree-`m` coefficients
`a_0, …, a_m` (`a(z) = a_m ∏ (z - α_i)`) into `a_m ^ k * ∑ α_i ^ k` at coefficient `k - 1`. -/
noncomputable def esymmToPsumPoly {R : Type*} [CommRing R] (m : ℕ) (a : ℕ → R) (k : ℕ) :
    Polynomial R :=
  monicEsymmToPsumPoly m (fun j => if j = 0 then 1 else (-1) ^ j * a m ^ (j - 1) * a (m - j)) k

theorem coeff_monicEsymmToPsumPoly {R : Type*} [CommRing R] {m : ℕ} (β : Fin m → R)
    {e : ℕ → R} (he : ∀ j, 1 ≤ j → j ≤ m → e j = (univ.val.map β).esymm j)
    {k : ℕ} (hk : 1 ≤ k) :
    (monicEsymmToPsumPoly m e k).coeff (k - 1) = ∑ i : Fin m, β i ^ k := by
  set E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  set A : Polynomial R := 1 - E
  set G : Polynomial R := ∑ ℓ ∈ range k, E ^ ℓ
  set P : Polynomial R :=
    ∑ b ∈ Icc 1 k, Polynomial.C (∑ i : Fin m, β i ^ b) * Polynomial.X ^ (b - 1)
  have hE0 : E.coeff 0 = 0 := by
    simp only [E, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    exact sum_eq_zero fun j hj => ite_eq_right (Nat.ne_of_gt (mem_Icc.1 hj).1).symm
  have hAcoeff (j : ℕ) : A.coeff j = (-1) ^ j * (univ.val.map β).esymm j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [A, hE0]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rw [show A = 1 - E from rfl, Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right hj0, zero_sub]
      simp only [E, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hjm : j ≤ m
      · rw [sum_eq_single j]
        · rw [ite_eq_left rfl, he j hj1 hjm]
          cases j with
          | zero => omega
          | succ j' => simp [pow_succ]
        · intro b _ hbj
          exact ite_eq_right hbj.symm
        · intro hnot
          exact False.elim (hnot (mem_Icc.2 ⟨hj1, hjm⟩))
      · rw [sum_eq_zero fun b hb =>
            ite_eq_right (Nat.ne_of_gt (lt_of_le_of_lt (mem_Icc.1 hb).2 (not_le.1 hjm))),
          neg_zero, Multiset.esymm_of_card_lt (by simpa using not_le.1 hjm), mul_zero]
  have hPcoeff (d : ℕ) (hd : d < k) : P.coeff d = ∑ i : Fin m, β i ^ (d + 1) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [sum_eq_single (d + 1)]
    · simp
    · intro b hb hbd
      have hb1 : 1 ≤ b := (mem_Icc.1 hb).1
      exact ite_eq_right (by omega)
    · intro hnot
      exact False.elim (hnot (mem_Icc.2 ⟨by omega, by omega⟩))
  have hAP_add_deriv (d : ℕ) (hd : d < k) : (A * P + A.derivative).coeff d = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_derivative, hAcoeff (d + 1)]
    have hsum : ∑ uv ∈ antidiagonal d, A.coeff uv.1 * P.coeff uv.2 =
        ∑ ab ∈ antidiagonal (d + 1) with ab.1 < d + 1,
          (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2) :=
      sum_antidiagonal_eq_filter_succ d _ _ fun uv huv => by
        have huv_eq := mem_antidiagonal.1 huv
        rw [hAcoeff uv.1, hPcoeff uv.2 (by omega)]
    rw [hsum, newton_esymm_psum β (d + 1)]
    push_cast
    have hpow : (-1 : R) ^ (d + 2) + (-1 : R) ^ (d + 1) = 0 := by
      rw [show d + 2 = d + 1 + 1 by omega, pow_succ]
      ring
    calc (-1 : R) ^ (d + 1 + 1) * ((d : R) + 1) * (univ.val.map β).esymm (d + 1) +
          (-1 : R) ^ (d + 1) * (univ.val.map β).esymm (d + 1) * ((d : R) + 1)
        = ((-1 : R) ^ (d + 2) + (-1 : R) ^ (d + 1)) *
            (((d : R) + 1) * (univ.val.map β).esymm (d + 1)) := by ring
      _ = 0 := by rw [hpow, zero_mul]
  have hzero : ((A * P + A.derivative) * G).coeff (k - 1) = 0 := by
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun uv huv => ?_
    have huv_eq := mem_antidiagonal.1 huv
    rw [hAP_add_deriv uv.1 (by omega), zero_mul]
  have hAG : A * G = 1 - E ^ k := by
    simpa [A, G, mul_comm] using mul_neg_geom_sum E k
  have hEkP : (E ^ k * P).coeff (k - 1) = 0 := by
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun uv huv => ?_
    have huv_eq := mem_antidiagonal.1 huv
    rw [coeff_pow_eq_zero_of_coeff_zero hE0 k uv.1 (by omega), zero_mul]
  have hmain : (-A.derivative * G).coeff (k - 1) = (A * G * P).coeff (k - 1) := by
    have h1 : A * G * P - (-A.derivative * G) = (A * P + A.derivative) * G := by ring
    have h2 := congrArg (fun q : Polynomial R => q.coeff (k - 1)) h1
    rw [Polynomial.coeff_sub, hzero, sub_eq_zero] at h2
    exact h2.symm
  change (-A.derivative * G).coeff (k - 1) = _
  rw [hmain, hAG, sub_mul, one_mul, Polynomial.coeff_sub, hEkP, sub_zero,
    hPcoeff (k - 1) (by omega), Nat.sub_add_cancel hk]

theorem coeff_esymmToPsumPoly {R : Type*} [CommRing R] {m : ℕ} (α : Fin m → R)
    {a : ℕ → R}
    (ha : ∀ r ≤ m, a r = (Polynomial.C (a m) *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff r)
    {k : ℕ} (hk : 1 ≤ k) :
    (esymmToPsumPoly m a k).coeff (k - 1) = a m ^ k * ∑ i : Fin m, α i ^ k := by
  let β : Fin m → R := fun i => a m * α i
  have he : ∀ j, 1 ≤ j → j ≤ m →
      (if j = 0 then 1 else (-1) ^ j * a m ^ (j - 1) * a (m - j)) =
        (univ.val.map β).esymm j := by
    intro j hj1 hjm
    rw [ite_eq_right (by omega)]
    have hprod : (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff (m - j) =
        (-1) ^ j * (univ.val.map α).esymm j := by
      have hm_sub : m - (m - j) = j := by omega
      have hcard : Multiset.card (univ.val.map α) = m := by simp
      have hv := Multiset.prod_X_sub_C_coeff (univ.val.map α) (k := m - j) (by omega)
      rw [hcard, hm_sub] at hv
      simpa [Finset.prod, Function.comp_def] using hv
    have hamj : a (m - j) = a m * ((-1) ^ j * (univ.val.map α).esymm j) := by
      rw [ha (m - j) (by omega), Polynomial.coeff_C_mul, hprod]
    have hβe : (univ.val.map β).esymm j = a m ^ j * (univ.val.map α).esymm j := by
      rw [Finset.esymm_map_val, Finset.esymm_map_val, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have htc : #t = j := (mem_powersetCard.1 ht).2
      simp only [β, prod_mul_distrib, prod_const, htc]
    rw [hamj, hβe]
    have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    calc (-1 : R) ^ j * a m ^ (j - 1) * (a m * ((-1 : R) ^ j * (univ.val.map α).esymm j))
        = ((-1 : R) ^ j * (-1 : R) ^ j) * (a m ^ (j - 1) * a m) * (univ.val.map α).esymm j := by
            ring
      _ = a m ^ j * (univ.val.map α).esymm j := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_succ, hj_eq]
  rw [esymmToPsumPoly, coeff_monicEsymmToPsumPoly β he hk, mul_sum]
  exact sum_congr rfl fun i _ => mul_pow (a m) (α i) k

/-- Truncated exponential generating polynomial `∑_{ℓ=0}^m (1 / ℓ!) L(u)^ℓ` converting power sums
`p_1, …, p_m` into elementary symmetric polynomials `e_0, …, e_m` when `(m! : F) ≠ 0`. -/
noncomputable def psumToEsymmPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    (m : ℕ) (p : ℕ → R) : Polynomial R :=
  let L : Polynomial R :=
    ∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) * Polynomial.X ^ k
  ∑ ℓ ∈ range (m + 1), Polynomial.C (algebraMap F R (ℓ.factorial : F)⁻¹) * L ^ ℓ

theorem natDegree_psumToEsymmPoly_le (F : Type*) [Field F] {R : Type*} [CommRing R]
    [Algebra F R] (m : ℕ) (p : ℕ → R) :
    (psumToEsymmPoly F m p).natDegree ≤ m ^ 2 := by
  unfold psumToEsymmPoly
  have hLdeg : (∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) *
        Polynomial.X ^ k).natDegree ≤ m := by
    nat_degree
    exact (mem_Icc.1 ‹_›).2
  nat_degree
  have := mem_range_succ_iff.1 ‹_›
  nlinarith

theorem coeff_psumToEsymmPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    {m : ℕ} (hm : (m.factorial : F) ≠ 0) (β : Fin m → R)
    {p : ℕ → R} (hp : ∀ k, 1 ≤ k → k ≤ m → p k = ∑ i : Fin m, β i ^ k)
    {r : ℕ} (hr : r ≤ m) :
    (psumToEsymmPoly F m p).coeff r = (univ.val.map β).esymm r := by
  have hk_ne (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) : (k : F) ≠ 0 := fun hk0 => hm <| by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk1 hkm
    rw [hc, Nat.cast_mul, hk0, zero_mul]
  set L : Polynomial R :=
    ∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) * Polynomial.X ^ k
  set S : Polynomial R :=
    ∑ ℓ ∈ range (m + 1), Polynomial.C (algebraMap F R (ℓ.factorial : F)⁻¹) * L ^ ℓ
  set A : Polynomial R :=
    ∑ j ∈ range (m + 1), Polynomial.C ((univ.val.map β).esymm j) * Polynomial.X ^ j
  have hL0 : L.coeff 0 = 0 := by
    simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact sum_eq_zero fun k hk => by rw [ite_eq_right (Nat.ne_of_lt (mem_Icc.1 hk).1), mul_zero]
  have hAcoeff (j : ℕ) (hj : j ≤ m) : A.coeff j = (univ.val.map β).esymm j := by
    simp [A, Polynomial.coeff_X_pow, Nat.lt_succ_of_le hj]
  have hLderiv : L.derivative =
      ∑ k ∈ Icc 1 m, Polynomial.C ((-1 : R) ^ (k - 1) * p k) * Polynomial.X ^ (k - 1) := by
    simp only [L, map_sum]
    refine sum_congr rfl fun k hk => (Polynomial.derivative_C_mul_X_pow _ _).trans <|
      congrArg (· * Polynomial.X ^ (k - 1)) <| congrArg Polynomial.C <| by
        rw [mul_right_comm, ← map_natCast (algebraMap F R), ← map_mul, mul_assoc,
          inv_mul_cancel₀ (hk_ne k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2), mul_one, map_pow, map_neg,
          map_one]
  have hLderiv_coeff (b : ℕ) (hb : b < m) :
      L.derivative.coeff b = (-1 : R) ^ b * ∑ i : Fin m, β i ^ (b + 1) := by
    rw [hLderiv, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [sum_eq_single (b + 1)
      (fun k hk hkb => by
        rw [ite_eq_right (fun h => hkb (Nat.eq_add_of_sub_eq (mem_Icc.1 hk).1 h.symm)), mul_zero])
      (fun hnot => (hnot (mem_Icc.2 ⟨by omega, by omega⟩)).elim),
      Nat.add_sub_cancel, ite_eq_left rfl, mul_one, hp (b + 1) (by omega) (by omega)]
  have hSderiv_eq : S.derivative =
      (∑ r ∈ range m,
        Polynomial.C (algebraMap F R (r.factorial : F)⁻¹) * L ^ r) * L.derivative := by
    simp only [S, sum_range_succ', map_add, map_sum, sum_mul, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, pow_zero, one_mul, Polynomial.derivative_one, add_zero]
    refine sum_congr rfl fun r hr => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Nat.add_sub_cancel, ← mul_assoc,
      ← mul_assoc, ← Polynomial.C_mul,
      show algebraMap F R ((r + 1).factorial : F)⁻¹ * ((r + 1 : ℕ) : R) =
          algebraMap F R (r.factorial : F)⁻¹ by
        rw [← map_natCast (algebraMap F R), ← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
          mul_right_comm, inv_mul_cancel₀ (hk_ne (r + 1) (by omega) (mem_range.1 hr)), one_mul]]
  have hS_recur (d : ℕ) (hd : d < m) :
      ((d + 1 : ℕ) : R) * S.coeff (d + 1) = (S * L.derivative).coeff d := by
    rw [show S * L.derivative = S.derivative +
        Polynomial.C (algebraMap F R (m.factorial : F)⁻¹) * L ^ m * L.derivative by
      rw [hSderiv_eq, show S =
          (∑ r ∈ range m, Polynomial.C (algebraMap F R (r.factorial : F)⁻¹) * L ^ r) +
          Polynomial.C (algebraMap F R (m.factorial : F)⁻¹) * L ^ m from sum_range_succ _ m,
        add_mul], Polynomial.coeff_add,
      show (Polynomial.C (algebraMap F R (m.factorial : F)⁻¹) * L ^ m * L.derivative).coeff d = 0 by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
          sum_eq_zero fun uv huv => by
            have := mem_antidiagonal.1 huv
            rw [coeff_pow_eq_zero_of_coeff_zero hL0 m uv.1 (by omega), zero_mul], mul_zero],
      add_zero, Polynomial.coeff_derivative]
    push_cast
    ring
  have hA_recur (d : ℕ) (hd : d < m) :
      ((d + 1 : ℕ) : R) * A.coeff (d + 1) = (A * L.derivative).coeff d := by
    rw [Polynomial.coeff_mul, hAcoeff (d + 1) (by omega),
      show ∑ uv ∈ antidiagonal d, A.coeff uv.1 * L.derivative.coeff uv.2 =
          (-1 : R) ^ (d + 2) * ∑ ab ∈ antidiagonal (d + 1) with ab.1 < d + 1,
            (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2) by
        rw [mul_sum]
        refine sum_antidiagonal_eq_filter_succ d _ _ fun uv huv => ?_
        have := mem_antidiagonal.1 huv
        rw [hAcoeff uv.1 (by omega), hLderiv_coeff uv.2 (by omega),
          show (-1 : R) ^ uv.2 = (-1 : R) ^ (d + 2) * (-1 : R) ^ uv.1 by
            rw [← pow_add, show d + 2 + uv.1 = 2 * (uv.1 + 1) + uv.2 by omega, pow_add, pow_mul,
              neg_one_sq, one_pow, one_mul]]
        ring,
      newton_esymm_psum β (d + 1), ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  suffices hall : ∀ j ≤ m, S.coeff j = A.coeff j by
    rw [show psumToEsymmPoly F m p = S from rfl, hall r hr, hAcoeff r hr]
  refine fun j => Nat.strongRecOn (motive := fun j => j ≤ m → S.coeff j = A.coeff j) j
    fun j ih hjm => ?_
  cases j with
  | zero =>
    simp only [S, hAcoeff 0 (Nat.zero_le m), sum_range_succ', Polynomial.coeff_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, pow_zero, AddMonoidAlgebra.coeff_one_zero, mul_one, Multiset.esymm_zero,
      add_eq_right]
    exact sum_eq_zero fun ℓ _ => by
      rw [coeff_pow_eq_zero_of_coeff_zero hL0 (ℓ + 1) 0 (Nat.succ_pos ℓ), mul_zero]
  | succ d =>
    have hinv : algebraMap F R ((d + 1 : ℕ) : F)⁻¹ * ((d + 1 : ℕ) : R) = 1 := by
      rw [← map_natCast (algebraMap F R), ← map_mul,
        inv_mul_cancel₀ (hk_ne (d + 1) (by omega) hjm), map_one]
    rw [← one_mul (S.coeff (d + 1)), ← hinv, mul_assoc, hS_recur d (by omega),
      show (S * L.derivative).coeff d = (A * L.derivative).coeff d by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        exact sum_congr rfl fun uv huv => by
          have := mem_antidiagonal.1 huv
          rw [ih uv.1 (by omega) (by omega)],
      ← hA_recur d (by omega), ← mul_assoc, hinv, one_mul]

private theorem map_psumToEsymmPoly (F : Type*) [Field F] {R S : Type*} [CommRing R] [Algebra F R]
    [CommRing S] [Algebra F S] (ψ : R →ₐ[F] S) (m : ℕ) (p : ℕ → R) :
    (psumToEsymmPoly F m p).map ψ.toRingHom = psumToEsymmPoly F m (fun k => ψ (p k)) := by
  simp only [psumToEsymmPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  refine sum_congr rfl fun ℓ _ => congrArg₂ (· * ·) (congrArg Polynomial.C (ψ.commutes _))
    (congrArg (· ^ ℓ) (sum_congr rfl fun k _ => congrArg (· * Polynomial.X ^ k)
      (congrArg Polynomial.C ?_)))
  change ψ (_ * p k) = _ * ψ (p k)
  rw [map_mul, ψ.commutes]

/-- The Andrews--Wigderson generating polynomial `Φ(w) ∈ R[w]` whose coefficients recover
`Φ(0) = a_m ^ (m * d) * ∏ h(α_i)` and `[w ^ r] Φ(w) = Φ(0) * esymm_r(g(α_i) / h(α_i))`. -/
noncomputable def awPhiPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    (m d : ℕ) (a g h : ℕ → R) : Polynomial R :=
  let rootPsum (j : ℕ) : R :=
    if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1)
  let qPoly : Polynomial (Polynomial R) :=
    ∑ i ∈ range (d + 1),
      Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) * Polynomial.X ^ i
  let Q (k : ℕ) : Polynomial R :=
    ∑ j ∈ range (k * d + 1),
      (qPoly ^ k).coeff j * Polynomial.C (a m ^ (k * d - j) * rootPsum j)
  (psumToEsymmPoly F (R := Polynomial R) m Q).coeff m

private theorem map_awPhiPoly_algHom (F : Type*) [Field F] {R S : Type*} [CommRing R]
    [Algebra F R] [CommRing S] [Algebra F S] (ψ : R →ₐ[F] S) (m d : ℕ) (a g h : ℕ → R) :
    (awPhiPoly F m d a g h).map ψ.toRingHom =
      awPhiPoly F m d (fun j => ψ (a j)) (fun i => ψ (g i)) (fun i => ψ (h i)) := by
  let ψP : Polynomial R →ₐ[F] Polynomial S := Polynomial.mapAlgHom ψ
  have hroot (j : ℕ) :
      ψ (if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1)) =
        if j = 0 then (m : S) else (esymmToPsumPoly m (fun r => ψ (a r)) j).coeff (j - 1) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · simp only [ite_eq_right hj0]
      have hm1 : Polynomial.map ψ.toRingHom (esymmToPsumPoly m a j) =
          esymmToPsumPoly m (fun r => ψ (a r)) j := by
        have hE_map :
            (∑ b ∈ Icc 1 m,
              Polynomial.C ((-1) ^ (b - 1) *
                (if b = 0 then 1 else (-1) ^ b * a m ^ (b - 1) * a (m - b))) *
                Polynomial.X ^ b).map ψ.toRingHom =
              ∑ b ∈ Icc 1 m,
                Polynomial.C ((-1) ^ (b - 1) *
                  (if b = 0 then 1 else (-1) ^ b * ψ (a m) ^ (b - 1) * ψ (a (m - b)))) *
                  Polynomial.X ^ b := by
          rw [Polynomial.map_sum]
          refine sum_congr rfl fun b hb => ?_
          simp [Nat.ne_of_gt (mem_Icc.1 hb).1]
        unfold esymmToPsumPoly monicEsymmToPsumPoly
        dsimp only
        rw [Polynomial.map_mul, Polynomial.map_neg, ← Polynomial.derivative_map,
          Polynomial.map_sub, Polynomial.map_one, hE_map, Polynomial.map_sum]
        congr 1
        exact sum_congr rfl fun ℓ _ => by rw [Polynomial.map_pow, hE_map]
      rw [show ψ ((esymmToPsumPoly m a j).coeff (j - 1)) =
        ψ.toRingHom ((esymmToPsumPoly m a j).coeff (j - 1)) from rfl, ← Polynomial.coeff_map, hm1]
  unfold awPhiPoly
  dsimp only
  set qR : Polynomial (Polynomial R) :=
    ∑ i ∈ range (d + 1),
      Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) * Polynomial.X ^ i
  set qS : Polynomial (Polynomial S) :=
    ∑ i ∈ range (d + 1),
      Polynomial.C (Polynomial.C (ψ (h i)) + Polynomial.C (ψ (g i)) * Polynomial.X) *
        Polynomial.X ^ i
  have hq : qR.map ψP.toRingHom = qS := by
    simp only [qR, qS, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    refine sum_congr rfl fun i _ => ?_
    congr 2
    change Polynomial.map ψ.toRingHom _ = _
    simp
  set QR : ℕ → Polynomial R := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qR ^ k).coeff j *
        Polynomial.C (a m ^ (k * d - j) *
          if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1))
  set QS : ℕ → Polynomial S := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qS ^ k).coeff j *
        Polynomial.C (ψ (a m) ^ (k * d - j) *
          if j = 0 then (m : S) else (esymmToPsumPoly m (fun r => ψ (a r)) j).coeff (j - 1))
  have hQ (k : ℕ) : ψP (QR k) = QS k := by
    simp only [QR, QS, map_sum, map_mul]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    · rw [← hq, ← Polynomial.map_pow, Polynomial.coeff_map]
      rfl
    · have hψC (x : R) : ψP (Polynomial.C x) = Polynomial.C (ψ x) := Polynomial.map_C ψ.toRingHom
      rw [hψC, hψC, map_pow, hroot j]
  change ψP.toRingHom ((psumToEsymmPoly F (R := Polynomial R) m QR).coeff m) = _
  rw [← Polynomial.coeff_map, map_psumToEsymmPoly]
  exact congrArg (fun p : Polynomial _ => p.coeff m) (congrArg (psumToEsymmPoly F m) (funext hQ))

theorem coeff_awPhiPoly_map (F : Type*) [Field F] {R A : Type*} [CommRing R] [Algebra F R]
    [CommRing A] [Algebra F A] (φ : R →ₐ[F] A)
    {m d : ℕ} (hm : (m.factorial : F) ≠ 0)
    {a g h : ℕ → R} (α u : Fin m → A)
    (ha : ∀ r ≤ m, φ (a r) = (Polynomial.C (φ (a m)) *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff r)
    (hu : ∀ i : Fin m, (∑ s ∈ range (d + 1), φ (h s) * α i ^ s) * u i = 1) :
    let den0 : A := φ (a m) ^ (m * d) * ∏ i : Fin m, ∑ s ∈ range (d + 1), φ (h s) * α i ^ s
    let val (i : Fin m) : A := (∑ s ∈ range (d + 1), φ (g s) * α i ^ s) * u i
    φ ((awPhiPoly F m d a g h).coeff 0) = den0 ∧
      ∀ r : ℕ, φ ((awPhiPoly F m d a g h).coeff r) = den0 * (univ.val.map val).esymm r := by
  set aA : ℕ → A := fun j => φ (a j)
  set gA : ℕ → A := fun i => φ (g i)
  set hA : ℕ → A := fun i => φ (h i)
  set hval : Fin m → A := fun i => ∑ s ∈ range (d + 1), hA s * α i ^ s
  set gval : Fin m → A := fun i => ∑ s ∈ range (d + 1), gA s * α i ^ s
  set β : Fin m → Polynomial A := fun i =>
    Polynomial.C (aA m ^ d) * (Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X)
  set rootPsumA : ℕ → A := fun j =>
    if j = 0 then (m : A) else (esymmToPsumPoly m aA j).coeff (j - 1)
  have hrootPsum (j : ℕ) : rootPsumA j = aA m ^ j * ∑ i : Fin m, α i ^ j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [rootPsumA]
    · simp only [rootPsumA, ite_eq_right hj0]
      exact coeff_esymmToPsumPoly α ha (Nat.pos_of_ne_zero hj0)
  let qPolyA : Polynomial (Polynomial A) :=
    ∑ s ∈ range (d + 1),
      Polynomial.C (Polynomial.C (hA s) + Polynomial.C (gA s) * Polynomial.X) * Polynomial.X ^ s
  have hq_eval (i : Fin m) :
      qPolyA.eval (Polynomial.C (α i)) =
        Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X := by
    simp only [qPolyA, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hval, gval, map_sum, Polynomial.C_mul,
      Polynomial.C_pow]
    simp_rw [add_mul, mul_right_comm _ Polynomial.X _, sum_add_distrib, ← sum_mul]
  have hq_deg (k : ℕ) : (qPolyA ^ k).natDegree ≤ k * d :=
    Polynomial.natDegree_pow_le.trans <| Nat.mul_le_mul_left k <| by
      dsimp only [qPolyA]
      nat_degree
  let QA : ℕ → Polynomial A := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qPolyA ^ k).coeff j * Polynomial.C (aA m ^ (k * d - j) * rootPsumA j)
  have hQ_eq (k : ℕ) (_hk1 : 1 ≤ k) (_hkm : k ≤ m) : QA k = ∑ i : Fin m, β i ^ k := by
    have h1 : QA k = ∑ j ∈ range (k * d + 1),
        (qPolyA ^ k).coeff j * Polynomial.C (aA m ^ (k * d) * ∑ i : Fin m, α i ^ j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hrootPsum j, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_range_succ_iff.1 hj)]
    rw [h1]
    calc ∑ j ∈ range (k * d + 1),
          (qPolyA ^ k).coeff j * Polynomial.C (aA m ^ (k * d) * ∑ i : Fin m, α i ^ j)
        = ∑ i : Fin m, Polynomial.C (aA m ^ (k * d)) *
            ∑ j ∈ range (k * d + 1), (qPolyA ^ k).coeff j * Polynomial.C (α i) ^ j := by
            simp_rw [Polynomial.C_mul, map_sum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            refine sum_congr rfl fun j _ => ?_
            simp only [Polynomial.C_pow]
            ring
      _ = ∑ i : Fin m, β i ^ k := by
            refine sum_congr rfl fun i _ => ?_
            dsimp only [β]
            rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg k)) (Polynomial.C (α i)),
              Polynomial.eval_pow, hq_eval, mul_pow, ← Polynomial.C_pow, ← pow_mul,
              mul_comm d k]
  have hPhiA : awPhiPoly F m d aA gA hA = ∏ i : Fin m, β i := by
    change (psumToEsymmPoly F (R := Polynomial A) m QA).coeff m = _
    rw [coeff_psumToEsymmPoly F hm β hQ_eq le_rfl, Finset.esymm_map_val]
    have hcard : powersetCard m (univ : Finset (Fin m)) = {univ} := by
      convert powersetCard_self (univ : Finset (Fin m))
      simp
    rw [hcard, sum_singleton]
  have hprod_eq : ∏ i : Fin m, β i =
      Polynomial.C (aA m ^ (m * d) * ∏ i : Fin m, hval i) *
        ∏ i : Fin m, (1 + Polynomial.C (gval i * u i) * Polynomial.X) := by
    have hfactor (i : Fin m) : β i =
        Polynomial.C (aA m ^ d * hval i) *
          (1 + Polynomial.C (gval i * u i) * Polynomial.X) := by
      have hui : Polynomial.C (hval i) * Polynomial.C (u i) = 1 := by
        rw [← Polynomial.C_mul, hu i, Polynomial.C_1]
      simp only [β, Polynomial.C_mul]
      calc Polynomial.C (aA m ^ d) * (Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X)
          = Polynomial.C (aA m ^ d) * (Polynomial.C (hval i) +
              (Polynomial.C (hval i) * Polynomial.C (u i)) *
                Polynomial.C (gval i) * Polynomial.X) := by rw [hui, one_mul]
        _ = Polynomial.C (aA m ^ d) * Polynomial.C (hval i) *
              (1 + Polynomial.C (gval i) * Polynomial.C (u i) * Polynomial.X) := by ring
    simp_rw [hfactor]
    rw [prod_mul_distrib, ← map_prod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm d m]
  have hcoeff_all (r : ℕ) :
      φ ((awPhiPoly F m d a g h).coeff r) =
        (aA m ^ (m * d) * ∏ i : Fin m, hval i) *
          (univ.val.map (fun i => gval i * u i)).esymm r := by
    have hc : φ ((awPhiPoly F m d a g h).coeff r) =
        ((awPhiPoly F m d a g h).map φ.toRingHom).coeff r := (Polynomial.coeff_map _ _).symm
    rw [hc, map_awPhiPoly_algHom F φ, hPhiA, hprod_eq, Polynomial.coeff_C_mul,
      coeff_prod_one_add_C_mul_X]
  exact ⟨by simpa using hcoeff_all 0, hcoeff_all⟩

/-! #### Universal constant-depth Andrews--Wigderson gadget and composed realizations -/

/-- Pack coefficient vectors `(a, g, h)` into `Fin ((m + 1) + (d + 1) + (d + 1))`. -/
@[expose]
def awInputs {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α) (g h : Fin (d + 1) → α) :
    Fin ((m + 1) + (d + 1) + (d + 1)) → α :=
  Fin.append (Fin.append a g) h

@[simp] theorem awInputs_left_left {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (j : Fin (m + 1)) :
    awInputs a g h ((Fin.castAdd (d + 1) j).castAdd (d + 1)) = a j := by
  simp [awInputs]

@[simp] theorem awInputs_left_right {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (s : Fin (d + 1)) :
    awInputs a g h ((Fin.natAdd (m + 1) s).castAdd (d + 1)) = g s := by
  simp [awInputs]

@[simp] theorem awInputs_right {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (s : Fin (d + 1)) :
    awInputs a g h (Fin.natAdd ((m + 1) + (d + 1)) s) = h s := by
  simp [awInputs]

/-- Node-count upper bound for the universal Andrews--Wigderson formula. -/
@[expose] def awUniversalCost (m d : ℕ) : ℕ :=
  4 * (m + d + 3) ^ 18

theorem awUniversalCost_le_mul_pow {m d M : ℕ} (h : m + d + 3 ≤ M) :
    awUniversalCost m d ≤ 4 * M ^ 18 :=
  Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 18)

private theorem natDegree_monicEsymmToPsumPoly_le {R : Type*} [CommRing R] (m : ℕ)
    (e : ℕ → R) (k : ℕ) :
    (monicEsymmToPsumPoly m e k).natDegree ≤ m * k + m := by
  unfold monicEsymmToPsumPoly
  set E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  have hEdeg : E.natDegree ≤ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_Icc.1 hj).2
  have hAdeg : (-(1 - E).derivative).natDegree ≤ m := by
    rw [Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ?_)
    nat_degree
  have hGdeg : (∑ ℓ ∈ range k, E ^ ℓ).natDegree ≤ m * k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ => ?_
    have := mem_range.1 hℓ
    exact (Polynomial.natDegree_pow_le).trans (by nlinarith)
  exact (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add hAdeg hGdeg).trans (by omega))

/-- Degree bound on the Andrews--Wigderson generating polynomial:
`(awPhiPoly F m d a g h).natDegree ≤ m`. -/
theorem natDegree_awPhiPoly_le (F : Type*) [Field F] {R : Type*} [CommRing R]
    [Algebra F R] (m d : ℕ) (a g h : ℕ → R) :
    (awPhiPoly F m d a g h).natDegree ≤ m := by
  have hpow_deg {p : Polynomial (Polynomial R)} {c₁ c₂ : ℕ}
      (hp : ∀ u, (p.coeff u).natDegree ≤ c₁ * u + c₂) (k : ℕ) :
      ∀ u, ((p ^ k).coeff u).natDegree ≤ c₁ * u + k * c₂ := by
    induction k with
    | zero =>
      intro u
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      intro u
      rw [pow_succ, Polynomial.coeff_mul]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun uv huv =>
        Polynomial.natDegree_mul_le.trans ?_
      have := mem_antidiagonal.1 huv
      have := ih uv.1
      have := hp uv.2
      nlinarith
  have halg (x : F) : (algebraMap F (Polynomial R) x).natDegree = 0 := by
    rw [IsScalarTower.algebraMap_apply F R (Polynomial R), Polynomial.algebraMap_eq,
      Polynomial.natDegree_C]
  unfold awPhiPoly psumToEsymmPoly
  dsimp only
  set qPoly : Polynomial (Polynomial R) :=
    ∑ i ∈ range (d + 1), Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) *
      Polynomial.X ^ i
  have hqX_deg (k j : ℕ) : ((qPoly ^ k).coeff j).natDegree ≤ k := by
    simpa using hpow_deg (p := qPoly) (c₁ := 0) (c₂ := 1) (fun u => by
      simp only [qPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => by
        split_ifs
        · nat_degree
        · simp) k j
  set L : Polynomial (Polynomial R) :=
    ∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F (Polynomial R) ((-1 : F) ^ (k - 1) * (k : F)⁻¹) *
        ∑ j ∈ range (k * d + 1), (qPoly ^ k).coeff j * Polynomial.C (a m ^ (k * d - j) *
          if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1))) * Polynomial.X ^ k
  have hLpow (ℓ u : ℕ) : ((L ^ ℓ).coeff u).natDegree ≤ u := by
    have hL1 (u : ℕ) : (L.coeff u).natDegree ≤ 1 * u + 0 := by
      simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, one_mul, add_zero]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      split_ifs with hku
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [halg, zero_add, hku]
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          Polynomial.natDegree_mul_le.trans (by
            rw [Polynomial.natDegree_C, add_zero]
            exact hqX_deg k j)
      · simp
    simpa using hpow_deg hL1 ℓ u
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ _ => by
    rw [Polynomial.coeff_C_mul]
    exact Polynomial.natDegree_mul_le.trans (by
      rw [halg, zero_add]
      exact hLpow ℓ m)

private noncomputable def awInA {F : Type*} (m d j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hj : j < m + 1 then .input ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else SPFormula.zero

private noncomputable def awInG {F : Type*} (m d s : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hs : s < d + 1 then .input ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else SPFormula.zero

private noncomputable def awInH {F : Type*} (m d s : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hs : s < d + 1 then .input (Fin.natAdd ((m + 1) + (d + 1)) ⟨s, hs⟩) else SPFormula.zero

private noncomputable def awETilde {F : Type*} [Field F] (m d j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if j = 0 then SPFormula.const 1
  else if j ≤ m then
    SPFormula.add ![(-1 : F) ^ j] ![SPFormula.prodOn (range (j - 1 + 1)) fun s =>
      if s = 0 then awInA m d (m - j) else awInA m d m]
  else SPFormula.zero

private noncomputable def awRootPsumF {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if j = 0 then SPFormula.const (m : F)
  else if hj : j ≤ m * d then
    let nodes := hchar.natNodes (r := m * j + m) (by nlinarith)
    SPFormula.interpScalar nodes (j - 1) fun idx =>
      let τ := nodes idx
      SPFormula.mul ![SPFormula.sumOn (Icc 1 m)
          (fun b => (-1 : F) ^ (b - 1) * (b : F) * τ ^ (b - 1)) (awETilde m d),
        SPFormula.sumOn (range j) (fun _ => 1) fun ℓ =>
          SPFormula.prodOn (range ℓ) fun _ =>
            SPFormula.sumOn (Icc 1 m) (fun b => (-1 : F) ^ (b - 1) * τ ^ b) (awETilde m d)]
  else SPFormula.zero

private noncomputable def awQkCoeff {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (w : F) (k j : ℕ)
    (hk : k ≤ m) : SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  let nodes := hchar.natNodes (r := k * d) (by nlinarith)
  SPFormula.interpScalar nodes j fun idx =>
    let ζ := nodes idx
    SPFormula.prodOn (range k) fun _ => SPFormula.add ![1, w]
      ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
        SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]

private noncomputable def awQkAt {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (w : F) (k : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hk : k ≤ m then
    SPFormula.sumOn (range (k * d + 1)) (fun _ => 1) fun j =>
      SPFormula.prodOn (range (k * d - j + 2)) fun idx =>
        if idx = 0 then awQkCoeff m d hchar w k j hk
        else if idx = 1 then awRootPsumF m d hchar j else awInA m d m
  else SPFormula.zero

/-- Universal `SPFormula` over the `(m + 1) + 2(d + 1)` formal coefficient variables computing
`[w ^ r] awPhiPoly` in product-depth at most `5`, depth at most `15`, and polynomial node count. -/
noncomputable def awUniversalFormula {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  let wNodes := hchar.natNodes (r := m) (by omega)
  let γNodes := hchar.natNodes (r := m ^ 2) (by nlinarith)
  SPFormula.interpScalar wNodes r fun iw =>
    let w := wNodes iw
    SPFormula.interpScalar γNodes m fun iγ =>
      let γ := γNodes iγ
      SPFormula.sumOn (range (m + 1)) (fun ℓ => (ℓ.factorial : F)⁻¹) fun ℓ =>
        SPFormula.prodOn (range ℓ) fun _ =>
          SPFormula.sumOn (Icc 1 m) (fun k => (-1 : F) ^ (k - 1) * (k : F)⁻¹ * γ ^ k)
            (awQkAt m d hchar w)

theorem polynomial_awUniversalFormula {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).polynomial =
      (awPhiPoly F m d
        (fun j => if hj : j < m + 1 then X ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else 0)
        (fun s => if hs : s < d + 1 then X ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else 0)
        (fun s => if hs : s < d + 1 then X (Fin.natAdd ((m + 1) + (d +
          1)) ⟨s, hs⟩) else 0)).coeff r := by
  let K_in := (m + 1) + (d + 1) + (d + 1)
  set aP : ℕ → MvPolynomial (Fin K_in) F := fun j =>
    if hj : j < m + 1 then X ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else 0
  set gP : ℕ → MvPolynomial (Fin K_in) F := fun s =>
    if hs : s < d + 1 then X ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else 0
  set hP : ℕ → MvPolynomial (Fin K_in) F := fun s =>
    if hs : s < d + 1 then X (Fin.natAdd ((m + 1) + (d + 1)) ⟨s, hs⟩) else 0
  have hin {p : Prop} [Decidable p] (i : p → Fin K_in) :
      ((if h : p then Formula.input (i h) else SPFormula.zero) : SPFormula F K_in).polynomial =
        if h : p then X (i h) else 0 := by split_ifs <;> simp
  let eVal (j : ℕ) : MvPolynomial (Fin K_in) F :=
    if j = 0 then 1 else (-1) ^ j * aP m ^ (j - 1) * aP (m - j)
  have heTilde (j : ℕ) (hj : j ≤ m) : (awETilde m d j : SPFormula F K_in).polynomial = eVal j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [awETilde, eVal]
    · simp only [awETilde, eVal, awInA, aP, hin, ite_eq_right hj0, ite_eq_left hj,
        SPFormula.polynomial_add, Fin.sum_univ_one, Matrix.cons_val_zero,
        SPFormula.polynomial_prodOn, prod_range_succ', ↓reduceIte, Nat.succ_ne_zero, prod_const,
        card_range, map_pow, map_neg, map_one]
      ring
  let rootPsumP (j : ℕ) : MvPolynomial (Fin K_in) F :=
    if j = 0 then (m : MvPolynomial (Fin K_in) F) else (esymmToPsumPoly m aP j).coeff (j - 1)
  have hrootPsumF (j : ℕ) (hj : j ≤ m * d) :
      (awRootPsumF m d hchar j).polynomial = rootPsumP j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [awRootPsumF, rootPsumP]
    · simp only [awRootPsumF, rootPsumP, ite_eq_right hj0, dite_eq_left hj]
      refine SPFormula.polynomial_interpScalar _ (j - 1)
        (natDegree_monicEsymmToPsumPoly_le m eVal j) fun idx => ?_
      simp only [esymmToPsumPoly, monicEsymmToPsumPoly, SPFormula.polynomial_mul, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.polynomial_sumOn,
        SPFormula.polynomial_prodOn, prod_const, card_range, Polynomial.eval_mul,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, map_one, one_mul, Polynomial.derivative_sub,
        Polynomial.derivative_one, zero_sub, neg_neg, map_sum, Polynomial.derivative_C_mul_X_pow]
      refine congrArg₂ (· * ·) (sum_congr rfl fun b hb => ?_)
        (sum_congr rfl fun ℓ _ => congrArg (· ^ ℓ) (sum_congr rfl fun b hb => ?_))
      all_goals
        rw [heTilde b (mem_Icc.1 hb).2]
        simp only [eVal, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast,
          map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
  refine SPFormula.polynomial_interpScalar _ r (natDegree_awPhiPoly_le F m d aP gP hP) fun iw => ?_
  set w := hchar.natNodes (r := m) (by omega) iw
  let evW : Polynomial (MvPolynomial (Fin K_in) F) →ₐ[F] MvPolynomial (Fin K_in) F :=
    (Polynomial.aeval (C w : MvPolynomial (Fin K_in) F)).restrictScalars F
  let qPolyR : Polynomial (Polynomial (MvPolynomial (Fin K_in) F)) :=
    ∑ s ∈ range (d + 1),
      Polynomial.C (Polynomial.C (hP s) + Polynomial.C (gP s) * Polynomial.X) * Polynomial.X ^ s
  let Q (k : ℕ) : Polynomial (MvPolynomial (Fin K_in) F) :=
    ∑ j ∈ range (k * d + 1),
      (qPolyR ^ k).coeff j * Polynomial.C (aP m ^ (k * d - j) * rootPsumP j)
  rw [show (awPhiPoly F m d aP gP hP).eval (C w) =
      (psumToEsymmPoly F m (fun k => evW (Q k))).coeff m by
    change evW.toRingHom ((psumToEsymmPoly F (R := Polynomial _) m Q).coeff m) = _
    rw [← Polynomial.coeff_map, map_psumToEsymmPoly]]
  refine SPFormula.polynomial_interpScalar _ m (natDegree_psumToEsymmPoly_le F m _) fun iγ => ?_
  simp only [psumToEsymmPoly, SPFormula.polynomial_sumOn, SPFormula.polynomial_prodOn, prod_const,
    card_range, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, algebraMap_eq]
  refine sum_congr rfl fun ℓ _ =>
    congrArg (C (ℓ.factorial : F)⁻¹ * ·) (congrArg (· ^ ℓ) (sum_congr rfl fun k hk => ?_))
  have hkm : k ≤ m := (mem_Icc.1 hk).2
  have hQk_eq : (awQkAt m d hchar w k).polynomial = evW (Q k) := by
    simp only [awQkAt, dite_eq_left hkm, SPFormula.polynomial_sumOn, SPFormula.polynomial_prodOn,
      Q, evW, map_sum, map_mul, AlgHom.coe_restrictScalars', Polynomial.aeval_C, map_one, one_mul]
    refine sum_congr rfl fun j hj => ?_
    have hcoeff_j : (awQkCoeff m d hchar w k j hkm).polynomial = evW ((qPolyR ^ k).coeff j) := by
      rw [show evW ((qPolyR ^ k).coeff j) = ((qPolyR.map evW.toRingHom) ^ k).coeff j from
        (Polynomial.coeff_map evW.toRingHom j).symm.trans (by rw [Polynomial.map_pow])]
      refine SPFormula.polynomial_interpScalar _ j
        (Polynomial.natDegree_pow_le.trans <| Nat.mul_le_mul_left k <|
          Polynomial.natDegree_map_le.trans (by
            dsimp only [qPolyR]
            nat_degree)) fun iζ => ?_
      simp only [qPolyR, evW, awInH, awInG, hP, gP, hin, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow,
        Polynomial.eval_finsetSum, SPFormula.polynomial_prodOn, prod_const, card_range,
        SPFormula.polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        SPFormula.polynomial_sumOn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        map_one, one_mul, mul_sum, ← sum_add_distrib]
      refine congrArg (· ^ k) (sum_congr rfl fun s _ => ?_)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars', map_add,
        map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow, Algebra.algebraMap_self,
        RingHom.id_apply]
      ring
    rw [show k * d - j + 2 = (k * d - j + 1) + 1 by omega, prod_range_succ',
      show k * d - j + 1 = (k * d - j) + 1 by omega, prod_range_succ',
      prod_congr rfl fun x _ => by
        rw [ite_eq_right (by omega), ite_eq_right (by omega), awInA, hin],
      prod_const, card_range]
    simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, hcoeff_j, aP, evW,
      AlgHom.coe_restrictScalars', Algebra.algebraMap_self, RingHom.id_apply]
    rw [hrootPsumF j ((mem_range_succ_iff.1 hj).trans (Nat.mul_le_mul_right d hkm))]
    ring
  rw [hQk_eq, map_mul, map_pow]
  ring

theorem productDepth_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).productDepth ≤ 5 := by
  have hinA (j : ℕ) : (awInA m d j : SPFormula F _).productDepth = 0 := by
    by_cases hj : j < m + 1 <;> simp [awInA, hj]
  have hinG (s : ℕ) : (awInG m d s : SPFormula F _).productDepth = 0 := by
    by_cases hs : s < d + 1 <;> simp [awInG, hs]
  have hinH (s : ℕ) : (awInH m d s : SPFormula F _).productDepth = 0 := by
    by_cases hs : s < d + 1 <;> simp [awInH, hs]
  have heTilde (j : ℕ) : (awETilde m d j : SPFormula F _).productDepth ≤ 1 := by
    unfold awETilde
    split_ifs
    · simp
    · simp only [SPFormula.productDepth_add, Fin.forall_fin_one, Finset.sup_le_iff, mem_univ,
        forall_true_left, Matrix.cons_val_zero]
      exact SPFormula.productDepth_prodOn_le fun s _ => by split_ifs <;> simp [hinA]
    · simp
  unfold awUniversalFormula
  refine SPFormula.productDepth_interpScalar_le _ r fun _ => ?_
  refine SPFormula.productDepth_interpScalar_le _ m fun _ => ?_
  refine SPFormula.productDepth_sumOn_le _ fun ℓ _ => ?_
  refine SPFormula.productDepth_prodOn_le fun _ _ => ?_
  refine SPFormula.productDepth_sumOn_le _ fun k _ => ?_
  unfold awQkAt
  split_ifs with hk
  · refine SPFormula.productDepth_sumOn_le _ fun j _ => ?_
    refine SPFormula.productDepth_prodOn_le fun idx _ => ?_
    split_ifs with h0 h1
    · unfold awQkCoeff
      refine (SPFormula.productDepth_interpScalar_le _ j (Δ := 1) fun _ => ?_).trans (by omega)
      refine SPFormula.productDepth_prodOn_le fun _ _ => ?_
      simp only [SPFormula.productDepth_add, Finset.sup_le_iff, mem_univ, forall_true_left,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨SPFormula.productDepth_sumOn_le _ fun s _ => (hinH s).le,
        SPFormula.productDepth_sumOn_le _ fun s _ => (hinG s).le⟩
    · unfold awRootPsumF
      split_ifs
      · simp
      · refine SPFormula.productDepth_interpScalar_le _ (j - 1) fun _ => ?_
        rw [SPFormula.productDepth_mul]
        refine Nat.add_le_add_right ?_ 1
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨(SPFormula.productDepth_sumOn_le _ fun b _ => heTilde b).trans (by omega), ?_⟩
        refine SPFormula.productDepth_sumOn_le _ fun ℓ' _ => ?_
        refine SPFormula.productDepth_prodOn_le fun _ _ => ?_
        exact SPFormula.productDepth_sumOn_le _ fun b _ => heTilde b
      · simp
    · simp [hinA]
  · simp

theorem depth_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).depth ≤ 15 := by
  have hinA (j : ℕ) : (awInA m d j : SPFormula F _).depth ≤ 1 := by
    by_cases hj : j < m + 1 <;> simp [awInA, hj, SPFormula.zero, Formula.depth_gate]
  have hinG (s : ℕ) : (awInG m d s : SPFormula F _).depth ≤ 1 := by
    by_cases hs : s < d + 1 <;> simp [awInG, hs, SPFormula.zero, Formula.depth_gate]
  have hinH (s : ℕ) : (awInH m d s : SPFormula F _).depth ≤ 1 := by
    by_cases hs : s < d + 1 <;> simp [awInH, hs, SPFormula.zero, Formula.depth_gate]
  have heTilde (j : ℕ) : (awETilde m d j : SPFormula F _).depth ≤ 3 := by
    unfold awETilde
    split_ifs
    · simp [SPFormula.const, Formula.depth_gate]
    · rw [SPFormula.add, Formula.depth_gate]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_one,
        Matrix.cons_val_zero]
      refine SPFormula.depth_prodOn_le (D := 1) fun s _ => ?_
      split_ifs <;> exact hinA _
    · simp [SPFormula.zero, Formula.depth_gate]
  unfold awUniversalFormula
  refine SPFormula.depth_interpScalar_le _ r (B := 14) fun _ => ?_
  refine SPFormula.depth_interpScalar_le _ m (B := 13) fun _ => ?_
  refine SPFormula.depth_sumOn_le _ (D := 12) fun ℓ _ => ?_
  refine SPFormula.depth_prodOn_le (D := 11) fun _ _ => ?_
  refine SPFormula.depth_sumOn_le _ (D := 10) fun k _ => ?_
  unfold awQkAt
  split_ifs with hk
  · refine SPFormula.depth_sumOn_le _ (D := 9) fun j _ => ?_
    refine SPFormula.depth_prodOn_le (D := 8) fun idx _ => ?_
    split_ifs with h0 h1
    · unfold awQkCoeff
      refine (SPFormula.depth_interpScalar_le _ j (B := 4) fun _ => ?_).trans (by omega)
      refine SPFormula.depth_prodOn_le (D := 3) fun _ _ => ?_
      rw [SPFormula.add, Formula.depth_gate]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨SPFormula.depth_sumOn_le _ (D := 1) fun s _ => hinH s,
        SPFormula.depth_sumOn_le _ (D := 1) fun s _ => hinG s⟩
    · unfold awRootPsumF
      split_ifs
      · simp [SPFormula.const, Formula.depth_gate]
      · refine SPFormula.depth_interpScalar_le _ (j - 1) (B := 7) fun _ => ?_
        rw [SPFormula.mul, Formula.depth_gate]
        refine Nat.add_le_add_right ?_ 1
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨(SPFormula.depth_sumOn_le _ (D := 3) fun b _ => heTilde b).trans (by omega), ?_⟩
        refine SPFormula.depth_sumOn_le _ (D := 5) fun ℓ' _ => ?_
        refine SPFormula.depth_prodOn_le (D := 4) fun _ _ => ?_
        exact SPFormula.depth_sumOn_le _ (D := 3) fun b _ => heTilde b
      · simp [SPFormula.zero, Formula.depth_gate]
    · exact (hinA m).trans (by omega)
  · simp [SPFormula.zero, Formula.depth_gate]

private theorem nodeCount_dite_input {F : Type*} {n : ℕ} {p : Prop} [Decidable p]
    (i : p → Fin n) :
    (if h : p then Formula.input (i h) else SPFormula.zero (K := F)).nodeCount = 1 := by
  split_ifs <;> simp

private theorem nodeCount_awETilde_le {F : Type*} [Field F] (m d j : ℕ) :
    (awETilde (F := F) m d j).nodeCount ≤ m + d + 3 := by
  unfold awETilde
  split_ifs with h0 hjm
  · simp
  · rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_one, Matrix.cons_val_zero,
      SPFormula.nodeCount_prodOn]
    have hs : ∑ s ∈ range (j - 1 + 1),
        (if s = 0 then awInA m d (m - j) else awInA (F := F) m d m).nodeCount = j - 1 + 1 := by
      calc _ = ∑ _s ∈ range (j - 1 + 1), 1 :=
            sum_congr rfl fun s _ => by split_ifs <;> simp only [awInA, nodeCount_dite_input]
        _ = j - 1 + 1 := by rw [sum_const, card_range, smul_eq_mul, mul_one]
    rw [hs]
    omega
  · simp

private theorem nodeCount_awRootPsumF_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (j : ℕ) :
    (awRootPsumF m d hchar j).nodeCount ≤ (m + d + 3) ^ 10 := by
  set M := m + d + 3
  have ⟨hM3, hMpos, hmM, hdM⟩ : 3 ≤ M ∧ 0 < M ∧ m + 1 ≤ M ∧ d + 1 ≤ M := by omega
  unfold awRootPsumF
  split_ifs with h0 hj
  · simp [Nat.one_le_pow 10 M hMpos]
  · have hlin (c : ℕ → F) :
        (SPFormula.sumOn (Icc 1 m) c (awETilde m d)).nodeCount ≤ M ^ 2 := by
      rw [SPFormula.nodeCount_sumOn]
      refine (Nat.add_le_add_right ((sum_le_card_nsmul _ _ M fun b _ =>
        nodeCount_awETilde_le m d b).trans (by simp : #(Icc 1 m) • M ≤ m * M)) 1).trans
        (by nlinarith)
    refine (SPFormula.nodeCount_interpScalar_le _ (j - 1) (S := 2 * M ^ 6) fun idx => ?_).trans ?_
    · simp only [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hjM2 : j ≤ M ^ 2 := hj.trans (by nlinarith)
      refine (Nat.add_le_add_right (Nat.add_le_add (hlin _) (d := M ^ 2 * (M ^ 4 + 1) + 1) ?_)
        1).trans ?_
      · rw [SPFormula.nodeCount_sumOn]
        refine Nat.add_le_add_right ((sum_le_card_nsmul _ _ (M ^ 4 + 1) fun ℓ hℓ => ?_).trans
          (by simpa [card_range, smul_eq_mul] using hjM2)) 1
        rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
        exact Nat.add_le_add_right
          ((Nat.mul_le_mul ((Nat.le_of_lt (mem_range.1 hℓ)).trans hjM2) (hlin _)).trans_eq
            (by ring)) 1
      · linarith [Nat.pow_le_pow_right hMpos (by omega : 2 ≤ 4),
          (by omega : 2 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hM3 4),
          show M ^ 2 * (M ^ 4 + 1) = M ^ 6 + M ^ 2 by ring,
          show 3 * M ^ 4 ≤ M ^ 6 from
            (Nat.mul_le_mul_right (M ^ 4) (by nlinarith : 3 ≤ M ^ 2)).trans_eq (by rw [← pow_add])]
    · have hnodesT : m * j + m + 1 ≤ M ^ 3 :=
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left m hj) m) 1).trans
          (by nlinarith [show m * d + 1 ≤ M ^ 2 by nlinarith])
      have h1 : (m * j + m + 1) * (2 * M ^ 6) ≤ 2 * M ^ 9 :=
        (Nat.mul_le_mul_right _ hnodesT).trans_eq (by rw [mul_left_comm, ← pow_add])
      nlinarith [Nat.one_le_pow 9 M hMpos, show M ^ 10 = M * M ^ 9 by rw [← pow_succ']]
  · simp [Nat.one_le_pow 10 M hMpos]

theorem nodeCount_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).nodeCount ≤ awUniversalCost m d := by
  set M := m + d + 3
  have ⟨hM3, hMpos, hmM, hdM⟩ : 3 ≤ M ∧ 0 < M ∧ m + 1 ≤ M ∧ d + 1 ≤ M := by omega
  have hsub_pow (c a b : ℕ) (hc : 1 ≤ c) (ha : a ≤ M - 1) :
      a * (c * M ^ b) + 1 ≤ c * M ^ (b + 1) :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ ha)
      (show 1 ≤ c * M ^ b by nlinarith [Nat.one_le_pow b M hMpos])).trans_eq
      (by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega), mul_left_comm, ← pow_succ'])
  unfold awUniversalFormula
  refine (SPFormula.nodeCount_interpScalar_le _ r (S := 4 * M ^ 17) fun iw => ?_).trans
    (hsub_pow 4 (m + 1) 17 (by omega) (by omega))
  set w := hchar.natNodes (r := m) (by omega) iw
  have hQk (k : ℕ) : (awQkAt m d hchar w k).nodeCount ≤ 2 * M ^ 12 := by
    unfold awQkAt
    split_ifs with hk
    · have hkdM2 : k * d + 1 ≤ M ^ 2 := by nlinarith
      have hqkCoeff (j : ℕ) : (awQkCoeff m d hchar w k j hk).nodeCount ≤ 3 * M ^ 4 := by
        refine (SPFormula.nodeCount_interpScalar_le _ _ (S := 2 * M ^ 2 + 1) fun _ => ?_).trans ?_
        · rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul, SPFormula.add,
            Formula.nodeCount_gate, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.nodeCount_sumOn,
            awInH, awInG, nodeCount_dite_input, sum_const, card_range, smul_eq_mul, mul_one]
          nlinarith [Nat.mul_le_mul (by omega : k ≤ M)
            (by omega : d + 1 + 1 + (d + 1 + 1) + 1 ≤ 2 * M)]
        · nlinarith [Nat.mul_le_mul_right (2 * M ^ 2 + 1) hkdM2, Nat.one_le_pow 2 M hMpos]
      rw [SPFormula.nodeCount_sumOn]
      refine (Nat.add_le_add_right ((sum_le_card_nsmul _ _ (M ^ 10 + 4 * M ^ 4) fun j hj => by
        have hjd : j ≤ k * d := mem_range_succ_iff.1 hj
        rw [SPFormula.nodeCount_prodOn, show k * d - j + 2 = (k * d - j + 1) + 1 by omega,
          sum_range_succ', show k * d - j + 1 = (k * d - j) + 1 by omega, sum_range_succ']
        simp only [↓reduceIte, Nat.succ_ne_zero]
        rw [sum_congr rfl fun x _ => by rw [ite_eq_right (by omega), awInA, nodeCount_dite_input]]
        simp only [sum_const, card_range, smul_eq_mul, mul_one]
        have hroot : (awRootPsumF m d hchar j).nodeCount ≤ M ^ 10 :=
          nodeCount_awRootPsumF_le m d hchar j
        linarith [hqkCoeff j, hroot, show k * d - j ≤ M ^ 2 by omega,
          show M ^ 2 + 1 ≤ M ^ 4 by nlinarith]).trans (by
        simpa [card_range, smul_eq_mul] using Nat.mul_le_mul_right (M ^ 10 + 4 * M ^ 4) hkdM2))
        1).trans ?_
      linarith [Nat.mul_le_mul_left (M ^ 6) (by nlinarith [Nat.one_le_pow 4 M hMpos] : 9 ≤ M ^ 6),
        Nat.one_le_pow 6 M hMpos, show M ^ 6 * M ^ 6 = M ^ 12 by rw [← pow_add],
        show M ^ 2 * (M ^ 10 + 4 * M ^ 4) = M ^ 12 + 4 * M ^ 6 by
          rw [mul_add, ← pow_add, mul_left_comm, ← pow_add]]
    · simp
      nlinarith [Nat.one_le_pow 12 M hMpos]
  refine (SPFormula.nodeCount_interpScalar_le _ m (S := 3 * M ^ 15) fun iγ => ?_).trans ?_
  · have hLAt : (SPFormula.sumOn (Icc 1 m) (fun k =>
          (-1 : F) ^ (k - 1) * (k : F)⁻¹ * (hchar.natNodes (r := m ^ 2) (by nlinarith) iγ) ^ k)
        (awQkAt m d hchar w)).nodeCount ≤ 2 * M ^ 13 := by
      rw [SPFormula.nodeCount_sumOn]
      exact (Nat.add_le_add_right ((sum_le_card_nsmul _ _ _ fun k _ => hQk k).trans (by simp))
        1).trans (hsub_pow 2 m 12 (by omega) (by omega))
    rw [SPFormula.nodeCount_sumOn]
    refine (Nat.add_le_add_right ((sum_le_card_nsmul _ _ (2 * M ^ 14) fun ℓ hℓ => ?_).trans
      (by simpa [card_range, smul_eq_mul] using
        (Nat.mul_le_mul_right (2 * M ^ 14) hmM).trans_eq (by rw [mul_left_comm, ← pow_succ']) :
        #(range (m + 1)) • (2 * M ^ 14) ≤ 2 * M ^ 15))
      1).trans (by linarith [Nat.one_le_pow 15 M hMpos])
    rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
    have := mem_range.1 hℓ
    exact (Nat.add_le_add_right (Nat.mul_le_mul (by omega : ℓ ≤ M - 1) hLAt) 1).trans
      (hsub_pow 2 (M - 1) 13 (by omega) le_rfl)
  · nlinarith [Nat.mul_le_mul_right (3 * M ^ 15) (by nlinarith : m ^ 2 + 1 ≤ M ^ 2),
      Nat.one_le_pow 17 M hMpos, show M ^ 2 * (3 * M ^ 15) = 3 * M ^ 17 by
        rw [mul_left_comm, ← pow_add]]

/-- `SPFormula` computing `[w ^ r] awPhiPoly` by substituting `(aF, gF, hF)` into
`awUniversalFormula`. -/
noncomputable def awGeneralFormula {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aF : Fin (m + 1) → SPFormula F N)
    (gF hF : Fin (d + 1) → SPFormula F N) (r : ℕ) : SPFormula F N :=
  SPFormula.substFormula (awInputs aF gF hF) (awUniversalFormula m d hchar r)

/-- `SPCircuit` computing `[w ^ r] awPhiPoly` by DAG-composing `(aC, gC, hC)` into
`(awUniversalFormula ...).toCircuit` without unfolding `(aC, gC, hC)`. -/
noncomputable def awGeneralCircuit {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aC : Fin (m + 1) → SPCircuit F N)
    (gC hC : Fin (d + 1) → SPCircuit F N) (r : ℕ) : SPCircuit F N :=
  SPCircuit.substCircuit (awInputs aC gC hC) (awUniversalFormula m d hchar r).toCircuit

private theorem aeval_awInputs_awUniversal {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aP : Fin (m + 1) → MvPolynomial (Fin N) F) (gP hP : Fin (d + 1) → MvPolynomial (Fin N) F)
    (r : ℕ) :
    aeval (awInputs aP gP hP) (awUniversalFormula m d hchar r).polynomial =
      (awPhiPoly F m d
        (fun j => if hj : j < m + 1 then aP ⟨j, hj⟩ else 0)
        (fun s => if hs : s < d + 1 then gP ⟨s, hs⟩ else 0)
        (fun s => if hs : s < d + 1 then hP ⟨s, hs⟩ else 0)).coeff r := by
  let ψ : MvPolynomial (Fin ((m + 1) + (d + 1) + (d + 1))) F →ₐ[F] MvPolynomial (Fin N) F :=
    aeval (awInputs aP gP hP)
  rw [polynomial_awUniversalFormula]
  change ψ.toRingHom ((awPhiPoly F m d _ _ _).coeff r) = _
  rw [← Polynomial.coeff_map, map_awPhiPoly_algHom F ψ]
  refine congrArg (fun p : Polynomial _ => p.coeff r)
    (congr (congr (congrArg (awPhiPoly F m d)
      (funext fun j => by split_ifs <;> simp only [ψ, aeval_X, awInputs_left_left, map_zero]))
      (funext fun s => by split_ifs <;> simp only [ψ, aeval_X, awInputs_left_right, map_zero]))
      (funext fun s => by split_ifs <;> simp only [ψ, aeval_X, awInputs_right, map_zero]))

theorem polynomial_awGeneralFormula {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aF : Fin (m + 1) → SPFormula F N) (gF hF : Fin (d + 1) → SPFormula F N) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).polynomial =
      (awPhiPoly F m d (fun j => if hj : j < m + 1 then (aF ⟨j, hj⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (gF ⟨s, hs⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (hF ⟨s, hs⟩).polynomial else 0)).coeff r := by
  rw [awGeneralFormula, SPFormula.polynomial_substFormula,
    show (fun i => (awInputs aF gF hF i).polynomial) = awInputs (fun j => (aF j).polynomial)
      (fun s => (gF s).polynomial) (fun s => (hF s).polynomial) from
      funext (Fin.addCases (Fin.addCases (fun _ => by simp) (fun _ => by simp)) fun _ => by simp)]
  exact aeval_awInputs_awUniversal m d hchar _ _ _ r

theorem polynomial_awGeneralCircuit {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aC : Fin (m + 1) → SPCircuit F N) (gC hC : Fin (d + 1) → SPCircuit F N) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).polynomial =
      (awPhiPoly F m d (fun j => if hj : j < m + 1 then (aC ⟨j, hj⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (gC ⟨s, hs⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (hC ⟨s, hs⟩).polynomial else 0)).coeff r := by
  rw [awGeneralCircuit, SPCircuit.polynomial_substCircuit, SPCircuit.polynomial_toCircuit,
    show (fun i => (awInputs aC gC hC i).polynomial) = awInputs (fun j => (aC j).polynomial)
      (fun s => (gC s).polynomial) (fun s => (hC s).polynomial) from
      funext (Fin.addCases (Fin.addCases (fun _ => by simp) (fun _ => by simp)) fun _ => by simp)]
  exact aeval_awInputs_awUniversal m d hchar _ _ _ r

private theorem awInputs_forall_bound {α : Type*} {m d B : ℕ} (cost : α → ℕ)
    {a : Fin (m + 1) → α} {g h : Fin (d + 1) → α}
    (ha : ∀ j, cost (a j) ≤ B) (hg : ∀ s, cost (g s) ≤ B) (hh : ∀ s, cost (h s) ≤ B) :
    ∀ i, cost (awInputs a g h i) ≤ B :=
  Fin.addCases (Fin.addCases (fun j => by simpa using ha j) (fun s => by simpa using hg s))
    (fun s => by simpa using hh s)

theorem productDepth_awGeneralFormula_le {F : Type*} [Field F] {N Δ : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aF : Fin (m + 1) → SPFormula F N} {gF hF : Fin (d + 1) → SPFormula F N}
    (ha : ∀ j, (aF j).productDepth ≤ Δ) (hg : ∀ s, (gF s).productDepth ≤ Δ)
    (hh : ∀ s, (hF s).productDepth ≤ Δ) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).productDepth ≤ Δ + 5 := by
  refine (SPFormula.productDepth_substFormula_le
    (awInputs_forall_bound SPFormula.productDepth ha hg hh) _).trans ?_
  have := productDepth_awUniversalFormula_le m d hchar r
  omega

theorem nodeCount_awGeneralFormula_le {F : Type*} [Field F] {N S : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aF : Fin (m + 1) → SPFormula F N} {gF hF : Fin (d + 1) → SPFormula F N}
    (ha : ∀ j, (aF j).nodeCount ≤ S) (hg : ∀ s, (gF s).nodeCount ≤ S)
    (hh : ∀ s, (hF s).nodeCount ≤ S) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).nodeCount ≤ awUniversalCost m d * S :=
  (SPFormula.nodeCount_substFormula_le (awInputs_forall_bound Formula.nodeCount ha hg hh)
      ((Formula.nodeCount_pos (aF 0)).trans_le (ha 0)) _).trans
    (Nat.mul_le_mul_right S (nodeCount_awUniversalFormula_le m d hchar r))

theorem productDepth_awGeneralCircuit_le {F : Type*} [Field F] {N Δ : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).productDepth ≤ Δ) (hg : ∀ s, (gC s).productDepth ≤ Δ)
    (hh : ∀ s, (hC s).productDepth ≤ Δ) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).productDepth ≤ Δ + 5 := by
  refine (SPCircuit.productDepth_substCircuit_le
    (awInputs_forall_bound SPCircuit.productDepth ha hg hh) _).trans ?_
  have := (SPCircuit.productDepth_toCircuit_le _).trans
    (productDepth_awUniversalFormula_le m d hchar r)
  omega

theorem depth_awGeneralCircuit_le {F : Type*} [Field F] {N D : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).depth ≤ D) (hg : ∀ s, (gC s).depth ≤ D)
    (hh : ∀ s, (hC s).depth ≤ D) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).depth ≤ D + 15 := by
  have hsub := SPCircuit.depth_substCircuit_le (awInputs_forall_bound Circuit.depth ha hg hh)
    (awUniversalFormula m d hchar r).toCircuit
  have hto := Formula.depth_toCircuit_le (awUniversalFormula m d hchar r)
  have hU := depth_awUniversalFormula_le m d hchar r
  circuit_bound [awGeneralCircuit]

theorem wireSize_awGeneralCircuit_le {F : Type*} [Field F] {N S : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).wireSize ≤ S) (hg : ∀ s, (gC s).wireSize ≤ S)
    (hh : ∀ s, (hC s).wireSize ≤ S) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).wireSize ≤
      ((m + 1) + 2 * (d + 1)) * S + 3 * awUniversalCost m d + N := by
  have hsub := awInputs_forall_bound SPCircuit.wireSize ha hg hh
  refine (SPCircuit.wireSize_substCircuit_le _ _).trans ?_
  have hsum : ∑ i : Fin ((m + 1) + (d + 1) + (d + 1)), (awInputs aC gC hC i).wireSize ≤
      ((m + 1) + 2 * (d + 1)) * S := by
    calc _ ≤ ∑ _i : Fin ((m + 1) + (d + 1) + (d + 1)), S := sum_le_sum fun i _ => hsub i
      _ = ((m + 1) + (d + 1) + (d + 1)) * S := by rw [sum_const, card_fin, smul_eq_mul]
      _ = ((m + 1) + 2 * (d + 1)) * S := by ring
  have hU : SPCircuit.wireSize (awUniversalFormula m d hchar r).toCircuit ≤
      3 * awUniversalCost m d := by
    refine (SPCircuit.wireSize_toCircuit_le _).trans ?_
    have hn := nodeCount_awUniversalFormula_le m d hchar r
    have hK : (m + 1) + (d + 1) + (d + 1) ≤ awUniversalCost m d := by
      unfold awUniversalCost
      have hpos : 1 ≤ (m + d + 3) ^ 17 := Nat.one_le_pow 17 (m + d + 3) (by omega)
      calc (m + 1) + (d + 1) + (d + 1) ≤ 2 * ((m + d + 3) * 1) := by omega
        _ ≤ 2 * ((m + d + 3) * (m + d + 3) ^ 17) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hpos)
        _ = 2 * (m + d + 3) ^ 18 := by rw [← pow_succ']
        _ ≤ 4 * (m + d + 3) ^ 18 := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

end AndrewsWigderson

/-- Concrete evaluated witness for `coeff_awPhiPoly_map`: for `f(y) = (y - 2)(y - 3)`,
`g(y) = y + 1`, `h(y) = y + 2` over `ℚ`, the roots are `α = ![2, 3]`, giving
`D_0 = h(2) h(3) = 20`, `N_1 = 20 (3/4 + 4/5) = 31`, and `N_2 = 20 (3/4 · 4/5) = 12`. -/
private example :
    let a : ℕ → ℚ := fun r => match r with | 0 => 6 | 1 => -5 | 2 => 1 | _ => 0
    let g : ℕ → ℚ := fun s => match s with | 0 => 1 | 1 => 1 | _ => 0
    let h : ℕ → ℚ := fun s => match s with | 0 => 2 | 1 => 1 | _ => 0
    (awPhiPoly ℚ 2 1 a g h).coeff 0 = 20 ∧
      (awPhiPoly ℚ 2 1 a g h).coeff 1 = 31 ∧
      (awPhiPoly ℚ 2 1 a g h).coeff 2 = 12 := by
  intro a g h
  let α : Fin 2 → ℚ := ![2, 3]
  let u : Fin 2 → ℚ := ![(4 : ℚ)⁻¹, (5 : ℚ)⁻¹]
  have hprod : Polynomial.C (a 2) * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (α i)) =
      Polynomial.C 6 + Polynomial.C (-5) * Polynomial.X + Polynomial.X ^ 2 := by
    simp only [a, α, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
    rw [show (6 : ℚ) = 2 * 3 by norm_num, show (-5 : ℚ) = -(2 + 3) by norm_num,
      map_mul, map_neg, map_add]
    ring
  have ha : ∀ r ≤ 2, (AlgHom.id ℚ ℚ) (a r) =
      (Polynomial.C ((AlgHom.id ℚ ℚ) (a 2)) *
        ∏ i : Fin 2, (Polynomial.X - Polynomial.C (α i))).coeff r := by
    intro r hr
    simp only [AlgHom.coe_id, id_eq]
    rw [hprod]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      simp [a, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hu : ∀ i : Fin 2, (∑ s ∈ range 2, (AlgHom.id ℚ ℚ) (h s) * α i ^ s) * u i = 1 := by
    intro i
    fin_cases i <;> norm_num [h, α, u, Finset.sum_range_succ]
  obtain ⟨h0, hall⟩ := coeff_awPhiPoly_map ℚ (AlgHom.id ℚ ℚ) (m := 2) (d := 1) (g := g)
    (by norm_num) α u ha hu
  have hden : (a 2) ^ (2 * 1) * ∏ i : Fin 2, ∑ s ∈ range 2, h s * α i ^ s = 20 := by
    norm_num [a, h, α, Fin.prod_univ_two, Finset.sum_range_succ]
  have hval0 : (∑ s ∈ range 2, g s * α 0 ^ s) * u 0 = 3 / 4 := by
    norm_num [g, α, u, Finset.sum_range_succ]
  have hval1 : (∑ s ∈ range 2, g s * α 1 ^ s) * u 1 = 4 / 5 := by
    norm_num [g, α, u, Finset.sum_range_succ]
  refine ⟨?_, ?_, ?_⟩
  · simp only [AlgHom.coe_id, id_eq] at h0
    exact h0.trans hden
  · have h1 := hall 1
    simp only [AlgHom.coe_id, id_eq, hden, Finset.esymm_map_val] at h1
    rw [h1]
    have hcard : powersetCard 1 (univ : Finset (Fin 2)) = {{0}, {1}} := by decide
    rw [hcard, sum_pair (by decide)]
    simp only [prod_singleton, hval0, hval1]
    norm_num
  · have h2 := hall 2
    simp only [AlgHom.coe_id, id_eq, hden, Finset.esymm_map_val] at h2
    rw [h2]
    have hcard : powersetCard 2 (univ : Finset (Fin 2)) = {univ} := by decide
    rw [hcard, sum_singleton, Fin.prod_univ_two, hval0, hval1]
    norm_num

end Cslib.Circuits.Arithmetic
