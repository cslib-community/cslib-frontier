/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.BivarSeries
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselModEval
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.PolyMulTransfer

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Single-Factor Quadratic Hensel Lifting in Arithmetic Circuits

This module proves the single quadratic Hensel-lifting step (`henselLiftStep_inSLP`) for
arithmetic circuits over infinite fields whenever `(e : F) ≠ 0` (including all characteristic-zero
fields): given a monic factor approximation `g_r`
of `Y`-degree `d` agreeing with `G` modulo `t^r` (where the homogenized lift of `f` factors as
`G^e * H`) and a Bézout inverse `u_r` satisfying `u_r * H ≡ 1 (mod (t^r, g_r))`, one quadratic
lifting step doubles the `t`-adic precision `r → 2r` for both `g_r` and `u_r` using modular
circuit evaluation (`CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselModEval`) and
fast bivariate power-series arithmetic
(`CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.BivarSeries`).

## Main results

* `Cslib.Circuits.Arithmetic.henselLiftStep_factor`: Phase 1 of quadratic Hensel lifting, doubling
  $t$-adic precision $r \to 2r$ for the monic factor approximation $g_r$.
* `Cslib.Circuits.Arithmetic.henselLiftStep_bezout`: Phase 2 of quadratic Hensel lifting, doubling
  $t$-adic precision $r \to 2r$ for the Bézout inverse $u_r$.
* `Cslib.Circuits.Arithmetic.henselLiftStep_inSLP`: single quadratic Hensel-lifting step doubling
  $t$-adic precision $r \to 2r$ for both $g_r$ and the Bézout inverse $u_r$.
* `Cslib.Circuits.Arithmetic.henselLiftIter_inSLP`: iterated quadratic Hensel lifting from
  precision $r = 1$ to $r = 2^K$.
* `Cslib.Circuits.Arithmetic.bivarEvalOne_inSLP`: reconstructs an $(m + 1)$-variable arithmetic
  circuit from a bivariate-series SLP by evaluating at $t = 1$ and $Y = X_0$.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits
open scoped BigOperators

/-! ### Shared arithmetic and monicity helpers -/

/-- Gate-count overhead
`c * ((s + m + 3) + (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4)) * (M(2r) + 1) * (M(d(e+1)+1) + 1)`
for a Hensel-lifting phase. -/
@[expose] noncomputable def henselStepCost (F : Type*) [CommSemiring F] (c s m d e r : ℕ) : ℕ :=
  c * (s + m + 3) * (polyMulComplexity F (2 * r) + 1) *
    (polyMulComplexity F (d * (e + 1) + 1) + 1) +
  c * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) *
    (polyMulComplexity F (2 * r) + 1) *
    (polyMulComplexity F (d * (e + 1) + 1) + 1)

private theorem henselStepCost_eq_prod (F : Type*) [CommSemiring F] (c s m d e r : ℕ) :
    henselStepCost F c s m d e r =
      c * ((s + m + 2) * ((polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1))) +
      c * ((Nat.log 2 (d * (e + 1)) + 2) * ((polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1))) +
      c * (Nat.log 2 e * ((polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1))) +
      3 * c * ((polyMulComplexity F (2 * r) + 1) *
        (polyMulComplexity F (d * (e + 1) + 1) + 1)) := by
  rw [henselStepCost]
  ring

private theorem henselStepCost_ge_linear (F : Type*) [CommSemiring F] {s m d e r a b c k : ℕ}
    (ha : a ≤ 100) (hb : b ≤ 100) (hc : c ≤ 100) (hk : k ≤ 300) :
    let P := (polyMulComplexity F (2 * r) + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)
    a * ((s + m + 2) * P) + b * ((Nat.log 2 (d * (e + 1)) + 2) * P) +
      c * (Nat.log 2 e * P) + k * P ≤ henselStepCost F 100 s m d e r := by
  intro P
  rw [henselStepCost_eq_prod]
  set Q := (polyMulComplexity F (2 * r) + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)
  have h1 := Nat.mul_le_mul_right ((s + m + 2) * Q) ha
  have h2 := Nat.mul_le_mul_right ((Nat.log 2 (d * (e + 1)) + 2) * Q) hb
  have h3 := Nat.mul_le_mul_right (Nat.log 2 e * Q) hc
  have h4 := Nat.mul_le_mul_right Q hk
  change a * ((s + m + 2) * Q) + b * ((Nat.log 2 (d * (e + 1)) + 2) * Q) +
    c * (Nat.log 2 e * Q) + k * Q ≤
    100 * ((s + m + 2) * Q) + 100 * ((Nat.log 2 (d * (e + 1)) + 2) * Q) +
      100 * (Nat.log 2 e * Q) + 3 * 100 * Q
  omega

private theorem hensel_monic_pow_props {A : Type*} [CommRing A] [Nontrivial A] {d : ℕ}
    (P : Polynomial A) (k : ℕ) (hPdeg : ∀ j > d, P.coeff j = 0) (hPtop : P.coeff d = 1) :
    (∀ j > d * k, (P ^ k).coeff j = 0) ∧ (P ^ k).coeff (d * k) = 1 ∧ (P ^ k).Monic := by
  have hPnd : P.natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hPdeg)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hPtop]; exact one_ne_zero))
  have hPmon : P.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hPnd, hPtop]
  have hPkmon : (P ^ k).Monic := hPmon.pow k
  have hPknd : (P ^ k).natDegree = d * k := by
    rw [hPmon.natDegree_pow, hPnd, mul_comm]
  refine ⟨fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ?_, hPkmon⟩
  rw [← hPknd]
  exact hPkmon.leadingCoeff

private theorem coeff_modByMonic_eq_zero_of_ge {A : Type*} [CommRing A] [Nontrivial A] {d : ℕ}
    {g X : Polynomial A} (hdeg : ∀ j > d, g.coeff j = 0) (hmon : g.coeff d = 1) :
    ∀ j ≥ d, (X %ₘ g).coeff j = 0 := by
  have hgm : g.Monic := by simpa using (hensel_monic_pow_props g 1 hdeg hmon).2.2
  have hgd : g.degree = (d : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hgm.ne_zero]
    have : g.natDegree = d :=
      le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hmon]; exact one_ne_zero))
    rw [this]
  intro j hj
  exact Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (hgd ▸ Polynomial.degree_modByMonic_lt X hgm) (by exact_mod_cast hj))

private theorem monic_coeff_mod {A : Type*} [Semiring A] {M D : ℕ}
    {Q : Polynomial (Polynomial A)} (htop : Q.coeff D = 1) :
    ∀ i < M, (Q.coeff D).coeff i = if i = 0 then 1 else 0 := fun _ _ ↦ by
  rw [htop, Polynomial.coeff_one]

private theorem reflect_coeff_zero_of_monic {A : Type*} [Semiring A] {M D : ℕ}
    {Q : Polynomial (Polynomial A)} (htop : Q.coeff D = 1) :
    ∀ i < M, ((Polynomial.reflect D Q).coeff 0).coeff i = if i = 0 then 1 else 0 := fun _ _ ↦ by
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le D), Nat.sub_zero, htop,
    Polynomial.coeff_one]

private theorem bivarModEq_sub_zero_of_bivarModEq {A : Type*} [Ring A] {M : ℕ}
    {B X Y : Polynomial (Polynomial A)} (h : BivarModEq M B X Y) :
    BivarModEq M B (X - Y) 0 := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W, fun j i hi ↦ by simpa [sub_zero] using hW j i hi⟩

private theorem coeff_sub_eq_zero_of_truncBivar_eq {A : Type*} [Ring A] {M D : ℕ}
    {P Q : Polynomial (Polynomial A)}
    (hP : ∀ j ≥ D, P.coeff j = 0) (hQ : ∀ j ≥ D, Q.coeff j = 0)
    (heq : truncBivar M D P = truncBivar M D Q) :
    ∀ j i, i < M → ((P - Q).coeff j).coeff i = 0 := fun j i hi ↦ by
  by_cases hj : j < D
  · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) heq
    simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi] at hEq
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
  · simp [hP j (by omega), hQ j (by omega)]

private theorem barrett_quot_eq_of_div_monic {A : Type*} [CommRing A] {M D d : ℕ}
    {g_pow Rem Q Rem' Target : Polynomial (Polynomial A)}
    (hg_deg : ∀ j > D, g_pow.coeff j = 0)
    (hg_mon : g_pow.coeff D = 1)
    (hRem_deg : ∀ j ≥ D + d, Rem.coeff j = 0)
    (hQ_tr : truncBivar M d Q = Q)
    (hRem'_tr : truncBivar M D Rem' = Rem')
    (hdiv : truncBivar M (D + d) (Q * g_pow + Rem') = truncBivar M (D + d) Rem)
    (hRem_eq : ∀ j i, i < M → ((Rem - Target * g_pow).coeff j).coeff i = 0) :
    ∀ j i, i < M → ((Q - Target).coeff j).coeff i = 0 := by
  have hmon := monic_coeff_mod (M := M) hg_mon
  have hdiv_all : ∀ j i, i < M → ((Q * g_pow + Rem' - Rem).coeff j).coeff i = 0 := by
    refine coeff_sub_eq_zero_of_truncBivar_eq (D := D + d) (fun j hj ↦ ?_) hRem_deg hdiv
    have hQg : (Q * g_pow).coeff j = 0 :=
      coeff_mul_eq_zero_of_ge_gt (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq hQ_tr hk)
        hg_deg (by omega)
    simp [hQg, coeff_eq_zero_of_truncBivar_eq hRem'_tr (by omega : j ≥ D)]
  have hRem'_zero : ∀ j i, i < M → (Rem'.coeff j).coeff i = 0 := by
    refine bivarModEq_zero_of_deg_lt (D := D) hg_deg hmon
      (fun j hj i _ ↦ by simp [coeff_eq_zero_of_truncBivar_eq hRem'_tr hj]) ?_
    refine ⟨Target - Q, fun j i hi ↦ ?_⟩
    have hid : Rem' - 0 - (Target - Q) * g_pow =
        (Q * g_pow + Rem' - Rem) + (Rem - Target * g_pow) := by ring
    rw [hid, Polynomial.coeff_add, Polynomial.coeff_add, hdiv_all j i hi,
      hRem_eq j i hi, add_zero]
  refine coeff_eq_zero_of_mul_monic_eq_zero (D := D) hg_deg hmon (fun j i hi ↦ ?_)
  have hid : (Q - Target) * g_pow =
      (Q * g_pow + Rem' - Rem) + (Rem - Target * g_pow) - Rem' := by ring
  rw [hid, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_add, hdiv_all j i hi, hRem_eq j i hi, hRem'_zero j i hi]
  simp

private theorem hensel_mul_le (F : Type*) [CommSemiring F] [Nontrivial F] {M Dbig a : ℕ}
    (ha : a ≤ Dbig + 1) :
    1 + polyMulComplexity F a * (1 + polyMulComplexity F M) ≤
      3 * ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)) := by
  have h1 := polyMulComplexity_le_add_one F ha
  have h2 := two_mul_add_one_le_polyMulComplexity F (Dbig + 1)
  nlinarith

private theorem hensel_prod_le (F : Type*) [CommSemiring F] [Nontrivial F] {M Dbig a : ℕ}
    (ha : a ≤ Dbig + 1) :
    M * a ≤ (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1) := by
  have h1 := two_mul_add_one_le_polyMulComplexity F M
  have h2 := two_mul_add_one_le_polyMulComplexity F (Dbig + 1)
  nlinarith

private theorem hensel_newton_bd (F : Type*) [CommSemiring F] [Nontrivial F] {M Dbig K : ℕ}
    (hK : K ≤ Dbig) :
    (Nat.log 2 K + 2) *
      (3 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) + 3 * (M * K)) ≤
    15 * ((Nat.log 2 Dbig + 2) *
      ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1))) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have hlog : Nat.log 2 K ≤ Nat.log 2 Dbig := Nat.log_mono_right hK
  have h1 : 1 + polyMulComplexity F K * (1 + polyMulComplexity F M) ≤ 3 * P :=
    hensel_mul_le F (by omega)
  have h2 : M * K ≤ P := hensel_prod_le F (by omega)
  have h2m : 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) =
      2 * (polyMulComplexity F K * (1 + polyMulComplexity F M)) := by ring
  have hinner : 3 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) + 3 * (M * K) ≤
      15 * P := by omega
  calc (Nat.log 2 K + 2) * _ ≤ (Nat.log 2 Dbig + 2) * (15 * P) :=
        Nat.mul_le_mul (by omega) hinner
    _ = 15 * ((Nat.log 2 Dbig + 2) * P) := by ring

private theorem hensel_barrett_bd (F : Type*) [CommSemiring F] [Nontrivial F] {M Dbig D K : ℕ}
    (hK : 1 ≤ K) (hDK : D + K ≤ Dbig + 1) :
    4 + 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) +
      2 * (M * (D + K)) ≤
    12 * ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have h1 : 1 + polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) ≤ 3 * P :=
    hensel_mul_le F (by omega)
  have h2 : M * (D + K) ≤ P := hensel_prod_le F hDK
  have h2m : 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) =
      2 * (polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M)) := by ring
  omega

private theorem hensel_eval_bd (F : Type*) [CommSemiring F] [Nontrivial F] {M Dbig s m D : ℕ}
    (hD : D ≤ Dbig) :
    (s + m + 2) *
      (6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
        8 * (M * (D + 1))) ≤
    26 * ((s + m + 2) *
      ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1))) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  have h1 : 1 + polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) ≤ 3 * P :=
    hensel_mul_le F (by omega)
  have h2 : M * (D + 1) ≤ P := hensel_prod_le F (by omega)
  have h4m : 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) =
      4 * (polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M)) := by ring
  have hinner : 6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
      8 * (M * (D + 1)) ≤ 26 * P := by omega
  calc (s + m + 2) * _ ≤ (s + m + 2) * (26 * P) := Nat.mul_le_mul_left _ hinner
    _ = 26 * ((s + m + 2) * P) := by ring

private theorem hensel_bivarPow_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F]
    {m d e M : ℕ}
    (hd : 1 ≤ d) {La : List (MvPolynomial (Fin m) F)} (hLa : IsArithSLPFrom m id La)
    (A : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
    (hAdeg : ∀ j > d, A.coeff j = 0) (hA : BivarInSLP M (d + 1) La A) (k : ℕ) (hk : k ≤ e) :
    ∃ Lb, IsArithSLPFrom m id Lb ∧ La <+: Lb ∧
      Lb.length ≤ La.length +
        6 * (Nat.log 2 e *
          ((polyMulComplexity F M + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1))) +
        4 * ((polyMulComplexity F M + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)) ∧
      BivarInSLP M (d * k + 1) Lb (A ^ k) := by
  set P := (polyMulComplexity F M + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)
  have hP1 : 1 ≤ P := Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  have hDbig_eq : d * (e + 1) = d * e + d := mul_add_one d e
  cases k with
  | zero =>
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ :=
      bivarConst_inSLP (M := M) (D := 1) hLa (1 : Polynomial (Polynomial F))
    have h1 : M * 1 ≤ P := hensel_prod_le F (by omega)
    exact ⟨Lb, hLb, hpb, by omega, by simpa using hmb⟩
  | succ k' =>
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := bivarPow_inSLP hLa (Nat.succ_pos k') hAdeg hA
    have hlog : Nat.log 2 (k' + 1) ≤ Nat.log 2 e := Nat.log_mono_right hk
    have h1 : 1 + polyMulComplexity F (d * (k' + 1) + 1) * (1 + polyMulComplexity F M) ≤ 3 * P :=
      hensel_mul_le F ((Nat.add_le_add_right (Nat.mul_le_mul_left d hk) 1).trans (by omega))
    have hprod : 2 * Nat.log 2 (k' + 1) *
        (1 + polyMulComplexity F (d * (k' + 1) + 1) * (1 + polyMulComplexity F M)) ≤
        6 * (Nat.log 2 e * P) := by
      calc 2 * Nat.log 2 (k' + 1) * _ ≤ (2 * Nat.log 2 e) * (3 * P) :=
            Nat.mul_le_mul (by omega) h1
        _ = 6 * (Nat.log 2 e * P) := by ring
    exact ⟨Lb, hLb, hpb, by dsimp only [P] at *; linarith only [hlb, hprod, hP1], hmb⟩

private theorem coeff_sub_truncBivar_eq_zero {A : Type*} [Ring A] {M D : ℕ}
    {P : Polynomial (Polynomial A)} (hP : ∀ j ≥ D, P.coeff j = 0) :
    ∀ j i, i < M → ((P - truncBivar M D P).coeff j).coeff i = 0 := fun j i hi ↦ by
  by_cases hj : j < D
  · simp [hj, hi]
  · simp [hj, hP j (by omega)]

private theorem bivarMulMod_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F]
    {m M d Dbig : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hd : 1 ≤ d) (hdd : d + d ≤ Dbig + 1)
    {g W_g X Y : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hg_deg : ∀ j > d, g.coeff j = 0)
    (hg_in : BivarInSLP M (d + 1) L g)
    (hW_in : BivarInSLP M d L W_g)
    (hW_inv : truncBivar M d (W_g * Polynomial.reflect d g) = truncBivar M d 1)
    (hX_deg : ∀ j ≥ d, X.coeff j = 0) (hX_in : BivarInSLP M d L X)
    (hY_deg : ∀ j ≥ d, Y.coeff j = 0) (hY_in : BivarInSLP M d L Y) :
    ∃ (Rem : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        15 * ((polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)) ∧
      BivarInSLP M d L' Rem ∧ truncBivar M d Rem = Rem ∧
      BivarModEq M g Rem (X * Y) := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hxy_mem⟩ := bivarMul_inSLP (D := d) hL hX_in hY_in
  let xy := truncBivar M d X * truncBivar M d Y
  have hxy_deg : ∀ j ≥ d + d, xy.coeff j = 0 := fun j hj ↦
    coeff_mul_eq_zero_of_ge
      (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem M d _) hk)
      (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem M d _) hk) hj
  obtain ⟨Q, Rem, L₂, hL₂, hp₂, hl₂, _, hRem_mem, hQ_tr, hRem_tr, hdiv⟩ :=
    barrettDivRem_inSLP (D := d) (K := d) hL₁ hg_deg (hg_in.mono_list hp₁)
      (hW_in.mono_list hp₁) (hxy_mem.mono_deg le_rfl (by omega)) hW_inv
  have h1 : BivarModEq M g xy Rem :=
    bivarModEq_of_barrettDivRem hg_deg hQ_tr hRem_tr hxy_deg hdiv
  have h2 : BivarModEq M g (X * Y) xy := bivarModEq_of_t_eq fun j i hi ↦ by
    have hdiff : X * Y - xy =
        (X - truncBivar M d X) * Y + truncBivar M d X * (Y - truncBivar M d Y) := by
      dsimp only [xy]
      ring
    have hz : ((X * Y - xy).coeff j).coeff i = 0 := by
      rw [hdiff, Polynomial.coeff_add, Polynomial.coeff_add,
        coeff_mul_t_eq_zero_of_left (coeff_sub_truncBivar_eq_zero hX_deg) j i hi,
        coeff_mul_t_eq_zero_of_right (coeff_sub_truncBivar_eq_zero hY_deg) j i hi, add_zero]
    rwa [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hz
  have hb1 := hensel_mul_le F (M := M) (Dbig := Dbig) (a := d) (by omega)
  have hb2 := hensel_barrett_bd F (M := M) (Dbig := Dbig) hd hdd
  refine ⟨Rem, L₂, hL₂, hp₁.trans hp₂, by omega, hRem_mem, hRem_tr,
    bivarModEq_symm (bivarModEq_trans h2 h1)⟩

/-! ### Phase 1 of quadratic Hensel lifting: lifting the monic factor `g_r → g'` -/

/-- Phase 1 of quadratic single-factor Hensel lifting: doubles `t`-adic precision `r → 2r` for the
monic factor approximation `g_r`. -/
theorem henselLiftStep_factor {F : Type*} [Field F] [Infinite F] {m d e r s : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hd : 1 ≤ d) (he_ne : (e : F) ≠ 0) (hr : 1 ≤ r)
    (α β : Fin m → F)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : ComputedWithin f s)
    {G H g_r u_r : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hfe : bivarHomLift α β f = G ^ e * H)
    (hG_deg : ∀ j > d, G.coeff j = 0) (hG_mon : G.coeff d = 1)
    (hgr_deg : ∀ j > d, g_r.coeff j = 0) (hgr_mon : g_r.coeff d = 1)
    (hgr_in : BivarInSLP (2 * r) (d + 1) L g_r)
    (hgr_eq : truncBivar r (d + 1) g_r = truncBivar r (d + 1) G)
    (hur_deg : ∀ j ≥ d, u_r.coeff j = 0)
    (hur_in : BivarInSLP (2 * r) d L u_r)
    (hur_inv : BivarModEq r g_r (u_r * H) 1) :
    ∃ (g' : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length + henselStepCost F 100 s m d e r ∧
      (∀ j > d, g'.coeff j = 0) ∧ g'.coeff d = 1 ∧
      BivarInSLP (2 * r) (d + 1) L' g' ∧
      truncBivar (2 * r) (d + 1) g' = truncBivar (2 * r) (d + 1) G := by
  classical
  have he : 1 ≤ e := Nat.pos_of_ne_zero fun h ↦ he_ne (by simp [h])
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let M := 2 * r
  let Dbig := d * (e + 1)
  have hM : 1 ≤ M := by omega
  have hde : 1 ≤ d * e := Nat.mul_le_mul hd he
  have hDbig_eq : Dbig = d * e + d := mul_add_one d e
  have hd_le_de : d ≤ d * e := Nat.le_mul_of_pos_right d he
  have hde_em1 : d * (e - 1) + d = d * e := by
    cases e with | zero => omega | succ k => simp [Nat.mul_succ]
  let P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  have hgr_pow_em1 := hensel_monic_pow_props g_r (e - 1) hgr_deg hgr_mon
  have hgr_pow_e := hensel_monic_pow_props g_r e hgr_deg hgr_mon
  -- Step 1–3: Compute `g_r^(e - 1)`, `g_r^e`, reciprocal `W_e`, and evaluate `f` mod `(t^M, g_r^e)`
  obtain ⟨L₁, hL₁, hp₁, hl₁, hgr_em1_mem⟩ :=
    hensel_bivarPow_inSLP (e := e) hd hL g_r hgr_deg hgr_in (e - 1) (Nat.sub_le e 1)
  obtain ⟨L₂, hL₂, hp₂, hl₂, hgr_e_mem⟩ :=
    hensel_bivarPow_inSLP (e := e) hd hL₁ g_r hgr_deg (hgr_in.mono_list hp₁) e le_rfl
  obtain ⟨W_e, L₃, hL₃, hp₃, hl₃, hWe_mem, _, hWe_inv⟩ :=
    newtonInv_inSLP (K := d * e) hL₂ (bivarInSLP_reflect (by omega) hgr_e_mem)
      (reflect_coeff_zero_of_monic hgr_pow_e.2.1)
  obtain ⟨Rem, L₄, hL₄, hp₄, hl₄, hRem_mem, hRem_tr, hRem_mod⟩ :=
    evalCircuitMod_inSLP (D := d * e) hL₃ hde hM α β hgr_pow_e.1
      (hgr_e_mem.mono_list hp₃) hWe_mem hWe_inv hf
  -- Step 4–5: Divide `Rem` by `g_r^(e - 1)` and scale `Q₁` by `(e : F)⁻¹`
  obtain ⟨L₄', hL₄', hp₄', hl₄', h0₄⟩ := hL₄.extend_const (0 : F)
  have hrev_em1_mem : BivarInSLP M d L₄' (Polynomial.reflect (d * (e - 1)) (g_r ^ (e - 1))) :=
      fun j _ i hi ↦ by
    rw [Polynomial.coeff_reflect]
    by_cases hj : j ≤ d * (e - 1)
    · rw [Polynomial.revAt_le hj]
      exact (hgr_em1_mem.mono_list (hp₂.trans (hp₃.trans (hp₄.trans hp₄'))))
        (d * (e - 1) - j) (by omega) i hi
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), hgr_pow_em1.1 j (by omega),
        Polynomial.coeff_zero]
      simpa using h0₄
  obtain ⟨W_em1, L₅, hL₅, hp₅', hl₅, hWem1_mem, _, hWem1_inv⟩ :=
    newtonInv_inSLP (K := d) hL₄' hrev_em1_mem (reflect_coeff_zero_of_monic hgr_pow_em1.2.1)
  have hp₅ : L₄ <+: L₅ := hp₄'.trans hp₅'
  have hRem_deg : ∀ j ≥ d * (e - 1) + d, Rem.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_truncBivar_eq hRem_tr (by omega)
  have hRem_mem' : BivarInSLP M (d * (e - 1) + d) L₅ Rem := hde_em1.symm ▸ hRem_mem.mono_list hp₅
  obtain ⟨Q₁, Rem₁, L₆, hL₆, hp₆, hl₆, hQ₁_mem, _, hQ₁_tr, hRem₁_tr, hQ₁_div⟩ :=
    barrettDivRem_inSLP (D := d * (e - 1)) (K := d) hL₅ hgr_pow_em1.1
      (hgr_em1_mem.mono_list (hp₂.trans (hp₃.trans (hp₄.trans hp₅)))) hWem1_mem hRem_mem' hWem1_inv
  obtain ⟨L₇, hL₇, hp₇, hl₇, hq₁_mem⟩ := bivarScale_inSLP (D := d) hL₆ ((e : F)⁻¹) hQ₁_mem
  let q₁ : Polynomial RT := Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) * Q₁
  have hq₁_deg : ∀ j ≥ d, q₁.coeff j = 0 := fun j hj ↦ by
    simp [q₁, Polynomial.coeff_C_mul, coeff_eq_zero_of_truncBivar_eq hQ₁_tr hj]
  -- Step 6–7: Compute `W_g`, `δ ≡ q₁ * u_r (mod (t^M, g_r))`, and monic `g'`
  have hp17 : L <+: L₇ := hp₁.trans (hp₂.trans (hp₃.trans (hp₄.trans (hp₅.trans (hp₆.trans hp₇)))))
  obtain ⟨W_g, L₈, hL₈, hp₈, hl₈, hWg_mem, _, hWg_inv⟩ :=
    newtonInv_inSLP (K := d) hL₇ (bivarInSLP_reflect (by omega) (hgr_in.mono_list hp17))
      (reflect_coeff_zero_of_monic hgr_mon)
  obtain ⟨δ, L₉, hL₉, hp₉, hl₉, hδ_mem, hδ_tr, hδ_cong_q1u⟩ :=
    bivarMulMod_inSLP (Dbig := Dbig) hL₈ hd (by omega) hgr_deg
      (hgr_in.mono_list (hp17.trans hp₈)) hWg_mem hWg_inv hq₁_deg (hq₁_mem.mono_list hp₈)
      hur_deg (hur_in.mono_list (hp17.trans hp₈))
  obtain ⟨L₁₀, hL₁₀, hp₁₀, hl₁₀, hadd_mem⟩ :=
    bivarAdd_inSLP (D := d) hL₉
      ((hgr_in.mono_deg le_rfl (by omega)).mono_list (hp17.trans (hp₈.trans hp₉))) hδ_mem
  obtain ⟨L₁₁, hL₁₁, hp₁₁, hl₁₁, h0_L11⟩ := hL₁₀.extend_const (0 : F)
  obtain ⟨L₁₂, hL₁₂, hp₁₂, hl₁₂, h1_L12⟩ := hL₁₁.extend_const (1 : F)
  let g' : Polynomial RT := truncBivar M d (g_r + δ) + Polynomial.monomial d 1
  have hg'_deg : ∀ j > d, g'.coeff j = 0 := fun j hj ↦ by
    dsimp only [g', RT, R]
    simp [show ¬ j < d by omega, show d ≠ j by omega]
  have hg'_mon : g'.coeff d = 1 := by
    dsimp only [g', RT, R]
    simp
  have hg'_in : BivarInSLP M (d + 1) L₁₂ g' := fun j hj i hi ↦ by
    by_cases hjd : j < d
    · have hEq : (g'.coeff j).coeff i = ((g_r + δ).coeff j).coeff i := by
        dsimp only [g', RT, R]
        simp [hjd, hi, show d ≠ j by omega]
      exact hEq ▸ hp₁₂.subset (hp₁₁.subset (hadd_mem j hjd i hi))
    · have hjeq : j = d := by omega
      subst hjeq
      rw [hg'_mon, Polynomial.coeff_one]
      split_ifs
      · simpa using h1_L12
      · simpa using hp₁₂.subset h0_L11
  -- Algebraic proof that `truncBivar M (d + 1) g' = truncBivar M (d + 1) G`
  have hg'_eq_G : truncBivar M (d + 1) g' = truncBivar M (d + 1) G := by
    let δ_true : Polynomial RT := G - g_r
    have hδt_deg : ∀ j ≥ d, δ_true.coeff j = 0 := fun j hj ↦ by
      by_cases hjeq : j = d
      · subst hjeq
        simp [δ_true, hG_mon, hgr_mon]
      · simp [δ_true, hG_deg j (by omega), hgr_deg j (by omega)]
    have hδt_r : ∀ j i, i < r → (δ_true.coeff j).coeff i = 0 :=
      coeff_sub_eq_zero_of_truncBivar_eq (fun j hj ↦ hG_deg j (by omega))
        (fun j hj ↦ hgr_deg j (by omega)) hgr_eq.symm
    let remH : Polynomial RT := (δ_true * H) %ₘ g_r
    let qH : Polynomial RT := (δ_true * H) /ₘ g_r
    have hdivH : δ_true * H = g_r * qH + remH :=
      (Polynomial.modByMonic_add_div (δ_true * H) g_r).symm.trans (add_comm _ _)
    have hremH_deg : ∀ j ≥ d, remH.coeff j = 0 := coeff_modByMonic_eq_zero_of_ge hgr_deg hgr_mon
    have hRem_cong : BivarModEq M (g_r ^ e) Rem ((e : Polynomial RT) * remH * g_r ^ (e - 1)) := by
      refine bivarModEq_trans (bivarModEq_symm hRem_mod) ?_
      rw [hfe]
      refine ⟨H + (e : Polynomial RT) * qH, fun j i hi ↦ ?_⟩
      have hpow_split : g_r ^ e = g_r ^ (e - 1) * g_r := by
        cases e with | zero => omega | succ k => simp [pow_succ]
      have hid : G ^ e * H - (e : Polynomial RT) * remH * g_r ^ (e - 1) -
          (H + (e : Polynomial RT) * qH) * g_r ^ e =
          (G ^ e - (g_r ^ e + (e : Polynomial RT) * g_r ^ (e - 1) * δ_true)) * H := by
        have hsub : (e : Polynomial RT) * g_r ^ (e - 1) * (δ_true * H) =
            (e : Polynomial RT) * remH * g_r ^ (e - 1) + (e : Polynomial RT) * qH * g_r ^ e := by
          rw [hdivH, hpow_split]
          ring
        linear_combination hsub
      rw [hid]
      exact coeff_mul_t_eq_zero_of_left (by
        rw [show G = g_r + δ_true from (add_sub_cancel g_r G).symm]
        exact pow_add_mod_two_mul g_r δ_true hδt_r e he) j i hi
    have hRem_eq_erem : ∀ j i, i < M →
        ((Rem - (e : Polynomial RT) * remH * g_r ^ (e - 1)).coeff j).coeff i = 0 := by
      refine bivarModEq_zero_of_deg_lt (D := d * e) hgr_pow_e.1 (monic_coeff_mod hgr_pow_e.2.1)
        (fun j hj i _ ↦ ?_) (bivarModEq_sub_zero_of_bivarModEq hRem_cong)
      have hE0 : ((e : Polynomial RT) * remH * g_r ^ (e - 1)).coeff j = 0 :=
        coeff_mul_eq_zero_of_ge_gt (D₁ := d) (D₂ := d * (e - 1))
          (fun k hk ↦ by
            rw [show (e : Polynomial RT) = Polynomial.C (e : RT) by simp, Polynomial.coeff_C_mul,
              hremH_deg k hk, mul_zero])
          hgr_pow_em1.1 (by omega)
      simp [coeff_eq_zero_of_truncBivar_eq hRem_tr hj, hE0]
    have hQ₁_eq := barrett_quot_eq_of_div_monic hgr_pow_em1.1 hgr_pow_em1.2.1 hRem_deg hQ₁_tr
      hRem₁_tr hQ₁_div hRem_eq_erem
    have hq₁_eq : ∀ j i, i < M → ((q₁ - remH).coeff j).coeff i = 0 := fun j i hi ↦ by
      have hinv : Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) *
          (e : Polynomial RT) = 1 := by
        rw [show (e : Polynomial RT) = Polynomial.C (Polynomial.C (MvPolynomial.C (e : F))) by
          simp, ← Polynomial.C_mul, ← Polynomial.C_mul, ← map_mul, inv_mul_cancel₀ he_ne,
          map_one, Polynomial.C_1, Polynomial.C_1]
      have hscale : q₁ - remH =
          Polynomial.C (Polynomial.C (MvPolynomial.C (e : F)⁻¹)) *
            (Q₁ - (e : Polynomial RT) * remH) := by
        dsimp only [q₁]
        conv_lhs => rw [← one_mul remH, ← hinv]
        ring
      exact hscale ▸ coeff_mul_t_eq_zero_of_right hQ₁_eq j i hi
    have hδ_cong_δt : BivarModEq M g_r (δ - δ_true) 0 := by
      have h2' : BivarModEq M g_r (q₁ * u_r) (remH * u_r) :=
        bivarModEq_mul (bivarModEq_of_t_eq fun j i hi ↦ by
          have hz := hq₁_eq j i hi
          rwa [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hz)
          (bivarModEq_refl M g_r u_r)
      have h3' : BivarModEq M g_r (remH * u_r) (δ_true * (u_r * H)) :=
        ⟨-qH * u_r, fun j i _ ↦ by
          simp [show remH * u_r - δ_true * (u_r * H) - (-qH * u_r) * g_r =
            (g_r * qH + remH - δ_true * H) * u_r by ring, ← hdivH]⟩
      have h4' : BivarModEq M g_r (δ_true * (u_r * H)) δ_true := by
        obtain ⟨W, hW⟩ := hur_inv
        exact ⟨δ_true * W, fun j i hi ↦ by
          rw [show δ_true * (u_r * H) - δ_true - δ_true * W * g_r =
            δ_true * (u_r * H - 1 - W * g_r) by ring]
          exact coeff_mul_t_eq_zero_add hδt_r hW j i (by omega)⟩
      exact bivarModEq_sub_zero_of_bivarModEq
        (bivarModEq_trans hδ_cong_q1u (bivarModEq_trans h2' (bivarModEq_trans h3' h4')))
    have hδ_eq_δt : ∀ j i, i < M → (δ.coeff j).coeff i = (δ_true.coeff j).coeff i := by
      have hz := bivarModEq_zero_of_deg_lt (D := d) hgr_deg (monic_coeff_mod hgr_mon)
        (fun j hj i _ ↦ by simp [coeff_eq_zero_of_truncBivar_eq hδ_tr hj, hδt_deg j hj]) hδ_cong_δt
      intro j i hi
      have h0 := hz j i hi
      rwa [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at h0
    refine truncBivar_eq_of_coeff_eq fun j hj i hi ↦ ?_
    by_cases hjd : j < d
    · have h1' := hδ_eq_δt j i hi
      dsimp only [g', RT, R]
      simp only [Polynomial.coeff_add, coeff_truncBivar, hjd, ↓reduceIte, coeff_truncPoly, hi,
        Polynomial.coeff_monomial, Finsupp.single_apply, show d ≠ j by omega, add_zero, h1',
        δ_true, Polynomial.coeff_sub]
      rw [Polynomial.coeff_sub]
      ring
    · have hjeq : j = d := by omega
      subst hjeq
      simp [hg'_mon, hG_mon]
  have hlen : L₁₂.length ≤ L.length + henselStepCost F 100 s m d e r := by
    have hb3 := hensel_newton_bd F (M := M) (Dbig := Dbig) (K := d * e) (by omega)
    have hb4 := hensel_eval_bd F (M := M) (Dbig := Dbig) (s := s) (m := m) (D := d * e) (by omega)
    have hb5 := hensel_newton_bd F (M := M) (Dbig := Dbig) (K := d) (by omega)
    have hb6 := hensel_barrett_bd F (M := M) (Dbig := Dbig) (D := d * (e - 1)) hd (by omega)
    have hb10 := hensel_prod_le F (M := M) (Dbig := Dbig) (a := d) (by omega)
    have hcost := henselStepCost_ge_linear F (s := s) (m := m) (d := d) (e := e) (r := r)
      (a := 26) (b := 45) (c := 12) (k := 42) (by decide) (by decide) (by decide) (by decide)
    dsimp only [P, M, Dbig] at *
    linarith only [hl₁, hl₂, hl₃, hl₄, hl₄', hl₅, hl₆, hl₇, hl₈, hl₉, hl₁₀, hl₁₁, hl₁₂,
      hb3, hb4, hb5, hb6, hb10, hP1, hcost]
  exact ⟨g', L₁₂, hL₁₂, hp17.trans (hp₈.trans (hp₉.trans (hp₁₀.trans (hp₁₁.trans hp₁₂)))),
    hlen, hg'_deg, hg'_mon, hg'_in, hg'_eq_G⟩

/-! ### Phase 2 of quadratic Hensel lifting: lifting the Bézout inverse `u_r → u'` -/

/-- Phase 2 of quadratic single-factor Hensel lifting: doubles `t`-adic precision `r → 2r` for the
Bézout inverse `u_r` modulo `g'`. -/
theorem henselLiftStep_bezout {F : Type*} [CommRing F] [IsDomain F] [Infinite F]
    {m d e r s : ℕ}
    {L₁₃ : List (MvPolynomial (Fin m) F)} (hL₁₃ : IsArithSLPFrom m id L₁₃)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hr : 1 ≤ r)
    (α β : Fin m → F)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : ComputedWithin f s)
    {G H g_r g' u_r : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hfe : bivarHomLift α β f = G ^ e * H)
    (hG_deg : ∀ j > d, G.coeff j = 0)
    (hgr_deg : ∀ j > d, g_r.coeff j = 0)
    (hgr_eq : truncBivar r (d + 1) g_r = truncBivar r (d + 1) G)
    (hg'_deg : ∀ j > d, g'.coeff j = 0) (hg'_mon : g'.coeff d = 1)
    (hg'_in : BivarInSLP (2 * r) (d + 1) L₁₃ g')
    (hg'_eq_G : truncBivar (2 * r) (d + 1) g' = truncBivar (2 * r) (d + 1) G)
    (hur_deg : ∀ j ≥ d, u_r.coeff j = 0)
    (hur_in : BivarInSLP (2 * r) d L₁₃ u_r)
    (hur_inv : BivarModEq r g_r (u_r * H) 1) :
    ∃ (u' : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L₁₃ <+: L' ∧
      L'.length ≤ L₁₃.length + henselStepCost F 100 s m d e r ∧
      (∀ j ≥ d, u'.coeff j = 0) ∧
      BivarInSLP (2 * r) d L' u' ∧
      BivarModEq (2 * r) g' (u' * H) 1 := by
  classical
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let M := 2 * r
  let Dbig := d * (e + 1)
  have hM : 1 ≤ M := by omega
  have hDbig_eq : Dbig = d * e + d := by dsimp only [Dbig]; ring
  have hd_le_de : d ≤ d * e := Nat.le_mul_of_pos_right d he
  have hDbig : 1 ≤ Dbig := by omega
  let P := (polyMulComplexity F M + 1) * (polyMulComplexity F (Dbig + 1) + 1)
  have hP1 : 1 ≤ P := by dsimp only [P]; nlinarith
  -- Step 8: Compute `g'^e`, `g'^(e+1)`, evaluate `f` mod `(t^M, g'^(e+1))`, and divide by `g'^e`
  have hg'_pow_e := hensel_monic_pow_props g' e hg'_deg hg'_mon
  have hg'_pow_ep1 := hensel_monic_pow_props g' (e + 1) hg'_deg hg'_mon
  obtain ⟨L₁₄, hL₁₄, hp₁₄, hl₁₄, hg'_e_mem⟩ :=
    hensel_bivarPow_inSLP hd hL₁₃ g' hg'_deg hg'_in e le_rfl
  obtain ⟨L₁₅, hL₁₅, hp₁₅, hl₁₅, h0_L15⟩ := hL₁₄.extend_const (0 : F)
  have hg'_padded : BivarInSLP M (d * e + 1) L₁₅ g' := fun j _ i hi ↦ by
    by_cases hjd : j < d + 1
    · exact hp₁₅.subset (hp₁₄.subset (hg'_in j hjd i hi))
    · rw [hg'_deg j (by omega), Polynomial.coeff_zero]; simpa using h0_L15
  obtain ⟨L₁₆, hL₁₆, hp₁₆, hl₁₆, hg'_ep1_raw⟩ :=
    bivarMul_inSLP (D := d * e + 1) hL₁₅ (hg'_e_mem.mono_list hp₁₅) hg'_padded
  have hg'_ep1_mem : BivarInSLP M (Dbig + 1) L₁₆ (g' ^ (e + 1)) := by
    refine (hg'_ep1_raw.mono_deg le_rfl (by omega)).of_truncBivar_eq
      (truncBivar_eq_of_coeff_eq fun j _ i hi ↦ ?_)
    rw [pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    by_cases h1' : pq.1 < d * e + 1
    · by_cases h2' : pq.2 < d * e + 1
      · simp only [coeff_truncBivar, h1', h2', ↓reduceIte, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        have hs := Finset.mem_antidiagonal.mp huv
        simp [show uv.1 < 2 * r by omega, show uv.2 < 2 * r by omega]
      · simp [h2', hg'_deg pq.2 (by omega)]
    · simp [h1', hg'_pow_e.1 pq.1 (by omega)]
  obtain ⟨W_ep1, L₁₇, hL₁₇, hp₁₇, hl₁₇, hWep1_mem, _, hWep1_inv⟩ :=
    newtonInv_inSLP (K := Dbig) hL₁₆ (bivarInSLP_reflect (by omega) hg'_ep1_mem)
      (reflect_coeff_zero_of_monic hg'_pow_ep1.2.1)
  obtain ⟨Rem₂, L₁₈, hL₁₈, hp₁₈, hl₁₈, hRem₂_mem, hRem₂_tr, hRem₂_mod⟩ :=
    evalCircuitMod_inSLP (D := Dbig) hL₁₇ hDbig hM α β hg'_pow_ep1.1
      (hg'_ep1_mem.mono_list hp₁₇) hWep1_mem hWep1_inv hf
  have hp15_18 : L₁₄ <+: L₁₈ := hp₁₅.trans (hp₁₆.trans (hp₁₇.trans hp₁₈))
  obtain ⟨W_e', L₁₉, hL₁₉, hp₁₉, hl₁₉, hWe'_mem, _, hWe'_inv⟩ :=
    newtonInv_inSLP (K := d) hL₁₈ (bivarInSLP_reflect (by omega) (hg'_e_mem.mono_list hp15_18))
      (reflect_coeff_zero_of_monic hg'_pow_e.2.1)
  have hRem₂_deg : ∀ j ≥ d * e + d, Rem₂.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_truncBivar_eq hRem₂_tr (by omega)
  have hRem₂_mem' : BivarInSLP M (d * e + d) L₁₉ Rem₂ := hDbig_eq ▸ hRem₂_mem.mono_list hp₁₉
  obtain ⟨h', Rem₃, L₂₀, hL₂₀, hp₂₀, hl₂₀, hh'_mem, _, hh'_tr, hRem₃_tr, hh'_div⟩ :=
    barrettDivRem_inSLP (D := d * e) (K := d) hL₁₉ hg'_pow_e.1
      (hg'_e_mem.mono_list (hp15_18.trans hp₁₉)) hWe'_mem hRem₂_mem' hWe'_inv
  have hh'_deg : ∀ j ≥ d, h'.coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_truncBivar_eq hh'_tr hj
  -- Step 9: Newton-lift `u' := (u_r * (2 - (u_r * h' mod g'))) mod g'`
  have hp14_20 : L₁₃ <+: L₂₀ := hp₁₄.trans (hp15_18.trans (hp₁₉.trans hp₂₀))
  obtain ⟨W_g', L₂₁, hL₂₁, hp₂₁, hl₂₁, hWg'_mem, _, hWg'_inv⟩ :=
    newtonInv_inSLP (K := d) hL₂₀ (bivarInSLP_reflect (by omega) (hg'_in.mono_list hp14_20))
      (reflect_coeff_zero_of_monic hg'_mon)
  have hur_L21 : BivarInSLP M d L₂₁ u_r := hur_in.mono_list (hp14_20.trans hp₂₁)
  have hg'_L21 : BivarInSLP M (d + 1) L₂₁ g' := hg'_in.mono_list (hp14_20.trans hp₂₁)
  obtain ⟨p₁, L₂₂, hL₂₂, hp₂₂, hl₂₂, hp₁_mem, hp₁_tr, hp₁_cong⟩ :=
    bivarMulMod_inSLP (Dbig := Dbig) hL₂₁ hd (by omega) hg'_deg hg'_L21 hWg'_mem hWg'_inv
      hur_deg hur_L21 hh'_deg (hh'_mem.mono_list hp₂₁)
  obtain ⟨L₂₃, hL₂₃, hp₂₃, hl₂₃, h2_mem⟩ :=
    bivarConst_inSLP (M := M) (D := d) hL₂₂ (Polynomial.C (Polynomial.C (2 : F)))
  have h2_mem' : BivarInSLP M d L₂₃ (2 : Polynomial RT) := by
    simpa [Polynomial.map_C, map_ofNat] using h2_mem
  obtain ⟨L₂₄, hL₂₄, hp₂₄, hl₂₄, h2sub_mem⟩ :=
    bivarSub_inSLP (D := d) hL₂₃ h2_mem' (hp₁_mem.mono_list hp₂₃)
  have htwoSub_deg : ∀ j ≥ d, ((2 : Polynomial RT) - p₁).coeff j = 0 := fun j hj ↦ by
    have h20 : (2 : Polynomial RT).coeff j = 0 := by
      rw [← Polynomial.C_ofNat, Polynomial.coeff_C]
      simp [show j ≠ 0 by omega]
    rw [Polynomial.coeff_sub, h20, coeff_eq_zero_of_truncBivar_eq hp₁_tr hj, sub_zero]
  have hp22_24 : L₂₁ <+: L₂₄ := hp₂₂.trans (hp₂₃.trans hp₂₄)
  obtain ⟨u', L₂₅, hL₂₅, hp₂₅, hl₂₅, hu'_mem, hu'_tr, hu'_cong⟩ :=
    bivarMulMod_inSLP (Dbig := Dbig) hL₂₄ hd (by omega) hg'_deg (hg'_L21.mono_list hp22_24)
      (hWg'_mem.mono_list hp22_24) hWg'_inv hur_deg (hur_L21.mono_list hp22_24)
      htwoSub_deg h2sub_mem
  -- Algebraic proof that `BivarModEq M g' (u' * H) 1`
  have hu'_inv : BivarModEq M g' (u' * H) 1 := by
    have hh'_cong : BivarModEq M g' h' H := by
      let remH' : Polynomial RT := H %ₘ g'
      let qH' : Polynomial RT := H /ₘ g'
      have hdivH' : H = g' * qH' + remH' := by
        rw [add_comm]; exact (Polynomial.modByMonic_add_div H g').symm
      have hremH'_deg : ∀ j ≥ d, remH'.coeff j = 0 := coeff_modByMonic_eq_zero_of_ge hg'_deg hg'_mon
      have hGg'_t : ∀ j i, i < M → ((G - g').coeff j).coeff i = 0 :=
        coeff_sub_eq_zero_of_truncBivar_eq (fun j hj ↦ hG_deg j (by omega))
          (fun j hj ↦ hg'_deg j (by omega)) hg'_eq_G.symm
      have hGpow_t : ∀ k : ℕ, ∀ j i, i < M → ((G ^ k - g' ^ k).coeff j).coeff i = 0 := by
        intro k
        induction k with
        | zero => intro _ _ _; simp
        | succ k ih =>
          intro j i hi
          rw [show G ^ (k + 1) - g' ^ (k + 1) = (G ^ k - g' ^ k) * G + g' ^ k * (G - g') by
            rw [pow_succ, pow_succ]; ring, Polynomial.coeff_add, Polynomial.coeff_add,
            coeff_mul_t_eq_zero_of_left ih j i hi,
            coeff_mul_t_eq_zero_of_right hGg'_t j i hi, add_zero]
      have hRem₂_eq : ∀ j i, i < M → ((Rem₂ - remH' * g' ^ e).coeff j).coeff i = 0 := by
        refine bivarModEq_zero_of_deg_lt (D := Dbig) hg'_pow_ep1.1
          (monic_coeff_mod hg'_pow_ep1.2.1) (fun j hj i _ ↦ ?_)
          (bivarModEq_sub_zero_of_bivarModEq (bivarModEq_trans (bivarModEq_symm hRem₂_mod) ?_))
        · have hE0 : (remH' * g' ^ e).coeff j = 0 :=
            coeff_mul_eq_zero_of_ge_gt (D₁ := d) (D₂ := d * e) hremH'_deg hg'_pow_e.1 (by omega)
          simp [coeff_eq_zero_of_truncBivar_eq hRem₂_tr hj, hE0]
        · rw [hfe]
          exact ⟨qH', fun j i hi ↦ by
            rw [show G ^ e * H - remH' * g' ^ e - qH' * g' ^ (e + 1) =
              (G ^ e - g' ^ e) * H + g' ^ e * (H - g' * qH' - remH') by rw [pow_succ]; ring,
              hdivH', show g' * qH' + remH' - g' * qH' - remH' = 0 by ring, mul_zero, add_zero]
            exact coeff_mul_t_eq_zero_of_left (hGpow_t e) j i hi⟩
      have hh'_eq := barrett_quot_eq_of_div_monic hg'_pow_e.1 hg'_pow_e.2.1 hRem₂_deg hh'_tr
        hRem₃_tr hh'_div hRem₂_eq
      exact ⟨-qH', fun j i hi ↦ by
        rw [show h' - H - (-qH') * g' = h' - remH' by rw [hdivH']; ring]; exact hh'_eq j i hi⟩
    have htwoSub_cong : BivarModEq M g' (2 - p₁) (2 - u_r * H) := by
      obtain ⟨W, hW⟩ :=
        bivarModEq_trans hp₁_cong (bivarModEq_mul (bivarModEq_refl M g' u_r) hh'_cong)
      exact ⟨-W, fun j i hi ↦ by
        rw [show 2 - p₁ - (2 - u_r * H) - (-W) * g' = -(p₁ - u_r * H - W * g') by ring,
          Polynomial.coeff_neg, Polynomial.coeff_neg, hW j i hi, neg_zero]⟩
    have hu'H_cong : BivarModEq M g' (u' * H) (u_r * (2 - u_r * H) * H) :=
      bivarModEq_mul (bivarModEq_trans hu'_cong
        (bivarModEq_mul (bivarModEq_refl M g' u_r) htwoSub_cong)) (bivarModEq_refl M g' H)
    have hquad : BivarModEq M g' (u_r * (2 - u_r * H) * H) 1 := by
      obtain ⟨W, hW⟩ := hur_inv
      have hgr_g'_r : ∀ j i, i < r → ((g_r - g').coeff j).coeff i = 0 :=
        coeff_sub_eq_zero_of_truncBivar_eq (D := d + 1) (fun j hj ↦ hgr_deg j (by omega))
          (fun j hj ↦ hg'_deg j (by omega)) (by
            rw [hgr_eq]
            exact truncBivar_eq_of_coeff_eq fun j hj i hi ↦ by
              have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hg'_eq_G
              simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly,
                show i < 2 * r by omega] at hEq
              exact hEq.symm)
      have hE_r : ∀ j i, i < r → ((u_r * H - 1 - W * g').coeff j).coeff i = 0 := fun j i hi ↦ by
        rw [show u_r * H - 1 - W * g' = (u_r * H - 1 - W * g_r) + W * (g_r - g') by ring,
          Polynomial.coeff_add, Polynomial.coeff_add, hW j i hi,
          coeff_mul_t_eq_zero_of_right hgr_g'_r j i hi, add_zero]
      exact ⟨-W * (2 * (u_r * H - 1) - W * g'), fun j i hi ↦ by
        rw [show u_r * (2 - u_r * H) * H - 1 - (-W * (2 * (u_r * H - 1) - W * g')) * g' =
          -((u_r * H - 1 - W * g') * (u_r * H - 1 - W * g')) by ring,
          Polynomial.coeff_neg, Polynomial.coeff_neg,
          coeff_mul_t_eq_zero_add hE_r hE_r j i (by omega), neg_zero]⟩
    exact bivarModEq_trans hu'H_cong hquad
  have hlen : L₂₅.length ≤ L₁₃.length + henselStepCost F 100 s m d e r := by
    have hb16 := hensel_mul_le F (M := M) (Dbig := Dbig) (a := d * e + 1) (by omega)
    have hb17 := hensel_newton_bd F (M := M) (Dbig := Dbig) (K := Dbig) le_rfl
    have hb18 := hensel_eval_bd F (M := M) (Dbig := Dbig) (s := s) (m := m) (D := Dbig) le_rfl
    have hb19 := hensel_newton_bd F (M := M) (Dbig := Dbig) (K := d) (by omega)
    have hb20 := hensel_barrett_bd F (M := M) (Dbig := Dbig) (D := d * e) hd (by omega)
    have hb23 := hensel_prod_le F (M := M) (Dbig := Dbig) (a := d) (by omega)
    have hcost := henselStepCost_ge_linear F (s := s) (m := m) (d := d) (e := e) (r := r)
      (a := 26) (b := 45) (c := 6) (k := 57) (by decide) (by decide) (by decide) (by decide)
    dsimp only [P, M, Dbig] at *
    linarith only [hl₁₄, hl₁₅, hl₁₆, hl₁₇, hl₁₈, hl₁₉, hl₂₀, hl₂₁, hl₂₂, hl₂₃, hl₂₄, hl₂₅,
      hb16, hb17, hb18, hb19, hb20, hb23, hP1, hcost]
  exact ⟨u', L₂₅, hL₂₅, hp14_20.trans (hp₂₁.trans (hp22_24.trans hp₂₅)), hlen,
    fun j hj ↦ coeff_eq_zero_of_truncBivar_eq hu'_tr hj, hu'_mem, hu'_inv⟩

/-! ### Single quadratic Hensel-lifting step `r → 2 * r` -/

/-- One quadratic single-factor Hensel-lifting step doubling precision from `r` to `2 * r`:
given monic `g_r` (`Y`-degree `d`, `truncBivar r (d+1) g_r = truncBivar r (d+1) G`) and
`u_r` (`Y`-degree `< d`, `u_r * H ≡ 1 (mod (t^r, g_r))`), computes monic `g_{2r}` agreeing with `G`
modulo `t^{2r}` and `u_{2r}` with `u_{2r} * H ≡ 1 (mod (t^{2r}, g_{2r}))`. -/
theorem henselLiftStep_inSLP {F : Type*} [Field F] [Infinite F] {m d e r s : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hd : 1 ≤ d) (he_ne : (e : F) ≠ 0) (hr : 1 ≤ r)
    (α β : Fin m → F)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : ComputedWithin f s)
    {G H g_r u_r : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hfe : bivarHomLift α β f = G ^ e * H)
    (hG_deg : ∀ j > d, G.coeff j = 0) (hG_mon : G.coeff d = 1)
    (hgr_deg : ∀ j > d, g_r.coeff j = 0) (hgr_mon : g_r.coeff d = 1)
    (hgr_in : BivarInSLP (2 * r) (d + 1) L g_r)
    (hgr_eq : truncBivar r (d + 1) g_r = truncBivar r (d + 1) G)
    (hur_deg : ∀ j ≥ d, u_r.coeff j = 0)
    (hur_in : BivarInSLP (2 * r) d L u_r)
    (hur_inv : BivarModEq r g_r (u_r * H) 1) :
    ∃ (g' u' : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length + henselStepCost F 200 s m d e r ∧
      (∀ j > d, g'.coeff j = 0) ∧ g'.coeff d = 1 ∧
      BivarInSLP (2 * r) (d + 1) L' g' ∧
      truncBivar (2 * r) (d + 1) g' = truncBivar (2 * r) (d + 1) G ∧
      (∀ j ≥ d, u'.coeff j = 0) ∧
      BivarInSLP (2 * r) d L' u' ∧
      BivarModEq (2 * r) g' (u' * H) 1 := by
  have he : 1 ≤ e := Nat.pos_of_ne_zero fun h ↦ he_ne (by simp [h])
  obtain ⟨g', L₁, hL₁, hp₁, hl₁, hg'_deg, hg'_mon, hg'_in, hg'_eq⟩ :=
    henselLiftStep_factor hL hd he_ne hr α β hf hfe hG_deg hG_mon hgr_deg hgr_mon hgr_in hgr_eq
      hur_deg hur_in hur_inv
  obtain ⟨u', L₂, hL₂, hp₂, hl₂, hu'_deg, hu'_in, hu'_inv⟩ :=
    henselLiftStep_bezout hL₁ hd he hr α β hf hfe hG_deg hgr_deg hgr_eq hg'_deg hg'_mon hg'_in
      hg'_eq hur_deg (hur_in.mono_list hp₁) hur_inv
  refine ⟨g', u', L₂, hL₂, hp₁.trans hp₂, ?_, hg'_deg, hg'_mon, hg'_in.mono_list hp₂, hg'_eq,
    hu'_deg, hu'_in, hu'_inv⟩
  have h200 : henselStepCost F 200 s m d e r =
      henselStepCost F 100 s m d e r + henselStepCost F 100 s m d e r := by
    rw [henselStepCost, henselStepCost]
    ring
  linarith only [hl₁, hl₂, h200]

/-! ### Iterated quadratic Hensel lifting `1 → 2^K` -/

/-- Iterated quadratic single-factor Hensel lifting from `t`-adic precision `1` to `2 ^ K`:
starting from `bivarHomLift α β f = G ^ e * H` and a `t = 0` Bézout relation
`u₀ * H₀ + v₀ * G₀ = 1`, builds an arithmetic SLP computing all bivariate coefficients of `G` up
to `Y`-degree `d` and `t`-degree `< 2 ^ K` in at most
`m + 1 + (d + 1) + d + K * (2 * henselStepCost F 200 s m d e d)` gates. -/
theorem henselLiftIter_inSLP {F : Type*} [Field F] [Infinite F] {m d e s K : ℕ}
    (hd : 1 ≤ d) (he_ne : (e : F) ≠ 0) (hK : 2 ^ K ≤ 2 * d)
    (α β : Fin m → F) {f : MvPolynomial (Fin (m + 1)) F} (hf : ComputedWithin f s)
    {G H : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    {u₀ v₀ : Polynomial F}
    (hfe : bivarHomLift α β f = G ^ e * H)
    (hG_gt : ∀ j > d, G.coeff j = 0) (hG_mon : G.coeff d = 1)
    (hG0_const : ∀ j, (G.coeff j).coeff 0 =
      MvPolynomial.C (MvPolynomial.eval 0 ((G.coeff j).coeff 0)))
    (hH0_const : ∀ j, (H.coeff j).coeff 0 =
      MvPolynomial.C (MvPolynomial.eval 0 ((H.coeff j).coeff 0)))
    (hu₀_deg : ∀ j ≥ d, u₀.coeff j = 0)
    (huv₀ : u₀ * H.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) +
      v₀ * G.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) = 1) :
    ∃ (gK : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (LK : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id LK ∧ (0 : MvPolynomial (Fin m) F) ∈ LK ∧
      LK.length ≤ m + 1 + (d + 1) + d + K * (2 * henselStepCost F 200 s m d e d) ∧
      BivarInSLP (2 ^ K) (d + 1) LK gK ∧
      truncBivar (2 ^ K) (d + 1) gK = truncBivar (2 ^ K) (d + 1) G := by
  classical
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let ev0 : RT →+* F := (MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)
  let liftC : F →+* RT := Polynomial.C.comp MvPolynomial.C
  let g₀ : Polynomial RT := (G.map ev0).map liftC
  let u₀Lift : Polynomial RT := u₀.map liftC
  obtain ⟨L_z, hL_z, _, hl_z, h0_z⟩ := (isArithSLPFrom_inputs m id (F := F)).extend_const (0 : F)
  have hLz_len : L_z.length = m + 1 := by simpa using hl_z
  have hinit_poly : ∀ (q : Polynomial F) (D : ℕ) (La : List R), IsArithSLPFrom m id La →
      L_z <+: La → ∃ Lb, IsArithSLPFrom m id Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + D ∧
        ∀ M, BivarInSLP M D Lb (q.map liftC) := by
    intro q D La hLa hpa
    have hrec : ∀ t ≤ D, ∃ Lb, IsArithSLPFrom m id Lb ∧ La <+: Lb ∧
        Lb.length ≤ La.length + t ∧ ∀ j < t, MvPolynomial.C (q.coeff j) ∈ Lb := by
      intro t
      induction t with
      | zero => exact fun _ ↦ ⟨La, hLa, List.prefix_refl La, le_rfl, fun _ h ↦ by omega⟩
      | succ t ih =>
        intro ht
        obtain ⟨Lc, hLc, hpc, hlc, hmc⟩ := ih (by omega)
        obtain ⟨Ld, hLd, hpd, hld, hmd⟩ := hLc.extend_const (q.coeff t)
        refine ⟨Ld, hLd, hpc.trans hpd, by omega, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hpd.subset (hmc j hlt)
        · exact hmd
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := hrec D le_rfl
    refine ⟨Lb, hLb, hpb, hlb, fun M j hj i _ ↦ ?_⟩
    rw [Polynomial.coeff_map]
    simp only [liftC, RingHom.comp_apply, Polynomial.coeff_C]
    split_ifs
    · exact hmb j hj
    · simpa using hpb.subset (hpa.subset h0_z)
  obtain ⟨L_i1, hL_i1, hp_i1, hl_i1, hg0_in⟩ :=
    hinit_poly (G.map ev0) (d + 1) L_z hL_z (List.prefix_refl L_z)
  obtain ⟨L_i2, hL_i2, hp_i2, hl_i2, hu0_in⟩ := hinit_poly u₀ d L_i1 hL_i1 hp_i1
  have h0_i2 : (0 : R) ∈ L_i2 := by simpa using hp_i2.subset (hp_i1.subset h0_z)
  have hstep_mono : ∀ r : ℕ, 2 * r ≤ 2 * d →
      henselStepCost F 200 s m d e r ≤ 2 * henselStepCost F 200 s m d e d := fun r hr ↦ by
    have hMr1 : polyMulComplexity F (2 * r) + 1 ≤ 2 * (polyMulComplexity F (2 * d) + 1) := by
      have := polyMulComplexity_le_add_one F hr
      omega
    rw [henselStepCost, henselStepCost]
    have h1 := Nat.mul_le_mul_right (polyMulComplexity F (d * (e + 1) + 1) + 1)
      (Nat.mul_le_mul_left (200 * (s + m + 3)) hMr1)
    have h2 := Nat.mul_le_mul_right (polyMulComplexity F (d * (e + 1) + 1) + 1)
      (Nat.mul_le_mul_left (200 * (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4)) hMr1)
    linarith
  have hpad : ∀ {D r : ℕ} {P : Polynomial RT} {La : List R},
      (0 : R) ∈ La → BivarInSLP r D La P → BivarInSLP (2 * r) D La (truncBivar r D P) :=
    fun h0 hP j hj i _ ↦ by
      rw [coeff_truncBivar]
      simp only [hj, ↓reduceIte, coeff_truncPoly]
      split_ifs with hi'
      · exact hP j hj i hi'
      · exact h0
  have hlifts : ∀ j ≤ K, ∃ (gj uj : Polynomial RT) (Lj : List R),
      IsArithSLPFrom m id Lj ∧ L_i2 <+: Lj ∧
      Lj.length ≤ L_i2.length + j * (2 * henselStepCost F 200 s m d e d) ∧
      (∀ k > d, gj.coeff k = 0) ∧ gj.coeff d = 1 ∧
      BivarInSLP (2 ^ j) (d + 1) Lj gj ∧
      truncBivar (2 ^ j) (d + 1) gj = truncBivar (2 ^ j) (d + 1) G ∧
      (∀ k ≥ d, uj.coeff k = 0) ∧ BivarInSLP (2 ^ j) d Lj uj ∧
      BivarModEq (2 ^ j) gj (uj * H) 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      have hg₀_eq : truncBivar 1 (d + 1) g₀ = truncBivar 1 (d + 1) G :=
        truncBivar_eq_of_coeff_eq fun k _ i hi ↦ by
          obtain rfl : i = 0 := by omega
          simp only [g₀, ev0, liftC, RT, R, Polynomial.coeff_map, RingHom.comp_apply,
            Polynomial.coeff_C_zero, Polynomial.coe_evalRingHom,
            ← Polynomial.coeff_zero_eq_eval_zero]
          exact (hG0_const k).symm
      refine ⟨g₀, u₀Lift, L_i2, hL_i2, List.prefix_refl L_i2, by simp,
        fun k hk ↦ by simp [g₀, hG_gt k hk], by simp [g₀, hG_mon],
        (hg0_in 1).mono_list hp_i2, hg₀_eq,
        fun k hk ↦ by simp [u₀Lift, hu₀_deg k hk], hu0_in 1, ?_⟩
      refine ⟨-v₀.map liftC, fun k i hi ↦ ?_⟩
      obtain rfl : i = 0 := by omega
      let H₀Lift : Polynomial RT := (H.map ev0).map liftC
      have hHH0 : ∀ j' i', i' < 1 → ((H - H₀Lift).coeff j').coeff i' = 0 := fun j' i' hi' ↦ by
        obtain rfl : i' = 0 := by omega
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero]
        simp only [H₀Lift, ev0, liftC, RT, R, Polynomial.coeff_map, RingHom.comp_apply,
          Polynomial.coeff_C_zero, Polynomial.coe_evalRingHom,
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact hH0_const j'
      have hbase_id : u₀Lift * H₀Lift - 1 - (-v₀.map liftC) * g₀ = 0 := by
        have hmap := congrArg (Polynomial.map liftC) huv₀
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hmap
        linear_combination hmap
      rw [show u₀Lift * H - 1 - (-v₀.map liftC) * g₀ =
          (u₀Lift * H₀Lift - 1 - (-v₀.map liftC) * g₀) + u₀Lift * (H - H₀Lift) by ring,
        hbase_id, zero_add]
      exact coeff_mul_t_eq_zero_of_right hHH0 k 0 (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨gj, uj, Lj, hLj, hpj, hlj, hgj_deg, hgj_mon, hgj_in, hgj_eq, huj_deg, huj_in,
        huj_inv⟩ := ih (by omega)
      have h2pow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
      let gjT : Polynomial RT := truncBivar (2 ^ j) (d + 1) gj
      let ujT : Polynomial RT := truncBivar (2 ^ j) d uj
      have hgjT_mon : gjT.coeff d = 1 := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
        change (gjT.coeff d).coeff i = (1 : RT).coeff i
        dsimp only [gjT, RT, R]
        rw [coeff_truncBivar]
        simp only [show d < d + 1 by omega, ↓reduceIte, coeff_truncPoly, hgj_mon,
          Polynomial.coeff_one]
        by_cases hi0 : i = 0
        · subst hi0
          simp [Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow (n := j))]
        · simp [hi0]
      have hujT_inv : BivarModEq (2 ^ j) gjT (ujT * H) 1 := by
        obtain ⟨W, hW⟩ := huj_inv
        refine ⟨W, fun k i hi ↦ ?_⟩
        rw [show ujT * H - 1 - W * gjT =
            (uj * H - 1 - W * gj) - (uj - ujT) * H + W * (gj - gjT) by ring,
          Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
          hW k i hi, coeff_mul_t_eq_zero_of_left (coeff_sub_truncBivar_eq_zero huj_deg) k i hi,
          coeff_mul_t_eq_zero_of_right
            (coeff_sub_truncBivar_eq_zero (fun k hk ↦ hgj_deg k (by omega))) k i hi]
        simp
      obtain ⟨g', u', L', hL', hp', hl', hg'_deg, hg'_mon, hg'_in, hg'_eq, hu'_deg, hu'_in,
        hu'_inv⟩ := henselLiftStep_inSLP hLj hd he_ne Nat.one_le_two_pow α β hf hfe
          hG_gt hG_mon
          (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem _ _ _) (by omega))
          hgjT_mon (hpad (hpj.subset h0_i2) hgj_in)
          (by rw [truncBivar_idem, hgj_eq])
          (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem _ _ _) hk)
          (hpad (hpj.subset h0_i2) huj_in) hujT_inv
      have hbd := hstep_mono (2 ^ j) (h2pow.symm ▸ (Nat.pow_le_pow_right (by decide) hj).trans hK)
      refine ⟨g', u', L', hL', hpj.trans hp', ?_, hg'_deg, hg'_mon,
        h2pow ▸ hg'_in, h2pow ▸ hg'_eq, hu'_deg, h2pow ▸ hu'_in, h2pow ▸ hu'_inv⟩
      calc L'.length ≤ Lj.length + henselStepCost F 200 s m d e (2 ^ j) := hl'
        _ ≤ (L_i2.length + j * (2 * henselStepCost F 200 s m d e d)) +
              2 * henselStepCost F 200 s m d e d := Nat.add_le_add hlj hbd
        _ = L_i2.length + (j + 1) * (2 * henselStepCost F 200 s m d e d) := by ring
  obtain ⟨gK, _, LK, hLK, hpK, hlK, _, _, hgK_in, hgK_eq, _, _, _⟩ := hlifts K le_rfl
  exact ⟨gK, LK, hLK, hpK.subset h0_i2, by omega, hgK_in, hgK_eq⟩

/-! ### Reconstructing an `(m + 1)`-variable circuit from a bivariate-series SLP -/

/-- Reconstructs the scaled `(m + 1)`-variable polynomial obtained by evaluating a bivariate-series
SLP `LK` at `t = 1` and `Y = X 0` via summation and Horner's rule, using at most
`LK.length + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2` gates. -/
theorem bivarEvalOne_inSLP {F : Type*} [CommSemiring F] {m d : ℕ}
    {LK : List (MvPolynomial (Fin m) F)} (hLK : IsArithSLPFrom m id LK)
    (h0_LK : (0 : MvPolynomial (Fin m) F) ∈ LK)
    (c : F) {G : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hG_in : BivarInSLP (d + 1) (d + 1) LK G) :
    ComputedWithin
      (MvPolynomial.C c * ∑ j ∈ Finset.range (d + 1),
        (∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)) *
          (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F) ^ j)
      (LK.length + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2) := by
  let L_emb : List (MvPolynomial (Fin (m + 1)) F) :=
    MvPolynomial.X 0 :: LK.map (MvPolynomial.rename Fin.succ)
  have hL_emb : IsArithSLPFrom (m + 1) id L_emb := by
    have hlenK := hLK.1
    refine ⟨?_, fun i ↦ ?_, fun k hk hge ↦ ?_⟩
    · simp only [L_emb, List.length_cons, List.length_map]
      omega
    · refine Fin.cases (fun _ ↦ by simp [L_emb]) (fun j _ ↦ ?_) i
      have hj : j.val < LK.length := lt_of_lt_of_le j.isLt hlenK
      simp only [L_emb, Fin.val_succ, List.getElem_cons_succ, List.getElem_map,
        hLK.2.1 j hj, MvPolynomial.rename_X]
      rfl
    · cases k with
      | zero => omega
      | succ k' =>
        have hk' : k' < LK.length := by
          simp only [L_emb, List.length_cons, List.length_map] at hk
          omega
        simp only [L_emb, List.getElem_cons_succ, List.getElem_map]
        rcases hLK.2.2 k' hk' (by omega) with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
        · exact Or.inl ⟨a, by rw [ha, MvPolynomial.rename_C]⟩
        · exact Or.inr (Or.inl ⟨i + 1, by omega, j + 1, by omega, by simp [hij]⟩)
        · exact Or.inr (Or.inr ⟨i + 1, by omega, j + 1, by omega, by simp [hij]⟩)
  have hGcoeff_emb : ∀ j < d + 1, ∀ i < d + 1,
      MvPolynomial.rename Fin.succ ((G.coeff j).coeff i) ∈ L_emb := fun j hj i hi ↦
    List.mem_cons_of_mem _ (List.mem_map_of_mem (hG_in j hj i hi))
  let coeffSum (j : ℕ) : MvPolynomial (Fin (m + 1)) F :=
    ∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)
  have h0_emb : (0 : MvPolynomial (Fin (m + 1)) F) ∈ L_emb := by
    rw [← map_zero (MvPolynomial.rename (R := F) Fin.succ)]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem h0_LK)
  have hall_coeffs : ∀ r ≤ d + 1, ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ L_emb <+: Lb ∧
      Lb.length ≤ L_emb.length + r * (d + 1) ∧ ∀ j < r, coeffSum j ∈ Lb := fun r ↦ by
    induction r with
    | zero => exact fun _ ↦ ⟨L_emb, hL_emb, List.prefix_refl L_emb, by simp, fun _ h ↦ by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (by omega)
      have hrec : ∀ t ≤ d + 1, ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ La <+: Lb ∧
          Lb.length ≤ La.length + t ∧
          (∑ i ∈ Finset.range t, MvPolynomial.rename Fin.succ ((G.coeff r).coeff i)) ∈ Lb :=
        fun t ↦ by
          induction t with
          | zero =>
            exact fun _ ↦ ⟨La, hLa, List.prefix_refl La, le_rfl, by simpa using hpa.subset h0_emb⟩
          | succ t ih' =>
            intro ht
            obtain ⟨Lc, hLc, hpc, hlc, hmc⟩ := ih' (by omega)
            obtain ⟨Ld, hLd, hpd, hld, hmd⟩ :=
              hLc.extend_add hmc (hpc.subset (hpa.subset (hGcoeff_emb r (by omega) t (by omega))))
            exact ⟨Ld, hLd, hpc.trans hpd, by omega, by rwa [Finset.sum_range_succ]⟩
      obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := hrec (d + 1) le_rfl
      refine ⟨Lb, hLb, hpa.trans hpb, by rw [Nat.succ_mul]; omega, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hpb.subset (hma j hlt)
      · exact hmb
  obtain ⟨L_c, hL_c, _, hl_c, hm_c⟩ := hall_coeffs (d + 1) le_rfl
  have hhorner : ∀ r ≤ d + 1, ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ L_c <+: Lb ∧
      Lb.length ≤ L_c.length + 2 * r + 1 ∧
      (∑ j ∈ Finset.range r, coeffSum (d + 1 - r + j) *
        (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F) ^ j) ∈ Lb := fun r ↦ by
    induction r with
    | zero =>
      intro _
      obtain ⟨Lb, hLb, hpb, hlb, hm0⟩ := hL_c.extend_const (0 : F)
      exact ⟨Lb, hLb, hpb, by omega, by simpa using hm0⟩
    | succ r ih =>
      intro hr
      obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (by omega)
      obtain ⟨Lb, hLb, hpb, hlb, hmul⟩ := hLa.extend_mul (mem_of_isArithSLPFrom_input hLa 0) hma
      obtain ⟨Lc, hLc, hpc, hlc, hadd⟩ :=
        hLb.extend_add (hpb.subset (hpa.subset (hm_c (d - r) (by omega)))) hmul
      refine ⟨Lc, hLc, hpa.trans (hpb.trans hpc), by omega, ?_⟩
      have heq : coeffSum (d - r) + MvPolynomial.X 0 *
          (∑ j ∈ Finset.range r, coeffSum (d + 1 - r + j) *
            (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F) ^ j) =
          ∑ j ∈ Finset.range (r + 1), coeffSum (d + 1 - (r + 1) + j) *
            (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) F) ^ j := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        conv_rhs => rw [add_comm]
        congr 1
        · simp
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [show d + 1 - (r + 1) + (j + 1) = d + 1 - r + j by omega, pow_succ']
            ring
      exact heq ▸ hadd
  obtain ⟨L_h, hL_h, _, hl_h, hm_h⟩ := hhorner (d + 1) le_rfl
  obtain ⟨L_c1, hL_c1, hp_c1, hl_c1, hmc⟩ := hL_h.extend_const c
  obtain ⟨L_fwd, hL_fwd, _, hl_fwd, hm_fwd⟩ := hL_c1.extend_mul hmc (hp_c1.subset hm_h)
  have hL_emb_len : L_emb.length = LK.length + 1 := by simp [L_emb]
  exact (hL_fwd.computedWithin (by simpa [coeffSum] using hm_fwd)).mono (by omega)

end Cslib.Circuits.Arithmetic
