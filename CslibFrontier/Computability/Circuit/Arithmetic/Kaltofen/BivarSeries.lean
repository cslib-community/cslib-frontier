/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.PolyMulTransfer

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Bivariate Power-Series Arithmetic and Barrett Division Circuits

This module builds straight-line programs (`Cslib.Circuits.Arithmetic.IsArithSLPFrom`) for truncated
univariate and bivariate polynomial arithmetic over $(R[t]/(t^M))[Y]$, where
$R = F[X_1, \dots, X_n]$ over a field $F$ of characteristic zero:

1. Truncation operators `Cslib.Circuits.Arithmetic.truncPoly` and
   `Cslib.Circuits.Arithmetic.truncBivar` and the straight-line membership predicate
   `Cslib.Circuits.Arithmetic.BivarInSLP`.
2. Fast truncated univariate and bivariate multiplication (`polyTruncMul_inSLP`, `bivarMul_inSLP`)
   using optimal multiplication circuits transferred from $F$ via
   `Cslib.Circuits.Arithmetic.exists_circuit_polyMulTarget_algebra`.
3. Reversal polynomials `Cslib.Circuits.Arithmetic.revPoly`, quadratic Newton inversion modulo
   $(t^M, Y^K)$ (`newtonInv_inSLP`), Barrett Euclidean division and remainder modulo a monic
   polynomial (`barrettDivRem_inSLP`), and binary powering (`bivarPow_inSLP`).

## Main definitions

* `Cslib.Circuits.Arithmetic.truncPoly`, `Cslib.Circuits.Arithmetic.truncBivar`: univariate and
  bivariate degree truncation operators.
* `Cslib.Circuits.Arithmetic.BivarInSLP`: membership of all $(t, Y)$-coefficients of a truncated
  bivariate polynomial in a straight-line list.
* `Cslib.Circuits.Arithmetic.revPoly`: degree-$N$ reversal of a univariate polynomial.

## Main results

* `Cslib.Circuits.Arithmetic.bivarMul_inSLP`: truncated bivariate multiplication in
  $O(M(D) M(M))$ arithmetic gates.
* `Cslib.Circuits.Arithmetic.newtonInv_inSLP`: quadratic Newton reciprocal modulo $(t^M, Y^K)$ in
  $O((\log_2 K + 1) M(K) M(M))$ gates.
* `Cslib.Circuits.Arithmetic.barrettDivRem_inSLP`: Barrett Euclidean division and remainder modulo a
  monic polynomial of degree $D$ in $O(M(\max(D+1, K)) M(M))$ gates.
* `Cslib.Circuits.Arithmetic.bivarPow_inSLP`: binary powering modulo $t^M$ in
  $O((\log_2 e + 1) M(de + 1) M(M))$ gates.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits
open scoped BigOperators

/-! ### Truncated univariate and bivariate polynomials in `IsArithSLPFrom` -/

/-- Degree-`< N` truncation of a univariate polynomial `p : Polynomial A`. -/
noncomputable def truncPoly {A : Type*} [Semiring A] (N : ℕ) (p : Polynomial A) : Polynomial A :=
  ∑ k ∈ Finset.range N, Polynomial.monomial k (p.coeff k)

@[simp]
theorem coeff_truncPoly {A : Type*} [Semiring A] (N : ℕ) (p : Polynomial A) (k : ℕ) :
    (truncPoly N p).coeff k = if k < N then p.coeff k else 0 := by
  classical
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro b _ hbk; simp [hbk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have := Finset.mem_range.mp hb; simp [show b ≠ k by omega]

theorem truncPoly_mul_truncPoly {A : Type*} [Semiring A] (N : ℕ) (p q : Polynomial A) :
    truncPoly N (truncPoly N p * truncPoly N q) = truncPoly N (p * q) := by
  ext k
  by_cases hk : k < N
  · simp only [coeff_truncPoly, hk, ↓reduceIte, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hs := Finset.mem_antidiagonal.mp hij
    simp [show ij.1 < N by omega, show ij.2 < N by omega]
  · simp [hk]

private lemma bivar_ext {A : Type*} [Semiring A] {P Q : Polynomial (Polynomial A)}
    (h : ∀ j i, (P.coeff j).coeff i = (Q.coeff j).coeff i) : P = Q :=
  AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ h j i))

/-- Truncation of a bivariate polynomial `P : Polynomial (Polynomial A)` to `t`-degree `< M` and
`Y`-degree `< D`. -/
noncomputable def truncBivar {A : Type*} [Semiring A] (M D : ℕ)
    (P : Polynomial (Polynomial A)) : Polynomial (Polynomial A) :=
  ∑ j ∈ Finset.range D, Polynomial.monomial j (truncPoly M (P.coeff j))

@[simp]
theorem coeff_truncBivar {A : Type*} [Semiring A] (M D : ℕ)
    (P : Polynomial (Polynomial A)) (j : ℕ) :
    (truncBivar M D P).coeff j = if j < D then truncPoly M (P.coeff j) else 0 := by
  classical
  simp only [truncBivar, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j < D
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hbj; simp [hbj]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have := Finset.mem_range.mp hb; simp [show b ≠ j by omega]

theorem truncBivar_eq_of_coeff_eq {A : Type*} [Semiring A] {M D : ℕ}
    {P Q : Polynomial (Polynomial A)}
    (h : ∀ j < D, ∀ i < M, (P.coeff j).coeff i = (Q.coeff j).coeff i) :
    truncBivar M D P = truncBivar M D Q := by
  ext j i
  by_cases hj : j < D
  · by_cases hi : i < M
    · simp [hj, hi, h j hj i hi]
    · simp [hj, hi]
  · simp [hj]

theorem truncBivar_add {A : Type*} [Semiring A] (M D : ℕ)
    (P Q : Polynomial (Polynomial A)) :
    truncBivar M D (P + Q) = truncBivar M D P + truncBivar M D Q := by
  ext j i; by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi]

theorem truncBivar_sub {A : Type*} [Ring A] (M D : ℕ)
    (P Q : Polynomial (Polynomial A)) :
    truncBivar M D (P - Q) = truncBivar M D P - truncBivar M D Q := by
  ext j i; by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi]

theorem truncBivar_mul_truncBivar {A : Type*} [Semiring A] (M D : ℕ)
    (P Q : Polynomial (Polynomial A)) :
    truncBivar M D (truncBivar M D P * truncBivar M D Q) = truncBivar M D (P * Q) := by
  refine bivar_ext fun j i ↦ ?_
  by_cases hj : j < D
  · by_cases hi : i < M
    · simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_mul,
        Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hspq := Finset.mem_antidiagonal.mp hpq
      simp only [show pq.1 < D by omega, show pq.2 < D by omega, ↓reduceIte]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hsab := Finset.mem_antidiagonal.mp hab
      simp [show ab.1 < M by omega, show ab.2 < M by omega]
    · simp [hj, hi]
  · simp [hj]

private lemma truncBivar_idem {A : Type*} [Semiring A] (M D : ℕ)
    (P : Polynomial (Polynomial A)) :
    truncBivar M D (truncBivar M D P) = truncBivar M D P := by
  refine bivar_ext fun j i ↦ ?_
  by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi]

private lemma truncBivar_truncBivar_of_le {A : Type*} [Semiring A] {M D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (P : Polynomial (Polynomial A)) :
    truncBivar M D₁ (truncBivar M D₂ P) = truncBivar M D₁ P := by
  refine bivar_ext fun j i ↦ ?_
  by_cases hj : j < D₁
  · by_cases hi : i < M <;> simp [hj, hi, show j < D₂ by omega]
  · simp [hj]

/-- All coefficients `((P.coeff j).coeff i)` for `j < D`, `i < M` appear in the SLP `L`. -/
@[expose] def BivarInSLP {F : Type*} [CommSemiring F] {σ : Type*} (M D : ℕ)
    (L : List (MvPolynomial σ F)) (P : Polynomial (Polynomial (MvPolynomial σ F))) : Prop :=
  ∀ j < D, ∀ i < M, (P.coeff j).coeff i ∈ L

theorem BivarInSLP.mono_list {F : Type*} [CommSemiring F] {σ : Type*} {M D : ℕ}
    {L L' : List (MvPolynomial σ F)} {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hp : L <+: L') (h : BivarInSLP M D L P) : BivarInSLP M D L' P :=
  fun j hj i hi ↦ hp.subset (h j hj i hi)

theorem BivarInSLP.of_truncBivar_eq {F : Type*} [CommSemiring F] {σ : Type*} {M D : ℕ}
    {L : List (MvPolynomial σ F)} {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (heq : truncBivar M D P = truncBivar M D Q) (h : BivarInSLP M D L P) : BivarInSLP M D L Q := by
  intro j hj i hi
  have hc := congrArg (fun R ↦ (R.coeff j).coeff i) heq
  simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi] at hc
  rw [← hc]
  exact h j hj i hi

theorem BivarInSLP.mono_deg {F : Type*} [CommSemiring F] {σ : Type*} {M₁ M₂ D₁ D₂ : ℕ}
    (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) {L : List (MvPolynomial σ F)}
    {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (h : BivarInSLP M₂ D₂ L P) : BivarInSLP M₁ D₁ L P :=
  fun j hj i hi ↦ h j (lt_of_lt_of_le hj hD) i (lt_of_lt_of_le hi hM)

/-- Every constant bivariate polynomial `P` (whose `(t, Y)` coefficients all lie in `F`) can be
materialized into `L` in at most `M * D` constant gates. -/
theorem bivarConst_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (P : Polynomial (Polynomial F)) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + M * D ∧
      BivarInSLP M D L' (P.map (Polynomial.mapRingHom MvPolynomial.C)) := by
  have hrow : ∀ (j : ℕ) (La : List (MvPolynomial σ F)), IsArithSLPFrom n x La →
      ∀ (r : ℕ), ∃ Lb, IsArithSLPFrom n x Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + r ∧
        ∀ i < r, ((P.map (Polynomial.mapRingHom MvPolynomial.C)).coeff j).coeff i ∈ Lb := by
    intro j La hLa r
    induction r with
    | zero => exact ⟨La, hLa, List.prefix_refl La, le_rfl, fun _ h ↦ by omega⟩
    | succ r ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih
      obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const ((P.coeff j).coeff r)
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hp₂.subset (hm₁ i hlt)
      · simpa [Polynomial.coeff_map] using hca
  have hcol : ∀ (d : ℕ), ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + M * d ∧
      BivarInSLP M d L' (P.map (Polynomial.mapRingHom MvPolynomial.C)) := by
    intro d
    induction d with
    | zero => exact ⟨L, hL, List.prefix_refl L, by simp, fun _ h ↦ by omega⟩
    | succ d ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih
      obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ := hrow d L₁ hL₁ M
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by rw [Nat.mul_succ]; omega, fun j hj i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hp₂.subset (hm₁ j hlt i hi)
      · exact hm₂ i hi
  exact hcol D

private lemma bivarPointwise_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D c : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (R : Polynomial (Polynomial (MvPolynomial σ F)))
    (hstep : ∀ j < D, ∀ i < M, ∀ La, IsArithSLPFrom n x La → L <+: La →
      ∃ Lb, IsArithSLPFrom n x Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + c ∧
        (R.coeff j).coeff i ∈ Lb) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + c * (M * D) ∧
      BivarInSLP M D L' R := by
  have hrow : ∀ (j : ℕ) (hj : j < D) (La : List (MvPolynomial σ F)),
      IsArithSLPFrom n x La → L <+: La →
      ∀ r ≤ M, ∃ Lb, IsArithSLPFrom n x Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + c * r ∧
        ∀ i < r, (R.coeff j).coeff i ∈ Lb := by
    intro j hj La hLa hpa r
    induction r with
    | zero => intro _; exact ⟨La, hLa, List.prefix_refl La, by simp, fun _ h ↦ by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih (by omega)
      obtain ⟨L₂, hL₂, hp₂, hl₂, hr'⟩ := hstep j hj r (by omega) L₁ hL₁ (hpa.trans hp₁)
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by rw [Nat.mul_succ]; omega, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hp₂.subset (hm₁ i hlt)
      · exact hr'
  have hcol : ∀ d ≤ D, ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length + c * (M * d) ∧ BivarInSLP M d L' R := by
    intro d
    induction d with
    | zero => intro _; exact ⟨L, hL, List.prefix_refl L, by simp, fun _ h ↦ by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih (by omega)
      obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ := hrow d (by omega) L₁ hL₁ hp₁ M le_rfl
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by rw [Nat.mul_succ, Nat.mul_add]; omega, fun j hj i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hp₂.subset (hm₁ j hlt i hi)
      · exact hm₂ i hi
  exact hcol D le_rfl

/-- Helper to add two truncated bivariate polynomials in `M * D` gates. -/
theorem bivarAdd_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP : BivarInSLP M D L P) (hQ : BivarInSLP M D L Q) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + M * D ∧
      BivarInSLP M D L' (P + Q) := by
  obtain ⟨L', hL', hp', hl', hm'⟩ := bivarPointwise_inSLP (c := 1) hL (P + Q)
    fun j hj i hi La hLa hpa ↦ by
      obtain ⟨Lb, hLb, hpb, hlb, hadd⟩ :=
        hLa.extend_add (hpa.subset (hP j hj i hi)) (hpa.subset (hQ j hj i hi))
      exact ⟨Lb, hLb, hpb, by omega, by simpa using hadd⟩
  exact ⟨L', hL', hp', by simpa using hl', hm'⟩

/-- Helper to subtract two truncated bivariate polynomials in `3 * (M * D)` gates. -/
theorem bivarSub_inSLP {F : Type*} [CommRing F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP : BivarInSLP M D L P) (hQ : BivarInSLP M D L Q) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + 3 * (M * D) ∧
      BivarInSLP M D L' (P - Q) :=
  bivarPointwise_inSLP (c := 3) hL (P - Q) fun j hj i hi La hLa hpa ↦ by
    obtain ⟨Lb, hLb, hpb, hlb, hsub⟩ :=
      hLa.extend_sub (hpa.subset (hP j hj i hi)) (hpa.subset (hQ j hj i hi))
    exact ⟨Lb, hLb, hpb, by omega, by simpa using hsub⟩

/-- Scale a truncated bivariate polynomial by a field scalar `a : F` in `1 + M * D` gates. -/
theorem bivarScale_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (a : F)
    {P : Polynomial (Polynomial (MvPolynomial σ F))} (hP : BivarInSLP M D L P) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + 1 + M * D ∧
      BivarInSLP M D L' (Polynomial.C (Polynomial.C (MvPolynomial.C a)) * P) := by
  obtain ⟨L₀, hL₀, hp₀, hl₀, hca⟩ := hL.extend_const a
  obtain ⟨L', hL', hp', hl', hm'⟩ := bivarPointwise_inSLP (c := 1) hL₀
    (Polynomial.C (Polynomial.C (MvPolynomial.C a)) * P) fun j hj i hi La hLa hpa ↦ by
      obtain ⟨Lb, hLb, hpb, hlb, hmul⟩ :=
        hLa.extend_mul (hpa.subset hca) (hpa.subset (hp₀.subset (hP j hj i hi)))
      exact ⟨Lb, hLb, hpb, by omega, by simpa [Polynomial.coeff_C_mul] using hmul⟩
  exact ⟨L', hL', hp₀.trans hp', by omega, hm'⟩

/-- Truncated univariate polynomial multiplication in `R[t]/(t^M)` (where `R = MvPolynomial σ F`):
appends at most `1 + polyMulComplexity F M` entries to `L`. -/
theorem polyTruncMul_inSLP {F : Type*} [Field F] [CharZero F] {σ : Type*} {n M : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {p q : Polynomial (MvPolynomial σ F)}
    (hp : ∀ i < M, p.coeff i ∈ L) (hq : ∀ i < M, q.coeff i ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + 1 + polyMulComplexity F M ∧
      ∀ i < M, (p * q).coeff i ∈ L' := by
  classical
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  obtain ⟨ct, hct_sz, hct_alg⟩ := exists_circuit_polyMulTarget_algebra F M
  let ab : Fin (2 * (M + 1)) → MvPolynomial σ F := fun i ↦
    if h1 : i.val < M then p.coeff i.val
    else if h2 : M + 1 ≤ i.val ∧ i.val < M + 1 + M then q.coeff (i.val - (M + 1))
    else 0
  have hab : ∀ i, ab i ∈ L₀ := fun i ↦ by
    dsimp only [ab]
    split_ifs with h1 h2
    · exact hp₀.subset (hp i.val h1)
    · exact hp₀.subset (hq (i.val - (M + 1)) (by omega))
    · simpa using h0
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := hL₀.extend_circuit ct ab hab
  refine ⟨L₁, hL₁, hp₀.trans hp₁, by omega, fun i hi ↦ ?_⟩
  have hev := hm₁ ⟨i, by omega⟩
  have hct_R := hct_alg (A := MvPolynomial σ F) ab
  rw [show algebraMap F (MvPolynomial σ F) = MvPolynomial.C from rfl] at hct_R
  rw [congrFun hct_R ⟨i, by omega⟩] at hev
  suffices h : polyMulTarget (MvPolynomial σ F) M ab ⟨i, by omega⟩ = (p * q).coeff i by
    rwa [← h]
  rw [polyMulTarget_eq_coeff_mul]
  have hP : (∑ j : Fin (M + 1), Polynomial.monomial j.val (ab ⟨j.val, by omega⟩)) =
      truncPoly M p := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    change (∑ j : Fin (M + 1), Polynomial.monomial j.val (ab ⟨j.val, by omega⟩)).coeff d =
      (truncPoly M p).coeff d
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      coeff_truncPoly]
    by_cases hd : d < M
    · rw [Finset.sum_eq_single ⟨d, by omega⟩]
      · simp [ab, hd]
      · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbd : b.val = d
      · simp [hbd, ab, hd, show ¬ M < d by omega]
      · simp [hbd]
  have hQ : (∑ j : Fin (M + 1), Polynomial.monomial j.val (ab ⟨M + 1 + j.val, by omega⟩)) =
      truncPoly M q := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    change (∑ j : Fin (M + 1), Polynomial.monomial j.val (ab ⟨M + 1 + j.val, by omega⟩)).coeff d =
      (truncPoly M q).coeff d
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      coeff_truncPoly]
    by_cases hd : d < M
    · rw [Finset.sum_eq_single ⟨d, by omega⟩]
      · simp only [ab, show ¬ M + 1 + d < M by omega, ↓reduceDIte,
          show M + 1 ≤ M + 1 + d ∧ M + 1 + d < M + 1 + M by omega, and_self,
          Nat.add_sub_cancel_left, hd, ↓reduceIte]
      · intro b _ hbd; simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbd : b.val = d
      · have hnot1 : ¬ M + 1 + d < M := by omega
        have hnot2 : ¬ M + 1 + d < M + 1 + M := by omega
        simp [hbd, ab, hnot1, hnot2]
      · simp [hbd]
  rw [hP, hQ]
  have htr := congrArg (fun r : Polynomial (MvPolynomial σ F) ↦ r.coeff i)
    (truncPoly_mul_truncPoly M p q)
  simpa [hi] using htr

/-- Truncated bivariate multiplication in `(R[t]/(t^M))[Y]`: given `P` and `Q` of `Y`-degree `< D`
present in `L`, computes `truncBivar M (2 * D) (P * Q)` (in fact all `Y`-coefficients `< 2 * D + 1`
of `truncBivar M D P * truncBivar M D Q`) in at most
`1 + polyMulComplexity F D * (1 + polyMulComplexity F M)` gates. -/
theorem bivarMul_inSLP {F : Type*} [Field F] [CharZero F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP : BivarInSLP M D L P) (hQ : BivarInSLP M D L Q) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length + 1 + polyMulComplexity F D * (1 + polyMulComplexity F M) ∧
      BivarInSLP M (2 * D + 1) L' (truncBivar M D P * truncBivar M D Q) := by
  classical
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  obtain ⟨cY, hcY_sz, hcY_alg⟩ := exists_circuit_polyMulTarget_algebra F D
  let R := MvPolynomial σ F
  let RT := Polynomial R
  let inp : Fin (2 * (D + 1)) → RT := fun j ↦
    if h1 : j.val < D then truncPoly M (P.coeff j.val)
    else if h2 : D + 1 ≤ j.val ∧ j.val < D + 1 + D then truncPoly M (Q.coeff (j.val - (D + 1)))
    else 0
  have hinp_mem : ∀ j (i : ℕ), i < M → (inp j).coeff i ∈ L₀ := fun j i hi ↦ by
    dsimp only [inp]
    split_ifs with h1 h2
    · simp only [coeff_truncPoly, hi, ↓reduceIte]
      exact hp₀.subset (hP j.val h1 i hi)
    · simp only [coeff_truncPoly, hi, ↓reduceIte]
      exact hp₀.subset (hQ (j.val - (D + 1)) (by omega) i hi)
    · simpa using h0
  -- Simulate `cY.program` gate-by-gate over `RT` modulo `t^M`.
  have hsim : ∀ {g : ℕ} (prog : Program (arithSignature F) (2 * (D + 1)) g),
      ∃ L', IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧
        L'.length ≤ L₀.length + g * (1 + polyMulComplexity F M) ∧
        ∀ w : Wire (2 * (D + 1)) g, ∀ i < M,
          (prog.trace (arithInterpretationWith F (algebraMap F RT)) inp w).coeff i ∈ L' := by
    intro g prog
    induction prog with
    | empty =>
      refine ⟨L₀, hL₀, List.prefix_refl L₀, by simp, fun w i hi ↦ ?_⟩
      cases w with
      | input j => simpa using hinp_mem j i hi
      | gate j => exact j.elim0
    | @gate g prog line ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, htr₁⟩ := ih
      rcases line with ⟨op, wires⟩
      have hM_le : M ≤ polyMulComplexity F M := by
        have := two_mul_add_one_le_polyMulComplexity F M
        omega
      cases op with
      | const a =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by rw [Nat.succ_mul]; omega, fun w i hi ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc]
          exact hp₂.subset (htr₁ w' i hi)
        | last =>
          rw [Program.trace_gate_last]
          change (Polynomial.C (MvPolynomial.C a)).coeff i ∈ L₂
          cases i with
          | zero => simpa using hca
          | succ _ => simpa using hp₂.subset (hp₁.subset h0)
      | add =>
        have haddM : ∀ r ≤ M, ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧
            L₂.length ≤ L₁.length + r ∧
            ∀ i < r,
              (prog.trace (arithInterpretationWith F (algebraMap F RT)) inp (wires 0) +
               prog.trace (arithInterpretationWith F (algebraMap F RT)) inp (wires 1)).coeff i ∈
                L₂ := by
          intro r
          induction r with
          | zero => exact fun _ ↦ ⟨L₁, hL₁, List.prefix_refl L₁, le_rfl, fun _ h ↦ by omega⟩
          | succ r ih' =>
            intro hr
            obtain ⟨La, hLa, hpa, hla, hma⟩ := ih' (by omega)
            obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ := hLa.extend_add
              (hpa.subset (htr₁ (wires 0) r (by omega)))
              (hpa.subset (htr₁ (wires 1) r (by omega)))
            refine ⟨Lb, hLb, hpa.trans hpb, by omega, fun i hi ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hpb.subset (hma i hlt)
            · rw [Polynomial.coeff_add]
              exact hmb
        obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ := haddM M le_rfl
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by rw [Nat.succ_mul]; omega, fun w i hi ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc]
          exact hp₂.subset (htr₁ w' i hi)
        | last =>
          rw [Program.trace_gate_last]
          exact hm₂ i hi
      | mul =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ :=
          polyTruncMul_inSLP hL₁ (htr₁ (wires 0)) (htr₁ (wires 1))
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by rw [Nat.succ_mul]; omega, fun w i hi ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc]
          exact hp₂.subset (htr₁ w' i hi)
        | last =>
          rw [Program.trace_gate_last]
          exact hm₂ i hi
  obtain ⟨L', hL', hp', hl', htr'⟩ := hsim cY.program
  refine ⟨L', hL', hp₀.trans hp', by rw [hcY_sz] at hl'; omega, fun j hj i hi ↦ ?_⟩
  have hev := htr' (cY.outputs ⟨j, hj⟩) i hi
  change (cY.eval (arithInterpretationWith F (algebraMap F RT)) inp ⟨j, hj⟩).coeff i ∈ L' at hev
  rw [hcY_alg] at hev
  suffices h : polyMulTarget RT D inp ⟨j, hj⟩ =
      (truncBivar M D P * truncBivar M D Q).coeff j by
    rwa [← h]
  rw [polyMulTarget_eq_coeff_mul]
  have hsum_eq (f : Fin (D + 1) → RT) (Z : Polynomial RT)
      (hf : ∀ k : Fin (D + 1), f k = if k.val < D then truncPoly M (Z.coeff k.val) else 0) :
      (∑ k : Fin (D + 1), Polynomial.monomial k.val (f k)) = truncBivar M D Z := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    change (∑ k : Fin (D + 1), Polynomial.monomial k.val (f k)).coeff d = (truncBivar M D Z).coeff d
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, coeff_truncBivar, hf]
    by_cases hd : d < D
    · rw [Finset.sum_eq_single ⟨d, by omega⟩]
      · simp [hd]
      · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbd : b.val = d
      · simp [hbd, hd]
      · simp [hbd]
  rw [hsum_eq (fun k ↦ inp ⟨k.val, by omega⟩) P fun k ↦ by
        dsimp only [inp]
        by_cases hk : k.val < D
        · simp [hk]
        · simp [hk, show ¬ D + 1 ≤ k.val by omega],
      hsum_eq (fun k ↦ inp ⟨D + 1 + k.val, by omega⟩) Q fun k ↦ by
        dsimp only [inp]
        by_cases hk : k.val < D
        · simp [hk, show ¬ D + 1 + k.val < D by omega,
            show D + 1 ≤ D + 1 + k.val ∧ D + 1 + k.val < D + 1 + D by omega]
        · simp [hk, show ¬ D + 1 + k.val < D by omega]]

/-! ### Reversal polynomials, Newton reciprocals, Barrett division, and binary powering -/

/-- Degree-`N` reversal of a univariate polynomial `P`:
`(revPoly N P).coeff j = if j ≤ N then P.coeff (N - j) else 0`. -/
noncomputable def revPoly {A : Type*} [Semiring A] (N : ℕ) (P : Polynomial A) : Polynomial A :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (P.coeff (N - j))

@[simp]
theorem coeff_revPoly {A : Type*} [Semiring A] (N : ℕ) (P : Polynomial A) (j : ℕ) :
    (revPoly N P).coeff j = if j ≤ N then P.coeff (N - j) else 0 := by
  classical
  simp only [revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ N
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hbj; simp [hbj]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have := Finset.mem_range.mp hb; simp [show b ≠ j by omega]

theorem revPoly_revPoly {A : Type*} [Semiring A] {N : ℕ} {P : Polynomial A}
    (hP : ∀ k > N, P.coeff k = 0) : revPoly N (revPoly N P) = P := by
  ext j
  by_cases hj : j ≤ N
  · simp [hj, show N - (N - j) = j by omega]
  · simp [hj, hP j (by omega)]

theorem revPoly_mul {A : Type*} [Semiring A] {N₁ N₂ : ℕ} {P Q : Polynomial A}
    (hP : ∀ k > N₁, P.coeff k = 0) (hQ : ∀ k > N₂, Q.coeff k = 0) :
    revPoly (N₁ + N₂) (P * Q) = revPoly N₁ P * revPoly N₂ Q := by
  ext j
  by_cases hj : j ≤ N₁ + N₂
  · simp only [coeff_revPoly, hj, ↓reduceIte, Polynomial.coeff_mul]
    have hsplit : ∀ (p : ℕ × ℕ), p ∈ Finset.antidiagonal (N₁ + N₂ - j) →
        P.coeff p.1 * Q.coeff p.2 =
          if p.1 ≤ N₁ ∧ p.2 ≤ N₂ then P.coeff p.1 * Q.coeff p.2 else 0 := fun p _ ↦ by
      split_ifs with h
      · rfl
      · rcases not_and_or.mp h with h1 | h2
        · rw [hP p.1 (by omega), zero_mul]
        · rw [hQ p.2 (by omega), mul_zero]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
    symm
    have hsplit2 : ∀ (q : ℕ × ℕ), q ∈ Finset.antidiagonal j →
        (if q.1 ≤ N₁ then P.coeff (N₁ - q.1) else 0) *
          (if q.2 ≤ N₂ then Q.coeff (N₂ - q.2) else 0) =
        if q.1 ≤ N₁ ∧ q.2 ≤ N₂ then P.coeff (N₁ - q.1) * Q.coeff (N₂ - q.2) else 0 := fun q _ ↦ by
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hsplit2, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun q ↦ (N₁ - q.1, N₂ - q.2)) (fun p ↦ (N₁ - p.1, N₂ - p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hq
      ext <;> dsimp only <;> omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      ext <;> dsimp only <;> omega
    · intro q _; rfl
  · simp only [coeff_revPoly, hj, ↓reduceIte, Polynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hs := Finset.mem_antidiagonal.mp hq
    by_cases h1 : q.1 ≤ N₁
    · simp [show ¬ q.2 ≤ N₂ by omega]
    · simp [h1]

/-- Reversal preserves `BivarInSLP` without adding any gates. -/
theorem bivarInSLP_revPoly {F : Type*} [CommSemiring F] {σ : Type*} {M N K : ℕ}
    {L : List (MvPolynomial σ F)} {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hKN : K ≤ N + 1) (hP : BivarInSLP M (N + 1) L P) :
    BivarInSLP M K L (revPoly N P) := by
  intro j hj i hi
  simp only [coeff_revPoly, show j ≤ N by omega, ↓reduceIte]
  exact hP (N - j) (by omega) i hi

/-- Quadratic Newton reciprocal in `(R[t]/(t^M))[Y]`: given `U` with `U.coeff 0 ≡ 1 (mod t^M)`
and `BivarInSLP M K L U`, computes `W` (`Y`-degree `< K`) with
`truncBivar M K (W * U) = 1` in `O((Nat.log 2 K + 1) * M(M) * M(K))` gates. -/
theorem newtonInv_inSLP {F : Type*} [Field F] [CharZero F] {σ : Type*} {n M K : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (hK : 1 ≤ K)
    {U : Polynomial (Polynomial (MvPolynomial σ F))} (hU : BivarInSLP M K L U)
    (hU0 : ∀ i < M, (U.coeff 0).coeff i = if i = 0 then 1 else 0) :
    ∃ (W : Polynomial (Polynomial (MvPolynomial σ F))) (L' : List (MvPolynomial σ F)),
      IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        (Nat.log 2 K + 2) * (2 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) +
          4 * (M * K)) ∧
      BivarInSLP M K L' W ∧
      truncBivar M K W = W ∧
      truncBivar M K (W * U) = truncBivar M K 1 := by
  classical
  let R := MvPolynomial σ F
  let RT := Polynomial R
  have hstep : ∀ (r : ℕ) (W : Polynomial RT) (La : List R),
      IsArithSLPFrom n x La → L <+: La → BivarInSLP M K La W →
      truncBivar M K W = W →
      truncBivar M (min r K) (W * U) = truncBivar M (min r K) 1 →
      ∃ (W' : Polynomial RT) (Lb : List R),
        IsArithSLPFrom n x Lb ∧ La <+: Lb ∧
        Lb.length ≤ La.length + (2 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) +
          4 * (M * K)) ∧
        BivarInSLP M K Lb W' ∧
        truncBivar M K W' = W' ∧
        truncBivar M (min (2 * r) K) (W' * U) = truncBivar M (min (2 * r) K) 1 := by
    intro r W La hLa hpa hW hWtr hWinv
    obtain ⟨L₁, hL₁, hp₁, hl₁, hWU⟩ := bivarMul_inSLP hLa hW (hU.mono_list hpa)
    obtain ⟨L₂, hL₂, hp₂, hl₂, htwo⟩ := bivarConst_inSLP hL₁ (Polynomial.C (Polynomial.C (2 : F)))
    have hWU_K : BivarInSLP M K L₂ (truncBivar M K W * truncBivar M K U) :=
      (hWU.mono_list hp₂).mono_deg le_rfl (by omega)
    obtain ⟨L₃, hL₃, hp₃, hl₃, hdiff⟩ := bivarSub_inSLP hL₂ htwo hWU_K
    obtain ⟨L₄, hL₄, hp₄, hl₄, hW'⟩ := bivarMul_inSLP hL₃
      (hW.mono_list (hp₁.trans (hp₂.trans hp₃))) hdiff
    let twoP : Polynomial RT :=
      (Polynomial.C (Polynomial.C (2 : F))).map (Polynomial.mapRingHom MvPolynomial.C)
    have htwo_eq : twoP = 2 := by
      dsimp only [twoP]
      rw [Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, map_ofNat,
        Polynomial.C_ofNat, Polynomial.C_ofNat]
    let W' := truncBivar M K (W * (twoP - truncBivar M K W * truncBivar M K U))
    have hW'_tr : truncBivar M K W' = W' := truncBivar_idem M K _
    have hW'_mem : BivarInSLP M K L₄ W' :=
      (hW'.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
        rw [truncBivar_mul_truncBivar, truncBivar_idem])
    have hW'_inv : truncBivar M (min (2 * r) K) (W' * U) = truncBivar M (min (2 * r) K) 1 := by
      have hmin_le : min (2 * r) K ≤ K := min_le_right _ _
      have hW'U : truncBivar M (min (2 * r) K) (W' * U) =
          truncBivar M (min (2 * r) K) (W * (2 - W * U) * U) := by
        have hinner : truncBivar M (min (2 * r) K) W' =
            truncBivar M (min (2 * r) K) (W * (2 - W * U)) := by
          rw [truncBivar_truncBivar_of_le hmin_le, htwo_eq,
            ← truncBivar_mul_truncBivar M (min (2 * r) K) W (2 - _), truncBivar_sub,
            ← truncBivar_mul_truncBivar M (min (2 * r) K) (truncBivar M K W) (truncBivar M K U),
            truncBivar_truncBivar_of_le hmin_le, truncBivar_truncBivar_of_le hmin_le,
            truncBivar_mul_truncBivar, ← truncBivar_sub, truncBivar_mul_truncBivar]
        rw [← truncBivar_mul_truncBivar M (min (2 * r) K) W' U, hinner, truncBivar_mul_truncBivar]
      rw [hW'U]
      have hid : 1 - W * (2 - W * U) * U = (1 - W * U) * (1 - W * U) := by ring
      suffices hzero : truncBivar M (min (2 * r) K) (1 - W * (2 - W * U) * U) = 0 by
        rw [truncBivar_sub] at hzero
        exact (sub_eq_zero.mp hzero).symm
      rw [hid]
      refine bivar_ext fun j i ↦ ?_
      by_cases hj : j < min (2 * r) K
      · by_cases hi : i < M
        · simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_zero,
            Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun pq hpq ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
          have hspq := Finset.mem_antidiagonal.mp hpq
          have hsab := Finset.mem_antidiagonal.mp hab
          have hlow (d : ℕ) (hd : d < min r K) (c : ℕ) (hc : c < M) :
              ((1 - W * U).coeff d).coeff c = 0 := by
            have hEq := congrArg (fun Z ↦ (Z.coeff d).coeff c) hWinv
            simp only [coeff_truncBivar, hd, ↓reduceIte, coeff_truncPoly, hc] at hEq
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
          by_cases h1 : pq.1 < min r K
          · rw [hlow pq.1 h1 ab.1 (by omega), zero_mul]
          · rw [hlow pq.2 (by omega) ab.2 (by omega), mul_zero]
        · simp [hj, hi]
      · simp [hj]
    refine ⟨W', L₄, hL₄, hp₁.trans (hp₂.trans (hp₃.trans hp₄)), ?_, hW'_mem, hW'_tr, hW'_inv⟩
    have h2mul : 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) =
        polyMulComplexity F K * (1 + polyMulComplexity F M) +
        polyMulComplexity F K * (1 + polyMulComplexity F M) := by ring
    omega
  -- Initialize `W₀ = 1`
  obtain ⟨L₀, hL₀, hp₀, hl₀, hW₀⟩ := bivarConst_inSLP hL (1 : Polynomial (Polynomial F))
  let W₀ : Polynomial RT := truncBivar M K 1
  have hW₀_mem : BivarInSLP M K L₀ W₀ :=
    hW₀.of_truncBivar_eq (by rw [Polynomial.map_one, truncBivar_idem])
  have hW₀_tr : truncBivar M K W₀ = W₀ := truncBivar_idem M K 1
  have hW₀_inv : truncBivar M (min 1 K) (W₀ * U) = truncBivar M (min 1 K) 1 := by
    have h1K : min 1 K = 1 := min_eq_left hK
    rw [h1K]
    refine bivar_ext fun j i ↦ ?_
    by_cases hj : j < 1
    · have hj0 : j = 0 := by omega
      subst hj0
      by_cases hi : i < M
      · simp only [coeff_truncBivar, Nat.zero_lt_one, ↓reduceIte, coeff_truncPoly, hi,
          Polynomial.mul_coeff_zero, Polynomial.coeff_one]
        have hW00 : W₀.coeff 0 = truncPoly M 1 := by
          dsimp only [W₀, RT, R]
          rw [coeff_truncBivar]
          simp [show 0 < K by omega]
        rw [hW00, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (0, i)]
        · by_cases hi0 : i = 0
          · subst hi0; simp [hi, hU0 0 hi]
          · simp [hi0, hU0 i hi]
        · intro ab hab hne
          have hs := Finset.mem_antidiagonal.mp hab
          have h0 : ab.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
          simp [Polynomial.coeff_one, h0]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add i)) hnot
      · simp [hi]
    · simp [hj]
  -- Iterate `s = Nat.log 2 K + 1` times so `2^s ≥ K`
  let stepCost := 2 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) + 4 * (M * K)
  have hiter : ∀ s : ℕ, ∃ (W : Polynomial RT) (L' : List R),
      IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧ L'.length ≤ L₀.length + s * stepCost ∧
      BivarInSLP M K L' W ∧ truncBivar M K W = W ∧
      truncBivar M (min (2 ^ s) K) (W * U) = truncBivar M (min (2 ^ s) K) 1 := by
    intro s
    induction s with
    | zero => exact ⟨W₀, L₀, hL₀, List.prefix_refl L₀, by simp, hW₀_mem, hW₀_tr, hW₀_inv⟩
    | succ s ih =>
      obtain ⟨W, La, hLa, hpa, hla, hWm, hWtr, hWi⟩ := ih
      obtain ⟨W', Lb, hLb, hpb, hlb, hW'm, hW'tr, hW'i⟩ :=
        hstep (2 ^ s) W La hLa (hp₀.trans hpa) hWm hWtr hWi
      refine ⟨W', Lb, hLb, hpa.trans hpb, ?_, hW'm, hW'tr, ?_⟩
      · rw [Nat.succ_mul]; dsimp only [stepCost] at hla ⊢; omega
      · simpa [pow_succ'] using hW'i
  obtain ⟨W, L', hL', hp', hl', hWm, hWtr, hWi⟩ := hiter (Nat.log 2 K + 1)
  have hpow : K ≤ 2 ^ (Nat.log 2 K + 1) := (Nat.lt_pow_succ_log_self (by decide) K).le
  rw [min_eq_right hpow] at hWi
  refine ⟨W, L', hL', hp₀.trans hp', ?_, hWm, hWtr, hWi⟩
  have hMK : M * K ≤ stepCost := by dsimp only [stepCost]; omega
  have hmul : (Nat.log 2 K + 2) * stepCost = (Nat.log 2 K + 1) * stepCost + stepCost := by ring
  dsimp only [stepCost] at hMK hmul hl' ⊢
  omega

/-- Barrett Euclidean division and remainder in `(R[t]/(t^M))[Y]`: given `B` of `Y`-deg `≤ D`,
a precomputed reciprocal `W` of `revPoly D B` modulo `(t^M, Y^K)`, and `P`,
computes `Q` (`Y`-degree `< K`) and `Rem` (`Y`-degree `< D`) with
`truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P` in
`O(M(M) * M(max (D + 1) K))` gates. -/
theorem barrettDivRem_inSLP {F : Type*} [Field F] [CharZero F] {σ : Type*} {n M D K : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (hK : 1 ≤ K)
    {B W P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB : BivarInSLP M (D + 1) L B) (hW : BivarInSLP M K L W) (hP : BivarInSLP M (D + K) L P)
    (hW_inv : truncBivar M K (W * revPoly D B) = truncBivar M K 1) :
    ∃ (Q Rem : Polynomial (Polynomial (MvPolynomial σ F))) (L' : List (MvPolynomial σ F)),
      IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        3 + 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) +
          3 * (M * (D + K)) ∧
      BivarInSLP M K L' Q ∧ BivarInSLP M D L' Rem ∧
      truncBivar M K Q = Q ∧ truncBivar M D Rem = Rem ∧
      truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P := by
  classical
  let R := MvPolynomial σ F
  let RT := Polynomial R
  let S := max (D + 1) K
  have hrevP : BivarInSLP M K L (revPoly (D + K - 1) P) :=
    bivarInSLP_revPoly (by omega) (by simpa [show D + K - 1 + 1 = D + K by omega] using hP)
  -- Step 1: multiply `revPoly (D + K - 1) P` and `W` mod `(t^M, Y^K)` using degree bound `S`
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have hpad_S (Z : Polynomial RT) (hZ : BivarInSLP M K L Z) :
      BivarInSLP M S L₀ (truncBivar M K Z) := fun j _ i hi ↦ by
    by_cases hjk : j < K
    · simp only [coeff_truncBivar, hjk, ↓reduceIte, coeff_truncPoly, hi]
      exact hp₀.subset (hZ j hjk i hi)
    · simp only [coeff_truncBivar, hjk, ↓reduceIte, Polynomial.coeff_zero]
      simpa using h0
  obtain ⟨L₁, hL₁, hp₁, hl₁, hQW_mem⟩ :=
    bivarMul_inSLP (D := S) hL₀ (hpad_S _ hrevP) (hpad_S _ hW)
  let Qrev : Polynomial RT := truncBivar M K (revPoly (D + K - 1) P * W)
  let Q : Polynomial RT := revPoly (K - 1) Qrev
  have hQ_tr : truncBivar M K Q = Q := by
    refine bivar_ext fun j i ↦ ?_
    by_cases hj : j < K
    · by_cases hi : i < M <;>
        simp [Q, Qrev, hj, hi, show j ≤ K - 1 by omega, show K - 1 - j < K by omega]
    · simp [Q, hj, show ¬ j ≤ K - 1 by omega]
  have hQ_deg : ∀ j > K - 1, Q.coeff j = 0 := fun j hj ↦ by
    simp [Q, show ¬ j ≤ K - 1 by omega]
  have hQ_mem : BivarInSLP M K L₁ Q := by
    have h2 : BivarInSLP M K L₁ Qrev :=
      (hQW_mem.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
        rw [← truncBivar_mul_truncBivar M K, truncBivar_truncBivar_of_le (by omega : K ≤ S),
          truncBivar_truncBivar_of_le (by omega : K ≤ S), truncBivar_idem, truncBivar_idem,
          truncBivar_mul_truncBivar, truncBivar_idem])
    exact bivarInSLP_revPoly (by omega) (by simpa [show K - 1 + 1 = K by omega] using h2)
  -- Step 2: compute `Q * B` mod `t^M` (using `S = max (D + 1) K`)
  have hQ_S : BivarInSLP M S L₁ Q := fun j _ i hi ↦ by
    by_cases hjk : j < K
    · exact hQ_mem j hjk i hi
    · rw [hQ_deg j (by omega), Polynomial.coeff_zero]; simpa using hp₁.subset h0
  have hB_S : BivarInSLP M S L₁ B := fun j _ i hi ↦ by
    by_cases hjD : j < D + 1
    · exact hp₁.subset (hp₀.subset (hB j hjD i hi))
    · rw [hB_deg j (by omega), Polynomial.coeff_zero]; simpa using hp₁.subset h0
  obtain ⟨L₂, hL₂, hp₂, hl₂, hQB_mem⟩ := bivarMul_inSLP (D := S) hL₁ hQ_S hB_S
  have hQB_DK : BivarInSLP M (D + K) L₂ (Q * B) :=
    (hQB_mem.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
      refine bivar_ext fun j i ↦ ?_
      by_cases hj : j < D + K
      · by_cases hi : i < M
        · simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_mul,
            Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun pq _ ↦ ?_
          by_cases hp1 : pq.1 < S
          · by_cases hp2 : pq.2 < S
            · simp only [hp1, hp2, ↓reduceIte]
              refine Finset.sum_congr rfl fun ab hab ↦ ?_
              have hsab := Finset.mem_antidiagonal.mp hab
              simp [show ab.1 < M by omega, show ab.2 < M by omega]
            · simp [hp2, hB_deg pq.2 (by omega)]
          · simp [hp1, hQ_deg pq.1 (by omega)]
        · simp [hj, hi]
      · simp [hj])
  -- Step 3: `Rem := truncBivar M D (P - Q * B)`
  obtain ⟨L₃, hL₃, hp₃, hl₃, hRem_DK⟩ :=
    bivarSub_inSLP (D := D + K) hL₂ (hP.mono_list (hp₀.trans (hp₁.trans hp₂))) hQB_DK
  let Rem : Polynomial RT := truncBivar M D (P - Q * B)
  have hRem_tr : truncBivar M D Rem = Rem := truncBivar_idem M D _
  have hRem_mem : BivarInSLP M D L₃ Rem :=
    (hRem_DK.mono_deg (M₁ := M) (D₁ := D) le_rfl (by omega)).of_truncBivar_eq
      (truncBivar_idem M D (P - Q * B)).symm
  -- Verify `truncBivar M (D + K) (P - Q * B) = Rem` via reversal identity
  have hhigh_zero : ∀ j, D ≤ j → j < D + K → ∀ i < M, ((P - Q * B).coeff j).coeff i = 0 := by
    have hrev_sub : revPoly (D + K - 1) (P - Q * B) =
        revPoly (D + K - 1) P - revPoly (K - 1) Q * revPoly D B := by
      have h1 : revPoly (D + K - 1) (P - Q * B) =
          revPoly (D + K - 1) P - revPoly (D + K - 1) (Q * B) := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun r ↦ ?_)
        change (revPoly (D + K - 1) (P - Q * B)).coeff r =
          (revPoly (D + K - 1) P - revPoly (D + K - 1) (Q * B)).coeff r
        by_cases hr : r ≤ D + K - 1 <;> simp [hr]
      rw [h1, show D + K - 1 = (K - 1) + D by omega, revPoly_mul hQ_deg hB_deg]
    have hrevQ : revPoly (K - 1) Q = Qrev := revPoly_revPoly (fun r hr ↦ by
      dsimp only [Qrev, RT, R]
      rw [coeff_truncBivar]
      simp [show ¬ r < K by omega])
    have hrev_zero : truncBivar M K (revPoly (D + K - 1) (P - Q * B)) = 0 := by
      rw [hrev_sub, hrevQ, truncBivar_sub, ← truncBivar_mul_truncBivar M K Qrev (revPoly D B),
        truncBivar_idem, truncBivar_mul_truncBivar, mul_assoc,
        ← truncBivar_mul_truncBivar M K (revPoly (D + K - 1) P) (W * revPoly D B),
        hW_inv, truncBivar_mul_truncBivar, mul_one, sub_self]
    intro j hjD hjDK i hi
    let r := D + K - 1 - j
    have hr : r < K := by omega
    have hEq := congrArg (fun Z ↦ (Z.coeff r).coeff i) hrev_zero
    simp only [coeff_truncBivar, hr, ↓reduceIte, coeff_truncPoly, hi, coeff_revPoly,
      show r ≤ D + K - 1 by omega, Polynomial.coeff_zero] at hEq
    simpa [r, show D + K - 1 - (D + K - 1 - j) = j by omega] using hEq
  have hdiv : truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P := by
    refine bivar_ext fun j i ↦ ?_
    by_cases hj : j < D + K
    · by_cases hi : i < M
      · simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_add]
        by_cases hjD : j < D
        · simp [Rem, hjD, hi]
        · have hz := hhigh_zero j (by omega) hj i hi
          simp only [Polynomial.coeff_sub, sub_eq_zero] at hz
          simp [Rem, hjD, hz]
      · simp [hj, hi]
    · simp [hj]
  refine ⟨Q, Rem, L₃, hL₃, hp₀.trans (hp₁.trans (hp₂.trans hp₃)), ?_,
    hQ_mem.mono_list (hp₂.trans hp₃),
    hRem_mem, hQ_tr, hRem_tr, hdiv⟩
  dsimp only [S] at hl₁ hl₂
  have h2mul : 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) =
      polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) +
      polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) := by ring
  omega

/-- Binary powering in `(R[t]/(t^M))[Y]`: given `P` of `Y`-degree `≤ d` present in `L` and `1 ≤ e`,
computes `truncBivar M (d * e + 1) (P ^ e)` in
`O((Nat.log 2 e + 1) * M(M) * M(d * e + 1))` gates. -/
theorem bivarPow_inSLP {F : Type*} [Field F] [CharZero F] {σ : Type*} {n M d e : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (he : 1 ≤ e)
    {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP_deg : ∀ j > d, P.coeff j = 0) (hP : BivarInSLP M (d + 1) L P) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length + 1 +
        (2 * Nat.log 2 e) * (1 + polyMulComplexity F (d * e + 1) * (1 + polyMulComplexity F M)) ∧
      BivarInSLP M (d * e + 1) L' (P ^ e) := by
  classical
  let D := d * e + 1
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have hP_D : BivarInSLP M D L₀ P := fun j _ i hi ↦ by
    by_cases hjd : j < d + 1
    · exact hp₀.subset (hP j hjd i hi)
    · rw [hP_deg j (by omega), Polynomial.coeff_zero]; simpa using h0
  have hpow_deg : ∀ k : ℕ, ∀ j > d * k, (P ^ k).coeff j = 0 := by
    intro k
    induction k with
    | zero => intro j hj; simp [Polynomial.coeff_one, show j ≠ 0 by omega]
    | succ k ih =>
      intro j hj
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hs := Finset.mem_antidiagonal.mp hpq
      by_cases h1 : d * k < pq.1
      · rw [ih pq.1 h1, zero_mul]
      · rw [hP_deg pq.2 (by nlinarith), mul_zero]
  have hmul_pow : ∀ (a b : ℕ), a + b ≤ e → ∀ (La : List (MvPolynomial σ F)),
      IsArithSLPFrom n x La → BivarInSLP M D La (P ^ a) → BivarInSLP M D La (P ^ b) →
      ∃ Lb, IsArithSLPFrom n x Lb ∧ La <+: Lb ∧
        Lb.length ≤ La.length + 1 + polyMulComplexity F D * (1 + polyMulComplexity F M) ∧
        BivarInSLP M D Lb (P ^ (a + b)) := by
    intro a b hab La hLa hPa hPb
    obtain ⟨Lb, hLb, hpb, hlb, hm⟩ := bivarMul_inSLP (D := D) hLa hPa hPb
    refine ⟨Lb, hLb, hpb, hlb, (hm.mono_deg le_rfl (by omega)).of_truncBivar_eq ?_⟩
    rw [pow_add]
    refine bivar_ext fun j i ↦ ?_
    by_cases hj : j < D
    · by_cases hi : i < M
      · simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_mul,
          Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun pq hpq ↦ ?_
        have hspq := Finset.mem_antidiagonal.mp hpq
        simp only [show pq.1 < D by omega, show pq.2 < D by omega, ↓reduceIte]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        have hsuv := Finset.mem_antidiagonal.mp huv
        simp [show uv.1 < M by omega, show uv.2 < M by omega]
      · simp [hj, hi]
    · simp [hj]
  let mulCost := 1 + polyMulComplexity F D * (1 + polyMulComplexity F M)
  have hrec : ∀ k : ℕ, 1 ≤ k → k ≤ e →
      ∃ L', IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧
        L'.length ≤ L₀.length + (2 * Nat.log 2 k) * mulCost ∧
        BivarInSLP M D L' (P ^ k) := by
    intro k
    induction k using Nat.binaryRecFromOne with
    | zero => intro h; omega
    | one => intro _ _; exact ⟨L₀, hL₀, List.prefix_refl L₀, by simp, by simpa using hP_D⟩
    | bit b k hk ih =>
      intro _ hke
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hkle : k ≤ e := by
        have : 2 * k ≤ Nat.bit b k := by cases b <;> simp [Nat.bit]
        omega
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih hk1 hkle
      have h2k : k + k ≤ e := by
        have : 2 * k ≤ Nat.bit b k := by cases b <;> simp [Nat.bit]
        omega
      obtain ⟨L₂, hL₂, hp₂, hl₂, hsq⟩ := hmul_pow k k h2k L₁ hL₁ hm₁ hm₁
      have hlog : Nat.log 2 (Nat.bit b k) = Nat.log 2 k + 1 := Nat.log_two_bit hk
      cases b with
      | false =>
        have hbit : Nat.bit false k = k + k := by simp [Nat.bit]; omega
        refine ⟨L₂, hL₂, hp₁.trans hp₂, ?_, hbit ▸ hsq⟩
        rw [hlog, show 2 * (Nat.log 2 k + 1) = 2 * Nat.log 2 k + 2 by omega, Nat.add_mul]
        dsimp only [mulCost] at hl₁ hl₂ ⊢; omega
      | true =>
        have hbit : Nat.bit true k = (k + k) + 1 := by simp [Nat.bit]; omega
        obtain ⟨L₃, hL₃, hp₃, hl₃, hm₃⟩ := hmul_pow (k + k) 1 (by omega) L₂ hL₂ hsq
          (by simpa using hP_D.mono_list (hp₁.trans hp₂))
        refine ⟨L₃, hL₃, hp₁.trans (hp₂.trans hp₃), ?_, hbit ▸ hm₃⟩
        rw [hlog, show 2 * (Nat.log 2 k + 1) = 2 * Nat.log 2 k + 2 by omega, Nat.add_mul]
        dsimp only [mulCost] at hl₁ hl₂ hl₃ ⊢; omega
  obtain ⟨L', hL', hp', hl', hm'⟩ := hrec e he le_rfl
  exact ⟨L', hL', hp₀.trans hp', by dsimp only [mulCost, D] at hl' ⊢; omega, hm'⟩

end Cslib.Circuits.Arithmetic
