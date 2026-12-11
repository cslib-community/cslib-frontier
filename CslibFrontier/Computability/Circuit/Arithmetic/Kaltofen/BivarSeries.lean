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

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring

/-!
# Truncated Bivariate Power-Series Arithmetic and Barrett Division Circuits

This module builds straight-line programs (`Cslib.Circuits.Arithmetic.IsArithSLPFrom`) for truncated
univariate and bivariate polynomial arithmetic over $(R[t]/(t^M))[Y]$, where
$R = F[X_1, \dots, X_n]$ over an infinite integral domain $F$:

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

/-- Every constant bivariate polynomial `P` (whose `(t, Y)` coefficients all lie in `F`) can be
materialized into `L` in at most `M * D` constant gates. -/
theorem bivarConst_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (P : Polynomial (Polynomial F)) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + M * D ∧
      BivarInSLP M D L' (P.map (Polynomial.mapRingHom MvPolynomial.C)) := by
  obtain ⟨L', hL', hp', hl', hm'⟩ :=
    bivarPointwise_inSLP (c := 1) hL (P.map (Polynomial.mapRingHom MvPolynomial.C))
      fun j _ i _ La hLa _ ↦ by
        obtain ⟨Lb, hLb, hpb, hlb, hca⟩ := hLa.extend_const ((P.coeff j).coeff i)
        exact ⟨Lb, hLb, hpb, by omega, by simpa [Polynomial.coeff_map] using hca⟩
  exact ⟨L', hL', hp', by simpa using hl', hm'⟩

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

/-- Helper to subtract two truncated bivariate polynomials in `1 + 2 * (M * D)` gates by emitting
`C (-1)` once, scaling `Q`, and adding to `P`. -/
theorem bivarSub_inSLP {F : Type*} [CommRing F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP : BivarInSLP M D L P) (hQ : BivarInSLP M D L Q) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + 1 + 2 * (M * D) ∧
      BivarInSLP M D L' (P - Q) := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hneg⟩ := bivarScale_inSLP hL (-1 : F) hQ
  obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := bivarAdd_inSLP hL₁ (hP.mono_list hp₁) hneg
  refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, hadd.of_truncBivar_eq ?_⟩
  congr 1
  rw [map_neg, map_one, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_neg, Polynomial.C_1]
  ring

private lemma sum_monomial_fin_eq {A : Type*} [Semiring A] {N : ℕ}
    (f : Fin (N + 1) → A) (g : ℕ → A)
    (hf : ∀ k : Fin (N + 1), f k = if k.val < N then g k.val else 0) :
    (∑ k : Fin (N + 1), Polynomial.monomial k.val (f k)) =
      ∑ k ∈ Finset.range N, Polynomial.monomial k (g k) := by
  classical
  ext d
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hf]
  by_cases hd : d < N
  · rw [Finset.sum_eq_single ⟨d, by omega⟩, Finset.sum_eq_single d]
    · simp [hd]
    · exact fun b _ hbd ↦ by simp [hbd]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hd) hnot
    · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · rw [Finset.sum_eq_zero fun b _ ↦ by
        by_cases hbd : b.val = d
        · simp [hbd, hd]
        · simp [hbd],
      Finset.sum_eq_zero fun b hb ↦ by
        have := Finset.mem_range.mp hb
        simp [show b ≠ d by omega]]

/-- Truncated univariate polynomial multiplication in `R[t]/(t^M)` (where `R = MvPolynomial σ F`):
appends at most `1 + polyMulComplexity F M` entries to `L`. -/
theorem polyTruncMul_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*} {n M : ℕ}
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
  rw [polyMulTarget_eq_coeff_mul,
    sum_monomial_fin_eq (fun j ↦ ab ⟨j.val, by omega⟩) (fun k ↦ p.coeff k) fun k ↦ by
      dsimp only [ab]
      by_cases hk : k.val < M
      · simp [hk]
      · simp [hk, show ¬ M + 1 ≤ k.val by omega],
    sum_monomial_fin_eq (fun j ↦ ab ⟨M + 1 + j.val, by omega⟩) (fun k ↦ q.coeff k) fun k ↦ by
      dsimp only [ab]
      by_cases hk : k.val < M
      · simp [hk, show ¬ M + 1 + k.val < M by omega,
          show M + 1 ≤ M + 1 + k.val ∧ M + 1 + k.val < M + 1 + M by omega]
      · simp [hk, show ¬ M + 1 + k.val < M by omega]]
  change (truncPoly M p * truncPoly M q).coeff i = (p * q).coeff i
  have htr := congrArg (fun r : Polynomial (MvPolynomial σ F) ↦ r.coeff i)
    (truncPoly_mul_truncPoly M p q)
  simpa [hi] using htr

/-- Truncated bivariate multiplication in `(R[t]/(t^M))[Y]`: given `P` and `Q` of `Y`-degree `< D`
present in `L`, computes `truncBivar M (2 * D) (P * Q)` (in fact all `Y`-coefficients `< 2 * D + 1`
of `truncBivar M D P * truncBivar M D Q`) in at most
`1 + polyMulComplexity F D * (1 + polyMulComplexity F M)` gates. -/
theorem bivarMul_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*} {n M D : ℕ}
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
      have hstep : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧
          L₂.length ≤ L₁.length + (1 + polyMulComplexity F M) ∧
          ∀ i < M, ((Program.gate prog ⟨op, wires⟩).trace
            (arithInterpretationWith F (algebraMap F RT)) inp
              (.gate (Fin.last g))).coeff i ∈ L₂ := by
        cases op with
        | const a =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          refine ⟨L₂, hL₂, hp₂, by omega, fun i _ ↦ ?_⟩
          rw [Program.trace_gate_last]
          change (Polynomial.C (MvPolynomial.C a)).coeff i ∈ L₂
          cases i with
          | zero => simpa using hca
          | succ _ => simpa using hp₂.subset (hp₁.subset h0)
        | add =>
          let tr := prog.trace (arithInterpretationWith F (algebraMap F RT)) inp
          obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ := hL₁.extend_add_family
            (fun i : Fin M ↦ (tr (wires 0)).coeff i.val)
            (fun i : Fin M ↦ (tr (wires 1)).coeff i.val)
            (fun i ↦ htr₁ (wires 0) i.val i.isLt) (fun i ↦ htr₁ (wires 1) i.val i.isLt)
          refine ⟨L₂, hL₂, hp₂, by omega, fun i hi ↦ ?_⟩
          rw [Program.trace_gate_last]
          change (tr (wires 0) + tr (wires 1)).coeff i ∈ L₂
          rw [Polynomial.coeff_add]
          exact hm₂ ⟨i, hi⟩
        | mul =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ :=
            polyTruncMul_inSLP hL₁ (htr₁ (wires 0)) (htr₁ (wires 1))
          refine ⟨L₂, hL₂, hp₂, by omega, fun i hi ↦ ?_⟩
          rw [Program.trace_gate_last]
          exact hm₂ i hi
      obtain ⟨L₂, hL₂, hp₂, hl₂, hlast⟩ := hstep
      refine ⟨L₂, hL₂, hp₁.trans hp₂, ?_, fun w i hi ↦ ?_⟩
      · rw [Nat.succ_mul]
        omega
      · cases w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc]
          exact hp₂.subset (htr₁ w' i hi)
        | last => exact hlast i hi
  obtain ⟨L', hL', hp', hl', htr'⟩ := hsim cY.program
  refine ⟨L', hL', hp₀.trans hp', by rw [hcY_sz] at hl'; omega, fun j hj i hi ↦ ?_⟩
  have hev := htr' (cY.outputs ⟨j, hj⟩) i hi
  change (cY.eval (arithInterpretationWith F (algebraMap F RT)) inp ⟨j, hj⟩).coeff i ∈ L' at hev
  rw [hcY_alg] at hev
  suffices h : polyMulTarget RT D inp ⟨j, hj⟩ =
      (truncBivar M D P * truncBivar M D Q).coeff j by
    rwa [← h]
  rw [polyMulTarget_eq_coeff_mul,
    sum_monomial_fin_eq (fun k ↦ inp ⟨k.val, by omega⟩) (fun k ↦ truncPoly M (P.coeff k)) fun k ↦ by
      dsimp only [inp]
      by_cases hk : k.val < D
      · simp [hk]
      · simp [hk, show ¬ D + 1 ≤ k.val by omega],
    sum_monomial_fin_eq (fun k ↦ inp ⟨D + 1 + k.val, by omega⟩)
      (fun k ↦ truncPoly M (Q.coeff k)) fun k ↦ by
      dsimp only [inp]
      by_cases hk : k.val < D
      · simp [hk, show ¬ D + 1 + k.val < D by omega,
          show D + 1 ≤ D + 1 + k.val ∧ D + 1 + k.val < D + 1 + D by omega]
      · simp [hk, show ¬ D + 1 + k.val < D by omega]]
  rfl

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

private lemma revPoly_eq_reflect {A : Type*} [Semiring A] {N : ℕ} {P : Polynomial A}
    (hP : ∀ k > N, P.coeff k = 0) : revPoly N P = Polynomial.reflect N P := by
  ext j
  rw [coeff_revPoly, Polynomial.coeff_reflect]
  by_cases hj : j ≤ N
  · simp [hj]
  · simp [hj, Polynomial.revAt_eq_self_of_lt (by omega : N < j), hP j (by omega)]

theorem revPoly_revPoly {A : Type*} [Semiring A] {N : ℕ} {P : Polynomial A}
    (hP : ∀ k > N, P.coeff k = 0) : revPoly N (revPoly N P) = P := by
  rw [revPoly_eq_reflect (fun k hk ↦ by simp [show ¬ k ≤ N by omega]),
    revPoly_eq_reflect hP, Polynomial.reflect_reflect]

theorem revPoly_mul {A : Type*} [Semiring A] {N₁ N₂ : ℕ} {P Q : Polynomial A}
    (hP : ∀ k > N₁, P.coeff k = 0) (hQ : ∀ k > N₂, Q.coeff k = 0) :
    revPoly (N₁ + N₂) (P * Q) = revPoly N₁ P * revPoly N₂ Q := by
  have hP_deg : P.natDegree ≤ N₁ := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP
  have hQ_deg : Q.natDegree ≤ N₂ := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQ
  have hPQ : ∀ k > N₁ + N₂, (P * Q).coeff k = 0 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mp
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP_deg hQ_deg))
  rw [revPoly_eq_reflect hPQ, revPoly_eq_reflect hP, revPoly_eq_reflect hQ,
    Polynomial.reflect_mul P Q hP_deg hQ_deg]

/-- Reversal preserves `BivarInSLP` without adding any gates. -/
theorem bivarInSLP_revPoly {F : Type*} [CommSemiring F] {σ : Type*} {M N K : ℕ}
    {L : List (MvPolynomial σ F)} {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hKN : K ≤ N + 1) (hP : BivarInSLP M (N + 1) L P) :
    BivarInSLP M K L (revPoly N P) := by
  intro j hj i hi
  simp only [coeff_revPoly, show j ≤ N by omega, ↓reduceIte]
  exact hP (N - j) (by omega) i hi

private lemma bivarInSLP_pad_zero {F : Type*} [CommSemiring F] {σ : Type*} {M D₁ D₂ : ℕ}
    {L : List (MvPolynomial σ F)} {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (h0 : (0 : MvPolynomial σ F) ∈ L) (hP : BivarInSLP M D₁ L P)
    (hP_deg : ∀ j ≥ D₁, P.coeff j = 0) : BivarInSLP M D₂ L P := fun j _ i hi ↦ by
  by_cases hj : j < D₁
  · exact hP j hj i hi
  · rw [hP_deg j (by omega), Polynomial.coeff_zero]; simpa using h0

private lemma truncBivar_eq_of_coeff_zero {A : Type*} [Semiring A] {M D₀ D₁ D₂ : ℕ}
    (h₁ : D₀ ≤ D₁) (h₂ : D₀ ≤ D₂) {P : Polynomial (Polynomial A)}
    (hP_deg : ∀ j ≥ D₀, P.coeff j = 0) :
    truncBivar M D₁ P = truncBivar M D₂ P := by
  refine bivar_ext fun j i ↦ ?_
  by_cases hj : j < D₀
  · by_cases hi : i < M <;> simp [hi, show j < D₁ by omega, show j < D₂ by omega]
  · by_cases h1 : j < D₁ <;> by_cases h2 : j < D₂ <;> simp [h1, h2, hP_deg j (by omega)]

/-- Pure ring-level quadratic Newton step modulo `(t^M, Y^K)`: if
`W * U ≡ 1 (mod t^M, Y^{min r K})`, then
`W' = truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U))` satisfies
`W' * U ≡ 1 (mod t^M, Y^{min (2 * r) K})`. -/
theorem truncBivar_newton_step {A : Type*} [CommRing A] {M r K : ℕ}
    {W U : Polynomial (Polynomial A)}
    (hinv : truncBivar M (min r K) (W * U) = truncBivar M (min r K) 1) :
    truncBivar M (min (2 * r) K)
      (truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U)) * U) =
      truncBivar M (min (2 * r) K) 1 := by
  let W' := truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U))
  have hmin_le : min (2 * r) K ≤ K := min_le_right _ _
  have hinner : truncBivar M (min (2 * r) K) W' =
      truncBivar M (min (2 * r) K) (W * (2 - W * U)) := by
    rw [truncBivar_truncBivar_of_le hmin_le,
      ← truncBivar_mul_truncBivar M (min (2 * r) K) W (2 - _), truncBivar_sub,
      ← truncBivar_mul_truncBivar M (min (2 * r) K) (truncBivar M K W) (truncBivar M K U),
      truncBivar_truncBivar_of_le hmin_le, truncBivar_truncBivar_of_le hmin_le,
      truncBivar_mul_truncBivar, ← truncBivar_sub, truncBivar_mul_truncBivar]
  rw [← truncBivar_mul_truncBivar M (min (2 * r) K) W' U, hinner, truncBivar_mul_truncBivar]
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
        have hEq := congrArg (fun Z ↦ (Z.coeff d).coeff c) hinv
        simp only [coeff_truncBivar, hd, ↓reduceIte, coeff_truncPoly, hc] at hEq
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
      by_cases h1 : pq.1 < min r K
      · rw [hlow pq.1 h1 ab.1 (by omega), zero_mul]
      · rw [hlow pq.2 (by omega) ab.2 (by omega), mul_zero]
    · simp [hj, hi]
  · simp [hj]

/-- Quadratic Newton reciprocal in `(R[t]/(t^M))[Y]`: given `U` with `U.coeff 0 ≡ 1 (mod t^M)`
and `BivarInSLP M K L U`, computes `W` (`Y`-degree `< K`) with
`truncBivar M K (W * U) = truncBivar M K 1` in `O((Nat.log 2 K + 1) * M(M) * M(K))` gates. -/
theorem newtonInv_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*}
    {n M K : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (hK : 1 ≤ K) {U : Polynomial (Polynomial (MvPolynomial σ F))} (hU : BivarInSLP M K L U)
    (hU0 : ∀ i < M, (U.coeff 0).coeff i = if i = 0 then 1 else 0) :
    ∃ (W : Polynomial (Polynomial (MvPolynomial σ F))) (L' : List (MvPolynomial σ F)),
      IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        (Nat.log 2 K + 2) * (3 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) +
          3 * (M * K)) ∧
      BivarInSLP M K L' W ∧
      truncBivar M K W = W ∧
      truncBivar M K (W * U) = truncBivar M K 1 := by
  classical
  let R := MvPolynomial σ F
  let RT := Polynomial R
  let stepCost := 3 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) + 3 * (M * K)
  have hstep : ∀ (r : ℕ) (W : Polynomial RT) (La : List R),
      IsArithSLPFrom n x La → L <+: La → BivarInSLP M K La W →
      truncBivar M (min r K) (W * U) = truncBivar M (min r K) 1 →
      ∃ (W' : Polynomial RT) (Lb : List R),
        IsArithSLPFrom n x Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + stepCost ∧
        BivarInSLP M K Lb W' ∧ truncBivar M K W' = W' ∧
        truncBivar M (min (2 * r) K) (W' * U) = truncBivar M (min (2 * r) K) 1 := by
    intro r W La hLa hpa hW hWinv
    obtain ⟨L₁, hL₁, hp₁, hl₁, hWU⟩ := bivarMul_inSLP hLa hW (hU.mono_list hpa)
    obtain ⟨L₂, hL₂, hp₂, hl₂, htwo⟩ := bivarConst_inSLP hL₁ (Polynomial.C (Polynomial.C (2 : F)))
    have hWU_K : BivarInSLP M K L₂ (truncBivar M K W * truncBivar M K U) :=
      (hWU.mono_list hp₂).mono_deg le_rfl (by omega)
    obtain ⟨L₃, hL₃, hp₃, hl₃, hdiff⟩ := bivarSub_inSLP hL₂ htwo hWU_K
    obtain ⟨L₄, hL₄, hp₄, hl₄, hW'⟩ := bivarMul_inSLP hL₃
      (hW.mono_list (hp₁.trans (hp₂.trans hp₃))) hdiff
    have htwo_eq :
        ((Polynomial.C (Polynomial.C (2 : F))).map (Polynomial.mapRingHom MvPolynomial.C) :
          Polynomial RT) = 2 := by
      rw [Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, map_ofNat,
        Polynomial.C_ofNat, Polynomial.C_ofNat]
    let W' := truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U))
    refine ⟨W', L₄, hL₄, hp₁.trans (hp₂.trans (hp₃.trans hp₄)),
      by dsimp only [stepCost]; rw [two_mul, add_mul]; omega,
      (hW'.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
        rw [htwo_eq, truncBivar_mul_truncBivar, truncBivar_idem]),
      truncBivar_idem M K _, truncBivar_newton_step hWinv⟩
  obtain ⟨L₀, hL₀, hp₀, hl₀, hW₀⟩ := bivarConst_inSLP hL (1 : Polynomial (Polynomial F))
  let W₀ : Polynomial RT := truncBivar M K 1
  have hW₀_mem : BivarInSLP M K L₀ W₀ :=
    hW₀.of_truncBivar_eq (by rw [Polynomial.map_one, truncBivar_idem])
  have hW₀_inv : truncBivar M (min 1 K) (W₀ * U) = truncBivar M (min 1 K) 1 := by
    rw [min_eq_left hK, ← truncBivar_mul_truncBivar M 1 W₀ U,
      truncBivar_truncBivar_of_le hK, truncBivar_mul_truncBivar, one_mul]
    refine truncBivar_eq_of_coeff_eq fun j hj i hi ↦ ?_
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hU0 i hi, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_one]
  have hiter : ∀ s : ℕ, ∃ (W : Polynomial RT) (L' : List R),
      IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧ L'.length ≤ L₀.length + s * stepCost ∧
      BivarInSLP M K L' W ∧ truncBivar M K W = W ∧
      truncBivar M (min (2 ^ s) K) (W * U) = truncBivar M (min (2 ^ s) K) 1 := by
    intro s
    induction s with
    | zero => exact ⟨W₀, L₀, hL₀, List.prefix_refl L₀, by simp, hW₀_mem, truncBivar_idem M K 1,
        hW₀_inv⟩
    | succ s ih =>
      obtain ⟨W, La, hLa, hpa, hla, hWm, _, hWi⟩ := ih
      obtain ⟨W', Lb, hLb, hpb, hlb, hW'm, hW'tr, hW'i⟩ :=
        hstep (2 ^ s) W La hLa (hp₀.trans hpa) hWm hWi
      refine ⟨W', Lb, hLb, hpa.trans hpb, ?_, hW'm, hW'tr, by simpa [pow_succ'] using hW'i⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨W, L', hL', hp', hl', hWm, hWtr, hWi⟩ := hiter (Nat.log 2 K + 1)
  have hpow : K ≤ 2 ^ (Nat.log 2 K + 1) := (Nat.lt_pow_succ_log_self (by decide) K).le
  rw [min_eq_right hpow] at hWi
  refine ⟨W, L', hL', hp₀.trans hp', ?_, hWm, hWtr, hWi⟩
  rw [show Nat.log 2 K + 2 = Nat.log 2 K + 1 + 1 by omega, add_mul, one_mul]
  dsimp only [stepCost] at hl' ⊢
  omega

/-- Pure ring-level Barrett division-remainder identity modulo `(t^M, Y^{D+K})`: given `B` of
`Y`-degree `≤ D` and a reciprocal `W` of `revPoly D B` modulo `(t^M, Y^K)`, the quotient
`Q = revPoly (K - 1) (truncBivar M K (revPoly (D + K - 1) P * W))` and remainder
`Rem = truncBivar M D (P - Q * B)` satisfy
`truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P`. -/
theorem truncBivar_barrett_divRem {A : Type*} [CommRing A] {M D K : ℕ} (hK : 1 ≤ K)
    {B W P : Polynomial (Polynomial A)} (hB_deg : ∀ j > D, B.coeff j = 0)
    (hW_inv : truncBivar M K (W * revPoly D B) = truncBivar M K 1) :
    let Q := revPoly (K - 1) (truncBivar M K (revPoly (D + K - 1) P * W))
    let Rem := truncBivar M D (P - Q * B)
    truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P := by
  intro Q Rem
  let Qrev := truncBivar M K (revPoly (D + K - 1) P * W)
  have hQ_deg : ∀ j > K - 1, Q.coeff j = 0 := fun j hj ↦ by simp [Q, show ¬ j ≤ K - 1 by omega]
  have hrev_sub : revPoly (D + K - 1) (P - Q * B) =
      revPoly (D + K - 1) P - revPoly (K - 1) Q * revPoly D B := by
    have h1 : revPoly (D + K - 1) (P - Q * B) =
        revPoly (D + K - 1) P - revPoly (D + K - 1) (Q * B) := by
      ext r
      by_cases hr : r ≤ D + K - 1 <;> simp [hr]
    rw [h1, show D + K - 1 = (K - 1) + D by omega, revPoly_mul hQ_deg hB_deg]
  have hrevQ : revPoly (K - 1) Q = Qrev := revPoly_revPoly fun r hr ↦ by
    rw [coeff_truncBivar]
    simp [show ¬ r < K by omega]
  have hrev_zero : truncBivar M K (revPoly (D + K - 1) (P - Q * B)) = 0 := by
    rw [hrev_sub, hrevQ, truncBivar_sub, ← truncBivar_mul_truncBivar M K Qrev (revPoly D B),
      truncBivar_idem, truncBivar_mul_truncBivar, mul_assoc,
      ← truncBivar_mul_truncBivar M K (revPoly (D + K - 1) P) (W * revPoly D B),
      hW_inv, truncBivar_mul_truncBivar, mul_one, sub_self]
  refine bivar_ext fun j i ↦ ?_
  by_cases hj : j < D + K
  · by_cases hi : i < M
    · simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_add]
      by_cases hjD : j < D
      · simp [Rem, hjD, hi]
      · let r := D + K - 1 - j
        have hr : r < K := by omega
        have hEq := congrArg (fun Z ↦ (Z.coeff r).coeff i) hrev_zero
        simp only [coeff_truncBivar, hr, ↓reduceIte, coeff_truncPoly, hi, coeff_revPoly,
          show r ≤ D + K - 1 by omega, Polynomial.coeff_zero,
          show D + K - 1 - r = j by omega] at hEq
        simp only [Polynomial.coeff_sub, sub_eq_zero] at hEq
        simp [Rem, hjD, hEq]
    · simp [hj, hi]
  · simp [hj]

/-- Barrett Euclidean division and remainder in `(R[t]/(t^M))[Y]`: given `B` of `Y`-deg `≤ D`,
a precomputed reciprocal `W` of `revPoly D B` modulo `(t^M, Y^K)`, and `P`,
computes `Q` (`Y`-degree `< K`) and `Rem` (`Y`-degree `< D`) with
`truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P` in
`O(M(M) * M(max (D + 1) K))` gates. -/
theorem barrettDivRem_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*}
    {n M D K : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (hK : 1 ≤ K) {B W P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB : BivarInSLP M (D + 1) L B) (hW : BivarInSLP M K L W) (hP : BivarInSLP M (D + K) L P)
    (hW_inv : truncBivar M K (W * revPoly D B) = truncBivar M K 1) :
    ∃ (Q Rem : Polynomial (Polynomial (MvPolynomial σ F))) (L' : List (MvPolynomial σ F)),
      IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        4 + 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) +
          2 * (M * (D + K)) ∧
      BivarInSLP M K L' Q ∧ BivarInSLP M D L' Rem ∧
      truncBivar M K Q = Q ∧ truncBivar M D Rem = Rem ∧
      truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P := by
  classical
  let R := MvPolynomial σ F
  let RT := Polynomial R
  let S := max (D + 1) K
  have hrevP : BivarInSLP M K L (revPoly (D + K - 1) P) :=
    bivarInSLP_revPoly (by omega) (by simpa [show D + K - 1 + 1 = D + K by omega] using hP)
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have h0' : (0 : R) ∈ L₀ := by simpa using h0
  have hpad_S (Z : Polynomial RT) (hZ : BivarInSLP M K L Z) :
      BivarInSLP M S L₀ (truncBivar M K Z) :=
    bivarInSLP_pad_zero h0'
      ((hZ.mono_list hp₀).of_truncBivar_eq (truncBivar_idem M K Z).symm)
      (fun j hj ↦ by simp [show ¬ j < K by omega])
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
  have hQ_deg : ∀ j ≥ K, Q.coeff j = 0 := fun j hj ↦ by simp [Q, show ¬ j ≤ K - 1 by omega]
  have hQ_mem : BivarInSLP M K L₁ Q := by
    have h2 : BivarInSLP M K L₁ Qrev :=
      (hQW_mem.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
        rw [← truncBivar_mul_truncBivar M K, truncBivar_truncBivar_of_le (by omega : K ≤ S),
          truncBivar_truncBivar_of_le (by omega : K ≤ S), truncBivar_idem, truncBivar_idem,
          truncBivar_mul_truncBivar, truncBivar_idem])
    exact bivarInSLP_revPoly (by omega) (by simpa [show K - 1 + 1 = K by omega] using h2)
  have hQ_S : BivarInSLP M S L₁ Q := bivarInSLP_pad_zero (hp₁.subset h0') hQ_mem hQ_deg
  have hB_S : BivarInSLP M S L₁ B :=
    bivarInSLP_pad_zero (hp₁.subset h0') (hB.mono_list (hp₀.trans hp₁))
      (fun j hj ↦ hB_deg j (by omega))
  obtain ⟨L₂, hL₂, hp₂, hl₂, hQB_mem⟩ := bivarMul_inSLP (D := S) hL₁ hQ_S hB_S
  have hQB_DK : BivarInSLP M (D + K) L₂ (Q * B) :=
    (hQB_mem.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
      rw [truncBivar_eq_of_coeff_zero (D₀ := K) (D₁ := S) (D₂ := D + K) (by omega) (by omega)
          hQ_deg,
        truncBivar_eq_of_coeff_zero (D₀ := D + 1) (D₁ := S) (D₂ := D + K) (by omega) (by omega)
          (fun j hj ↦ hB_deg j (by omega)),
        truncBivar_mul_truncBivar])
  obtain ⟨L₃, hL₃, hp₃, hl₃, hRem_DK⟩ :=
    bivarSub_inSLP (D := D + K) hL₂ (hP.mono_list (hp₀.trans (hp₁.trans hp₂))) hQB_DK
  let Rem : Polynomial RT := truncBivar M D (P - Q * B)
  refine ⟨Q, Rem, L₃, hL₃, hp₀.trans (hp₁.trans (hp₂.trans hp₃)), ?_,
    hQ_mem.mono_list (hp₂.trans hp₃),
    (hRem_DK.mono_deg (M₁ := M) (D₁ := D) le_rfl (by omega)).of_truncBivar_eq
      (truncBivar_idem M D (P - Q * B)).symm,
    hQ_tr, truncBivar_idem M D _, truncBivar_barrett_divRem hK hB_deg hW_inv⟩
  dsimp only [S] at hl₁ hl₂
  rw [two_mul, add_mul]
  omega

/-- Binary powering in `(R[t]/(t^M))[Y]`: given `P` of `Y`-degree `≤ d` present in `L` and `1 ≤ e`,
computes `truncBivar M (d * e + 1) (P ^ e)` in
`O((Nat.log 2 e + 1) * M(M) * M(d * e + 1))` gates. -/
theorem bivarPow_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*}
    {n M d e : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (he : 1 ≤ e) {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP_deg : ∀ j > d, P.coeff j = 0) (hP : BivarInSLP M (d + 1) L P) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length + 1 +
        (2 * Nat.log 2 e) * (1 + polyMulComplexity F (d * e + 1) * (1 + polyMulComplexity F M)) ∧
      BivarInSLP M (d * e + 1) L' (P ^ e) := by
  classical
  let D := d * e + 1
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have hP_D : BivarInSLP M D L₀ P :=
    bivarInSLP_pad_zero (by simpa using h0) (hP.mono_list hp₀) (fun j hj ↦ hP_deg j (by omega))
  have hmul_pow : ∀ (a b : ℕ), ∀ (La : List (MvPolynomial σ F)),
      IsArithSLPFrom n x La → BivarInSLP M D La (P ^ a) → BivarInSLP M D La (P ^ b) →
      ∃ Lb, IsArithSLPFrom n x Lb ∧ La <+: Lb ∧
        Lb.length ≤ La.length + 1 + polyMulComplexity F D * (1 + polyMulComplexity F M) ∧
        BivarInSLP M D Lb (P ^ (a + b)) := by
    intro a b La hLa hPa hPb
    obtain ⟨Lb, hLb, hpb, hlb, hm⟩ := bivarMul_inSLP (D := D) hLa hPa hPb
    exact ⟨Lb, hLb, hpb, hlb, (hm.mono_deg le_rfl (by omega)).of_truncBivar_eq
      (by rw [pow_add, truncBivar_mul_truncBivar])⟩
  let mulCost := 1 + polyMulComplexity F D * (1 + polyMulComplexity F M)
  have hrec : ∀ k : ℕ, 1 ≤ k →
      ∃ L', IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧
        L'.length ≤ L₀.length + (2 * Nat.log 2 k) * mulCost ∧
        BivarInSLP M D L' (P ^ k) := by
    intro k
    induction k using Nat.binaryRecFromOne with
    | zero => intro h; omega
    | one => intro _; exact ⟨L₀, hL₀, List.prefix_refl L₀, by simp, by simpa using hP_D⟩
    | bit b k hk ih =>
      intro _
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih (Nat.pos_of_ne_zero hk)
      obtain ⟨L₂, hL₂, hp₂, hl₂, hsq⟩ := hmul_pow k k L₁ hL₁ hm₁ hm₁
      have hlog : Nat.log 2 (Nat.bit b k) = Nat.log 2 k + 1 := Nat.log_two_bit hk
      cases b with
      | false =>
        have hbit : Nat.bit false k = k + k := by
          simp [Nat.bit]
          omega
        refine ⟨L₂, hL₂, hp₁.trans hp₂, ?_, hbit ▸ hsq⟩
        rw [hlog, show 2 * (Nat.log 2 k + 1) = 2 * Nat.log 2 k + 2 by omega, Nat.add_mul]
        dsimp only [mulCost] at hl₁ hl₂ ⊢
        omega
      | true =>
        have hbit : Nat.bit true k = (k + k) + 1 := by
          simp [Nat.bit]
          omega
        obtain ⟨L₃, hL₃, hp₃, hl₃, hm₃⟩ := hmul_pow (k + k) 1 L₂ hL₂ hsq
          (by simpa using hP_D.mono_list (hp₁.trans hp₂))
        refine ⟨L₃, hL₃, hp₁.trans (hp₂.trans hp₃), ?_, hbit ▸ hm₃⟩
        rw [hlog, show 2 * (Nat.log 2 k + 1) = 2 * Nat.log 2 k + 2 by omega, Nat.add_mul]
        dsimp only [mulCost] at hl₁ hl₂ hl₃ ⊢
        omega
  obtain ⟨L', hL', hp', hl', hm'⟩ := hrec e he
  exact ⟨L', hL', hp₀.trans hp', by dsimp only [mulCost, D] at hl' ⊢; omega, hm'⟩

/-- Non-vacuity check over the non-field infinite integral domain `ℤ`: quadratic Newton inversion on
the non-constant, `t`-dependent unit `revPoly 1 (Y + (1 + t)) = 1 + (1 + t) * Y` modulo
`(t^2, Y^2)`, followed by Barrett division of `P = Y^2 + t` by `B = Y + (1 + t)` modulo
`(t^2, Y^3)`, yields the expected reciprocal and remainder (`Rem ≡ 1 + 3t (mod t^2)`). -/
private example :
    let B : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)) :=
      Polynomial.X + Polynomial.C (1 + Polynomial.X)
    let P : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)) :=
      Polynomial.X ^ 2 + Polynomial.C Polynomial.X
    ∃ (W Q Rem : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)))
      (L' : List (MvPolynomial (Fin 1) ℤ)),
      IsArithSLPFrom 1 id L' ∧
      BivarInSLP 2 2 L' W ∧ BivarInSLP 2 2 L' Q ∧ BivarInSLP 2 1 L' Rem ∧
      truncBivar 2 2 (W * revPoly 1 B) = truncBivar 2 2 1 ∧
      truncBivar 2 3 (Q * B + Rem) = truncBivar 2 3 P ∧
      (W.coeff 1).coeff 1 = -1 ∧ (Rem.coeff 0).coeff 0 = 1 ∧ (Rem.coeff 0).coeff 1 = 3 := by
  intro B P
  let B₀ : Polynomial (Polynomial ℤ) := Polynomial.X + Polynomial.C (1 + Polynomial.X)
  let P₀ : Polynomial (Polynomial ℤ) := Polynomial.X ^ 2 + Polynomial.C Polynomial.X
  obtain ⟨L₁, hL₁, _, _, hB₁⟩ := bivarConst_inSLP (M := 2) (D := 2) (isArithSLPFrom_inputs 1 id) B₀
  obtain ⟨L₂, hL₂, hp₂, _, hP₂⟩ := bivarConst_inSLP (M := 2) (D := 3) hL₁ P₀
  rw [show B₀.map (Polynomial.mapRingHom (MvPolynomial.C : ℤ →+* _)) = B by simp [B₀, B]] at hB₁
  rw [show P₀.map (Polynomial.mapRingHom (MvPolynomial.C : ℤ →+* _)) = P by simp [P₀, P]] at hP₂
  have hB₂ : BivarInSLP 2 2 L₂ B := hB₁.mono_list hp₂
  have hB_deg : ∀ j > 1, B.coeff j = 0 := fun j hj ↦ by
    rcases j with _ | _ | j
    · omega
    · omega
    · simp [B, Polynomial.coeff_X_of_ne_one (by omega : j + 2 ≠ 1), Polynomial.coeff_one]
  have hrevB : revPoly 1 B = 1 + Polynomial.C (1 + Polynomial.X) * Polynomial.X := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    rcases j with _ | _ | j
    · simp [B, Polynomial.coeff_one]
    · simp [B, Polynomial.coeff_one, Polynomial.coeff_mul_X]
    · simp [B, Polynomial.coeff_one, Polynomial.coeff_mul_X, show ¬ j + 2 ≤ 1 by omega]
  have hU0 : ∀ i < 2, ((revPoly 1 B).coeff 0).coeff i = if i = 0 then 1 else 0 := fun i _ ↦ by
    rw [hrevB]; simp [Polynomial.coeff_one]
  obtain ⟨W, L₃, hL₃, hp₃, _, hWm, _, hWinv⟩ :=
    newtonInv_inSLP (M := 2) (K := 2) hL₂ (by decide) (bivarInSLP_revPoly le_rfl hB₂) hU0
  obtain ⟨Q, Rem, L₄, hL₄, hp₄, _, hQm, hRm, hQtr, hRtr, hdiv⟩ :=
    barrettDivRem_inSLP (M := 2) (D := 1) (K := 2) hL₃ (by decide) hB_deg
      (hB₂.mono_list hp₃) hWm (hP₂.mono_list hp₃) hWinv
  have h1X (q : Polynomial (MvPolynomial (Fin 1) ℤ)) :
      (q * (1 + Polynomial.X)).coeff 0 = q.coeff 0 ∧
      (q * (1 + Polynomial.X)).coeff 1 = q.coeff 1 + q.coeff 0 :=
    ⟨by rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, add_zero],
      by rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X q 0]⟩
  have hW_c (j : ℕ) (hj : j < 2) (i : ℕ) (hi : i < 2) :
      ((W + W * Polynomial.C (1 + Polynomial.X) * Polynomial.X).coeff j).coeff i =
        ((1 : Polynomial (Polynomial _)).coeff j).coeff i := by
    have h := congrArg (fun Z ↦ (Z.coeff j).coeff i) hWinv
    rw [hrevB, mul_add, mul_one, ← mul_assoc] at h
    simpa [hj, hi] using h
  have hW00 : (W.coeff 0).coeff 0 = 1 := by simpa using hW_c 0 (by decide) 0 (by decide)
  have hW01 : (W.coeff 0).coeff 1 = 0 := by
    simpa [Polynomial.coeff_one] using hW_c 0 (by decide) 1 (by decide)
  have hW11 : (W.coeff 1).coeff 1 = -1 := by
    have h := hW_c 1 (by decide) 1 (by decide)
    rw [Polynomial.coeff_add, Polynomial.coeff_mul_X _ 0, Polynomial.coeff_mul_C,
      Polynomial.coeff_add, (h1X _).2, hW00, hW01, zero_add] at h
    simp only [Polynomial.coeff_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      Polynomial.coeff_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hD_c (j : ℕ) (hj : j < 3) (i : ℕ) (hi : i < 2) :
      ((Q * Polynomial.X).coeff j).coeff i + (Q.coeff j * (1 + Polynomial.X)).coeff i +
        (Rem.coeff j).coeff i = (P.coeff j).coeff i := by
    have h := congrArg (fun Z ↦ (Z.coeff j).coeff i) hdiv
    simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi] at h
    rw [show Q * B = Q * Polynomial.X + Q * Polynomial.C (1 + Polynomial.X) by
      simp [B, mul_add]] at h
    simpa only [Polynomial.coeff_add, Polynomial.coeff_mul_C] using h
  have hR_hi : ∀ j ≥ 1, Rem.coeff j = 0 := fun j hj ↦ by
    rw [← hRtr, coeff_truncBivar, ite_eq_right (by omega)]
  have hQ_hi : ∀ j ≥ 2, Q.coeff j = 0 := fun j hj ↦ by
    rw [← hQtr, coeff_truncBivar, ite_eq_right (by omega)]
  have hQ10 : (Q.coeff 1).coeff 0 = 1 := by
    have h := hD_c 2 (by decide) 0 (by decide)
    rw [Polynomial.coeff_mul_X _ 1, hQ_hi 2 (by decide), hR_hi 2 (by decide)] at h
    simpa [P] using h
  have hQ11 : (Q.coeff 1).coeff 1 = 0 := by
    have h := hD_c 2 (by decide) 1 (by decide)
    rw [Polynomial.coeff_mul_X _ 1, hQ_hi 2 (by decide), hR_hi 2 (by decide)] at h
    simpa [P, Polynomial.coeff_one] using h
  have hQ00 : (Q.coeff 0).coeff 0 = -1 := by
    have h := hD_c 1 (by decide) 0 (by decide)
    rw [Polynomial.coeff_mul_X _ 0, hR_hi 1 (by decide), (h1X _).1, hQ10] at h
    simpa [P, eq_neg_iff_add_eq_zero] using h
  have hQ01 : (Q.coeff 0).coeff 1 = -1 := by
    have h := hD_c 1 (by decide) 1 (by decide)
    rw [Polynomial.coeff_mul_X _ 0, hR_hi 1 (by decide), (h1X _).2, hQ10, hQ11] at h
    simpa [P, eq_neg_iff_add_eq_zero] using h
  have hR00 : (Rem.coeff 0).coeff 0 = 1 := by
    have h := hD_c 0 (by decide) 0 (by decide)
    rw [Polynomial.coeff_mul_X_zero, (h1X _).1, hQ00] at h
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      OfNat.zero_ne_ofNat, ↓reduceIte, zero_add, Polynomial.coeff_X_zero, Polynomial.coeff_zero]
      at h
    rw [show (Rem.coeff 0).coeff 0 = (-1 + (Rem.coeff 0).coeff 0) + 1 by ring, h]; ring
  have hR01 : (Rem.coeff 0).coeff 1 = 3 := by
    have h := hD_c 0 (by decide) 1 (by decide)
    rw [Polynomial.coeff_mul_X_zero, (h1X _).2, hQ00, hQ01] at h
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      OfNat.zero_ne_ofNat, ↓reduceIte, zero_add, Polynomial.coeff_X_one, Polynomial.coeff_zero]
      at h
    rw [show (Rem.coeff 0).coeff 1 = (-1 + -1 + (Rem.coeff 0).coeff 1) + 2 by ring, h]; ring
  exact ⟨W, Q, Rem, L₄, hL₄, hWm.mono_list hp₄, hQm, hRm, hWinv, hdiv, hW11, hR00, hR01⟩

end Cslib.Circuits.Arithmetic
