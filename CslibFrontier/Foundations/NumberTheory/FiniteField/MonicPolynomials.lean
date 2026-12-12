/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Tuple Indexing of Monic Polynomials over Finite Rings

This module provides a purely algebraic bijection between coefficient tuples `Fin n → R` and monic
polynomials of degree `n` over `R` (`monicOfTuple`), together with the finite set
`monicDegFinset R n` of all monic degree-`n` polynomials when `R` is finite.

## Main definitions

* `Cslib.NumberTheory.monicOfTuple`: the monic degree-`n` polynomial
  `X ^ n + ∑ j : Fin n, C (c j) * X ^ j.val`.
* `Cslib.NumberTheory.monicDegFinset`: the finite set of all monic degree-`n` polynomials over `R`.

## Main results

* `Cslib.NumberTheory.monic_and_natDegree_X_pow_add`: adding a polynomial of `natDegree < n` to
  `X ^ n` yields a monic polynomial of `natDegree = n`.
* `Cslib.NumberTheory.monicOfTuple_monic_and_deg`: `monicOfTuple n c` is monic of degree `n`.
* `Cslib.NumberTheory.monicOfTuple_coeff_lt`: lower coefficients of `monicOfTuple n c` equal `c`.
* `Cslib.NumberTheory.monicOfTuple_injective`: `monicOfTuple n` is injective on `Fin n → R`.
* `Cslib.NumberTheory.mem_monicDegFinset_iff`: `g ∈ monicDegFinset R n ↔ g.Monic ∧ g.natDegree = n`.
* `Cslib.NumberTheory.monicDegFinset_zero`: `monicDegFinset R 0 = {1}`.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

section MonicPolys

variable {R : Type*} [CommRing R]

/-- Adding a polynomial of degree `< n` to `X ^ n` yields a monic polynomial of degree `n`. -/
theorem monic_and_natDegree_X_pow_add [Nontrivial R]
    {n : ℕ} {P : R[X]} (hP : P.natDegree < n) :
    (X ^ n + P).Monic ∧ (X ^ n + P).natDegree = n := by
  have hdeg : (X ^ n + P).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, coeff_add, coeff_X_pow, ite_eq_left rfl,
    coeff_eq_zero_of_natDegree_lt hP, add_zero]

/-- The monic degree-`n` polynomial `X ^ n + ∑ j : Fin n, C (c j) * X ^ j` built from a coefficient
tuple `c : Fin n → R`. -/
@[expose] noncomputable def monicOfTuple (n : ℕ) (c : Fin n → R) : R[X] :=
  X ^ n + ∑ j : Fin n, C (c j) * X ^ j.val

/-- `monicOfTuple n c` is monic of `natDegree = n`. -/
theorem monicOfTuple_monic_and_deg [Nontrivial R] (n : ℕ) (c : Fin n → R) :
    (monicOfTuple n c).Monic ∧ (monicOfTuple n c).natDegree = n := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [monicOfTuple]
  · refine monic_and_natDegree_X_pow_add ?_
    have hle : (∑ j : Fin n, C (c j) * X ^ j.val).natDegree ≤ n - 1 :=
      natDegree_sum_le_of_forall_le univ _ fun j _ =>
        (natDegree_C_mul_X_pow_le (c j) j.val).trans (Nat.le_sub_one_of_lt j.isLt)
    omega

/-- For `k < n`, the `k`-th coefficient of `monicOfTuple n c` is `c ⟨k, hk⟩`. -/
theorem monicOfTuple_coeff_lt {n : ℕ} (c : Fin n → R) {k : ℕ} (hk : k < n) :
    (monicOfTuple n c).coeff k = c ⟨k, hk⟩ := by
  dsimp only [monicOfTuple]
  rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff,
    sum_eq_single ⟨k, hk⟩]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro j _ hj
    have hne : k ≠ j.val := fun hv => hj (Fin.ext hv.symm)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · intro hnot
    exact absurd (mem_univ _) hnot

private theorem eq_monicOfTuple_of_monic_deg [Nontrivial R]
    {n : ℕ} {g : R[X]} (hmon : g.Monic) (hdeg : g.natDegree = n) :
    g = monicOfTuple n (fun j => g.coeff j.val) := by
  ext k
  rcases lt_trichotomy k n with hlt | heq | hgt
  · rw [monicOfTuple_coeff_lt _ hlt]
  · subst heq
    have h1 := monicOfTuple_monic_and_deg k (fun j => g.coeff j.val)
    have hc1 : g.coeff k = 1 := hdeg ▸ hmon.coeff_natDegree
    have hc2 : (monicOfTuple k (fun j => g.coeff j.val)).coeff k = 1 := by
      have hcoeff := h1.1.coeff_natDegree
      rwa [h1.2] at hcoeff
    rw [hc1, hc2]
  · have h1 := (monicOfTuple_monic_and_deg n (fun j => g.coeff j.val)).2
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt),
      coeff_eq_zero_of_natDegree_lt (h1.symm ▸ hgt)]

/-- `monicOfTuple n` is injective on coefficient tuples `Fin n → R`. -/
theorem monicOfTuple_injective (n : ℕ) :
    Function.Injective (monicOfTuple (R := R) n) := by
  intro c₁ c₂ heq
  funext j
  have h := congrArg (fun P : R[X] => P.coeff j.val) heq
  rwa [monicOfTuple_coeff_lt c₁ j.isLt, monicOfTuple_coeff_lt c₂ j.isLt] at h

end MonicPolys

/-- Finite set of all monic polynomials of degree `n` over a finite commutative ring `R`. -/
@[expose] noncomputable def monicDegFinset (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (n : ℕ) : Finset R[X] :=
  (univ : Finset (Fin n → R)).image (monicOfTuple n)

/-- Membership in `monicDegFinset R n` characterizes monic polynomials of degree `n`. -/
theorem mem_monicDegFinset_iff {R : Type*} [CommRing R] [Nontrivial R] [Fintype R]
    [DecidableEq R] {n : ℕ} {g : R[X]} :
    g ∈ monicDegFinset R n ↔ g.Monic ∧ g.natDegree = n := by
  simp only [monicDegFinset, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ monicOfTuple_monic_and_deg n c,
    fun ⟨hm, hd⟩ => ⟨fun j => g.coeff j.val, (eq_monicOfTuple_of_monic_deg hm hd).symm⟩⟩

/-- The degree-`0` monic polynomial set is `{1}`. -/
theorem monicDegFinset_zero (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    monicDegFinset R 0 = {1} := by
  dsimp only [monicDegFinset]
  have huniv0 : (univ : Finset (Fin 0 → R)) = {Fin.elim0} := by
    ext f
    simp [funext_iff]
  have hm0 : monicOfTuple (R := R) 0 Fin.elim0 = 1 := by simp [monicOfTuple]
  rw [huniv0, image_singleton, hm0]

end Cslib.NumberTheory
