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
import Mathlib.Tactic.ComputeDegree

/-!
# Tuple Indexing of Monic Polynomials over Finite Semirings

This module provides a purely algebraic bijection between coefficient tuples `Fin n → R` and monic
polynomials of degree `n` over `R` (`monicOfTuple`), together with the finite set
`monicDegFinset R n` of all monic degree-`n` polynomials when `R` is finite.

## Main definitions

* `Cslib.NumberTheory.monicOfTuple`: the monic degree-`n` polynomial
  `X ^ n + ∑ j : Fin n, C (c j) * X ^ j.val`.
* `Cslib.NumberTheory.monicDegFinset`: the finite set of all monic degree-`n` polynomials over `R`.

## Main results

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

variable {R : Type*} [Semiring R]

/-- The monic degree-`n` polynomial `X ^ n + ∑ j : Fin n, C (c j) * X ^ j` built from a coefficient
tuple `c : Fin n → R`. -/
@[expose] noncomputable def monicOfTuple (n : ℕ) (c : Fin n → R) : R[X] :=
  X ^ n + ∑ j : Fin n, C (c j) * X ^ j.val

/-- `monicOfTuple n c` is monic of `natDegree = n`. -/
theorem monicOfTuple_monic_and_deg [Nontrivial R] (n : ℕ) (c : Fin n → R) :
    (monicOfTuple n c).Monic ∧ (monicOfTuple n c).natDegree = n := by
  have hlt : (∑ j : Fin n, C (c j) * X ^ j.val).degree < (n : WithBot ℕ) :=
    (degree_sum_le univ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ => by
      have := j.isLt
      compute_degree!
  refine ⟨monic_X_pow_add hlt, natDegree_eq_of_degree_eq_some ?_⟩
  rw [monicOfTuple, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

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

private theorem eq_monicOfTuple_of_monic_deg {n : ℕ} {g : R[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = n) :
    g = monicOfTuple n (fun j => g.coeff j.val) := by
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hdeg, sum_range_succ, add_comm]
  rw [← hdeg, coeff_natDegree, hmon.leadingCoeff, map_one, one_mul, hdeg, monicOfTuple,
    Fin.sum_univ_eq_sum_range (fun k => C (g.coeff k) * X ^ k) n]

/-- `monicOfTuple n` is injective on coefficient tuples `Fin n → R`. -/
theorem monicOfTuple_injective (n : ℕ) :
    Function.Injective (monicOfTuple (R := R) n) := by
  intro c₁ c₂ heq
  funext j
  have h := congrArg (fun P : R[X] => P.coeff j.val) heq
  rwa [monicOfTuple_coeff_lt c₁ j.isLt, monicOfTuple_coeff_lt c₂ j.isLt] at h

end MonicPolys

/-- Finite set of all monic polynomials of degree `n` over a finite semiring `R`. -/
@[expose] noncomputable def monicDegFinset (R : Type*) [Semiring R] [Fintype R] [DecidableEq R]
    (n : ℕ) : Finset R[X] :=
  (univ : Finset (Fin n → R)).image (monicOfTuple n)

/-- Membership in `monicDegFinset R n` characterizes monic polynomials of degree `n`. -/
theorem mem_monicDegFinset_iff {R : Type*} [Semiring R] [Nontrivial R] [Fintype R]
    [DecidableEq R] {n : ℕ} {g : R[X]} :
    g ∈ monicDegFinset R n ↔ g.Monic ∧ g.natDegree = n := by
  simp only [monicDegFinset, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ monicOfTuple_monic_and_deg n c,
    fun ⟨hm, hd⟩ => ⟨fun j => g.coeff j.val, (eq_monicOfTuple_of_monic_deg hm hd).symm⟩⟩

/-- The degree-`0` monic polynomial set is `{1}`. -/
theorem monicDegFinset_zero (R : Type*) [Semiring R] [Fintype R] [DecidableEq R] :
    monicDegFinset R 0 = {1} := by
  dsimp only [monicDegFinset]
  have huniv0 : (univ : Finset (Fin 0 → R)) = {Fin.elim0} := by
    ext f
    simp [funext_iff]
  have hm0 : monicOfTuple (R := R) 0 Fin.elim0 = 1 := by simp [monicOfTuple]
  rw [huniv0, image_singleton, hm0]

end Cslib.NumberTheory
