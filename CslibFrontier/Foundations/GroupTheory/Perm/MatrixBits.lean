/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, next to `Matrix.permMatrix`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The bits of a permutation matrix

The permutation matrix of `σ : Perm (Fin n)`, read in row-major order, is a bit string of length
`n * n` whose bit at `(i, j)` is `σ i = j` (`Equiv.Perm.matrixBits`). Distinct permutations have
distinct matrices (`Equiv.Perm.matrixBits_injective`), and each matrix has `n` ones
(`Equiv.Perm.card_matrixBits`). As a graph on `Fin n × Fin n`, it is the perfect matching
`{(i, σ i)}`.

## Main definitions

* `Equiv.Perm.matrixBits`: the bits of the permutation matrix in row-major order.

## Main results

* `Equiv.Perm.matrixBits_finProdFinEquiv`: the bit at `(i, j)`.
* `Equiv.Perm.matrixBits_injective`: the matrix determines the permutation.
* `Equiv.Perm.card_matrixBits`: a permutation matrix has `n` ones.
-/

public section

open Finset

namespace Equiv.Perm

variable {n : ℕ}

/-- The bits of the permutation matrix of `σ` in row-major order: the bit at `(i, j)` is
`σ i = j`. -/
@[expose] def matrixBits (σ : Perm (Fin n)) (z : Fin (n * n)) : Bool :=
  decide (σ (finProdFinEquiv.symm z).1 = (finProdFinEquiv.symm z).2)

/-- The bit of the permutation matrix at `(i, j)` is `σ i = j`. -/
@[simp] theorem matrixBits_finProdFinEquiv (σ : Perm (Fin n)) (i j : Fin n) :
    σ.matrixBits (finProdFinEquiv (i, j)) = decide (σ i = j) := by
  simp [matrixBits]

/-- The permutation matrix determines the permutation. -/
theorem matrixBits_injective : Function.Injective (matrixBits (n := n)) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  have := congrFun h (finProdFinEquiv (i, σ i))
  simp only [matrixBits_finProdFinEquiv, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

/-- A permutation matrix has `n` ones. -/
theorem card_matrixBits (σ : Perm (Fin n)) : #{z | σ.matrixBits z = true} = n := by
  rw [Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp

end Equiv.Perm
