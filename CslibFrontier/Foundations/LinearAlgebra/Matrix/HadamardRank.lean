/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DisjMod2RankSeparation
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Hadamard-product, outer-product, and finite-sum matrix rank bounds

Elementary submultiplicativity and subadditivity inequalities for `Matrix.rank` over a field `K`.
`Cslib.ForMathlib.Matrix.rank_hadamard_le` is re-exported from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.DisjMod2RankSeparation`; this module adds:

* `Matrix.rank_outer_le_one`: every outer-product matrix `i, j ↦ u i * v j` has rank at most `1`.
* `Matrix.rank_finset_sum_le`: `(∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank`.
-/

namespace Matrix

variable {K : Type*} [Field K]

/-- Every outer-product matrix `i, j ↦ u i * v j` has rank at most `1`. -/
public theorem rank_outer_le_one {α β : Type*} [Finite β]
    (u : α → K) (v : β → K) : (Matrix.of fun i j => u i * v j).rank ≤ 1 := by
  let A : Matrix α (Fin 1) K := Matrix.of fun i _ => u i
  let B : Matrix (Fin 1) β K := Matrix.of fun _ j => v j
  have h : (Matrix.of fun i j => u i * v j) = A * B := by
    ext i j
    simp only [A, B, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans
    ((Matrix.rank_le_card_width A).trans (by simp only [Fintype.card_fin, le_refl]))

/-- Subadditivity of matrix rank over finite sums. -/
public theorem rank_finset_sum_le {ι α β : Type*} [Finite β]
    (s : Finset ι) (A : ι → Matrix α β K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Matrix.rank_zero, le_refl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end Matrix

