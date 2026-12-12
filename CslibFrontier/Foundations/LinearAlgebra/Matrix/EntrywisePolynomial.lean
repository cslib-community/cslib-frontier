/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.AlonPerturbedIdentityAndXorSplitting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Rank after applying a polynomial to each entry

The space of monomials in `r` variables of degree **at most** `d` has size
`(r + d).choose d`. For a rank-`r` matrix, sum the homogeneous Hadamard-power bounds
to get the same bound on the rank after entrywise polynomial evaluation.

## Main results

* `Matrix.rank_map_eval_le_choose`: entrywise polynomial evaluation of degree at most `d`
  produces a matrix of rank at most `(M.rank + d).choose d`.
-/

namespace Matrix

/-- Applying a polynomial of degree at most `d` entrywise to a rank-`r` matrix gives rank
at most `(r + d).choose d`, including when the polynomial is constant or the matrix is zero. -/
public theorem rank_map_eval_le_choose {K α β : Type*} [Field K] [Finite β]
    (M : Matrix α β K) (p : Polynomial K) {d : ℕ} (hp : p.natDegree ≤ d) :
    (M.map fun x => p.eval x).rank ≤ (M.rank + d).choose d := by
  have h : (M.map fun x => p.eval x) =
      ∑ k ∈ Finset.range (d + 1), p.coeff k • M.map (fun x => x ^ k) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) _
  rw [h]
  refine (rank_finset_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (d + 1), M.rank.multichoose k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Nat.multichoose_eq]
      exact (rank_smul_le _ _).trans (rank_hadamardPow_le_choose M)
    _ = (M.rank + d).choose d := by
      rw [Nat.sum_range_multichoose, Nat.add_comm d M.rank]
      exact Nat.choose_symm_of_eq_add rfl

end Matrix
