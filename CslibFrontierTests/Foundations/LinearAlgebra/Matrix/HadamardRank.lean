/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import Mathlib.Data.Rat.Defs

/-!
# Tests for `Matrix.HadamardRank`

Concrete checks for `Matrix.rank_hadamard_le`, `Matrix.rank_outer_le_one`, and
`Matrix.rank_finset_sum_le` on explicit matrices over `ℚ`.
-/

public section

namespace CslibFrontierTests.HadamardRank

open Matrix

/-- The outer product of `(1, 2)` and `(3, 4)` over `ℚ` has rank at most `1`. -/
example : (Matrix.of fun i j : Fin 2 =>
    (![1, 2] : Fin 2 → ℚ) i * (![3, 4] : Fin 2 → ℚ) j).rank ≤ 1 :=
  Matrix.rank_outer_le_one ![1, 2] ![3, 4]

/-- The Hadamard product of two rank-`≤ 1` outer-product matrices has rank at most `1`. -/
example :
    let u : Fin 2 → ℚ := ![1, 2]
    let v : Fin 2 → ℚ := ![3, 4]
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => u i * v j
    (Matrix.of fun i j => A i j * A i j).rank ≤ 1 := by
  intro u v A
  have hle : A.rank ≤ 1 := Matrix.rank_outer_le_one u v
  exact (Matrix.rank_hadamard_le A A).trans (by nlinarith)

/-- The `2 × 2` identity matrix decomposes as a sum of two rank-`1` coordinate outer products,
saturating `Matrix.rank_finset_sum_le` (`2 ≤ 2`). -/
example :
    let E : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun k =>
      Matrix.of fun i j => (if i = k then (1 : ℚ) else 0) * (if j = k then 1 else 0)
    (∑ k ∈ Finset.univ, E k).rank = 2 ∧
      (∑ k ∈ Finset.univ, E k).rank ≤ ∑ k ∈ Finset.univ, (E k).rank ∧
      ∑ k ∈ Finset.univ, (E k).rank ≤ 2 := by
  intro E
  have hsum : (∑ k ∈ Finset.univ, E k) = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E]
  have hrk : (∑ k ∈ Finset.univ, E k).rank = 2 := by
    rw [hsum, Matrix.rank_one, Fintype.card_fin]
  have hle : ∑ k ∈ Finset.univ, (E k).rank ≤ 2 := by
    have h0 := Matrix.rank_outer_le_one (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)
      (fun j : Fin 2 => if j = 0 then (1 : ℚ) else 0)
    have h1 := Matrix.rank_outer_le_one (fun i : Fin 2 => if i = 1 then (1 : ℚ) else 0)
      (fun j : Fin 2 => if j = 1 then (1 : ℚ) else 0)
    rw [Fin.sum_univ_two]
    exact Nat.add_le_add h0 h1
  exact ⟨hrk, Matrix.rank_finset_sum_le Finset.univ E, hle⟩

end CslibFrontierTests.HadamardRank
