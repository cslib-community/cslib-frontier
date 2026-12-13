/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.FineGrained.ContractionMatching

/-! # Permanents and perfect matchings by tensor contraction: checked instances

Permanents of small `0/1` matrices (the all-ones `3 × 3` matrix, the identity, a matrix with an
empty row, a matrix given by rows of unequal length), perfect matchings of the cycle `C₆` and of
`K₃,₃`, the guard on instances with an empty scope, the edge list of a graph with repeated,
reversed and loop edges, and the values of the two counters on instances meeting their degree
promises. -/

namespace CslibFrontierTests.ContractionMatching

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.ContractionMatching

/-! ### Permanents -/

/-- The all-ones `3 × 3` matrix. -/
def ones₃ : List (List Bool) := [[true, true, true], [true, true, true], [true, true, true]]

/-- The `3 × 3` identity matrix. -/
def id₃ : List (List Bool) := [[true, false, false], [false, true, false], [false, false, true]]

private theorem permanent_ones₃ : (boolTableMatrix ones₃).permanent = 6 := by
  have hm : boolTableMatrix ones₃ = Matrix.of fun _ _ => (1 : ℕ) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hm, Matrix.permanent]
  simp only [Matrix.of_apply, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, smul_eq_mul, mul_one, Fintype.card_fin]
  rfl

-- The all-ones matrix has permanent `3! = 6`, and the degree-3 counter outputs `6`.
example : (CSP.permanentInstance 3 (rowEntry ones₃)).partitionFunction CSP.exactlyOneWeight = 6 ∧
    ∃ count : List (List Bool) → ℕ, count ones₃ = 6 := by
  obtain ⟨count, -, -, -, hcount, -⟩ := exists_permanentCounter 3
  refine ⟨?_, count, ?_⟩
  · rw [CSP.partitionFunction_permanentInstance]
    exact (congrArg Matrix.permanent (boolTableMatrix_eq_rowEntry ones₃)).symm.trans permanent_ones₃
  · rw [hcount ones₃ (by decide) (by decide), permanent_ones₃]

-- Identity, unequal rows (cut/padded with zeros), and empty row.
example : (boolTableMatrix id₃).permanent = 1 := by
  rw [boolTableMatrix_eq_rowEntry, ← CSP.partitionFunction_permanentInstance]; decide +kernel

example : boolTableMatrix [[true], [true, true, true]] = !![1, 0; 1, 1] ∧
    (boolTableMatrix [[true], [true, true, true]]).permanent = 1 := by
  refine ⟨by decide, ?_⟩
  rw [boolTableMatrix_eq_rowEntry, ← CSP.partitionFunction_permanentInstance]; decide +kernel

example : (boolTableMatrix [[true, true], [false, false]]).permanent = 0 := by
  rw [boolTableMatrix_eq_rowEntry, ← CSP.partitionFunction_permanentInstance]; decide +kernel

-- Variable layout and guards on empty or wide scopes.
example : CSP.permanentInstance 3 (rowEntry id₃) =
      [⟨(), [0]⟩, ⟨(), [4]⟩, ⟨(), [8]⟩, ⟨(), [0]⟩, ⟨(), [4]⟩, ⟨(), [8]⟩] ∧
    (CSP.permanentInstance 3 (rowEntry ones₃)).vars.count 5 = 2 ∧
    guarded 2 (CSP.permanentInstance 2 (rowEntry [[true, true], [false, false]])) = zeroInstance ∧
    guarded 2 (CSP.permanentInstance 3 (rowEntry ones₃)) = zeroInstance := by decide

/-! ### Perfect matchings -/

/-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
def cycle₆ : Graph := ⟨List.range 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]⟩

/-- The complete bipartite graph `K₃,₃` with sides `{0, 1, 2}` and `{3, 4, 5}`. -/
def k₃₃ : Graph :=
  ⟨List.range 6, (List.range 3).flatMap fun i => (List.range 3).map fun j => (i, j + 3)⟩

-- The cycle `C₆` has two perfect matchings.
example : cycle₆.perfectMatchingInstance.partitionFunction CSP.exactlyOneWeight = 2 := by
  decide +kernel

-- `K₃,₃` has `3! = 6` perfect matchings and the degree-3 counter outputs `6`.
example : Nat.card {M : k₃₃.induced.Subgraph // M.IsPerfectMatching} = 6 ∧
    ∃ count : Graph → ℕ, count k₃₃ = 6 := by
  have hk : k₃₃.perfectMatchingInstance.partitionFunction CSP.exactlyOneWeight = 6 := by
    rw [show k₃₃.perfectMatchingInstance = CSP.permanentInstance 3 (rowEntry ones₃) by decide,
      CSP.partitionFunction_permanentInstance]
    exact (congrArg Matrix.permanent (boolTableMatrix_eq_rowEntry ones₃)).symm.trans permanent_ones₃
  have hcard : Nat.card {M : k₃₃.induced.Subgraph // M.IsPerfectMatching} = 6 := by
    rw [← Graph.partitionFunction_perfectMatchingInstance, hk]
  obtain ⟨count, -, -, -, hcount, -⟩ := exists_perfectMatchingCounter 3
  exact ⟨hcard, count, by
    rw [hcount k₃₃ fun v => (Graph.card_neighborSet_le v).trans (by revert v; decide), hcard]⟩

-- Edge list deduplication, loop/undeclared-vertex dropping, and isolated-vertex guard.
example : Graph.edgeList ⟨[0, 1, 2, 1], [(0, 1), (1, 0), (1, 1), (1, 2), (2, 5), (0, 1)]⟩ =
      [(0, 1), (1, 2)] ∧
    guarded 2 (Graph.perfectMatchingInstance ⟨[0, 1, 2], [(0, 1)]⟩) = zeroInstance := by decide

example : Nat.card {M : Graph.induced ⟨[0, 1, 2], [(0, 1)]⟩ |>.Subgraph // M.IsPerfectMatching} =
    0 := by
  rw [← Graph.partitionFunction_perfectMatchingInstance]; decide +kernel

end CslibFrontierTests.ContractionMatching
