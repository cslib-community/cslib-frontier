/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycleSplit

/-! Tests for the single-cycle predicate: a permutation matrix in row-major order, a split vertex of
an asymmetric matrix, and access to the verifier projection hypothesis from another module. -/

public section

namespace CslibFrontierTests.IncidenceCNFSingleCycle

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF BitString

-- The permutation matrix of the rotation of `Fin 3` has ones, in row-major order, at `(0, 1)`,
-- `(1, 2)` and `(2, 0)`.
example :
    (finRotate 3).matrixBits = ![false, true, false, false, false, true, true, false, false] := by
  decide

-- Splitting vertex `0`: the only arc leaving `0` is the forced arc to the new vertex, which takes
-- over the arcs that left `0`.
example : Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) none = 1 := by
  simp [Matrix.splitVertex]

example : Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) (some 1) = 0 := by
  simp [Matrix.splitVertex]

example : Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 none (some 1) = 2 := by
  simp [Matrix.splitVertex]

-- `VerifierProjection` unfolds outside its module: it gives arc labels whose Hamiltonian cycle sum
-- is the multilinear representative of the 2-CNF on no vertices.
example (h : VerifierProjection ℚ) : ∃ m, ∃ ℓ : ArcLabels ℚ (0 + Nat.choose 0 2) m,
    ℓ.matrix.hamiltonianCycleSum = multilinearExtension fun z => bitVal ℚ (fn 0 z) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨m, -, ℓ, hℓ⟩ := h 0
  exact ⟨m, ℓ, hℓ⟩

end CslibFrontierTests.IncidenceCNFSingleCycle
