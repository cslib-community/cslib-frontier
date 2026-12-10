/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.PlantedClique.Program
import CslibFrontier.Algorithms.PlantedClique.Selection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
meta import CslibFrontier.Algorithms.PlantedClique.Program
meta import CslibFrontier.Algorithms.PlantedClique.Selection

/-!
# Computational clients of the uniform recovery program

The full recovery run below starts from an asymmetric raw word, with set diagonal bits and
empty lower-triangle entries. It checks that the decoder, stored integer power search, stable
selection and list-valued cleanup compose to recover an interspersed six-clique. This small
instance is an execution check outside the probability theorem's conservative size promise.

Further checks cover missing bits, ignored diagonal bits, the no-growth fallback, and a
zero-dimensional input. The certificate client computes the public target size from a varying
vertex count and then calls the same recovery program on the supplied raw adjacency word.

Run with `scripts/build.sh CslibFrontierTests.PlantedCliqueProgram --wfail --iofail`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PlantedCliqueProgram

open Cslib.Algorithms.PlantedClique Turing.MultiTapeTM

private def upperOnlyClique : RecoveryInput where
  vertexCount := 8
  cliqueSize := 6
  adjacencyBits := (List.range 8).flatMap fun i =>
    (List.range 8).map fun j =>
      decide (i ≤ j ∧ i ∈ ([0, 1, 3, 4, 6, 7] : List ℕ) ∧
        j ∈ ([0, 1, 3, 4, 6, 7] : List ℕ))

-- The decoder removes diagonal bits and reflects upper-triangle edges.
example : (RecoveryInput.mk 2 1 [true, true, false, true]).signedRows =
    [[0, 1], [1, 0]] := by
  decide +kernel

-- Two framed unary fields of lengths two and one, followed by two raw bits.
example : (encRecoveryInput (RecoveryInput.mk 2 1 [true, false])).length = 10 := by
  decide +kernel

set_option linter.hashCommand false

#guard recoverInput upperOnlyClique == [0, 1, 3, 4, 6, 7]

-- The only supplied bit is diagonal, and every missing edge bit is false.
#guard recoverInput (RecoveryInput.mk 3 2 [true]) == []

#guard recoveredIntegerVector (RecoveryInput.mk 1 1 []) == [0]

#guard recoverInput (RecoveryInput.mk 0 6 [true, false, true]) == []

-- Runtime dimensions and raw words are inputs to one composed machine certificate.
example : ComputableInPolyTime
    (fun p : ℕ × List Bool => recoverInput ⟨p.1, p.1 / 2, p.2⟩)
    (encProd encUnary encBits) (encList encUnary) := by
  apply computableInPolyTime_recoverInput.comp
  fun_prop

end CslibFrontierTests.PlantedCliqueProgram

namespace CslibFrontierTests.PlantedCliqueSelection

open Cslib.Algorithms.PlantedClique Turing.MultiTapeTM

set_option linter.hashCommand false

-- Equal absolute scores retain their original index order.
#guard largestIndices 2 [-4, 4, 1, -5] == [3, 0]

-- A requested size beyond the available coordinates keeps each index once.
#guard largestIndices 9 [-4, 4, 1, -5] == [3, 0, 1, 2]

-- The lower triangular word entries are ignored by the symmetric graph decoder.
example : (RecoveryInput.mk 3 2 [false, true]).adjacent 1 0 = true := by decide

-- This path has both selected vertices adjacent only to its middle vertex.
example : (RecoveryInput.mk 3 2 [false, true, false, false, false, true]).cleanup [0, 2] =
    [1] := by decide

-- The missing second edge is padded by false, so the degree threshold fails everywhere.
example : (RecoveryInput.mk 3 2 [false, true]).cleanup [0, 2] = [] := by decide

-- The loopless convention counts three neighbors inside a complete four-vertex graph.
example : (RecoveryInput.mk 4 4 (List.replicate 16 true)).cleanup [0, 1, 2, 3] =
    [0, 1, 2, 3] := by decide

example : ComputableInPolyTime (fun p : ℕ × List ℤ => largestIndices p.1 p.2)
    (encProd encUnary (encList encIntBin)) (encList encUnary) := by
  fun_prop

example : ComputableInPolyTime (fun p : RecoveryInput × List ℕ => p.1.cleanup p.2)
    (encProd encRecoveryInput (encList encUnary)) (encList encUnary) := by
  fun_prop

-- A separate binary-natural client does not capture the input in its comparison.
example : ComputableInPolyTime
    (fun xs : List ℕ => xs.mergeSort fun a b => decide (a ≤ b))
    (encList encNat) (encList encNat) := by
  have hrel : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => decide (p.1.2 ≤ p.2))
      (encProd (encProd (encList encNat) encNat) encNat) encBool :=
    ComputableInPolyTime.binary_le.comp
      (g := fun p : (List ℕ × ℕ) × ℕ => (p.1.2, p.2)) (by fun_prop)
  exact ComputableInPolyTime.mergeSortWithInput
    (r := fun (_ : List ℕ) a b => a ≤ b) ComputableInPolyTime.id' hrel
    (fun _ _ _ _ => le_trans) (fun _ => le_total)

end CslibFrontierTests.PlantedCliqueSelection
