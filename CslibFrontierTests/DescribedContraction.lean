/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.DescribedContraction
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.DescribedLift

/-! # Direct summation and row-count boundary checks over described networks -/

namespace CslibFrontierTests.DescribedContraction

open Cslib.Circuits.Frontier Cslib.Circuits.Frontier.DescribedNetwork Cslib.BitString
  Turing.MultiTapeTM

-- Named node record retains the former field order and all framing exactly.
example {Q T : Type} (encQ : Q ↪ List Bool) (encT : T ↪ List Bool) (x : Node Q T) :
    encNode encQ encT x =
      encProd encUnary (encProd (encInput encQ encT) (encProd encBits encUnary))
        (x.kind, x.input, x.word, x.index) := rfl

/-- One edge between two vertices with tables `[2, 3]` and `[5, 7]`: contraction
`2 * 5 + 3 * 7 = 31`. -/
def oneEdge : DescribedNetwork (List ℕ) := ⟨1, [([0], [2, 3]), ([0], [5, 7])]⟩

example : oneEdge.contraction ExplicitTensorNetwork.entry = 31 := by decide

-- The stack machine modulo `2 ^ 4`, with fuel `2 (2 ^ 1 * 3) + 1 = 13`, returns `31 % 16 = 15`.
example : (sumScheme SumOps.mod ExplicitTensorNetwork.entry).run fuel sumRoot (4, oneEdge) =
    some 15 := by
  decide

-- With one step fewer, the sum still waits for the second assignment's weight
-- `3 * 7 = 21 ≡ 5`.
example : (sumScheme SumOps.mod ExplicitTensorNetwork.entry).run (fun _ => 12) sumRoot
    (4, oneEdge) = some 5 := by
  decide

/-- One edge between two vertices whose entries are coefficient lists of
`(ℤ / 4)[U] / (U ^ 2 + U + 1)`: `U, 1` and `U, 3`. The contraction is
`U ^ 2 + 3 = 2 - U`, the list `[2, 3]`. -/
def galoisEdge : DescribedNetwork (List (List ℕ)) :=
  ⟨1, [([0], [[0, 1], [1, 0]]), ([0], [[0, 1], [3, 0]])]⟩

/-- Table lookup on coefficient lists. -/
def galoisEntry (t : List (List ℕ)) (bs : List Bool) : List ℕ :=
  t.getD (lsbValue bs) []

-- The stack machine over coefficient lists at the precision `(2, [1, 1])`.
example : (sumScheme SumOps.galois galoisEntry).run fuel sumRoot ((2, [1, 1]), galoisEdge) =
    some [2, 3] := by
  decide

-- An edgeless network can satisfy `IsRowsFirstBipartite 7` vacuously with `0` vertices, so the
-- edge hypothesis in `rows_le_of_isRowsFirstBipartite` is necessary.
example : (⟨0, []⟩ : DescribedNetwork Unit).IsRowsFirstBipartite 7 := by decide
example : ¬ 7 ≤ (⟨0, []⟩ : DescribedNetwork Unit).vertices.length := by decide

end CslibFrontierTests.DescribedContraction
