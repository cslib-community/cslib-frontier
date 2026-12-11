/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings `encStepState`,
-- `encStepArgs`, `encEdgePair`, and `encEdgeIn` (on private structures `StepState`, `StepArgs`,
-- `EdgePair`, and `EdgeIn`) in `Computability.PolyTime.PacketPacking` match their expected nested
-- `encProd` layouts.
import all CslibFrontier.Computability.PolyTime.PacketPacking

/-!
# Encoding word-preservation tests for `PolyTime.PacketPacking`

Checked equalities verifying that the private `encStepState`, `encStepArgs`, `encEdgePair`, and
`encEdgeIn` encodings produce the exact same encoded words as their nested `encProd` tuple
encodings.
-/

namespace Cslib.PacketPacking

open Turing.MultiTapeTM

example (p : LabelParams) (words : Cslib.BalancedSchedules.PartialSchedules) :
    encStepState ⟨p, words⟩ =
      encProd encLabelParams Cslib.BalancedSchedules.encPartialSchedules (p, words) := rfl

example (p : LabelParams) (words : Cslib.BalancedSchedules.PartialSchedules) (slot : Bool × ℕ) :
    encStepArgs ⟨⟨p, words⟩, slot⟩ = encStepIn ((p, words), slot) := rfl

example (a r : ℕ) (rowWord colWord : List ℕ) :
    encEdgePair ⟨⟨a, r⟩, rowWord, colWord⟩ =
      encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat))
        ((a, r), (rowWord, colWord)) := rfl

example (a r : ℕ) (rowWord colWord : List ℕ) (c : ℕ) :
    encEdgeIn ⟨⟨⟨a, r⟩, rowWord, colWord⟩, c⟩ =
      encProd (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
        encUnary (((a, r), (rowWord, colWord)), c) := rfl

end Cslib.PacketPacking
