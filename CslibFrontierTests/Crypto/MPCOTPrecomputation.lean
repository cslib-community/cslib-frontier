/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation`

Concrete unit tests instantiating Beaver's Random-OT → Chosen-OT (`otPrecompProtocol`) over
`ZMod 7` (`k = 2`), along with a negative recovery boundary witness when the receiver's choice mask
`b` or unchosen sender pad `r` is incorrect.
-/

public section

namespace CslibFrontierTests.Crypto.MPCOTPrecomputation

open Cslib
open Cslib.Crypto.Protocols.MPC

def sampleM7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 5 else 2
  | ⟨1, _⟩, bit => if bit then 6 else 1

def sampleR7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, bit => if bit then 4 else 3
  | ⟨1, _⟩, bit => if bit then 2 else 5

def sampleC7 : Fin 2 → Bool := fun j => decide (j = 0)

def sampleB7 : Fin 2 → Bool := fun _ => true

/-- Concrete algebraic recovery and output values for `otPrecompRecover` over `ZMod 7` (`k = 2`). -/
theorem otPrecomp_zmod7_correct :
    let u := otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7)
    let rb : Fin 2 → ZMod 7 := fun j => sampleR7 j (sampleB7 j)
    otPrecompRecover u sampleC7 rb = (fun j => sampleM7 j (sampleC7 j)) ∧
      otPrecompRecover u sampleC7 rb 0 = (5 : ZMod 7) ∧
      otPrecompRecover u sampleC7 rb 1 = (1 : ZMod 7) := by
  decide

/-- Boundary witness: supplying an incorrect receiver pad breaks `otPrecompRecover`, returning the
corrupted value `m + (r_true - r_bad)` instead of `m`. -/
theorem otPrecomp_wrong_pad_boundary :
    let u := otPrecompMaskPayload sampleM7 sampleR7 (otPrecompMaskChoice sampleC7 sampleB7)
    otPrecompRecover u sampleC7 (fun _ => 0) 0 = (2 : ZMod 7) ∧
      otPrecompRecover u sampleC7 (fun _ => 0) 0 ≠ sampleM7 0 (sampleC7 0) := by
  decide

end CslibFrontierTests.Crypto.MPCOTPrecomputation
