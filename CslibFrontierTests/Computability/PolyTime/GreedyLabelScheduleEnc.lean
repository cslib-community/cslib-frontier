/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encSlotIdxIn` and `encOuterSlot` (on private structures `SlotIdxIn` and `OuterSlot`) in
-- `Computability.PolyTime.GreedyLabelSchedule`.
import all CslibFrontier.Computability.PolyTime.GreedyLabelSchedule

/-!
# Encoding layout tests for `Computability.PolyTime.GreedyLabelSchedule`

Checked equalities verifying the purely private flat layout of `encSlotIdxIn` (`SlotIdxIn`) and
that `encOuterSlot` (`OuterSlot`) matches its former nested `encProd` layout bit-for-bit.
-/

namespace Cslib.BalancedSchedules

open Turing.MultiTapeTM

example (n m s : ℕ) :
    encSlotIdxIn ⟨n, m, s⟩ = encProd encUnary (encProd encUnary encNat) (n, (m, s)) := rfl

example (s : ℕ) (acc : OuterAcc) (slot : Bool × ℕ) :
    encOuterSlot ⟨(s, acc), slot⟩ =
      encProd encOuterSt (encProd encBool encUnary) ((s, acc), slot) := rfl

end Cslib.BalancedSchedules
