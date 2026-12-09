/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encSlotIdxIn`, `encOuterAccView`, `encOuterState`, and `encOuterSlot` (on private structures
-- `SlotIdxIn`, `OuterAccView`, `OuterState`, and `OuterSlot`) in
-- `Computability.PolyTime.GreedyLabelSchedule`.
import all CslibFrontier.Computability.PolyTime.GreedyLabelSchedule

/-!
# Encoding layout tests for `Computability.PolyTime.GreedyLabelSchedule`

Checked equalities verifying the purely private flat layout of `encSlotIdxIn` (`SlotIdxIn`) and
that `encOuterAccView` (`OuterAccView`), `encOuterState` (`OuterState`), and `encOuterSlot`
(`OuterSlot`) match their former nested `encProd` layouts bit-for-bit.
-/

namespace Cslib.BalancedSchedules

open Turing.MultiTapeTM

example (n m s : ℕ) :
    encSlotIdxIn ⟨n, m, s⟩ = encProd encUnary (encProd encUnary encNat) (n, (m, s)) := rfl

example (p : ScheduleParams) (vs fs : List (Option (List ℕ))) :
    encOuterAccView ⟨p, vs, fs⟩ = encOuterAcc (p, (vs, fs)) := rfl

example (s : ℕ) (p : ScheduleParams) (vs fs : List (Option (List ℕ))) :
    encOuterState ⟨s, p, vs, fs⟩ = encOuterSt (s, (p, (vs, fs))) := rfl

example (s : ℕ) (p : ScheduleParams) (vs fs : List (Option (List ℕ)))
    (isFac : Bool) (idx : ℕ) :
    encOuterSlot ⟨⟨s, p, vs, fs⟩, isFac, idx⟩ =
      encProd encOuterSt (encProd encBool encUnary) ((s, (p, (vs, fs))), (isFac, idx)) := rfl

end Cslib.BalancedSchedules
