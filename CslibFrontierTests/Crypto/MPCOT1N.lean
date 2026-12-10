/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.OT1N
import CslibFrontier.Crypto.Protocols.MPC.SharedMul
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.ZMod.Basic

/-!
# Tests for 1-out-of-`N` Oblivious Transfer from 1-out-of-2 OT

Definitional `ot14Spec` / `ot14World` compatibility (including zero-cast typechecking of
`perfectSemiHonestPrivate_bcrOT1N 2 Bool`) and concrete boundary evaluations of `bcrSenderQuery`,
`bcrReceiverRealAns`, and `bcrReceiverOutput` across the `idx ≤ k` vs. `idx = k + 1` branch split
(`k = 1` over `ZMod 5` and `k = 0` over `Bool`), using ordinary module imports (no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.Protocols.MPC

/-- Definitional compatibility of `ot1NSpec 4 Bool` with `ot14Spec` and `ot14World`. -/
example :
    ot1NSpec 4 Bool = ot14Spec ∧
      @ot1NAnswer 4 Bool = ot14Answer ∧
      ot1NWorld 4 Bool = ot14World ∧
      ot1NFunctionality 4 Bool = ot14World () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `bcrOT1NProtocol 2 Bool` realizes `ot14World ()` in `otWorld Bool` directly with zero casts. -/
example :
    PerfectSemiHonestPrivate (bcrOT1NProtocol 2 Bool) (otWorld Bool) (ot14World ())
      (bcrOT1NSim 2 Bool) :=
  perfectSemiHonestPrivate_bcrOT1N 2 Bool

/-- Concrete branch-split evaluation for `k = 1` (`OT_1^3` over `ZMod 5`): sender queries,
receiver answers, and reconstructed outputs for `idx = 0, 1` (`idx ≤ k`) and `idx = 2`
(`idx = k + 1`). -/
example :
    let m : Fin 3 → ZMod 5 := ![2, 4, 1]
    let r : Fin 1 → ZMod 5 := ![3]
    bcrSenderQuery 0 m r = (2, 3) ∧
      bcrSenderQuery 1 m r = (2, 4) ∧
      bcrReceiverRealAns m 0 r 0 = 2 ∧
      bcrReceiverRealAns m 0 r 1 = 2 ∧
      bcrReceiverOutput 0 (bcrReceiverRealAns m 0 r) = 2 ∧
      bcrReceiverRealAns m 1 r 0 = 3 ∧
      bcrReceiverRealAns m 1 r 1 = 2 ∧
      bcrReceiverOutput 1 (bcrReceiverRealAns m 1 r) = 4 ∧
      bcrReceiverRealAns m 2 r 0 = 3 ∧
      bcrReceiverRealAns m 2 r 1 = 4 ∧
      bcrReceiverOutput 2 (bcrReceiverRealAns m 2 r) = 1 := by
  decide

/-- Degenerate `k = 0` boundary (`OT_1^2` over `Bool`, zero masks, `1` OT call): both `idx = 0`
and `idx = 1` recover the sender's bit directly. -/
example :
    let m : Fin 2 → Bool := ![true, false]
    let r : Fin 0 → Bool := Fin.elim0
    bcrSenderQuery 0 m r = (true, false) ∧
      bcrReceiverOutput 0 (bcrReceiverRealAns m 0 r) = true ∧
      bcrReceiverOutput 1 (bcrReceiverRealAns m 1 r) = false := by
  decide
