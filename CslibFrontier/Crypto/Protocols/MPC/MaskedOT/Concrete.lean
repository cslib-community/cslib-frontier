/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT

/-!
# Concrete security and pad-test receiver transfer for `MaskedOT`

This module lifts the corrupted-sender and corrupted-receiver pad-test results of
`CslibFrontier/Crypto/Protocols/MPC/MaskedOT.lean` to resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin`:

## Main definitions

* `Cslib.Crypto.Protocols.MPC.maskedOTSenderRealGame`,
  `Cslib.Crypto.Protocols.MPC.maskedOTSenderIdealGame`: real and simulated distinguishing games
  against a corrupted sender `{0}`.
* `Cslib.Crypto.Protocols.MPC.maskedOTReceiverRealGame`,
  `Cslib.Crypto.Protocols.MPC.maskedOTReceiverIdealGame`: real and simulated distinguishing games
  against a corrupted receiver `{1}`.
* `Cslib.Crypto.Protocols.MPC.maskedOTPadTestIdealGame`,
  `Cslib.Crypto.Protocols.MPC.maskedOTPadTestRealGame`: pad-hiding distinguishing games for
  `maskedOTPadTest`.

## Main results

* `Cslib.Crypto.Protocols.MPC.maskedOT_sender_indistinguishableWithin`: under
  `∀ n r, unmask n r (mask n r (otOutputs (x n) 1)) = otOutputs (x n) 1`, a corrupted sender `{0}`
  has exact distinguishing advantage `0` over arbitrary `{Resource, Within}`.
* `Cslib.Crypto.Protocols.MPC.maskedOT_receiver_indistinguishableWithin_of_padTest_le`: zero-loss
  transfer from `(PadWithin, εPad)` pad-hiding bounds on `maskedOTPadTest` to
  `maskedOTReceiverIdealGame` vs. `maskedOTReceiverRealGame`. Statistical instantiations (such as
  uniform independent XOR pads in `CslibFrontierTests/Crypto/ConcreteMpcOtTriple.lean`) hold
  unconditionally; any computational instantiation of `PadWithin` / `TargetWithin` must charge
  adversary description size alongside runtime (`#5285`), and downstream computational pad-transfer
  or KDF reductions are deferred under `#6045`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### 1. Unconditional sender privacy and pad-test receiver transfer -/

/-- Real joint distinguishing game of `maskedOT` against a corrupted sender `{0}`. -/
@[expose] noncomputable def maskedOTSenderRealGame (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((maskedOT (mask n) (unmask n) (samplePads n)).realJoint (otWorld (G n)) {0} (x n)).bind
    fun r => ProbComp.eval (D n r)

/-- Ideal joint distinguishing game of `otFunctionality` with `maskedOTSenderSim` (`{0}`). -/
@[expose] noncomputable def maskedOTSenderIdealGame (G M : ℕ → Type)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (otFunctionality (M n)) {0}
    (maskedOTSenderSim (samplePads n)) (x n))).bind fun r => ProbComp.eval (D n r)

/-- **Unconditional `maskedOT` sender privacy (`Game.IndistinguishableWithin`, `0` error)**:
whenever `unmask n r` recovers `otOutputs (x n) 1` from `mask n r`, corrupted-sender advantage
is `0` over arbitrary `{Resource, Within}`. -/
theorem maskedOT_sender_indistinguishableWithin {Resource : Type*} (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (hmask : ∀ n r, unmask n r (mask n r (otOutputs (x n) 1)) = otOutputs (x n) 1)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (maskedOTSenderIdealGame G M samplePads x)
      (maskedOTSenderRealGame G M mask unmask samplePads x) Within (fun _ _ => 0) := by
  intro n _ D _
  rw [maskedOTSenderIdealGame, maskedOTSenderRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage (maskedOT (mask n) (unmask n) (samplePads n)) (otWorld (G n))
    (otFunctionality (M n)) {0} (maskedOTSenderSim (samplePads n)) (x n) (D n) ≤ 0
  exact (semiHonestAdvantage_maskedOT_sender (mask n) (unmask n) (samplePads n) (x n)
    (hmask n) (D n)).le

/-- Ideal joint distinguishing game of `otFunctionality` with `maskedOTReceiverSim` (`{1}`). -/
@[expose] noncomputable def maskedOTReceiverIdealGame (G M : ℕ → Type)
    (mask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n)) (pad : (n : ℕ) → ProbComp (M n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (ProbComp.eval (idealJoint (otFunctionality (M n)) {1}
    (maskedOTReceiverSim (mask n) (samplePads n) (pad n)) (x n))).bind fun r =>
      ProbComp.eval (D n r)

/-- Real joint distinguishing game of `maskedOT` against a corrupted receiver `{1}`. -/
@[expose] noncomputable def maskedOTReceiverRealGame (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (D : (n : ℕ) →
      ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((maskedOT (mask n) (unmask n) (samplePads n)).realJoint (otWorld (G n)) {1} (x n)).bind
    fun r => ProbComp.eval (D n r)

/-- Ideal pad-test game giving `maskedOTPadTest` a fresh sample from `pad n` next to the
receiver's pad. -/
@[expose] noncomputable def maskedOTPadTestIdealGame (G M : ℕ → Type)
    (samplePads : (n : ℕ) → ProbComp (G n × G n)) (pad : (n : ℕ) → ProbComp (M n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (test : (n : ℕ) → G n → M n → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let r ← samplePads n
    let u ← pad n
    let σ : Bool := x n 1
    test n (if σ then r.2 else r.1) u

/-- Real pad-test game giving `maskedOTPadTest` the sender's unchosen input masked by the other
pad. -/
@[expose] noncomputable def maskedOTPadTestRealGame (G M : ℕ → Type)
    (mask : (n : ℕ) → G n → M n → M n) (samplePads : (n : ℕ) → ProbComp (G n × G n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (test : (n : ℕ) → G n → M n → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let r ← samplePads n
    let σ : Bool := x n 1
    test n (if σ then r.2 else r.1)
      (if σ then mask n r.1 (x n 0).1 else mask n r.2 (x n 0).2)

/-- Zero-loss pad-test transfer helper: turns a concrete `(PadWithin, εPad)` pad-hiding bound on
`maskedOTPadTest` into `Game.IndistinguishableWithin` between `maskedOTReceiverIdealGame` and
`maskedOTReceiverRealGame`. Used directly for statistical uniform-pad OT in
`CslibFrontierTests/Crypto/ConcreteMpcOtTriple.lean`; any computational `PadWithin` /
`TargetWithin` client must account for adversary description size as well as runtime (`#5285`,
with downstream computational pad-transfer / KDF reductions tracked under `#6045`). -/
theorem maskedOT_receiver_indistinguishableWithin_of_padTest_le
    {PadResource TargetResource : Type*} (G M : ℕ → Type)
    (mask unmask : (n : ℕ) → G n → M n → M n)
    (samplePads : (n : ℕ) → ProbComp (G n × G n)) (pad : (n : ℕ) → ProbComp (M n))
    (x : (n : ℕ) → (i : Fin 2) → OTIn (M n) i)
    (hmask : ∀ n r, unmask n r (mask n r (otOutputs (x n) 1)) = otOutputs (x n) 1)
    (PadWithin : ℕ → PadResource → ((n : ℕ) → G n → M n → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource →
      ((n : ℕ) → ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (M n)) (MaskedOTCoins (G n)) (maskedOTSchedule (G n) (M n)) i) ×
        ((i : Fin 2) → OTOut (M n) i) → ProbComp Bool) → Prop)
    (εPad : ℕ → PadResource → ℝ≥0)
    (hPad : Game.IndistinguishableWithin (maskedOTPadTestIdealGame G M samplePads pad x)
      (maskedOTPadTestRealGame G M mask samplePads x) PadWithin εPad)
    (mapRes : ℕ → TargetResource → PadResource)
    (hwithin : ∀ n r D, TargetWithin n r D →
      PadWithin n (mapRes n r) fun m => maskedOTPadTest (mask m) (x m) (D m)) :
    Game.IndistinguishableWithin (maskedOTReceiverIdealGame G M mask samplePads pad x)
      (maskedOTReceiverRealGame G M mask unmask samplePads x) TargetWithin
      (fun n r => εPad n (mapRes n r)) := by
  intro n r D hD
  have heq := semiHonestAdvantage_maskedOT_receiver_eq (mask n) (unmask n) (samplePads n) (pad n)
    (x n) (hmask n) (D n)
  have hpad := hPad n (mapRes n r) (fun m => maskedOTPadTest (mask m) (x m) (D m))
    (hwithin n r D hD)
  rw [maskedOTReceiverIdealGame, maskedOTReceiverRealGame, ← ProbComp.eval_bind]
  change semiHonestAdvantage (maskedOT (mask n) (unmask n) (samplePads n)) (otWorld (G n))
    (otFunctionality (M n)) {1} (maskedOTReceiverSim (mask n) (samplePads n) (pad n))
    (x n) (D n) ≤ εPad n (mapRes n r)
  exact (le_of_eq heq).trans hpad

end Cslib.Crypto.Protocols.MPC
