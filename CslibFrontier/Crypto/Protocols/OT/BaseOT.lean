/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Abstract Batched 1-out-of-2 Base-OT Interface

Definitions only: provides the schedule-independent batched `d`-instance 1-out-of-2 oblivious
transfer interface (`BaseOTResult`, `BaseOTScheme`, `BaseOTScheme.corruptSenderAdvantage`,
`BaseOTScheme.corruptReceiverAdvantage`) and its 2-message Receiver-first specialization
(`TwoMsgBaseOTReceiverTranscript`, `TwoMsgBaseOTScheme`, `TwoMsgBaseOTScheme.toBaseOTScheme`),
allowing downstream VOLE and MPC protocols (tracked under #13167) to abstract over 2-message
KEM-based OTs (`CslibFrontier.Crypto.Protocols.OT.BaseOTFromKEM`) and other batched-OT
realizations without pulling KEM or MPC composition modules into their public import cone.

`BaseOTScheme` sits above `MPC.Protocol` rather than replacing it: `MPC.Protocol` fixes up-front
coin sampling (`sampleCoins`) and deterministic transitions, whereas `Cslib.Crypto.KEM.encaps` is a
`ProbComp` invoked on a received public key. `BaseOTScheme.toOuterMeasure_chosen_ne_le` is the
direct `closeTo_pure_iff` projection of `BaseOTScheme.correct`.

## Main definitions

* `Cslib.Crypto.Protocols.OT.BaseOTResult`, `Cslib.Crypto.Protocols.OT.BaseOTScheme`: abstract
  `d`-instance 1-out-of-2 Base-OT interface with general `failProb`
  (`toOuterMeasure_chosen_ne_le`).
* `Cslib.Crypto.Protocols.OT.BaseOTScheme.corruptSenderAdvantage`,
  `Cslib.Crypto.Protocols.OT.BaseOTScheme.corruptReceiverAdvantage`: semi-honest distinguishing
  advantages against a corrupted OT-Sender and a corrupted OT-Receiver.
* `Cslib.Crypto.Protocols.OT.TwoMsgBaseOTReceiverTranscript`,
  `Cslib.Crypto.Protocols.OT.TwoMsgBaseOTScheme`,
  `Cslib.Crypto.Protocols.OT.TwoMsgBaseOTScheme.toBaseOTScheme`: 2-message Receiver-first
  Base-OT interface retaining the declared receiver state `StR`.
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- Outcome of a `d`-instance 1-out-of-2 Base-OT execution: OT-Sender transcript, OT-Receiver
chosen messages, and OT-Receiver transcript. -/
@[ext] structure BaseOTResult (d : ℕ) (Msg TrS TrR : Type) where
  /-- OT-Sender transcript / view (for corrupted OT-Sender simulation). -/
  senderTranscript : TrS
  /-- OT-Receiver output messages (intended to equal `fun i => m i (γ i)`). -/
  chosen : Fin d → Msg
  /-- OT-Receiver transcript / view (for corrupted OT-Receiver simulation). -/
  receiverTranscript : TrR
  deriving DecidableEq

/-- Abstract `d`-instance 1-out-of-2 Base-OT scheme realizing batched OT up to correctness
failure probability `failProb` (`0` for exact schemes). -/
structure BaseOTScheme (d : ℕ) (Msg TrS TrR : Type) where
  /-- Probabilistic execution on OT-Sender message pairs `m` and OT-Receiver choice bits `γ`. -/
  exec : (Fin d → Bool → Msg) → (Fin d → Bool) → ProbComp (BaseOTResult d Msg TrS TrR)
  /-- Correctness failure probability upper bound (`0` for exact schemes). -/
  failProb : ℝ≥0 := 0
  /-- Batched OT correctness within total-variation distance `failProb`. -/
  correct : ∀ m γ,
    CloseTo ((ProbComp.eval (exec m γ)).map BaseOTResult.chosen)
      (PMF.pure fun i => m i (γ i)) (failProb : ℝ≥0∞)

/-- The probability that `ot.exec m γ` delivers an incorrect chosen vector is at most
`ot.failProb`. -/
theorem BaseOTScheme.toOuterMeasure_chosen_ne_le {d : ℕ} {Msg TrS TrR : Type}
    (ot : BaseOTScheme d Msg TrS TrR) (m : Fin d → Bool → Msg) (γ : Fin d → Bool) :
    (ProbComp.eval (ot.exec m γ)).toOuterMeasure {res | res.chosen ≠ fun i => m i (γ i)} ≤
      (ot.failProb : ℝ≥0∞) := by
  have h := closeTo_pure_iff.mp (ot.correct m γ)
  rwa [PMF.toOuterMeasure_map_apply] at h

/-- Semi-honest distinguishing advantage against a corrupted OT-Sender (`m` known, hiding `γ`). -/
@[expose] noncomputable def BaseOTScheme.corruptSenderAdvantage {d : ℕ} {Msg TrS TrR : Type}
    (ot : BaseOTScheme d Msg TrS TrR) (simS : (Fin d → Bool → Msg) → ProbComp TrS)
    (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : TrS × (Fin d → Msg) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (ot.exec m γ >>= fun res => D (res.senderTranscript, res.chosen)))
    (ProbComp.eval (simS m >>= fun trS => D (trS, fun i => m i (γ i))))

/-- Semi-honest distinguishing advantage against a corrupted OT-Receiver (`γ` and chosen
messages known, hiding unchosen messages). -/
@[expose] noncomputable def BaseOTScheme.corruptReceiverAdvantage {d : ℕ} {Msg TrS TrR : Type}
    (ot : BaseOTScheme d Msg TrS TrR) (simR : (Fin d → Bool) → (Fin d → Msg) → ProbComp TrR)
    (m : Fin d → Bool → Msg) (γ : Fin d → Bool)
    (D : (Fin d → Msg) × TrR → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (ot.exec m γ >>= fun res => D (res.chosen, res.receiverTranscript)))
    (ProbComp.eval (simR γ (fun i => m i (γ i)) >>= fun trR => D (fun i => m i (γ i), trR)))

/-- Declared OT-Receiver transcript of a 2-message Receiver-first Base-OT: the receiver's declared
local state `state : StR` alongside both protocol messages `(msg1, msg2)`. -/
@[ext] structure TwoMsgBaseOTReceiverTranscript (Msg1 StR Msg2 : Type) where
  /-- Receiver's declared state output by `recvFlight1` (omits internal `ProbComp` coins). -/
  state : StR
  /-- First protocol message sent by the OT-Receiver. -/
  msg1 : Msg1
  /-- Second protocol message returned by the OT-Sender. -/
  msg2 : Msg2
  deriving DecidableEq

/-- A 2-message (1-round) Receiver-first `d`-instance 1-out-of-2 Base-OT scheme: the OT-Receiver
sends `msg1` while retaining `stR`, the OT-Sender replies `msg2`, and the OT-Receiver locally
finalizes `chosen` from `(stR, msg2)` up to failure probability `failProb`. -/
structure TwoMsgBaseOTScheme (d : ℕ) (Msg Msg1 StR Msg2 : Type) where
  /-- OT-Receiver Flight 1: takes choice bits `γ`, outputs `(msg1, stR)`. -/
  recvFlight1 : (Fin d → Bool) → ProbComp (Msg1 × StR)
  /-- OT-Sender Flight 2: takes message pairs `m` and `msg1`, outputs `msg2`. -/
  sendFlight2 : (Fin d → Bool → Msg) → Msg1 → ProbComp Msg2
  /-- OT-Receiver local finalization from `(stR, msg2)`. -/
  recvFinalize : StR → Msg2 → Fin d → Msg
  /-- Correctness failure probability upper bound (`0` for exact 2-message OTs). -/
  failProb : ℝ≥0 := 0
  /-- 2-message OT correctness within total-variation distance `failProb`. -/
  correct : ∀ m γ,
    CloseTo
      (ProbComp.eval do
        let (msg1, stR) ← recvFlight1 γ
        let msg2 ← sendFlight2 m msg1
        return recvFinalize stR msg2)
      (PMF.pure fun i => m i (γ i)) (failProb : ℝ≥0∞)

/-- View a 2-message Receiver-first Base-OT as a `BaseOTScheme` whose OT-Sender transcript is the
incoming flight `Msg1` (omitting the sender's locally generated `sendFlight2` coins and reply
`Msg2`) and whose OT-Receiver transcript is `TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2`
(retaining only the declared receiver state `StR`; internal `ProbComp` coins of `recvFlight1` are
omitted). -/
@[expose] noncomputable def TwoMsgBaseOTScheme.toBaseOTScheme {d : ℕ} {Msg Msg1 StR Msg2 : Type}
    (ot : TwoMsgBaseOTScheme d Msg Msg1 StR Msg2) :
    BaseOTScheme d Msg Msg1 (TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2) where
  exec m γ := do
    let (msg1, stR) ← ot.recvFlight1 γ
    let msg2 ← ot.sendFlight2 m msg1
    return ⟨msg1, ot.recvFinalize stR msg2, ⟨stR, msg1, msg2⟩⟩
  failProb := ot.failProb
  correct m γ := by
    have hEq :
        (ProbComp.eval do
          let (msg1, stR) ← ot.recvFlight1 γ
          let msg2 ← ot.sendFlight2 m msg1
          return (⟨msg1, ot.recvFinalize stR msg2, ⟨stR, msg1, msg2⟩⟩ :
            BaseOTResult d Msg Msg1 (TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2))).map
            BaseOTResult.chosen =
        ProbComp.eval do
          let (msg1, stR) ← ot.recvFlight1 γ
          let msg2 ← ot.sendFlight2 m msg1
          return ot.recvFinalize stR msg2 := by
      simp only [pmf_norm]
    rw [hEq]
    exact ot.correct m γ

end Cslib.Crypto.Protocols.OT
