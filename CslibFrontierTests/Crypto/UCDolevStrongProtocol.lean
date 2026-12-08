/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Protocol

/-!
# Concrete Executable Tests for `fbc`, `fsyncSig`, and the Dolev–Strong UC Protocol

Six kernel-checked concrete traces exercising `fbc`, `fsyncSig`, and `dsHybrid`/`dsProtocol`:

1. **3-party dishonest majority (`n = 3, t = 2, C = {1, 2}`, honest `sender = 0`)**: honest sender
   broadcasts `42`; forged injections of unsigned `99` are rejected; party `0` finishes with
   `extracted 0 = [42]` and `decided 2 0 = some (some 42)`.
2. **3-party corrupt-sender equivocation (`n = 3, t = 2, C = {0}`, honest `{1, 2}`)**: corrupted
   sender `0` sends `10` to party `1` and `20` to party `2`; honest parties relay in round `1`,
   both extract `{10, 20}`, and both decide `some none`.
3. **4-party late-chain pigeonhole witness (`n = 4, t = 2, C = {0, 1}`, honest `{2, 3}`)**:
   corrupted `{0, 1}` deliver `⟨77, [0, 1]⟩` only to party `3` in round `1`; party `3` broadcasts
   the length-3 chain `⟨77, [0, 1, 3]⟩` in round `2` while a forged length-3 chain `⟨88, [0, 1, 3]⟩`
   is rejected; both honest parties decide `some (some 77)`.
4. **Tightness boundary (`C.card > t`: `n = 4, t = 1, C = {0, 1}`, honest `{2, 3}`)**: corrupted
   `{0, 1}` inject `⟨77, [0, 1]⟩` only to party `2` in round `1`; party `2` decides `some (some 77)`
   while party `3` decides `some none`, confirming `fsyncSig` does not bake in agreement.
5. **No pre-emption of an honest sender**: stepping honest sender `0` before `recordSenderInput`
   leaves `ready 0 = false` and blocks `advanceRound` (and `fbc.finalize` before `broadcast` is a
   no-op); once `0` submits `42`, the protocol completes with `some (some 42)`.
6. **Direct forgery rejection (differential witness)**: `decide` check at `currentRound = 1` on a
   length-matching (`signers.length = 2`), `Nodup`, sender-rooted chain `[0, 1]` that
   `fsyncSig.onBackdoor (.inject …)` rejects the chain when honest party `0` has not signed `99`
   and accepts the exact same chain once `0` has signed `99`.
-/

namespace CslibFrontierTests.Crypto.UCDolevStrongProtocol

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.DolevStrong

private def runStep {n : ℕ} (sender : Fin n) (t : ℕ)
    (st : DSHybridState n ℕ × SyncSigState n ℕ)
    (act : Fin n ⊕ SyncSigBackQ n ℕ) : DSHybridState n ℕ × SyncSigState n ℕ :=
  match act with
  | .inl i => stepHonestParty sender t i st.1 st.2
  | .inr q => (st.1, (st.2.onBackdoor sender (t + 1) q).2)

private def runTrace {n : ℕ} (sender : Fin n) (t : ℕ)
    (init : DSHybridState n ℕ × SyncSigState n ℕ)
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) : DSHybridState n ℕ × SyncSigState n ℕ :=
  acts.foldl (runStep sender t) init

/-! ### 1. 3-party dishonest majority (`n = 3, t = 2, C = {1, 2}`, honest `sender = 0`) -/

private def dishonestMajEnd : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2
    (({} : DSHybridState 3 ℕ).recordSenderInput 0 0 42, { corrupt := ({1, 2} : Finset (Fin 3)) })
    [ .inl 0,
      .inr (.inject 0 { msg := 99, signers := [0] }),
      .inr .advanceRound,
      .inl 0,
      .inr (.inject 0 { msg := 42, signers := [0, 1] }),
      .inr (.inject 0 { msg := 99, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 0,
      .inr (.inject 0 { msg := 42, signers := [0, 1, 2] }),
      .inr .advanceRound,
      .inl 0 ]

theorem dishonestMaj_validity_witness :
    dishonestMajEnd.2.currentRound = 3 ∧
      dishonestMajEnd.1.extracted 0 = [42] ∧
      dishonestMajEnd.1.decided 2 0 = some (some 42) := by
  decide

/-! ### 2. 3-party corrupt-sender equivocation (`n = 3, t = 2, C = {0}`, honest `{1, 2}`) -/

private def equivocationEnd : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2 ({}, { corrupt := ({0} : Finset (Fin 3)) })
    [ .inl 1, .inl 2,
      .inr (.inject 1 { msg := 10, signers := [0] }),
      .inr (.inject 2 { msg := 20, signers := [0] }),
      .inr .advanceRound,
      .inl 1, .inl 2,
      .inr .advanceRound,
      .inl 1, .inl 2,
      .inr .advanceRound,
      .inl 1, .inl 2 ]

theorem corruptSender_equivocation_agreement :
    equivocationEnd.2.currentRound = 3 ∧
      10 ∈ equivocationEnd.1.extracted 1 ∧ 20 ∈ equivocationEnd.1.extracted 1 ∧
      10 ∈ equivocationEnd.1.extracted 2 ∧ 20 ∈ equivocationEnd.1.extracted 2 ∧
      equivocationEnd.1.decided 2 1 = some none ∧
      equivocationEnd.1.decided 2 2 = some none := by
  decide

/-! ### 3. 4-party late-chain pigeonhole witness (`n = 4, t = 2, C = {0, 1}`, honest `{2, 3}`) -/

private def lateChainMid : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 2 ({}, { corrupt := ({0, 1} : Finset (Fin 4)) })
    [ .inl 2, .inl 3,
      .inr .advanceRound,
      .inl 2, .inl 3,
      .inr (.inject 3 { msg := 77, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

private def lateChainEnd : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 2 lateChainMid
    [ .inr (.inject 2 { msg := 88, signers := [0, 1, 3] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

theorem lateChain_pigeonhole_witness :
    let forgeRes :=
      lateChainMid.2.onBackdoor (0 : Fin 4) 3 (.inject 2 { msg := 88, signers := [0, 1, 3] })
    forgeRes.1 = .injected false ∧
      forgeRes.2.injected 2 = [] ∧
      lateChainEnd.2.currentRound = 3 ∧
      lateChainEnd.1.decided 2 2 = some (some 77) ∧
      lateChainEnd.1.decided 2 3 = some (some 77) := by
  decide

/-! ### 4. Tightness boundary: agreement fails when `C.card > t` (`n = 4, t = 1, C = {0, 1}`) -/

private def exceedThresholdEnd : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 1 ({}, { corrupt := ({0, 1} : Finset (Fin 4)) })
    [ .inl 2, .inl 3,
      .inr .advanceRound,
      .inl 2, .inl 3,
      .inr (.inject 2 { msg := 77, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

theorem exceedThreshold_disagreement_witness :
    exceedThresholdEnd.2.currentRound = 2 ∧
      exceedThresholdEnd.1.decided 1 2 = some (some 77) ∧
      exceedThresholdEnd.1.decided 1 3 = some none := by
  decide

/-! ### 5. Honest sender cannot be pre-empted (`dsHybrid` and `fbc`) -/

private def preemptAttempt : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2 ({}, { corrupt := ({1, 2} : Finset (Fin 3)) })
    [ .inl 0, .inr .advanceRound ]

private def postSubmitComplete : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2
    (preemptAttempt.1.recordSenderInput 0 0 42, preemptAttempt.2)
    [ .inl 0, .inr .advanceRound, .inl 0, .inr .advanceRound,
      .inl 0, .inr .advanceRound, .inl 0 ]

theorem honestSender_noPreemption_witness :
    preemptAttempt.2.currentRound = 0 ∧
      preemptAttempt.2.ready 0 = false ∧
      postSubmitComplete.2.currentRound = 3 ∧
      postSubmitComplete.1.decided 2 0 = some (some 42) ∧
      (({ senderCorrupt := false } : BroadcastState 3 ℕ).onBackdoor .finalize).2.outcome =
        none := by
  decide

/-! ### 6. Direct kernel forgery rejection (length-matching differential witness) -/

theorem forgery_rejected_witness :
    let ch : SyncSigChain 3 ℕ := { msg := 99, signers := [0, 1] }
    let stUnsigned : SyncSigState 3 ℕ :=
      { currentRound := 1, corrupt := ({1, 2} : Finset (Fin 3)) }
    let stSigned : SyncSigState 3 ℕ :=
      { currentRound := 1, corrupt := ({1, 2} : Finset (Fin 3)),
        signed := fun p => if p = 0 then [99] else [] }
    let resReject := stUnsigned.onBackdoor (0 : Fin 3) 3 (.inject 0 ch)
    let resAccept := stSigned.onBackdoor (0 : Fin 3) 3 (.inject 0 ch)
    ch.signers.head? = some 0 ∧ ch.signers.Nodup ∧
      ch.signers.length = stUnsigned.currentRound + 1 ∧
      resReject.1 = .injected false ∧ resReject.2.injected 0 = [] ∧
      resAccept.1 = .injected true ∧ resAccept.2.injected 0 = [ch] := by
  decide

end CslibFrontierTests.Crypto.UCDolevStrongProtocol
