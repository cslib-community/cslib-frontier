/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.MulOTWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Growth
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionWrap
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Tactic.EncLen

/-!
# Tests for the word-state `fotFixedLen`-hybrid commitment protocol

Boundary witnesses for `hComHybrid0Word` at `cap = 1`, `κ = 1`: an honest commit-and-open run on
word states, rejection of forged openings, write-once slots, and the exact words of short network
messages. Two further examples concern lengths: the reply premise of the state-growth bound holds
with a polynomial bound for a concrete `fotFixedLen` port, and exported replies are not bounded by
the parameters alone.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UCHComProtocolWord

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom
open Turing.MultiTapeTM

/-- Word state after an honest `4`-session setup at `cap = 1`, `κ = 1`, before the setup check. -/
def sSetup : HComHybridWordState :=
  let r := [true, false]
  let m0s := [[false, true], [true, false], [true, true], [false, false]]
  { sender := { setup := some (r, m0s) }
    receiver :=
      { delta := some [true, false, true, false]
        chal := some ([[true, true], [true, false], [false, true], [false, false]], [[true]]) } }

/-- Word state once the honest setup response has been accepted. -/
def sPassed : HComHybridWordState :=
  { sender := { sSetup.sender with setupResp := some ⟨[true], [[true, true, false, false]]⟩ }
    receiver := { sSetup.receiver with setupPassed := true } }

/-- Word state once bit `true` has been committed in slot `0` and its masked bit accepted. -/
def sCommitted : HComHybridWordState :=
  let s := (sPassed.stepParty 1 ∅ 0 (.commit 0 true)).2
  ((s.netSendCommit ∅ 0).2.netRecvCommit 1 ∅ 0 false).2

/-- Word state once committer `0` has published the opening of `[0]`. -/
def sOpening : HComHybridWordState :=
  ((sCommitted.stepParty 1 ∅ 0 (.openLin [0])).2.netSendOpen 1 ∅ [0]).2

-- The honest setup response passes the check of verifier `1`.
example :
    let s := (sSetup.netSendSetupResponse 1 1 ∅ [[true]]).2
    s.netVerifySetup 1 1 ∅ ⟨[true], [[true, true, false, false]]⟩ = (.ack, sPassed) := by
  intro s
  rw [show s = { sSetup with sender := sPassed.sender } from rfl]
  have hc : checkSetupResp 1 1 [true, false, true, false]
      [[true, true], [true, false], [false, true], [false, false]] [[true]]
      ⟨[true], [[true, true, false, false]]⟩ = true := by decide
  simp [HComHybridWordState.netVerifySetup, sPassed, sSetup, hc]

-- An honest run delivers the committed bit, and verifier `1` learns nothing about the opening
-- before `recvOpen`.
example :
    (sCommitted.stepParty 1 ∅ 1 (.queryCommit 0)).1 = some (.committed 0) ∧
      sOpening.sender.sentOpen = [([0], (true, [false, true, true, false]))] ∧
      (sOpening.stepParty 1 ∅ 1 (.queryOpen [0])).1 = none ∧
      ((sOpening.netRecvOpen 1 ∅ [0] true [false, true, true, false]).2.stepParty 1 ∅ 1
        (.queryOpen [0])).1 = some (.openedLin [0] true) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- With both parties honest, a forged opening is ignored. With committer `0` corrupted it reaches
-- the check, fails, and aborts verifier `1`.
example :
    (sOpening.netRecvOpen 1 ∅ [0] false [false, true, true, false]).2 = sOpening ∧
      (sOpening.netRecvOpen 1 {0} [0] false [false, true, true, false]).2.receiver.aborted =
        true ∧
      ((sOpening.netRecvOpen 1 {0} [0] false [false, true, true, false]).2.stepParty 1 {0} 1
        (.queryOpen [0])).1 = some .aborted :=
  ⟨rfl, rfl, rfl⟩

-- Slots are write-once and bounded by the capacity, and corrupted party ports are inert.
example :
    (sCommitted.stepParty 1 ∅ 0 (.commit 0 false)).2 = sCommitted ∧
      (sCommitted.stepParty 1 ∅ 0 (.commit 1 true)).2 = sCommitted ∧
      (sPassed.stepParty 1 {0} 0 (.commit 0 true)).2 = sPassed :=
  ⟨rfl, rfl, rfl⟩

-- The head entry of a duplicated key determines the projected table.
example :
    let s : HComHybridWordState := { sender := { bits := [(0, true), (0, false), (2, false)] } }
    s.toAbstract.sender.bits 0 = some true ∧ s.toAbstract.sender.bits 1 = none ∧
      s.toAbstract.sender.bits 2 = some false := by
  decide

-- The two setup commands and an acknowledgement encode as short constant tags.
example :
    hComNetPort.query .startCommitterSetup = [false] ∧
      hComNetPort.query .startVerifierSetup = [true, false] ∧
      hComNetPort.reply .ack = [true, true, true, true] := by
  decide

-- The reply premise of `length_hComHybrid0Word_handle_le` holds for a concrete `fotFixedLen` port
-- with `R` polynomial in the reply bound, uniformly in `κ`, `C`, the query, and the state.
example (cap : ℕ → ℕ) :
    ∃ a d : ℕ, ∀ (κ lim : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × HComInput) ⊕ HComNetQ)
      (s : HComHybridWordState), ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.dynParty Decoder.nat (WordPort.party fotBitsIn))) lim
        (((hComHybrid0Word cap κ C).handle q).run s)),
      (encHComHybridWordState y.2).length ≤ (encHComHybridWordState s).length +
        16 * ((WordInterface.protocol hcomPartyPort hComNetPort).request q).length +
          64 * ((κ + 1) * (cap κ + κ + a * (lim + 1) ^ d + 1)) := by
  obtain ⟨a, d, h⟩ := WordPort.exists_decodeReply_length_bound
    (WordPort.dynParty Decoder.nat (WordPort.party (n := 2) fotBitsIn))
  refine ⟨a, d, fun κ lim C q s y hy => length_hComHybrid0Word_handle_le cap κ C _ ?_ q s hy⟩
  intro _ u hu m hm
  have hm' : (WordPort.dynParty Decoder.nat (WordPort.party (n := 2) fotBitsIn)).replyDecoder.decode
      u = some (.delivered m) := hm
  have hlen := h lim u hu
  rw [hm'] at hlen
  exact (Nat.le_add_right m.length 2).trans hlen

-- A `queryOpen` reply repeats the queried index list, so exported replies are not bounded by the
-- parameters alone.
example (cap : ℕ → ℕ) {I : WordInterface StringOTDynSpec} :
    ¬ Machine.IsReplyBounded (hComHybrid0Word cap) I
      (WordInterface.protocol hcomPartyPort hComNetPort) := by
  rintro ⟨bound, -, h⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let ids := List.replicate (bound p + 1) 0
  let s : HComHybridWordState := { receiver := { recvOpen := [(ids, true)] } }
  have hx := h p (.inl (1, .queryOpen ids)) s (some (.openedLin ids true), s) (by
    have hs : s.stepParty (cap 0) ∅ 1 (.queryOpen ids) = (some (.openedLin ids true), s) := by
      simp [s, HComHybridWordState.stepParty, HComReceiverWordState.poll]
    change _ ∈ OracleComp.support (ProbOracleComp.lowerWith I 0
      (pure (s.stepParty (cap 0) ∅ 1 (.queryOpen ids))))
    rw [hs, ProbOracleComp.lowerWith_pure]
    exact rfl)
  have hlen : ids.length ≤ (encHComOutput (.openedLin ids true)).length := by
    rw [encHComOutput_apply]
    enc_len [encHComOutput_toSum, Cslib.Encoding.length_encList]
  have hids : ids.length = bound p + 1 := List.length_replicate
  have hrep : (hcomPartyPort.reply (some (.openedLin ids true))).length =
      (encHComOutput (.openedLin ids true)).length + 1 := rfl
  have hx' : (hcomPartyPort.reply (some (.openedLin ids true))).length ≤ bound p := hx
  omega

end CslibFrontierTests.UCHComProtocolWord
