/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.EquivCore

/-!
# Concrete Word-Port, State, and Core-Equivalence Tests for `hComMulSimWord`

Module-mode usability client and concrete boundary/state tests for `HComMulSimWord.Ports`,
`HComMulSimWord.Core`, and `HComMulSimWord.EquivCore`.
-/

namespace CslibFrontierTests.Crypto.UCHComMulSimWord

open Cslib
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HComMulSimWord
open Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal
open Turing.MultiTapeTM

/-! ### Word-port codecs, `reqGet`, and AND-slot inspection checks -/

/- Concrete round-trip checks for `mulOTPartyPort`, `mulOTBackPort`, `mulNetPort`, and
`hcomMulSimWordStateDecoder` on non-trivial records. -/
private example :
    let sp : MulSpec := ⟨1, 2, 3, 4⟩
    let sid : MulOTSID := ⟨sp, 5, 2⟩
    let qOT : Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool)) :=
      (0, ⟨sid, .send ⟨[true, false, true], [false, true, false]⟩⟩)
    let bOT : SubSessionBackdoor MulOTSID OTBackdoor := ⟨sid, .deliver⟩
    let qNet : MulNetQ := .respondChal2 5 2 [true, false, true]
    let st : HComMulSimWordState :=
      { p0 :=
          { req := [(5, sp)], rBit := [(5, false)], otStarted := [(5, 2)],
            chal1Done := [(5, 2)], chal2 := [((5, 2), [true, false])],
            sessOk := [((5, 2), true)], beaverD := [(5, true)], beaverU := [(5, false)],
            outShare := [(5, false)], aborted := [6] },
        p1 :=
          { req := [(5, sp)], choice := [((5, 2), true)], recvV := [((5, 2), [true, false])],
            ready0 := [(5, 2)], chal1 := [((5, 2), [false, true])],
            check1Ok := [((5, 2), true)], check2Ok := [((5, 2), true)],
            beaverE := [(5, false)], beaverV := [(5, false)], outShare := [(5, false)],
            aborted := [6] },
        ot :=
          { msgs := [(sid, ⟨[true, false], [false, true]⟩)],
            choice := [(sid, true)], deliv := [sid], abort := [] },
        chal1Data := [((5, 2), ⟨[true], [false], [true]⟩)],
        chal2Data := [((5, 2), ⟨[false], [true], [false]⟩)],
        hcom := HComAndWordState.init 10 }
    mulNetPort.queryDecoder.decode (mulNetPort.query qNet) = qNet ∧
      mulNetPort.replyDecoder.decode (mulNetPort.reply (.challenge (some [true, false]))) =
        .challenge (some [true, false]) ∧
      mulOTPartyPort.reply (some (.delivered [true, false])) = [true, true, true, false] ∧
      chalTripleDecoder.decode (encChalTriple ⟨[true], [false], [true]⟩) =
        ⟨[true], [false], [true]⟩ ∧
      mulOTPartyPort.queryDecoder.decode (mulOTPartyPort.query qOT) = qOT ∧
      mulOTBackPort.queryDecoder.decode (mulOTBackPort.query bOT) = bOT ∧
      hcomMulSimWordStateDecoder.decode (encHComMulSimWordState st) = st := by
  refine ⟨by decide, by decide, by decide, by decide,
    mulOTPartyPort.queryDecoder.decode_enc _,
    mulOTBackPort.queryDecoder.decode_enc _,
    hcomMulSimWordStateDecoder.decode_enc _⟩

/- Noncomputable `hcomMulRealNetPort` round-trips and `reqGet` boundary filtering for
out-of-bounds or non-distinct `MulSpec` entries. -/
private example (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ)
    (r : RoutedNetR HComMulOutput HComMulCompNetR) :
    hcomMulRealNetPort.queryDecoder.decode (hcomMulRealNetPort.query q) = q ∧
      hcomMulRealNetPort.replyDecoder.decode (hcomMulRealNetPort.reply r) = r ∧
      reqGet 5 [(0, ⟨1, 2, 3, 4⟩), (1, ⟨0, 1, 0, 2⟩), (2, ⟨5, 1, 2, 3⟩)] 0 = some ⟨1, 2, 3, 4⟩ ∧
      reqGet 5 [(0, ⟨1, 2, 3, 4⟩), (1, ⟨0, 1, 0, 2⟩), (2, ⟨5, 1, 2, 3⟩)] 1 = none ∧
      reqGet 5 [(0, ⟨1, 2, 3, 4⟩), (1, ⟨0, 1, 0, 2⟩), (2, ⟨5, 1, 2, 3⟩)] 2 = none :=
  ⟨hcomMulRealNetPort.queryDecoder.decode_enc q,
    hcomMulRealNetPort.replyDecoder.decode_enc r,
    rfl, rfl, rfl⟩

/- `andSlotIsIdle` and `andSlotIsVerified` distinguish `.idle`, `.pending`, `.verified`, and
`.aborted` slots even when bank `0` has `aborted = true`. -/
private example :
    let h0 := HComAndWordState.init 4
    let h1 : HComAndWordState :=
      { hcom :=
          { bank0 := { h0.hcom.bank0 with aborted := true },
            bank1 := h0.hcom.bank1 },
        andSlots0 := [(1, .pending 0 0), (2, .verified 0 0), (3, .aborted)],
        andSlots1 := [] }
    andSlotIsIdle h1 0 0 = true ∧
      andSlotIsIdle h1 0 1 = false ∧
      andSlotIsIdle h1 0 2 = false ∧
      andSlotIsIdle h1 0 3 = false ∧
      andSlotIsVerified h1 0 0 = false ∧
      andSlotIsVerified h1 0 1 = false ∧
      andSlotIsVerified h1 0 2 = true ∧
      andSlotIsVerified h1 0 3 = false := by
  intro h0 h1
  simp [andSlotIsIdle_eq, andSlotIsVerified_eq, HComAndWordState.toHComAndState_andSlots, h1,
    List.lookup]

/-! ### `MulOTWordState`, `extractShare`, and core equivalence witnesses -/

/- Concrete `MulOTWordState` send/choose/deliver transitions update `statusOf` flags, match
`multiOTStepIn` / `multiOTStepBack` via `ot_stepIn_eq` and `ot_stepBack_eq`, normalize sender
messages to `mulOTLen 0`, and satisfy `toSimState_init`. -/
private example :
    let sp : MulSpec := ⟨0, 0, 1, 1⟩
    let sid : MulOTSID := ⟨sp, 0, 0⟩
    let msgs : OTMessages (List Bool) := ⟨[true, false], [true]⟩
    let ot0 : MulOTWordState := {}
    let ot1 := (ot0.stepIn 0 0 ⟨sid, .send msgs⟩).2
    let ot2 := (ot1.stepIn 0 1 ⟨sid, .choose true⟩).2
    let ot3 := (ot2.stepBack ⟨sid, .deliver⟩).2
    (ot1.statusOf sid).senderReady = true ∧
      (ot1.statusOf sid).receiverReady = false ∧
      (ot3.statusOf sid).delivered = true ∧
      (ot3.statusOf sid).aborted = false ∧
      (fitOTMessages (mulOTLen 0) msgs).m₁.length = mulOTLen 0 ∧
      ((ot0.stepIn 0 0 ⟨sid, .send msgs⟩).1,
        (ot0.stepIn 0 0 ⟨sid, .send msgs⟩).2.get 0) =
        multiOTStepIn 0 ⟨sid, .send msgs⟩ (ot0.get 0) ∧
      ((ot2.stepBack ⟨sid, .deliver⟩).1, (ot2.stepBack ⟨sid, .deliver⟩).2.get 0) =
        multiOTStepBack ⟨sid, .deliver⟩ (ot2.get 0) ∧
      (HComMulSimWordState.init 3 0).toSimState 3 0 = HComMulSimState.init 3 0 := by
  refine ⟨by decide, by decide, by decide, by decide, length_fitOTMessages_m₁ _ _,
    ot_stepIn_eq 0 0 _ {}, ot_stepBack_eq 0 _ _, toSimState_init 3 0⟩

/- `IdealWF` is preserved across `idealNetOracle (fHComMul (fun _ => 3)) ∅` runs that mix an
invalid (ignored) `reqMul` and a valid in-bounds `reqMul`, `extractShare0` / `extractShare1` match
concrete bank bits, and `dummyAdversary` is uniform strict PPT over `hcomMulRealNetPort`. -/
private example {sF' : HComMulState} {r : HComMulBackR}
    (h : (r, sF') ∈ (ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) ∅)
      (do
        let _ ← qIdealParty 0 (.reqMul 0 ⟨0, 1, 0, 2⟩)
        let _ ← qIdealParty 0 (.reqMul 1 ⟨0, 1, 2, 0⟩)
        qIdealBack (.queryMul 1))
      (HComMulState.init 3 ∅)).support) :
    IdealWF 3 sF' ∧
      (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR)).IsPPT hcomMulRealNetPort hcomMulRealNetPort ∧
      extractShare0 2 0 0 true true (HComAndWordState.init 10) = true ∧
      extractShare1 2 0 0 true
        ((HComAndWordState.init 10).setBankBit 1 (slotRecvV 2 0 0 0 0) true) = true := by
  refine ⟨idealWF_runWith (fun _ => 3) ∅ _ (idealWF_init 3 ∅) h,
    Adversary.isPPT_dummyAdversary 2 hcomMulRealNetPort, by decide, by decide⟩

end CslibFrontierTests.Crypto.UCHComMulSimWord
