/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.NetPPT

/-!
# External `module`-mode tests for `HComMulProtocolWord.PolyTime` and `NetPPT`

Verifies total state/loop-result codec round-trips and encoding pins, reply-extractor behavior and
`fun_prop` registration, polynomial-time parameter schedules, concrete loop and handler
`IsOraclePPTOn` instantiations (at zero, constant, and linear capacities), and non-vacuous
party/network handler transitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCHComMulProtocolWordPPT

open Turing.MultiTapeTM Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

-- Codec round-trips for `HComMulHybridWordState` (empty and populated across `p0`/`p1`) and
-- `CheckLoopRes`, with distinct non-empty encodings and exact `checkResTag`/`checkResYs` pins.
example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let sPop : HComMulHybridWordState :=
      { p0 :=
          { bits := [(0, true)], req := [(0, sp)], rBit := [(0, false)]
            otData := [((0, 0), ([true, false], [true, false, true]))]
            chal1Done := [(0, 0)], chal2 := [((0, 0), [true])], sessOk := [((0, 0), true)]
            beaverD := [(0, true)], beaverU := [(0, false)], outShare := [(0, false)]
            aborted := [1] }
        p1 :=
          { bits := [(1, false)], req := [(0, sp)], choice := [((0, 0), true)]
            recvV := [((0, 0), [false, true, true])], ready0 := [(0, 0)]
            chal1 := [((0, 0), [false])], check1Ok := [((0, 0), true)]
            check2Ok := [((0, 0), true)], beaverE := [(0, false)], beaverV := [(0, true)]
            outShare := [(0, true)], aborted := [2] } }
    0 < (encHComMulHybridWordState ({} : HComMulHybridWordState)).length ∧
      encHComMulHybridWordState {} ≠ encHComMulHybridWordState sPop ∧
      hcomMulHybridWordStateDecoder.decode (encHComMulHybridWordState {}) = {} ∧
      hcomMulHybridWordStateDecoder.decode (encHComMulHybridWordState sPop) = sPop ∧
      checkLoopResDecoder.decode (encCheckLoopRes .waiting) = .waiting ∧
      checkLoopResDecoder.decode (encCheckLoopRes (.passed [true, false])) =
        .passed [true, false] ∧
      checkLoopResDecoder.decode (encCheckLoopRes .failed) = .failed ∧
      checkResTag .waiting = 0 ∧ checkResTag (.passed [true]) = 1 ∧ checkResTag .failed = 2 ∧
      checkResYs .waiting = [] ∧ checkResYs (.passed [true, false]) = [true, false] ∧
      checkResYs .failed = [] :=
  ⟨by decide, by decide, hcomMulHybridWordStateDecoder.decode_enc _,
    hcomMulHybridWordStateDecoder.decode_enc _, checkLoopResDecoder.decode_enc _,
    checkLoopResDecoder.decode_enc _, checkLoopResDecoder.decode_enc _,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Reply extractors distinguish `openedLin`, `delivered`, `aborted`, and unrelated/silent replies.
example :
    andOutOpenedBit none = none ∧
      andOutOpenedBit (some (.committed 0)) = none ∧
      andOutOpenedBit (some (.openedLin [0, 1] true)) = some true ∧
      andOutOpenedBit (some (.andVerified 0 0 1 2)) = none ∧
      andOutOpenedBit (some .aborted) = none ∧
      andOutIsAborted (some .aborted) = true ∧
      andOutIsAborted (some (.openedLin [0] false)) = false ∧
      andOutIsAborted none = false ∧
      otOutDelivered none = none ∧
      otOutDelivered (some .aborted) = none ∧
      otOutDelivered (some (.delivered [true, false])) = some [true, false] ∧
      otOutIsAborted (some .aborted) = true ∧
      otOutIsAborted (some (.delivered [])) = false ∧
      otOutIsAborted none = false := by
  decide

-- Parameter schedule certificates instantiate cleanly at zero, constant, and linear capacities.
example :
    let capLin : ℕ → ℕ := fun κ => κ + 4
    mulOTLen 0 = 3 ∧ mulExtCap capLin 0 = 32 ∧
      ComputableInPolyTime mulCheckReps encUnary encUnary ∧
      ComputableInPolyTime mulOTLen encUnary encUnary ∧
      ComputableInPolyTime (mulExtCap (fun _ => 0)) encUnary encNat ∧
      ComputableInPolyTime (mulExtCap capLin) encUnary encNat := by
  have hlin : ComputableInPolyTime (fun κ => κ + 4) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 4))
  exact ⟨by decide, by decide, computable_mulCheckReps_unary .id',
    computable_mulOTLen_unary .id', computable_mulExtCap (.const 0), computable_mulExtCap hlin⟩

-- Non-degenerate honest vs corrupted party and outer-network handler traces.
example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s1 : HComMulHybridWordState := { p0 := { req := [(0, sp)] } }
    let s2 : HComMulHybridWordState := { p0 := { req := [(0, sp)], aborted := [0] } }
    (hComMulPartyHandleWord 4 ∅ 0 (.reqMul 0 sp) {} = pure (none, s1)) ∧
      (hComMulPartyHandleWord 4 {0} 0 (.reqMul 0 sp) {} = pure (none, {})) ∧
      (hComMulNetHandleWord 4 0 ∅ (.abortParty 0 0) s1 = pure (.ack, s2)) ∧
      (hComMulNetHandleWord 4 0 {0} (.abortParty 0 0) s1 = pure (.ack, s1)) ∧
      (hComMulPartyHandleWord 4 ∅ 0 (.queryMul 0) s2 = pure (some .aborted, s2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte, MulSpec.inBounds]; rfl
  · simp only [hComMulPartyHandleWord, Finset.mem_singleton, ↓reduceIte]
  · simp only [hComMulNetHandleWord, hComMulNetP0Word, mulNetAbort0Word, Finset.notMem_empty,
      ↓reduceIte]; rfl
  · simp only [hComMulNetHandleWord, hComMulNetP0Word, Finset.mem_singleton, ↓reduceIte]
  · simp only [hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte]; rfl

-- `oppt_hComMulPartyHandleWord` and `oppt_hComMulNetHandleWord` instantiate cleanly at zero and
-- linear capacities.
example :
    (IsOraclePPTOn encMulPartyCall encMulPartyOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulPartyHandleWord 0 x.1.1.corrupted x.2.1 x.2.2 x.1.2)) ∧
    (IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetHandleWord (x.1.1.secParam + 4) x.1.1.secParam x.1.1.corrupted x.2 x.1.2)) := by
  have hlin : ComputableInPolyTime (fun κ => κ + 4) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 4))
  have hnet := oppt_hComMulNetHandleWord hlin
  exact ⟨oppt_hComMulPartyHandleWord (.const 0), hnet⟩

-- Direct external `module`-mode instantiation of `mulOppt_commitListLoop` and
-- `mulOppt_pollCommitsLoop` at a concrete unary count and slot schedule.
example :
    (IsOraclePPTOn encUnary encUnit fun k =>
      mulLow k (commitListLoop 0 (fun t => t) [] k)) ∧
    (IsOraclePPTOn encUnary encBool fun k =>
      mulLow k (pollCommitsLoop 1 (fun t => t) k)) :=
  ⟨mulOppt_commitListLoop 0 .id'
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)) (.const []) .id',
    mulOppt_pollCommitsLoop 1 .id'
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)) .id'⟩

end CslibFrontierTests.Crypto.UCHComMulProtocolWordPPT
