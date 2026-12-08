/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Ports
import Mathlib.Tactic.NormNum.Prime

/-!
# Wire-compatibility, clamping, and routed-network query tests for PVW08 OT ports

Standalone private regression suite (`-- upstream: local-only (test)`, zero public imports, zero
exported declarations) exercising the Part 1 codec, word-port, clamping, and routed-network query
layer (`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Ports.lean` and
`DualMode.lean`, #5293):

* Binary wire layouts (`encPVWCRS`, `encPVWRecvMsg`, `encPVWCiphertext`, `encPVWSendMsg`,
  `encOTBoolMsgs`, `encOTStatus`), total-decoder round trips, and non-canonical / empty word
  decoding.
* Word-port requests, replies, and `Computational.outerNetPort` layout equality for
  `fotBoolPartyPort`, `fotBoolBackPort`, `fotBoolIdealNetPort`, `pvwOTRawNetPort`, and
  `pvwOTRealNetPort`.
* Shared routed-network query eliminator and payload extractors (`pvwOTNetQElim`, `pvwOTNetQPK`,
  `pvwOTNetQCT`) across party, raw-OT, CRS-party, and CRS-backdoor routes, `PVWOTReplyFits`
  boundaries, `length_pvwOTRealNetPort_reply_le`, and `pvwClamp*` invariance/bounds on `d23`.
* Concrete polynomial-time certificates for routed query elimination/extraction, clamping, and
  dual-mode word primitives (`computableInPolyTime_pvwOTNetQElim`,
  `computableInPolyTime_pvwOTNetQPK`, `computableInPolyTime_pvwOTNetQCT`,
  `computableInPolyTime_pvwEncryptPair`, `computableInPolyTime_pvwDecrypt`,
  `computableInPolyTime_pvwExtractChoice`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCObliviousTransferPorts

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### Wire encodings, total decoders, and non-canonical words -/

/-- Layout of the wire encodings on explicit values: the first fields are framed and the last field
is unframed. -/
example :
    encPVWCRS { h := [true], u := [], v := [false, true] } =
        [true, true, false, false, false, true] ∧
      encPVWRecvMsg { a := [true], b := [false] } = [true, true, false, false] ∧
      encPVWCiphertext { c := [false], d := [true] } = [true, false, false, true] ∧
      encPVWSendMsg { ct₀ := { c := [], d := [] }, ct₁ := { c := [], d := [true] } } =
        [true, false, false, false, true] := by
  decide

/-- The total decoders invert the wire encodings on explicit words, including `encOTBoolMsgs` and
`encOTStatus`. -/
example :
    pvwCRSDecoder.decode [true, true, false, false, false, true] =
        { h := [true], u := [], v := [false, true] } ∧
      pvwRecvMsgDecoder.decode [true, true, false, false] = { a := [true], b := [false] } ∧
      pvwCiphertextDecoder.decode [true, false, false, true] = { c := [false], d := [true] } ∧
      pvwSendMsgDecoder.decode [true, false, false, false, true] =
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [], d := [true] } } ∧
      otBoolMsgsDecoder.decode (encOTBoolMsgs ⟨true, false⟩) = ⟨true, false⟩ ∧
      otStatusDecoder.decode (encOTStatus ⟨true, false, true, false⟩) =
        ⟨true, false, true, false⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Requests and replies of `fotBoolPartyPort` on explicit words, in both directions. -/
example :
    fotBoolPartyPort.query (0, .send ⟨true, false⟩) = [false, false, true, true, false, false] ∧
      fotBoolPartyPort.queryDecoder.decode [false, false, true, true, false, false] =
        (0, .send ⟨true, false⟩) ∧
      fotBoolPartyPort.query (1, .query) = [true, true, false, true] ∧
      fotBoolPartyPort.queryDecoder.decode [true, true, false, true] = (1, .query) ∧
      fotBoolPartyPort.reply (some (.delivered false)) = [true, true, false] ∧
      fotBoolPartyPort.replyDecoder.decode [true, true, false] = some (.delivered false) ∧
      fotBoolPartyPort.replyDecoder.decode [true] = some .aborted :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A routed request and a routed reply of `pvwOTRealNetPort` on explicit words, in both
directions. -/
example :
    pvwOTRealNetPort.query (.inr (.inl (.deliverPK { a := [true], b := [false] }))) =
        [true, false, true, false, true, true, false, false] ∧
      pvwOTRealNetPort.queryDecoder.decode
          [true, false, true, false, true, true, false, false] =
        .inr (.inl (.deliverPK { a := [true], b := [false] })) ∧
      pvwOTRealNetPort.reply
          (.inr (.inr (.inl (some { h := [true], u := [], v := [false, true] })))) =
        [true, true, false, true, true, true, false, false, false, true] ∧
      pvwOTRealNetPort.replyDecoder.decode
          [true, true, false, true, true, true, false, false, false, true] =
        .inr (.inr (.inl (some { h := [true], u := [], v := [false, true] }))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A backdoor request and a backdoor reply of `fotBoolIdealNetPort` on explicit words, in both
directions. -/
example :
    fotBoolIdealNetPort.query (.inr .deliver) = [true, true, false] ∧
      fotBoolIdealNetPort.queryDecoder.decode [true, true, false] = .inr .deliver ∧
      fotBoolIdealNetPort.query (.inr .abort) = [true, true, true] ∧
      fotBoolIdealNetPort.reply (.inr .ack) = [true] ∧
      fotBoolIdealNetPort.replyDecoder.decode [true] = .inr .ack :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Words that encode nothing: no receiver key has the empty word as its encoding, and the total
decoder reads the empty word as two empty words. -/
example :
    (∀ pk : PVWRecvMsg, encPVWRecvMsg pk ≠ []) ∧
      pvwRecvMsgDecoder.decode [] = { a := [], b := [] } := by
  refine ⟨fun pk h => ?_, rfl⟩
  have hlen := length_encPVWRecvMsg pk
  rw [h, List.length_nil] at hlen
  omega

/-- Words that encode nothing on `pvwOTRealNetPort`: the decoders are total, and re-encoding the
decoded value differs from the invalid word. -/
example :
    pvwOTRealNetPort.queryDecoder.decode [] = .inl (0, .send ⟨false, false⟩) ∧
      pvwOTRealNetPort.query (.inl (0, .send ⟨false, false⟩)) ≠ [] ∧
      pvwOTRealNetPort.replyDecoder.decode [true, false, true] = .inr (.inl (.pk none)) ∧
      pvwOTRealNetPort.reply (.inr (.inl (.pk none))) ≠ [true, false, true] ∧
      pvwSendMsgDecoder.decode [] =
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [], d := [] } } :=
  ⟨rfl, by decide, rfl, by decide, rfl⟩

/-- The routed real network port has the layout of `Computational.outerNetPort`: party port, OT
channel, and the party port and backdoor of the CRS functionality. -/
example : pvwOTRealNetPort = Computational.outerNetPort fotBoolPartyPort pvwOTRawNetPort
    (crsPartyPort 2 pvwCRSDecoder) (crsBackPort pvwCRSDecoder) := rfl

/-! ### Routed-network query API, reply bounds, clamping, and polytime certificates -/

/-- `pvwOTNetQPK` and `pvwOTNetQCT` extract payloads on `.deliverPK`/`.deliverCT` and return
empty defaults across all other routed queries; `pvwOTNetQElim` routes CRS party indices. -/
example :
    pvwOTNetQPK (.inr (.inl (.deliverPK { a := [true], b := [false] }))) =
        { a := [true], b := [false] } ∧
      pvwOTNetQPK (.inr (.inr (.inl (1, ())))) = { a := [], b := [] } ∧
      pvwOTNetQCT (.inr (.inl (.deliverCT
          { ct₀ := { c := [true], d := [] }, ct₁ := { c := [], d := [false] } }))) =
        { ct₀ := { c := [true], d := [] }, ct₁ := { c := [], d := [false] } } ∧
      pvwOTNetQCT (.inr (.inl .abort)) =
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [], d := [] } } ∧
      pvwOTNetQElim 0 1 2 3 (fun _ => 4) (fun _ => 5) (fun i => i.val + 6) 8
          (.inr (.inr (.inl (1, ())))) = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `PVWOTReplyFits` rejects keys/ciphertexts/CRSs exceeding the word bound and accepts them at a
sufficient bound, and `length_pvwOTRealNetPort_reply_le` bounds their encoded length. -/
example :
    ¬ PVWOTReplyFits 1 (.inr (.inl (.pk (some { a := [true, true], b := [] })))) ∧
      PVWOTReplyFits 2 (.inr (.inl (.pk (some { a := [true, true], b := [] })))) ∧
      ¬ PVWOTReplyFits 1 (.inr (.inl (.ct (some
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [false, true], d := [] } })))) ∧
      PVWOTReplyFits 2 (.inr (.inl (.ct (some
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [false, true], d := [] } })))) ∧
      (pvwOTRealNetPort.reply (.inr (.inl (.ct (some
        { ct₀ := { c := [true, false], d := [false] },
          ct₁ := { c := [false, true], d := [true, false] } }))))).length ≤ 9 * 2 + 12 := by
  refine ⟨?_, ?_, ?_, ?_, length_pvwOTRealNetPort_reply_le (by simp only [PVWOTReplyFits]; decide)⟩
  all_goals simp only [PVWOTReplyFits]; decide

/-- Clamping is invariant on canonical `pvwChoosePK` / `pvwEncryptPair` at `d23` and enforces the
explicit word-length bounds `length_pvwClamp*_le`. -/
example (α y z : ZMod (schnorrDecodableGroups.order d23)) (b : Bool) (r s₀ t₀ s₁ t₁ : ℕ)
    (msgs : OTMessages Bool) (crs : PVWCRS) :
    let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
    let B := F.elemLenBound d23
    pvwClampRecvMsg B (pvwChoosePK F d23 (pvwCRSOfExponents F d23 α y z) b r) =
        pvwChoosePK F d23 (pvwCRSOfExponents F d23 α y z) b r ∧
      pvwClampSendMsg B (pvwEncryptPair F d23 (pvwCRSOfExponents F d23 α y z)
        (pvwChoosePK F d23 (pvwCRSOfExponents F d23 α y z) b r) s₀ t₀ s₁ t₁ msgs) =
        pvwEncryptPair F d23 (pvwCRSOfExponents F d23 α y z)
          (pvwChoosePK F d23 (pvwCRSOfExponents F d23 α y z) b r) s₀ t₀ s₁ t₁ msgs ∧
      (pvwClampCRS B crs).h.length ≤ B ∧
      (pvwClampCRS B crs).u.length ≤ B ∧
      (pvwClampCRS B crs).v.length ≤ B :=
  ⟨pvwClampRecvMsg_choosePK_ofExponents _ d23 α y z b r,
    pvwClampSendMsg_encryptPair_choosePK_ofExponents _ d23 α y z b r s₀ t₀ s₁ t₁ msgs,
    length_pvwClampCRS_le _ crs⟩

/-- Polynomial-time certificates for routed query payload extraction, clamping, and dual-mode
primitives over `pvwOTRealNetPort` and `pvwOTRawNetPort` on `d23`. -/
example :
    ComputableInPolyTime (fun q => pvwClampRecvMsg 8 (pvwOTNetQPK q))
        pvwOTRealNetPort.query encPVWRecvMsg ∧
      ComputableInPolyTime (fun q => pvwClampSendMsg 8 (pvwOTNetQCT q))
        pvwOTRealNetPort.query encPVWSendMsg ∧
      ComputableInPolyTime (fun q => PVWNetR.pk (some (pvwOTNetQPK q)))
        pvwOTRealNetPort.query pvwOTRawNetPort.reply ∧
      ComputableInPolyTime (fun q => PVWNetR.ct (some (pvwOTNetQCT q)))
        pvwOTRealNetPort.query pvwOTRawNetPort.reply ∧
      ComputableInPolyTime
        (fun x : PVWCRS × PVWRecvMsg × OTMessages Bool =>
          pvwDecrypt schnorrDecodableGroups.toPrimeOrderGroupFamily d23 true 3
            (pvwEncryptPair schnorrDecodableGroups.toPrimeOrderGroupFamily d23 x.1 x.2.1
              1 2 3 4 x.2.2))
        (encProd encPVWCRS (encProd encPVWRecvMsg encOTBoolMsgs)) encBool ∧
      ComputableInPolyTime
        (fun pk : PVWRecvMsg =>
          pvwExtractChoice schnorrDecodableGroups.toPrimeOrderGroupFamily d23 5 pk)
        encPVWRecvMsg encBool := by
  have hd : ComputableInPolyTime (fun _ : Unit => d23) encUnit schnorrDecodableGroups.encDesc :=
    .const d23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact computableInPolyTime_pvwClampRecvMsg (.const 8)
      (computableInPolyTime_pvwOTNetQPK .id')
  · exact computableInPolyTime_pvwClampSendMsg (.const 8)
      (computableInPolyTime_pvwOTNetQCT .id')
  · exact computableInPolyTime_pvwNetR_pk
      ((ComputableInPolyTime.optionSome _).comp (computableInPolyTime_pvwOTNetQPK .id'))
  · exact computableInPolyTime_pvwNetR_ct
      ((ComputableInPolyTime.optionSome _).comp (computableInPolyTime_pvwOTNetQCT .id'))
  · have hpair := computableInPolyTime_pvwEncryptPair
      schnorrDecodableGroups.toPrimeOrderGroupFamily
      (hd.comp (ComputableInPolyTime.const ())) (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (.const 1) (.const 2) (.const 3) (.const 4)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    exact computableInPolyTime_pvwDecrypt schnorrDecodableGroups.toPrimeOrderGroupFamily
      (hd.comp (ComputableInPolyTime.const ())) (.const true) (.const 3) hpair
  · exact computableInPolyTime_pvwExtractChoice schnorrDecodableGroups.toPrimeOrderGroupFamily
      (hd.comp (ComputableInPolyTime.const ())) (.const 5) .id'

end CslibFrontierTests.Crypto.UCObliviousTransferPorts
