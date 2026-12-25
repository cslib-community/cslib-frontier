/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordState
import CslibFrontier.Tactic.RealizePPT

/-!
# Checked Tests for String-OT Word Ports and Strict-PPT Certificates

External `module`-mode boundary and instantiation checks exercising the public exports of
`Functionality.StringOT.WordState`, `Constructions.StringOT.Ports`, and
`Constructions.StringOT.WordState`: wire-layout and round-trip pins, zero-length and linear
schedule instantiations, and direct application of `DynHybridProtocol.IsPPT.absorbDynHybrid`.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Tests.StringOTWordState

open Turing.MultiTapeTM

/-! ### Wire-layout and round-trip pins -/

example :
    let msgs : OTMessages (List Bool) := ⟨[true, false], []⟩
    let c : StringOTCipher := ⟨[true], [false, true], [true], []⟩
    let dP := fotFixedLenPartyPort.queryDecoder.decode
    let dN := stringOTNetPort.queryDecoder.decode
    dP (fotFixedLenPartyPort.query (0, .send msgs)) = (0, .send msgs) ∧
      dP (fotFixedLenPartyPort.query (1, .choose true)) = (1, .choose true) ∧
      dP (fotFixedLenPartyPort.query (1, .query)) = (1, .query) ∧
      fotFixedLenPartyPort.reply none = [] ∧
      fotFixedLenPartyPort.reply (some .aborted) = [true] ∧
      fotFixedLenPartyPort.reply (some (.delivered [true, false])) = [true, true, true, false] ∧
      fotFixedLenBackPort.reply .ack = [] ∧
      fotFixedLenIdealNetPort.queryDecoder.decode
        (fotFixedLenIdealNetPort.query (.inr .deliver)) = .inr .deliver ∧
      dN (stringOTNetPort.query (.corruptCipher c)) = .corruptCipher c ∧
      dN (stringOTNetPort.query .readCipher) = .readCipher ∧
      dN (stringOTNetPort.query .deliverCipher) = .deliverCipher ∧
      dN (stringOTNetPort.query .abort) = .abort ∧
      stringOTNetPort.reply .ack = [] ∧ stringOTNetPort.reply (.cipher none) = [true] ∧
      stringOTNetPort.replyDecoder.decode (stringOTNetPort.reply (.cipher (some c))) =
        .cipher (some c) :=
  ⟨fotFixedLenPartyPort.queryDecoder.decode_enc _, fotFixedLenPartyPort.queryDecoder.decode_enc _,
    fotFixedLenPartyPort.queryDecoder.decode_enc _, by decide, by decide, by decide, by decide,
    fotFixedLenIdealNetPort.queryDecoder.decode_enc _, stringOTNetPort.queryDecoder.decode_enc _,
    stringOTNetPort.queryDecoder.decode_enc _, stringOTNetPort.queryDecoder.decode_enc _,
    stringOTNetPort.queryDecoder.decode_enc _, by decide, by decide,
    stringOTNetPort.replyDecoder.decode_enc _⟩

example (c : StringOTCipher) (sid : ℕ) :
    stringOTRealNetPort.queryDecoder.decode
        (stringOTRealNetPort.query (.outer (.corruptCipher c))) =
        .outer (.corruptCipher c) ∧
      stringOTRealNetPort.queryDecoder.decode
        (stringOTRealNetPort.query (.sub sid (.inr .query))) = .sub sid (.inr .query) ∧
      stringOTRealNetPort.replyDecoder.decode
        (stringOTRealNetPort.reply (.inl (.cipher (some c)))) = .inl (.cipher (some c)) ∧
      stringOTRealNetPort.replyDecoder.decode
        (stringOTRealNetPort.reply (.inr (.inr .ack))) = .inr (.inr .ack) :=
  ⟨stringOTRealNetPort.queryDecoder.decode_enc _,
    stringOTRealNetPort.queryDecoder.decode_enc _,
    stringOTRealNetPort.replyDecoder.decode_enc _,
    stringOTRealNetPort.replyDecoder.decode_enc _⟩

example :
    (encStringOTMsgs ⟨[true, false], [false]⟩).length = 6 ∧
      (encStringOTCipher ⟨[true], [false], [true, true], []⟩).length = 11 ∧
      (fotBoolBackPort.reply (.status ⟨true, true, true, true⟩)).length ≤ 11 :=
  ⟨by rw [length_encStringOTMsgs]; rfl,
    by rw [length_encStringOTCipher]; rfl,
    length_fotBoolBackPort_reply_le _⟩

/-! ### Non-vacuity certificate instantiations -/

private theorem computable_zeroLen : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encUnary :=
  ComputableInPolyTime.const 0

private theorem computable_linLen :
    ComputableInPolyTime (fun κ : ℕ => 2 * κ + 1) encUnary encUnary := by
  realize_ppt

example : (fot Bool).IsPPT fotBoolPartyPort fotBoolBackPort :=
  fotBool_isPPT

example : Machine.IsReplyBounded (fot Bool).toProtocol WordInterface.empty
    (WordInterface.protocol fotBoolPartyPort fotBoolBackPort) :=
  fotBool_isReplyBounded

example : (fotFixedLen (fun _ => 0)).IsPPT fotFixedLenPartyPort fotFixedLenBackPort :=
  fotFixedLen_isPPT computable_zeroLen

example : (fotFixedLen (fun κ => 2 * κ + 1)).IsPPT fotFixedLenPartyPort fotFixedLenBackPort :=
  fotFixedLen_isPPT computable_linLen

example : ∃ cert : PPTCertificate (fotFixedLen (fun κ => 2 * κ + 1)).toProtocol WordInterface.empty
      (WordInterface.protocol fotFixedLenPartyPort fotFixedLenBackPort),
    StepPolyBounded cert 11 0 :=
  fotFixedLen_exists_stepPolyBounded computable_linLen

example : DynHybridProtocol.IsPPT Decoder.nat (stringOTHybrid (fun κ => 2 * κ + 1))
    fotFixedLenPartyPort stringOTNetPort fotBoolPartyPort :=
  stringOTHybrid_isPPT computable_linLen

example : Machine.IsReplyBounded (stringOTHybrid (fun κ => 2 * κ + 1))
    (WordInterface.net (WordPort.dynParty Decoder.nat fotBoolPartyPort))
    (WordInterface.protocol fotFixedLenPartyPort stringOTNetPort) :=
  stringOTHybrid_isReplyBounded
    (((Cslib.PolynomiallyBounded.const 2).mul .id).add (.const 1))

/-! ### Direct compatibility with `DynHybridProtocol.IsPPT.absorbDynHybrid` -/

example (C : Finset (Fin 2))
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary)
    (hlenP : Cslib.PolynomiallyBounded len)
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool))
        (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (OTOutput (List Bool))
        (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply))}
    (hZ : Z.IsPPT fotFixedLenPartyPort
      (WordPort.sum fotFixedLenPartyPort stringOTRealNetPort)) :
    SSP.Distinguisher.IsPPT (absorbDynHybrid C (stringOTHybrid len) Z)
      (WordInterface.dynSession Decoder.nat
        (WordInterface.exec fotBoolPartyPort fotBoolIdealNetPort)) :=
  DynHybridProtocol.IsPPT.absorbDynHybrid Decoder.nat C
    (WordPort.computable_partyIndex fotFixedLenInPort)
    hZ (stringOTHybrid_isPPT hlen) (stringOTHybrid_isReplyBounded hlenP)

/-! ### Zero-length schedule boundary witness -/

example :
    let s0 : FixedLenOTState := { msgLen := 0 }
    let s1 := (fotFixedLenInput 0 (.send ⟨[true, false], [true]⟩) s0).2
    let s2 := (fotFixedLenInput 1 (.choose false) s1).2
    let s3 := (fotFixedLenBackdoor .deliver s2).2
    (fotFixedLenInput 1 .query s3).1 = some (.delivered []) :=
  rfl

end Cslib.Crypto.Protocols.UC.Tests.StringOTWordState
