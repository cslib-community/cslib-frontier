/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Realize
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the strict-PPT certificates and the UC emulation of PVW08 oblivious transfer

Checks of the word ports, the simulator's certificates, the certificate of the DDH distinguisher
`pvwDDHDistinguisher`, and the emulation witnesses of the PVW08 dual-mode DDH 1-out-of-2 OT
protocol in the CRS-hybrid model
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean`, #8377,
#5293). The file is a `module` with ordinary imports, so it sees what a client of the library sees.

Checked with no hypothesis:

* the encodings `encPVWCRS`, `encPVWRecvMsg`, `encPVWCiphertext`, `encPVWSendMsg` and the ports
  `fotBoolPartyPort`, `pvwOTRealNetPort`, `fotBoolIdealNetPort` on explicit words: the layouts,
  the round trips through the total decoders, what the decoders return on words that encode
  nothing, and the `Computational.outerNetPort` layout;
* a concrete strict-PPT environment `Z` end to end (admitted tester for every corruption set,
  `isPPT_pvwDDHDistinguisher` directly on `schnorrDecodableGroups` with no decoder hypothesis, and
  `pvwOTDummyWitness_of_ddh`);
* the simulator's certificates `pvwOTSim_isPPT` and `isPPT_compSim_pvwOTSim` at the Schnorr group
  of order `11` in `(ZMod 23)ˣ` with the constant setup, and `PVWOTReplyFits` boundaries.
-/

namespace CslibFrontierTests.Crypto.UCObliviousTransferPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Words: layouts, round trips and words that encode nothing -/

/-- Layout of the wire encodings on explicit values: the first fields are framed and the last
field is unframed. -/
example :
    encPVWCRS { h := [true], u := [], v := [false, true] } =
        [true, true, false, false, false, true] ∧
      encPVWRecvMsg { a := [true], b := [false] } = [true, true, false, false] ∧
      encPVWCiphertext { c := [false], d := [true] } = [true, false, false, true] ∧
      encPVWSendMsg { ct₀ := { c := [], d := [] }, ct₁ := { c := [], d := [true] } } =
        [true, false, false, false, true] := by
  decide

/-- The total decoders invert the four wire encodings on those words. -/
example :
    pvwCRSDecoder.decode [true, true, false, false, false, true] =
        { h := [true], u := [], v := [false, true] } ∧
      pvwRecvMsgDecoder.decode [true, true, false, false] = { a := [true], b := [false] } ∧
      pvwCiphertextDecoder.decode [true, false, false, true] = { c := [false], d := [true] } ∧
      pvwSendMsgDecoder.decode [true, false, false, false, true] =
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [], d := [true] } } :=
  ⟨rfl, rfl, rfl, rfl⟩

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

/-- Words that encode nothing. No receiver key has the empty word as its encoding, and the total
decoder reads the empty word as the key of two empty words. -/
example :
    (∀ pk : PVWRecvMsg, encPVWRecvMsg pk ≠ []) ∧
      pvwRecvMsgDecoder.decode [] = { a := [], b := [] } := by
  refine ⟨fun pk h => ?_, rfl⟩
  have hlen := length_encPVWRecvMsg pk
  rw [h, List.length_nil] at hlen
  omega

/-- Words that encode nothing, on the routed real network port: the decoders are total, and
encoding the decoded value does not give the word back. -/
example :
    pvwOTRealNetPort.queryDecoder.decode [] = .inl (0, .send ⟨false, false⟩) ∧
      pvwOTRealNetPort.query (.inl (0, .send ⟨false, false⟩)) ≠ [] ∧
      pvwOTRealNetPort.replyDecoder.decode [true, false, true] = .inr (.inl (.pk none)) ∧
      pvwOTRealNetPort.reply (.inr (.inl (.pk none))) ≠ [true, false, true] ∧
      pvwSendMsgDecoder.decode [] = { ct₀ := { c := [], d := [] }, ct₁ := { c := [], d := [] } } :=
  ⟨rfl, by decide, rfl, by decide, rfl⟩

/-- The routed real network port has the layout of `Computational.outerNetPort`: party port, OT
channel, and the party port and the backdoor of the CRS functionality. -/
example : pvwOTRealNetPort = Computational.outerNetPort fotBoolPartyPort pvwOTRawNetPort
    (crsPartyPort 2 pvwCRSDecoder) (crsBackPort pvwCRSDecoder) := rfl

/-! ### Concrete tester, end to end -/

/-- A concrete tester, end to end. The environment `Z` makes one request: it asks the receiver for
its output and accepts exactly when the receiver reports a delivery of `true`. It is strict PPT
over `fotBoolPartyPort` and the control port `pvwOTRealNetPort`; it is an admitted tester against
the dummy adversary for every corruption set; the DDH distinguisher `pvwDDHDistinguisher` built
from it and a constant sampler is strict PPT directly at `schnorrDecodableGroups`
(`isPPT_pvwDDHDistinguisher`, with no decoder hypothesis); and under the hypotheses of
`pvwOTDummyWitness_of_ddh` its real execution with the dummy adversary and its ideal execution
with the simulator are computationally close, for every corruption set. -/
example :
    let Z : PVWEnvironment :=
      fun _ _ => (fun r => decide (r = (some (.delivered true) : Option (OTOutput Bool)))) <$>
        queryParty (1 : Fin 2) (.query : OTInput Bool)
    let draw : Computational.Sampler := fun _ => pure [true, false]
    Z.IsPPT fotBoolPartyPort pvwOTRealNetPort ∧
      (∀ C, (pvwOTSource pvwOTRealNetPort).Tests fotBoolPartyPort pvwOTRealNetPort
        (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
          (RoutedNetR (OTOutput Bool) PVWFullNetR)) C Z) ∧
      (∀ C : Finset (Fin 2), (pvwDDHDistinguisher schnorrDecodableGroups C Z draw).IsPPT) ∧
      ∀ {d : ℕ → schnorrDecodableGroups.Desc},
        ComputableInPolyTime d encUnary schnorrDecodableGroups.encDesc →
        schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)) →
        ∀ C : Finset (Fin 2),
        Computational.Close
          (exec (pvwOTProtocol schnorrDecodableGroups d)
            (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
              (RoutedNetR (OTOutput Bool) PVWFullNetR)) C Z)
          (exec (fot Bool).toProtocol (pvwOTSim schnorrDecodableGroups d) C Z) := by
  intro Z draw
  have hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort := by
    have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
    have hq :=
      (WordInterface.exec fotBoolPartyPort pvwOTRealNetPort).isOraclePPTOn_lowerWith_query
        (query := fun _ : EnvParam => (Sum.inl ((1 : Fin 2), (.query : OTInput Bool)) :
          (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ))
        (limit := EnvParam.replyBound) (.const _) (.const _) hb
    have hacc : ComputableInPolyTime
        (fun r : Option (OTOutput Bool) => decide (r = some (.delivered true)))
        fotBoolPartyPort.reply encBool :=
      ComputableInPolyTime.id'.decide_eq'
        (.const (some (.delivered true) : Option (OTOutput Bool)))
    refine ((IsOraclePPTOn.iff_encoded.mpr hq).map hacc).congr fun e _ o s => ?_
    apply congrArg (fun p => ProbOracleComp.runWith o p s)
    simp [Z, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) [true, false]).isPPTOn
  exact ⟨hZ, fun C => pvwOTSource_tests_dummy C hZ,
    fun C => isPPT_pvwDDHDistinguisher schnorrDecodableGroups C hZ hdraw,
    fun hd hddh C =>
      (pvwOTDummyWitness_of_ddh schnorrDecodableGroups hd hddh).close C Z
        (pvwOTSource_tests_dummy C hZ)⟩

/-! ### Certificates at a concrete group, with no hypothesis -/

/-- The simulator's certificates at the Schnorr group of prime order `11` inside `(ZMod 23)ˣ`,
generated by `2`, with the constant setup: the simulator is strict PPT and its composition with
the dummy adversary is strict PPT. -/
example :
    let d23 : schnorrDecodableGroups.Desc :=
      ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
    schnorrDecodableGroups.order d23 = 11 ∧
      (pvwOTSim schnorrDecodableGroups fun _ => d23).IsPPT fotBoolIdealNetPort
        pvwOTRealNetPort ∧
      (compSim (pvwOTSim schnorrDecodableGroups fun _ => d23)
        (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
          (RoutedNetR (OTOutput Bool) PVWFullNetR))).IsPPT fotBoolIdealNetPort
        pvwOTRealNetPort := by
  intro d23
  exact ⟨rfl, pvwOTSim_isPPT schnorrDecodableGroups (.const d23),
    isPPT_compSim_pvwOTSim schnorrDecodableGroups (.const d23) pvwOTRealNetPort
      pvwOTSource_eligible_dummy.1⟩

/-! ### Reply-size predicate boundaries -/

/-- `PVWOTReplyFits` rejects a receiver key or ciphertext pair with a word longer than the bound,
and accepts them at a sufficient bound. -/
example :
    ¬ PVWOTReplyFits 1 (.inr (.inl (.pk (some { a := [true, true], b := [] })))) ∧
      PVWOTReplyFits 2 (.inr (.inl (.pk (some { a := [true, true], b := [] })))) ∧
      ¬ PVWOTReplyFits 1 (.inr (.inl (.ct (some
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [false, true], d := [] } })))) ∧
      PVWOTReplyFits 2 (.inr (.inl (.ct (some
        { ct₀ := { c := [], d := [] }, ct₁ := { c := [false, true], d := [] } })))) := by
  simp only [PVWOTReplyFits]
  decide

end CslibFrontierTests.Crypto.UCObliviousTransferPPT
