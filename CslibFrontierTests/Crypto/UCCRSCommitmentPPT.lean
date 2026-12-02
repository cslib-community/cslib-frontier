/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the strict-PPT certificates and the UC emulation of the CRS commitment

Checks of the word ports, the simulator's certificates, the certificate of the DDH distinguisher
`fixedCRSRun`, and the emulation witnesses of the dual-mode DDH commitment in the CRS-hybrid model
(`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Realize.lean`, #8377, #5293). The
file is a `module` with ordinary imports, so it sees what a client of the library sees.

Checked with no hypothesis:

* the encodings `encCRSTriple`, `encCRSCommitMsg`, `encCRSOpenMsg` and the ports `fcomPartyPort`,
  `crsCommitRealNetPort`, `fcomIdealNetPort` on explicit words: the layouts, the round trips
  through the total decoders, what the decoders return on words that encode nothing, and the
  `Computational.outerNetPort` layout;
* a concrete strict-PPT environment `Z` end to end (admitted tester for every corruption set,
  `isPPT_fixedCRSRun` with and without `absorbAdversary`, and `crsCommitDummyWitness_of_ddh`);
* the simulator's certificates `crsCommitSim_isPPT` and `isPPT_compSim_crsCommitSim` at the Schnorr
  group of order `11` in `(ZMod 23)ˣ` with the constant setup, `isPPT_fixedCRSRun` at a family
  that has this one group (whose description decoder is a constant), and `CRSCommitReplyFits`
  boundaries.
-/

namespace CslibFrontierTests.Crypto.UCCRSCommitmentPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Words: layouts, round trips and words that encode nothing -/

/-- Layout of the three message encodings on explicit values: the first fields are framed, the
last field is not, and the exponent of an opening is in binary, least significant bit first. -/
example :
    encCRSTriple { h := [true], u := [], v := [false, true] } =
        [true, true, false, false, false, true] ∧
      encCRSCommitMsg { c₁ := [true], c₂ := [false] } = [true, true, false, false] ∧
      encCRSOpenMsg { bit := true, rand := 5 } = [true, true, false, true, false, true] := by
  decide

/-- The total decoders invert the three encodings on those words. -/
example :
    crsTripleDecoder.decode [true, true, false, false, false, true] =
        { h := [true], u := [], v := [false, true] } ∧
      crsCommitMsgDecoder.decode [true, true, false, false] = { c₁ := [true], c₂ := [false] } ∧
      crsOpenMsgDecoder.decode [true, true, false, true, false, true] =
        { bit := true, rand := 5 } := by
  decide

/-- Requests and replies of `fcomPartyPort` on explicit words, in both directions: the framed unary
party index followed by the payload, and the replies `[true]` (receipt) and `[true, true, b]`
(opening to `b`). -/
example :
    fcomPartyPort.query (0, .commit true) = [false, false, true] ∧
      fcomPartyPort.queryDecoder.decode [false, false, true] = (0, .commit true) ∧
      fcomPartyPort.query (1, .query) = [true, true, false, true, true] ∧
      fcomPartyPort.queryDecoder.decode [true, true, false, true, true] = (1, .query) ∧
      fcomPartyPort.reply (some (.opened false)) = [true, true, false] ∧
      fcomPartyPort.replyDecoder.decode [true, true, false] = some (.opened false) ∧
      fcomPartyPort.replyDecoder.decode [true] = some .receipt := by
  decide

/-- A routed request and a routed reply of `crsCommitRealNetPort` on explicit words, in both
directions: the tag `[true, false]` selects the commitment channel and the tag
`[true, true, false]` the routed party port of the CRS functionality. -/
example :
    crsCommitRealNetPort.query (.inr (.inl (.deliverCommit { c₁ := [true], c₂ := [false] }))) =
        [true, false, true, false, true, true, false, false] ∧
      crsCommitRealNetPort.queryDecoder.decode
          [true, false, true, false, true, true, false, false] =
        .inr (.inl (.deliverCommit { c₁ := [true], c₂ := [false] })) ∧
      crsCommitRealNetPort.reply
          (.inr (.inr (.inl (some { h := [true], u := [], v := [false, true] })))) =
        [true, true, false, true, true, true, false, false, false, true] ∧
      crsCommitRealNetPort.replyDecoder.decode
          [true, true, false, true, true, true, false, false, false, true] =
        .inr (.inr (.inl (some { h := [true], u := [], v := [false, true] }))) := by
  decide

/-- A backdoor request and a backdoor reply of `fcomIdealNetPort` on explicit words, in both
directions. -/
example :
    fcomIdealNetPort.query (.inr .deliverOpen) = [true, true, true] ∧
      fcomIdealNetPort.queryDecoder.decode [true, true, true] = .inr .deliverOpen ∧
      fcomIdealNetPort.reply (.inr (some (.opened true))) = [true, true, true, true] ∧
      fcomIdealNetPort.replyDecoder.decode [true, true, true, true] =
        .inr (some (.opened true)) := by
  decide

/-- Words that encode nothing. No commitment message has the empty word as its encoding, and the
total decoder reads the empty word as the message of two empty words. -/
example :
    (∀ c : CRSCommitMsg, encCRSCommitMsg c ≠ []) ∧
      crsCommitMsgDecoder.decode [] = { c₁ := [], c₂ := [] } := by
  refine ⟨fun c h => ?_, rfl⟩
  have hlen := length_encCRSCommitMsg c
  rw [h, List.length_nil] at hlen
  omega

/-- Words that encode nothing, on the routed real network port: the decoders are total, and
encoding the decoded value does not give the word back. -/
example :
    crsCommitRealNetPort.queryDecoder.decode [] = .inl (0, .commit false) ∧
      crsCommitRealNetPort.query (.inl (0, .commit false)) ≠ [] ∧
      crsCommitRealNetPort.replyDecoder.decode [true, false, true] =
        .inr (.inl (.commitMsg none)) ∧
      crsCommitRealNetPort.reply (.inr (.inl (.commitMsg none))) ≠ [true, false, true] ∧
      crsOpenMsgDecoder.decode [] = { bit := false, rand := 0 } := by
  decide

/-- The routed real network port has the layout of `Computational.outerNetPort`: party port,
commitment channel, and the party port and the backdoor of the CRS functionality. -/
example : crsCommitRealNetPort = Computational.outerNetPort fcomPartyPort crsCommitRawNetPort
    (crsPartyPort 2 crsTripleDecoder) (crsBackPort crsTripleDecoder) := rfl

/-! ### Concrete tester, end to end -/

/-- A concrete tester, end to end. The environment `Z` makes one request: it asks the receiver for
its output and accepts exactly when the receiver reports an opening to `true`. It is strict PPT
over `fcomPartyPort` and the control port `crsCommitRealNetPort`; it is an admitted tester against
the dummy adversary for every corruption set; given a total decoder of group descriptions, the
DDH distinguisher `fixedCRSRun` built from it and a constant sampler is strict PPT at
`schnorrGroups`, with the dummy adversary absorbed (`isPPT_fixedCRSRun`) and as it stands; and
under the hypotheses of `crsCommitDummyWitness_of_ddh` its real execution with the dummy adversary
and its ideal execution with the simulator are computationally close, for every corruption set. -/
example :
    let Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR) :=
      fun _ _ => (fun r => decide (r = (some (.opened true) : Option CommitmentOutput))) <$>
        queryParty (1 : Fin 2) (.query : CommitmentInput)
    let draw : Computational.Sampler := fun _ => pure [true, false]
    Z.IsPPT fcomPartyPort crsCommitRealNetPort ∧
      (∀ C, (crsCommitSource crsCommitRealNetPort).Tests fcomPartyPort crsCommitRealNetPort
        (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
          (RoutedNetR CommitmentOutput CRSCommitFullNetR)) C Z) ∧
      (∀ (_ : Decoder schnorrGroups.encDesc) (C : Finset (Fin 2)),
        (fixedCRSRun schnorrGroups C
          (absorbAdversary C (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
            (RoutedNetR CommitmentOutput CRSCommitFullNetR)) Z) draw).IsPPT ∧
          (fixedCRSRun schnorrGroups C Z draw).IsPPT) ∧
      ∀ {d : ℕ → schnorrGroups.Desc}, ComputableInPolyTime d encUnary schnorrGroups.encDesc →
        Decoder schnorrGroups.encDesc → schnorrGroups.DDH (fun n => PMF.pure (d n)) →
        ∀ C : Finset (Fin 2),
        Computational.Close
          (exec (crsCommitProtocol schnorrGroups d)
            (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
              (RoutedNetR CommitmentOutput CRSCommitFullNetR)) C Z)
          (exec fcom.toProtocol (crsCommitSim schnorrGroups d) C Z) := by
  intro Z draw
  have hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort := by
    have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
    have hq :=
      (WordInterface.exec fcomPartyPort crsCommitRealNetPort).isOraclePPTOn_lowerWith_query
        (query := fun _ : EnvParam => (Sum.inl ((1 : Fin 2), (.query : CommitmentInput)) :
          (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ))
        (limit := EnvParam.replyBound) (.const _) (.const _) hb
    have hacc : ComputableInPolyTime
        (fun r : Option CommitmentOutput => decide (r = some (.opened true)))
        fcomPartyPort.reply encBool :=
      ComputableInPolyTime.id'.decide_eq' (.const (some (.opened true) : Option CommitmentOutput))
    refine ((IsOraclePPTOn.iff_encoded.mpr hq).map hacc).congr fun e _ o s => ?_
    apply congrArg (fun p => ProbOracleComp.runWith o p s)
    simp [Z, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) [true, false]).isPPTOn
  refine ⟨hZ, fun C => crsCommitSource_tests_dummy C hZ, fun descDecoder C => ?_,
    fun hd descDecoder hddh C =>
      (crsCommitDummyWitness_of_ddh schnorrGroups hd descDecoder hddh).close C Z
        (crsCommitSource_tests_dummy C hZ)⟩
  have h := isPPT_fixedCRSRun schnorrGroups descDecoder C crsCommitSource_eligible_dummy.1 hZ
    (crsCommitSource_tests_dummy C hZ).2 hdraw
  exact ⟨h, by rwa [absorbAdversary_dummy] at h⟩

/-! ### Certificates at a concrete group, with no hypothesis -/

/-- The simulator's certificates at the Schnorr group of prime order `11` inside `(ZMod 23)ˣ`,
generated by `2`, with the constant setup: the simulator is strict PPT and its composition with
the dummy adversary is strict PPT. -/
example :
    let d23 : schnorrGroups.Desc :=
      ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
    schnorrGroups.order d23 = 11 ∧
      (crsCommitSim schnorrGroups fun _ => d23).IsPPT fcomIdealNetPort
        crsCommitRealNetPort ∧
      (compSim (crsCommitSim schnorrGroups fun _ => d23)
        (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
          (RoutedNetR CommitmentOutput CRSCommitFullNetR))).IsPPT fcomIdealNetPort
        crsCommitRealNetPort := by
  intro d23
  exact ⟨rfl, crsCommitSim_isPPT schnorrGroups (.const d23),
    isPPT_compSim_crsCommitSim schnorrGroups (.const d23) crsCommitRealNetPort
      crsCommitSource_eligible_dummy.1⟩

/-- The decoder hypothesis of `isPPT_fixedCRSRun` can be met on Schnorr-group words: the
restriction of `schnorrGroups` to the single group of order `11` is a family with a total decoder
of descriptions (a constant), and there `fixedCRSRun` is strict PPT for every strict-PPT
environment and sampler and every corruption set. This is about the running time of the
distinguisher only: DDH does not hold in one fixed group. -/
example : ∃ F : PrimeOrderGroupFamily, Nonempty (Decoder F.encDesc) ∧
    (∀ desc, F.order desc = 11) ∧
    ∀ (C : Finset (Fin 2))
      {Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)} {draw : Computational.Sampler},
      Z.IsPPT fcomPartyPort crsCommitRealNetPort → IsPPTOn encUnary encBits draw →
        (fixedCRSRun F C Z draw).IsPPT := by
  let d23 : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  let enc : { d : schnorrGroups.Desc // d = d23 } ↪ List Bool :=
    (Function.Embedding.subtype _).trans schnorrGroups.encDesc
  let F : PrimeOrderGroupFamily :=
    { Desc := { d : schnorrGroups.Desc // d = d23 }
      encDesc := enc
      order d := schnorrGroups.order d.val
      prime_order d := schnorrGroups.prime_order d.val
      Carrier d := schnorrGroups.Carrier d.val
      addCommGroup d := schnorrGroups.addCommGroup d.val
      module d := schnorrGroups.module d.val
      generator d := schnorrGroups.generator d.val
      card_carrier d := schnorrGroups.card_carrier d.val
      generator_ne_zero d := schnorrGroups.generator_ne_zero d.val
      encode d := schnorrGroups.encode d.val
      encode_injective d := schnorrGroups.encode_injective d.val
      add p := schnorrGroups.add (p.1.val, p.2)
      add_encode d := schnorrGroups.add_encode d.val
      smul p := schnorrGroups.smul (p.1.val, p.2)
      smul_encode d := schnorrGroups.smul_encode d.val
      computableInPolyTime_order :=
        schnorrGroups.computableInPolyTime_order.comp (ComputableInPolyTime.of_eq fun _ => rfl)
      computableInPolyTime_generator :=
        schnorrGroups.computableInPolyTime_generator.comp
          (ComputableInPolyTime.of_eq fun _ => rfl)
      computableInPolyTime_add :=
        schnorrGroups.computableInPolyTime_add.comp
          (((ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl).comp
            (ComputableInPolyTime.fst enc (encProd encBits encBits))).prod
            (ComputableInPolyTime.snd enc (encProd encBits encBits)))
      computableInPolyTime_smul :=
        schnorrGroups.computableInPolyTime_smul.comp
          (((ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl).comp
            (ComputableInPolyTime.fst enc (encProd encNat encBits))).prod
            (ComputableInPolyTime.snd enc (encProd encNat encBits))) }
  have descDecoder : Decoder F.encDesc :=
    { decode := fun _ => ⟨d23, rfl⟩
      decode_enc := fun d => Subtype.ext d.property.symm
      computable := (ComputableInPolyTime.const (encOut := enc) ⟨d23, rfl⟩).exists_degree }
  refine ⟨F, ⟨descDecoder⟩, fun desc => ?_, fun C Z draw hZ hdraw => ?_⟩
  · obtain ⟨_, rfl⟩ := desc
    rfl
  · have h := isPPT_fixedCRSRun F descDecoder (draw := draw) C crsCommitSource_eligible_dummy.1
      hZ (crsCommitSource_tests_dummy C hZ).2 hdraw
    rwa [absorbAdversary_dummy] at h

/-! ### Reply-size predicate boundaries -/

/-- `CRSCommitReplyFits` rejects a commitment with a word longer than the bound and an opening
whose exponent is longer than the bound, and accepts the commitment at a sufficient bound. -/
example :
    ¬ CRSCommitReplyFits 1 0 (.inr (.inl (.commitMsg (some { c₁ := [true, true], c₂ := [] })))) ∧
      CRSCommitReplyFits 2 0 (.inr (.inl (.commitMsg (some { c₁ := [true, true], c₂ := [] })))) ∧
      ¬ CRSCommitReplyFits 2 1 (.inr (.inl (.openMsg (some { bit := true, rand := 5 })))) := by
  simp only [CRSCommitReplyFits]
  decide

end CslibFrontierTests.Crypto.UCCRSCommitmentPPT
