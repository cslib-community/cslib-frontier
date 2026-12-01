/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Reduction
-- `import all`: unfolds `dhDistinguisher` and reads the private all-honest tuple-world helpers
-- (`DhTuple`, `DhTuple.share`, `DhTuplePort`, `DhFlags`,
-- `DhFlags.{started,setStarted,released,setReleased}`, `dhTupleChallenge`, `answerTuple`,
-- `dhTupleContext`) without exporting internal helpers from `Reduction.lean`.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# Computational UC emulation for sampled-setup Diffie–Hellman key exchange

This module lifts the concrete reduction of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Reduction.lean` and the exact
corrupted-case simulation of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Corrupted.lean` to the profile-based
uniform strict-PPT emulation statement `Computational.EmulatesOn` (#8377 / #5293).

## Model boundary

Every result here holds in this library's static-corruption, pull-based, uniform strict-PPT word
model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and `PPT.lean`). No claim of
equivalence with ITM UC [Canetti2020] is made; multi-session, adaptive-corruption, and push-based
extensions are tracked in #8377.

## Auxiliary-input sampling

`advantage_dh_le` fixes a single `aux : List Bool`, whereas `Computational.EmulatesOn` quantifies
over every uniform strict-PPT auxiliary-input sampler `draw : ℕ → ProbComp (List Bool)`.
Pointwise negligibility at each fixed `aux` does not yield uniform negligibility over `draw`. We
therefore define `dhSampledDistinguisher F A Z draw`, which draws `aux ← draw κ` and invokes
`dhDistinguisher F A Z aux` inside a single uniform strict-PPT `DDHDistinguisher`. The advantage
bound `advantage_dh_sampled_le` folds `draw` into the environment (`absorbSampler`) and invokes
`advantage_dh_le` directly without repeating the four-hop hybrid proof.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhSampledDistinguisher`: uniform DDH distinguisher sampling
  `aux ← draw κ` before running `dhDistinguisher F A Z aux`.
* `Cslib.Crypto.Protocols.UC.dhSource`, `Cslib.Crypto.Protocols.UC.dhTarget`: real and ideal
  `Computational.Profile`s (`dhSource` requires `DhAdversaryAdmissible` on adversaries and
  `Computational.AdversaryCap` on testers; `dhTarget` imposes no extra profile predicates).

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_dhSampledDistinguisher`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhDistinguisher`: `dhSampledDistinguisher` and
  `dhDistinguisher` are uniform strict PPT whenever `A`, `Z`, and `draw` are strict PPT and `A`
  satisfies `AdversaryCap` at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.advantage_dh_sampled_le`: sampled all-honest distinguishing advantage
  bounded by the DDH advantage of `dhSampledDistinguisher F A Z draw` plus `4 / 2 ^ κ`.
* `Cslib.Crypto.Protocols.UC.dhSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.dhSource_tests_dummy`: the dummy adversary and every strict-PPT
  environment are admitted unconditionally by `dhSource`.
* `Cslib.Crypto.Protocols.UC.dhWitness_of_ddh`, `Cslib.Crypto.Protocols.UC.dhDummyWitness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dh_emulatesOn_of_ddh_control`,
  `Cslib.Crypto.Protocols.UC.dh_emulatesOn_of_ddh`: computational UC realization of
  `(fkeGroup F gen).toProtocol` by `dhReal F gen` under
  `F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)`.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Uniform sampled auxiliary-input DDH distinguisher -/

/-- Uniform DDH distinguisher wrapping `dhDistinguisher`: draws `aux ← draw κ` once and executes
`dhDistinguisher F A Z aux` on the DDH challenge `(d, u, v, w)` (static-corruption pull-based UC
model, #8377 / #5293). -/
def dhSampledDistinguisher (F : DecodablePrimeOrderGroupFamily) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun κ d u v w => do
    let aux ← draw κ
    dhDistinguisher F A Z aux κ d u v w

/-! ### Private word interface and PPT certificate for `dhTupleChallenge` -/

private def encDhTuple (F : DecodablePrimeOrderGroupFamily) : DhTuple F ↪ List Bool where
  toFun t := encPair F.encDesc (encPair encBits (encPair encBits encBits))
    (t.desc, t.share0, t.share1, t.key)
  inj' a b h := by
    have h' := (encPair F.encDesc (encPair encBits (encPair encBits encBits))).injective h
    rcases a with ⟨d₁, s0₁, s1₁, k₁⟩; rcases b with ⟨d₂, s0₂, s1₂, k₂⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩; rfl

private def dhTupleDecoder (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : Decoder (encDhTuple F) :=
  (Decoder.pair descDecoder
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))).map
    (fun p => { desc := p.1, share0 := p.2.1, share1 := p.2.2.1, key := p.2.2.2 })
    (fun t => (t.desc, t.share0, t.share1, t.key))
    (fun _ => rfl) (fun _ => rfl)

private def dhTupleWire (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordInterface (DhTuplePort F) :=
  WordInterface.net
    { query := encUnit
      queryDecoder := Decoder.unit
      reply := encDhTuple F
      replyDecoder := dhTupleDecoder F descDecoder }

private def encDhFlags : DhFlags ↪ List Bool where
  toFun f := encPair encBool (encPair encBool (encPair encBool encBool))
    (f.started0, f.started1, f.released0, f.released1)
  inj' a b h := by
    have h' := (encPair encBool (encPair encBool (encPair encBool encBool))).injective h
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl⟩; rfl

private def dhFlagsDecoder : Decoder encDhFlags :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.bool Decoder.bool))).map
    (fun p => { started0 := p.1, started1 := p.2.1, released0 := p.2.2.1, released1 := p.2.2.2 })
    (fun f => (f.started0, f.started1, f.released0, f.released1))
    (fun _ => rfl) (fun _ => rfl)

private def dhFlagsCodec : WordCodec DhFlags where
  enc := encDhFlags
  decode := dhFlagsDecoder.decode
  decode_enc := dhFlagsDecoder.decode_enc

private theorem length_encDhFlags (f : DhFlags) : (encDhFlags f).length = 10 := by
  change (encPair encBool (encPair encBool (encPair encBool encBool)) _).length = 10
  simp only [length_encPair, encBool_apply, List.length_singleton]

private theorem tuple_field_lengths_le {F : DecodablePrimeOrderGroupFamily} (t : DhTuple F) :
    (F.encDesc t.desc).length ≤ (encDhTuple F t).length ∧
      t.share0.length ≤ (encDhTuple F t).length ∧
      t.share1.length ≤ (encDhTuple F t).length ∧
      t.key.length ≤ (encDhTuple F t).length := by
  have hlen : (encDhTuple F t).length =
      2 * (F.encDesc t.desc).length + 1 +
        (2 * t.share0.length + 1 + (2 * t.share1.length + 1 + t.key.length)) := by
    change (encPair F.encDesc (encPair encBits (encPair encBits encBits)) _).length = _
    simp only [length_encPair, encBits_apply]
  omega

private theorem dhTupleChallenge_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    Machine.IsPPTFamily (dhTupleChallenge F).toMachine (dhTupleWire F descDecoder)
      (WordInterface.protocol (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder)) := by
  let party := keGroupPartyPort F descDecoder
  let raw := dhRawNetPort F descDecoder
  let iE := WordInterface.protocol party raw
  let iI := dhTupleWire F descDecoder
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hch : ComputableInPolyTime (fun x : X => x.2.1.1) eX (encFinite iE.Channel) := by
    unfold eX X encHandlerCall; fun_prop
  have hreq : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits := by
    unfold eX X encHandlerCall; fun_prop
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits := by
    unfold eX X encHandlerCall; fun_prop
  have hrb : ComputableInPolyTime (fun x : X => x.1.replyBound) eX encUnary := by
    unfold eX X encHandlerCall; fun_prop
  have hfl : ComputableInPolyTime (fun x : X => dhFlagsDecoder.decode x.2.2) eX encDhFlags :=
    dhFlagsDecoder.computableInPolyTime.comp hsw
  have hflF : Finite DhFlags :=
    Finite.of_injective
      (fun f : DhFlags => (f.started0, f.started1, f.released0, f.released1))
      fun a b h => by
        rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  let _ := hflF
  have htupleFlat : ComputableInPolyTime
      (fun t : DhTuple F => (t.desc, t.share0, t.share1, t.key))
      (encDhTuple F) (encPair F.encDesc (encPair encBits (encPair encBits encBits))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htDesc : ComputableInPolyTime DhTuple.desc (encDhTuple F) F.encDesc :=
    (ComputableInPolyTime.fst F.encDesc
      (encPair encBits (encPair encBits encBits))).comp htupleFlat
  have htS0 : ComputableInPolyTime DhTuple.share0 (encDhTuple F) encBits :=
    ((ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp
      (ComputableInPolyTime.snd F.encDesc
        (encPair encBits (encPair encBits encBits)))).comp htupleFlat
  have htS1 : ComputableInPolyTime DhTuple.share1 (encDhTuple F) encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp
        (ComputableInPolyTime.snd F.encDesc
          (encPair encBits (encPair encBits encBits))))).comp htupleFlat
  have htKey : ComputableInPolyTime DhTuple.key (encDhTuple F) encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp
        (ComputableInPolyTime.snd F.encDesc
          (encPair encBits (encPair encBits encBits))))).comp htupleFlat
  let getTuple (x : X) : WordOracleComp Unit (DhTuple F) :=
    (dhTupleDecoder F descDecoder).decode <$>
      (List.take x.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encUnit ()))
  have hgetTuple : IsOraclePPTOn eX (encDhTuple F) getTuple :=
    (IsOraclePPTOn.query_take () (.const (encUnit ())) hrb).map
      (dhTupleDecoder F descDecoder).computableInPolyTime
  have hpTag : ComputableInPolyTime
      (fun x : X => ((party.queryDecoder.decode x.2.1.2).1,
        match (party.queryDecoder.decode x.2.1.2).2 with | .params => false | .key => true))
      eX (encFinite (Fin 2 × Bool)) :=
    ((ComputableInPolyTime.of_finite (id : Fin 2 × Bool → Fin 2 × Bool)
        (encIn := encPair (encFinEnum (Fin 2)) encBool)
        (encOut := encFinite (Fin 2 × Bool))).comp
      (ComputableInPolyTime.of_eq
        (f := fun p : Fin 2 × KeGroupInput =>
          (p.1, match p.2 with | .params => false | .key => true))
        fun ⟨i, k⟩ => (keGroupPartyPort_query F descDecoder i k).symm)).comp
      (party.queryDecoder.computableInPolyTime.comp hreq)
  let partyBranch (x : X) : WordOracleComp Unit (List Bool × List Bool) :=
    let (i, inp) := party.queryDecoder.decode x.2.1.2
    let fl := dhFlagsDecoder.decode x.2.2
    (fun t : DhTuple F =>
      match inp with
      | .params => (party.reply (some (.inl t.desc)), encDhFlags fl)
      | .key =>
        let fl₁ := fl.setStarted i
        (party.reply (if fl₁.released (1 - i) then some (.inr t.key) else none),
          encDhFlags fl₁)) <$>
      getTuple x
  have hpartyPPT : IsOraclePPTOn eX (encPair encBits encBits) partyBranch := by
    have hmap : ∀ c : Fin 2 × Bool,
        IsOraclePPTOn eX (encPair encBits encBits) fun x =>
          let fl := dhFlagsDecoder.decode x.2.2
          (fun t : DhTuple F =>
            if c.2 then
              let fl₁ := fl.setStarted c.1
              (party.reply (if fl₁.released (1 - c.1) then some (.inr t.key) else none),
                encDhFlags fl₁)
            else (party.reply (some (.inl t.desc)), encDhFlags fl)) <$>
            getTuple x := fun ⟨i, b⟩ => by
      cases b with
      | false =>
        have hrep : ComputableInPolyTime
            (fun t : DhTuple F => party.reply (some (.inl t.desc))) (encDhTuple F) encBits :=
          ((ComputableInPolyTime.optionSome (encSum F.encDesc encBits)).comp
            ((ComputableInPolyTime.sumInl F.encDesc encBits).comp htDesc)).of_enc_eq fun t => by
            simp [party, keGroupPartyPort_reply]
        exact hgetTuple.map_with
          ((hrep.comp (ComputableInPolyTime.snd eX (encDhTuple F))).prod
            (hfl.encoding_comp.comp (ComputableInPolyTime.fst eX (encDhTuple F))))
      | true =>
        have hnext : ComputableInPolyTime (fun f : DhFlags => f.setStarted i) encDhFlags
            encDhFlags := ComputableInPolyTime.of_finite _
        have hrel : ComputableInPolyTime (fun f : DhFlags => (f.setStarted i).released (1 - i))
            encDhFlags encBool := ComputableInPolyTime.of_finite _
        have hkey : ComputableInPolyTime
            (fun t : DhTuple F => party.reply (some (.inr t.key))) (encDhTuple F) encBits :=
          ((ComputableInPolyTime.optionSome (encSum F.encDesc encBits)).comp
            ((ComputableInPolyTime.sumInr F.encDesc encBits).comp htKey)).of_enc_eq fun t => by
            simp [party, keGroupPartyPort_reply]
        have hrep := ((hrel.comp hfl).comp (ComputableInPolyTime.fst eX (encDhTuple F))).ite'
          (hkey.comp (ComputableInPolyTime.snd eX (encDhTuple F)))
          (.const (party.reply none))
        refine hgetTuple.map_with ((hrep.of_enc_eq fun ⟨x, t⟩ => by
          simp only [Function.comp_apply]
          cases ((dhFlagsDecoder.decode x.2.2).setStarted i).released (1 - i) <;> rfl).prod
          ((hnext.comp hfl).encoding_comp.comp (ComputableInPolyTime.fst eX (encDhTuple F))))
    refine (IsOraclePPTOn.finite_cases hpTag hmap).congr fun x σ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [partyBranch, Decoder.decode]
    cases (party.queryDecoder.decode x.2.1.2).2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  let rawTag : DhNetQ → Fin 6
    | .inl () => 0
    | .inr (.inl _) => 1
    | .inr (.inr (.leak 0)) => 2
    | .inr (.inr (.leak 1)) => 3
    | .inr (.inr (.release 0)) => 4
    | .inr (.inr (.release 1)) => 5
  have hrawTag : ComputableInPolyTime (fun x : X => rawTag (raw.queryDecoder.decode x.2.1.2)) eX
      (encFinite (Fin 6)) := by
    have hdupTag : ComputableInPolyTime
        (fun b : DuplexBackdoor => match b with
          | .leak 0 => (2 : Fin 6) | .leak 1 => 3 | .release 0 => 4 | .release 1 => 5)
        duplexBackdoorPort.query (encFinite (Fin 6)) :=
      ((ComputableInPolyTime.of_finite (fun p : Bool × Bool =>
          match p with
          | (false, false) => (2 : Fin 6) | (false, true) => 3
          | (true, false) => 4 | (true, true) => 5)
          (encIn := encPair encBool encBool) (encOut := encFinite (Fin 6))).comp
        (ComputableInPolyTime.of_eq
          (f := fun b : DuplexBackdoor => match b with
            | .leak i => (false, decide (i = 1)) | .release i => (true, decide (i = 1)))
          fun b => (duplexBackdoorPort_query b).symm)).of_enc_eq fun b => by
          rcases b with i | i <;> fin_cases i <;> rfl
    have hrt : ComputableInPolyTime rawTag raw.query (encFinite (Fin 6)) :=
      ((ComputableInPolyTime.sumElim (encA := encUnit)
          (encB := duplexNetPort.query) (.const (0 : Fin 6))
          (ComputableInPolyTime.sumElim (.const (1 : Fin 6)) hdupTag)).comp
        (ComputableInPolyTime.of_eq (f := id)
          fun q => (dhRawNetPort_query F descDecoder q).symm)).of_enc_eq fun q => by
        rcases q with ⟨⟩ | (_ | (i | i))
        · rfl
        · rfl
        · fin_cases i <;> rfl
        · fin_cases i <;> rfl
    exact hrt.comp (raw.queryDecoder.computableInPolyTime.comp hreq)
  let mkLeak (i : Fin 2) (x : X) : WordOracleComp Unit (List Bool × List Bool) :=
    let fl := dhFlagsDecoder.decode x.2.2
    (fun t : DhTuple F =>
      (raw.reply (.inr (.inr (if fl.started i then some (t.share i) else none))),
        encDhFlags fl)) <$> getTuple x
  have hleakPPT (i : Fin 2) : IsOraclePPTOn eX (encPair encBits encBits) (mkLeak i) := by
    have hst : ComputableInPolyTime (fun f : DhFlags => f.started i) encDhFlags encBool :=
      ComputableInPolyTime.of_finite _
    have hsh : ComputableInPolyTime (fun t : DhTuple F => t.share i) (encDhTuple F) encBits := by
      fin_cases i
      · exact htS0
      · exact htS1
    have hopt : ComputableInPolyTime (fun t : DhTuple F => some (t.share i))
        (encDhTuple F) duplexBackdoorPort.reply :=
      ((ComputableInPolyTime.optionSome encBits).comp hsh).of_enc_eq fun t =>
        duplexBackdoorPort_reply (some (t.share i))
    have hsome : ComputableInPolyTime
        (fun t : DhTuple F => raw.reply (.inr (.inr (some (t.share i))))) (encDhTuple F) encBits :=
      ((ComputableInPolyTime.sumInr (encOption F.encDesc)
        (WordPort.sum duplexPartyPort duplexBackdoorPort).reply).comp
        ((ComputableInPolyTime.sumInr duplexPartyPort.reply duplexBackdoorPort.reply).comp
          hopt)).of_enc_eq fun t => by
        simp [raw, dhRawNetPort_reply, WordPort.sum]
    have hrep := ((hst.comp hfl).comp (ComputableInPolyTime.fst eX (encDhTuple F))).ite'
      (hsome.comp (ComputableInPolyTime.snd eX (encDhTuple F)))
      (.const (raw.reply (.inr (.inr none))))
    exact hgetTuple.map_with ((hrep.of_enc_eq fun ⟨x, t⟩ => by
      simp only [Function.comp_apply]
      cases (dhFlagsDecoder.decode x.2.2).started i <;> rfl).prod
      (hfl.encoding_comp.comp (ComputableInPolyTime.fst eX (encDhTuple F))))
  let mkRel (i : Fin 2) (x : X) : WordOracleComp Unit (List Bool × List Bool) :=
    let fl := dhFlagsDecoder.decode x.2.2
    pure (raw.reply (.inr (.inr none)),
      encDhFlags (if fl.started i then fl.setReleased i else fl))
  have hrelPPT (i : Fin 2) : IsOraclePPTOn eX (encPair encBits encBits) (mkRel i) := by
    have hup : ComputableInPolyTime
        (fun f : DhFlags => if f.started i then f.setReleased i else f) encDhFlags encDhFlags :=
      ComputableInPolyTime.of_finite _
    exact ((ComputableInPolyTime.const (raw.reply (.inr (.inr none)))).prod
      (hup.comp hfl).encoding_comp).isPPTOn.isOraclePPTOn
  let rawBranches : Fin 6 → X → WordOracleComp Unit (List Bool × List Bool)
    | 0 => fun x => (fun t : DhTuple F =>
        (raw.reply (.inl (some t.desc)), encDhFlags (dhFlagsDecoder.decode x.2.2))) <$> getTuple x
    | 1 => fun x => pure (raw.reply (.inr (.inl none)), encDhFlags (dhFlagsDecoder.decode x.2.2))
    | 2 => mkLeak 0
    | 3 => mkLeak 1
    | 4 => mkRel 0
    | 5 => mkRel 1
  have hrawPPT : IsOraclePPTOn eX (encPair encBits encBits)
      (fun x => rawBranches (rawTag (raw.queryDecoder.decode x.2.1.2)) x) := by
    refine IsOraclePPTOn.finite_cases hrawTag fun c => ?_
    fin_cases c
    · have hdRep : ComputableInPolyTime
          (fun t : DhTuple F => raw.reply (.inl (some t.desc))) (encDhTuple F) encBits :=
        ((ComputableInPolyTime.sumInl (encOption F.encDesc)
          (WordPort.sum duplexPartyPort duplexBackdoorPort).reply).comp
          ((ComputableInPolyTime.optionSome F.encDesc).comp htDesc)).of_enc_eq fun t => by
          simp [raw, dhRawNetPort_reply]
      exact hgetTuple.map_with
        ((hdRep.comp (ComputableInPolyTime.snd eX (encDhTuple F))).prod
          (hfl.encoding_comp.comp (ComputableInPolyTime.fst eX (encDhTuple F))))
    · exact ((ComputableInPolyTime.const (raw.reply (.inr (.inl none)))).prod
        hfl.encoding_comp).isPPTOn.isOraclePPTOn
    · exact hleakPPT 0
    · exact hleakPPT 1
    · exact hrelPPT 0
    · exact hrelPPT 1
  let allBranch : iE.Channel → X → WordOracleComp Unit (List Bool × List Bool)
    | .inl () => partyBranch
    | .inr () => fun x => rawBranches (rawTag (raw.queryDecoder.decode x.2.1.2)) x
  have hhandle := IsOraclePPTOn.finite_cases (branch := allBranch) hch fun c => by
    rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact hpartyPPT
    · exact hrawPPT
  refine ⟨{
    codec := fun _ _ => dhFlagsCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encDhFlags {})).isPPTOn
    handle := ?_
    normalize := dhFlagsDecoder.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ s result hres => by
      unfold wordHandle at hres
      obtain ⟨y, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      have hy := length_encDhFlags y.2
      have hs := length_encDhFlags s
      change (encDhFlags y.2).length ≤ (encDhFlags s).length + 0
      omega }⟩
  refine hhandle.congr fun x σ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, sw⟩
  · simp only [allBranch, partyBranch, party, getTuple, wordHandle, dhTupleChallenge,
      HybridFunctionality.toMachine, dhFlagsCodec, dhTupleWire, iE, WordInterface.protocol,
      WordInterface.sum, WordInterface.net, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]
    exact congrArg (ProbOracleComp.query _ >>= ·) (funext fun _ => by
      cases ((keGroupPartyPort F descDecoder).queryDecoder.decode req).2 <;> rfl)
  · simp only [allBranch, wordHandle, dhTupleChallenge, HybridFunctionality.toMachine,
      dhFlagsCodec, dhTupleWire, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      StateT.run, ProbOracleComp.lowerWith]
    generalize raw.queryDecoder.decode req = q
    rcases q with ⟨⟩ | (_ | (i | i))
    · simp only [rawTag, rawBranches, getTuple, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_eq_bind_pure_comp, bind_assoc]
      exact congrArg (ProbOracleComp.query _ >>= ·) (funext fun _ => rfl)
    · rfl
    · fin_cases i <;>
      · simp only [rawTag, rawBranches, mkLeak, getTuple, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_eq_bind_pure_comp,
          bind_assoc]
        exact congrArg (ProbOracleComp.query _ >>= ·) (funext fun _ => rfl)
    · fin_cases i <;> rfl

private theorem dhTupleChallenge_isReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    Machine.IsReplyBounded (dhTupleChallenge F).toMachine (dhTupleWire F descDecoder)
      (WordInterface.protocol (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder)) := by
  obtain ⟨c, k, hc⟩ := (dhTupleDecoder F descDecoder).computableInPolyTime
    |>.polyBounded_length.exists_le
  have hrb : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (·.replyBound) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
        (encPPTParam 2) encUnary).polyBounded_length
  refine ⟨fun p => c * (p.replyBound + 1) ^ k + 5,
    ((PolyBounded.const c).mul ((hrb.add (PolyBounded.const 1)).pow k)).add (PolyBounded.const 5),
    fun p q s x hx => ?_⟩
  have hdecLe (w : List Bool) :
      (encDhTuple F ((dhTupleDecoder F descDecoder).decode (List.take p.replyBound w))).length ≤
        c * (p.replyBound + 1) ^ k :=
    (hc (List.take p.replyBound w)).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le _ _) 1) k))
  have hoptSome : ∀ {α : Type} (e : α ↪ List Bool) (a : α),
      (encOption e (some a)).length = (e a).length + 1 := fun _ _ => rfl
  rcases q with ⟨i, inp⟩ | ⟨⟨⟩ | _ | i | i⟩
  · simp only [dhTupleChallenge, HybridFunctionality.toMachine, StateT.run,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, dhTupleWire, WordInterface.net] at hx
    obtain ⟨t, ht, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
    have hfl := tuple_field_lengths_le
      ((dhTupleDecoder F descDecoder).decode (List.take p.replyBound w))
    have hdl := hdecLe w
    cases inp with
    | params =>
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      change ((keGroupPartyPort F descDecoder).reply (some (.inl _))).length ≤
        c * (p.replyBound + 1) ^ k + 5
      rw [keGroupPartyPort_reply, hoptSome, encSum_inl, List.length_cons]
      omega
    | key =>
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      change ((keGroupPartyPort F descDecoder).reply _).length ≤ c * (p.replyBound + 1) ^ k + 5
      split_ifs
      · rw [keGroupPartyPort_reply, hoptSome, encSum_inr, List.length_cons, encBits_apply]
        omega
      · simp [keGroupPartyPort_reply, encOption]
  · simp only [dhTupleChallenge, HybridFunctionality.toMachine, StateT.run,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, dhTupleWire, WordInterface.net] at hx
    obtain ⟨t, ht, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have hfl := tuple_field_lengths_le
      ((dhTupleDecoder F descDecoder).decode (List.take p.replyBound w))
    have hdl := hdecLe w
    change ((dhRawNetPort F descDecoder).reply (.inl (some _))).length ≤
      c * (p.replyBound + 1) ^ k + 5
    rw [dhRawNetPort_reply, encSum_inl, List.length_cons, hoptSome]
    omega
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum, encOption]
  · simp only [dhTupleChallenge, HybridFunctionality.toMachine, StateT.run,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, dhTupleWire, WordInterface.net] at hx
    obtain ⟨t, ht, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have hfl := tuple_field_lengths_le
      ((dhTupleDecoder F descDecoder).decode (List.take p.replyBound w))
    have hdl := hdecLe w
    change ((dhRawNetPort F descDecoder).reply _).length ≤ c * (p.replyBound + 1) ^ k + 5
    split_ifs
    · simp only [dhRawNetPort_reply, WordPort.sum, encSum_inr, duplexBackdoorPort_reply,
        hoptSome, encBits_apply, List.length_cons]
      match i with
      | 0 => simp only [DhTuple.share, ↓reduceIte]; omega
      | 1 => simp only [DhTuple.share, one_ne_zero, ↓reduceIte]; omega
    · simp [WordPort.sum, encOption]
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum, encOption]

private theorem run_lower_dhTuple (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (K : ProbOracleComp (DhTuplePort F) Bool) (t : DhTuple F) :
    (K.lowerWith (dhTupleWire F descDecoder) (encDhTuple F t).length).run
        (fun _ => pure (encDhTuple F t)) = answerTuple K t := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.run_simulate]
  change K.run _ = K.run (fun _ => pure t)
  refine congrArg K.run (funext fun _ => ?_)
  unfold WordInterface.lowerQuery
  rw [ProbOracleComp.run_map, ProbOracleComp.run_map, ProbOracleComp.run_query]
  simp [dhTupleWire, WordInterface.net, (dhTupleDecoder F descDecoder).decode_enc]

/-- **`dhSampledDistinguisher` is uniform strict PPT**: given strict-PPT `A`, `Z`, and
auxiliary-input sampler `draw`, together with a reachable reply cap `AdversaryCap` for `A` at
`C = ∅`, `dhSampledDistinguisher F A Z draw` satisfies `DDHDistinguisher.IsPPT` over
`F.toPrimeOrderGroupFamily.encDDHInput` (no extra challenge-service cap is required because
`dhTupleChallenge` is unconditionally `Machine.IsReplyBounded`). -/
theorem isPPT_dhSampledDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
    {draw : Computational.Sampler}
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) control A ∅ Z)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (dhSampledDistinguisher F A Z draw).IsPPT := by
  let party := keGroupPartyPort F descDecoder
  let realNet := dhRealNetPort F descDecoder
  let wire := dhTupleWire F descDecoder
  obtain ⟨capA, hcapPoly, hcapReach⟩ := hcapA
  have hAZ : (absorbAdversary ∅ A Z).IsPPT party realNet :=
    hZ.link_of_reachable (hA.liftAdversary (party := party)) ∅ capA hcapPoly hcapReach
  have hctx : IsOraclePPTOn (Operation := Unit) encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith wire e.replyBound (dhTupleContext F A Z e.secParam e.aux) :=
    hAZ.isOraclePPTOn_lowerWith_link
      ((dhTupleChallenge_isPPT F descDecoder).routeCorrupt
        (computable_keGroupPartyIndex F descDecoder))
      (dhTupleChallenge_isReplyBounded F descDecoder).routeCorrupt ∅
  let ddhEnc := F.toPrimeOrderGroupFamily.encDDHInput
  let pairEnc := encPair ddhEnc encBits
  let tupleOf (x : F.toPrimeOrderGroupFamily.DDHInput) : DhTuple F :=
    { desc := x.groupParameters
      share0 := F.encode x.groupParameters x.leftPublic
      share1 := F.encode x.groupParameters x.rightPublic
      key := F.encode x.groupParameters x.candidateShared }
  let flatEnc := encPair encUnary (encPair F.encDesc (encPair encBits (encPair encBits encBits)))
  let flatOf (x : F.toPrimeOrderGroupFamily.DDHInput) :=
    (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
      F.encode x.groupParameters x.rightPublic, F.encode x.groupParameters x.candidateShared)
  have hflat : ∀ x : F.toPrimeOrderGroupFamily.DDHInput,
      flatEnc (flatOf x) = ddhEnc x := fun x => by
    simp only [flatEnc, flatOf, ddhEnc, F.toPrimeOrderGroupFamily.encDDHInput_apply, encPair_apply,
      encBits_apply]
  have hsec : ComputableInPolyTime (fun x : F.toPrimeOrderGroupFamily.DDHInput => x.secParam)
      ddhEnc encUnary :=
    (ComputableInPolyTime.fst encUnary
      (encPair F.encDesc (encPair encBits (encPair encBits encBits)))).comp
      (ComputableInPolyTime.of_eq hflat)
  have htw : ComputableInPolyTime (fun x : F.toPrimeOrderGroupFamily.DDHInput =>
      encDhTuple F (tupleOf x)) ddhEnc encBits :=
    ((ComputableInPolyTime.snd encUnary
      (encPair F.encDesc (encPair encBits (encPair encBits encBits)))).comp
      (ComputableInPolyTime.of_eq hflat)).encoding_comp
      |>.of_enc_eq fun _ => rfl
  have htwPair : ComputableInPolyTime
      (fun a : F.toPrimeOrderGroupFamily.DDHInput × List Bool => encDhTuple F (tupleOf a.1))
      pairEnc encBits := htw.comp (ComputableInPolyTime.fst ddhEnc encBits)
  have hlen : ComputableInPolyTime
      (fun a : F.toPrimeOrderGroupFamily.DDHInput × List Bool =>
        (encDhTuple F (tupleOf a.1)).length) pairEnc encUnary :=
    ComputableInPolyTime.length_bits.comp htwPair
  let prepare (a : F.toPrimeOrderGroupFamily.DDHInput × List Bool) : EnvParam :=
    ⟨a.1.secParam, (encDhTuple F (tupleOf a.1)).length, a.2⟩
  have hprep : ComputableInPolyTime prepare pairEnc encEnvParam := by
    have hk := hsec.comp (ComputableInPolyTime.fst ddhEnc encBits)
    have hz := ComputableInPolyTime.snd ddhEnc encBits
    unfold prepare
    fun_prop
  let O (a : F.toPrimeOrderGroupFamily.DDHInput × List Bool) (_ : Unit × List Bool) :
      StateT Unit ProbComp (List Bool) :=
    StateT.lift (pure (encDhTuple F (tupleOf a.1)))
  let hEnc := encHandlerCall pairEnc (encFinite Unit) encUnit
  have ho : IsPPTOn hEnc (encPair encBits encUnit)
      (fun p : (F.toPrimeOrderGroupFamily.DDHInput × List Bool) × (Unit × List Bool) × Unit =>
        O p.1 p.2.1 p.2.2) := by
    have hproj : ComputableInPolyTime
        (fun p : (F.toPrimeOrderGroupFamily.DDHInput × List Bool) × (Unit × List Bool) × Unit =>
          p.1) hEnc pairEnc := by unfold hEnc encHandlerCall; fun_prop
    exact ((htwPair.comp hproj).prod (.const ())).isPPTOn
  have hrun := hctx.isPPTOn_runState (oracle := O) (initial := fun _ => ())
    (resources := fun a _ => (encDhTuple F (tupleOf a.1)).length)
    hprep ho (.const ()) (fun _ _ => True) (fun _ => trivial)
    (hlen.comp (ComputableInPolyTime.fst pairEnc encBits))
    (fun a _ s _ y hy => by
      change y ∈ (pure (encDhTuple F (tupleOf a.1), s) : PMF (List Bool × Unit)).support at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩)
  have hclosed : IsPPTOn pairEnc encBool
      (fun a : F.toPrimeOrderGroupFamily.DDHInput × List Bool =>
        answerTuple (dhTupleContext F A Z a.1.secParam a.2) (tupleOf a.1)) := by
    refine (hrun.map (ComputableInPolyTime.fst encBool encUnit)).congr fun a => ?_
    dsimp only [O, prepare]
    let prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) Bool :=
      ProbOracleComp.lowerWith wire (encDhTuple F (tupleOf a.1)).length
        (dhTupleContext F A Z a.1.secParam a.2)
    have hrl : (ProbOracleComp.runState prog
        (fun _ => StateT.lift (pure (encDhTuple F (tupleOf a.1))))).run () =
        (·, ()) <$> prog.run (fun _ => pure (encDhTuple F (tupleOf a.1))) :=
      ProbOracleComp.runState_lift prog (fun _ => pure (encDhTuple F (tupleOf a.1))) ()
    have h1 : Prod.fst <$> (ProbOracleComp.runState prog
        (fun _ => StateT.lift (pure (encDhTuple F (tupleOf a.1))))).run () =
        answerTuple (dhTupleContext F A Z a.1.secParam a.2) (tupleOf a.1) := by
      rw [hrl, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
      simp only [pure_bind, Function.comp_apply, bind_pure]
      exact run_lower_dhTuple F descDecoder (dhTupleContext F A Z a.1.secParam a.2) (tupleOf a.1)
    exact congrArg ProbComp.eval h1
  exact (hdraw.preprocess hsec).bind_with hclosed

/-- **`dhDistinguisher` is uniform strict PPT** for every fixed auxiliary input `aux : List Bool`:
direct specialization of `isPPT_dhSampledDistinguisher` to the constant sampler
`fun _ => pure aux`. -/
theorem isPPT_dhDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
    (aux : List Bool)
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) control A ∅ Z) :
    (dhDistinguisher F A Z aux).IsPPT := by
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => (pure aux : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) aux).isPPTOn
  have h := isPPT_dhSampledDistinguisher F descDecoder hA hZ hcapA hdraw
  exact h.congr fun x => by
    simp only [dhSampledDistinguisher, dhDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]

/-! ### Lifting the concrete DDH advantage bound over a sampled auxiliary input -/

private def absorbSampler {n : ℕ} {In Out AdvQ AdvR : Type}
    (draw : Computational.Sampler) (Z : Environment n In Out AdvQ AdvR) :
    Environment n In Out AdvQ AdvR :=
  fun κ _ => do
    let aux ← ProbOracleComp.sample (draw κ)
    Z κ aux

private theorem eval_exec_absorbSampler {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    (exec π A C (absorbSampler draw Z) κ []).eval =
      Computational.sampled (exec π A C Z) draw κ := by
  simp only [exec, absorbSampler, Machine.run, Machine.link, Machine.runFrom_bind,
    Machine.runFrom_sample, bind_map_left, map_bind, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind, Computational.sampled]
  exact PMF.bind_comm _ _ _

private theorem eval_answerTuple_sample_bind {F : DecodablePrimeOrderGroupFamily} {α β : Type}
    (p : ProbComp α) (k : α → ProbOracleComp (DhTuplePort F) β) (t : DhTuple F) :
    answerTuple (ProbOracleComp.sample p >>= k) t = (p >>= fun a => answerTuple (k a) t) := by
  change ProbOracleComp.run (ProbOracleComp.sample p >>= k) (fun _ => pure t) = _
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  rfl

private theorem link_sample_bind {ιI ιE α β : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (p : ProbComp α) (k : α → ProbOracleComp E β) :
    M.link (ProbOracleComp.sample p >>= k) =
      (ProbOracleComp.sample M.init >>= fun s0 =>
        ProbOracleComp.sample p >>= fun a => Prod.fst <$> M.runFrom (k a) s0) := by
  simp only [Machine.link, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]

private theorem eval_dhDistinguisher_absorbSampler (F : DecodablePrimeOrderGroupFamily)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    (dhDistinguisher F A (absorbSampler draw Z) [] κ d u v w).eval =
      (dhSampledDistinguisher F A Z draw κ d u v w).eval := by
  let t : DhTuple F :=
    { desc := d, share0 := F.encode d u, share1 := F.encode d v, key := F.encode d w }
  change (answerTuple ((routeCorrupt ∅ ((dhTupleChallenge F).toMachine κ ∅)).link
      ((liftAdversary (A κ ∅)).link (ProbOracleComp.sample (draw κ) >>= Z κ))) t).eval =
    (draw κ >>= fun aux =>
      answerTuple ((routeCorrupt ∅ ((dhTupleChallenge F).toMachine κ ∅)).link
        ((liftAdversary (A κ ∅)).link (Z κ aux))) t).eval
  rw [link_sample_bind]
  simp only [Machine.link, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind,
    eval_answerTuple_sample_bind, ProbComp.eval_bind]
  have hswap : ∀ s0,
      ((liftAdversary (A κ ∅)).init.eval.bind fun sA =>
        (draw κ).eval.bind fun aux =>
          (answerTuple (Prod.fst <$> (routeCorrupt ∅ ((dhTupleChallenge F).toMachine κ ∅)).runFrom
            (Prod.fst <$> (liftAdversary (A κ ∅)).runFrom (Z κ aux) sA) s0) t).eval) =
      (draw κ).eval.bind fun aux =>
        (liftAdversary (A κ ∅)).init.eval.bind fun sA =>
          (answerTuple (Prod.fst <$> (routeCorrupt ∅ ((dhTupleChallenge F).toMachine κ ∅)).runFrom
            (Prod.fst <$> (liftAdversary (A κ ∅)).runFrom (Z κ aux) sA) s0) t).eval :=
    fun _ => PMF.bind_comm _ _ _
  simp_rw [hswap]
  exact PMF.bind_comm _ _ _

/-- **Sampled all-honest DDH reduction lemma.** Lifting `advantage_dh_le` over an arbitrary
auxiliary-input sampler `draw` bounds the sampled distinguishing advantage between `dhReal F gen`
with `A` and `(fkeGroup F gen).toProtocol` with `compSim (dhSim F) A` at `C = ∅` by the DDH
advantage of the single uniform distinguisher `dhSampledDistinguisher F A Z draw` plus
`4 / 2 ^ κ`. -/
theorem advantage_dh_sampled_le (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (dhReal F gen) A ∅ Z) draw κ)
        (Computational.sampled (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z)
          draw κ) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ) +
        4 / 2 ^ κ := by
  have hrealGame :
      F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhDistinguisher F A (absorbSampler draw Z) []) κ =
        F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, eval_ddhRealExperiment,
      eval_dhDistinguisher_absorbSampler]
  have hrandGame :
      F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhDistinguisher F A (absorbSampler draw Z) []) κ =
        F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhSampledDistinguisher F A Z draw) κ := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, eval_ddhRandomExperiment,
      eval_dhDistinguisher_absorbSampler]
  rw [← eval_exec_absorbSampler, ← eval_exec_absorbSampler, ← hrealGame, ← hrandGame]
  exact advantage_dh_le F gen A (absorbSampler draw Z) κ []

/-! ### Source and target profiles and headline `EmulatesOn` theorems -/

/-- Real-world computational UC profile for `dhReal F gen` with control port `control`
(#8377 / #5293). Uses `dhRealNetPort F descDecoder`, admits adversaries satisfying
`DhAdversaryAdmissible`, and admits testers satisfying `Computational.AdversaryCap`. Neither
premise mentions `dhSim` or `compSim`. -/
@[expose] def dhSource (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR where
  network := dhRealNetPort F descDecoder
  adversary := DhAdversaryAdmissible F descDecoder control
  tester A C Z :=
    Computational.AdversaryCap (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) control A C Z

/-- Ideal-world computational UC profile for `(fkeGroup F gen).toProtocol` with control port types
`AdvQ`, `AdvR` (#8377 / #5293). Uses `dhIdealNetPort F descDecoder` and imposes no extra profile
predicates beyond strict PPT. -/
@[expose] def dhTarget (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (AdvQ AdvR : Type) :
    Computational.Profile 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      AdvQ AdvR where
  network := dhIdealNetPort F descDecoder
  adversary _ := True
  tester _ _ _ := True

/-- The dummy adversary is unconditionally eligible under `dhSource`. -/
theorem dhSource_eligible_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    (dhSource F descDecoder (dhRealNetPort F descDecoder)).Eligible
      (dhRealNetPort F descDecoder) (dummyAdversary 2 DhRealQ (DhRealR F)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (dhRealNetPort F descDecoder),
    dhAdversaryAdmissible_dummy F descDecoder⟩

/-- Every environment `Z` and corruption set `C` satisfy `Computational.AdversaryCap` against the
dummy adversary unconditionally. -/
private theorem dhSource_adversaryCap_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (C : Finset (Fin 2))
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) :
    Computational.AdversaryCap (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhRealNetPort F descDecoder) (dummyAdversary 2 DhRealQ (DhRealR F)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2)
      (WordInterface.exec (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder))

/-- Every strict-PPT environment is unconditionally admitted by `dhSource` when paired with the
dummy adversary. -/
theorem dhSource_tests_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (C : Finset (Fin 2))
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)}
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)) :
    (dhSource F descDecoder (dhRealNetPort F descDecoder)).Tests
      (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dummyAdversary 2 DhRealQ (DhRealR F)) C Z :=
  ⟨hZ, dhSource_adversaryCap_dummy F descDecoder C Z⟩

private theorem negligible_four_div_two_pow : Negligible (fun κ : ℕ => (4 / 2 ^ κ : ℝ≥0)) :=
  negligible_const_div_two_pow 4

/-- Designated computational UC witness showing `compSim (dhSim F) A` simulates any
`dhSource`-eligible adversary `A` over any control port `control` under
`F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)` (static-corruption, pull-based, uniform
strict-PPT word model, #8377 / #5293; not ITM UC [Canetti2020]). -/
theorem dhWitness_of_ddh (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval))
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (hA : (dhSource F descDecoder control).Eligible control A) :
    Computational.Witness (keGroupPartyPort F descDecoder) control
      (dhSource F descDecoder control) (dhTarget F descDecoder AdvQ AdvR)
      (dhReal F gen) (fkeGroup F gen).toProtocol A (compSim (dhSim F) A) := by
  refine ⟨⟨isPPT_compSim_dhSim F descDecoder hA.2, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ => ?_⟩
  by_cases hC : C = ∅
  · subst hC
    intro draw hdraw
    have hD : (dhSampledDistinguisher F A Z draw).IsPPT :=
      isPPT_dhSampledDistinguisher F descDecoder hA.1 hZ.1 hZ.2 hdraw
    exact negligible_of_le ((hddh _ hD).add negligible_four_div_two_pow)
      (advantage_dh_sampled_le F gen A Z draw)
  · exact Computational.Close.of_eval_eq fun κ aux =>
      eval_exec_dh_eq_of_nonempty F gen A (Finset.nonempty_iff_ne_empty.mpr hC) Z κ aux

/-- Named dummy-adversary computational UC witness pairing `dummyAdversary 2 DhRealQ (DhRealR F)`
directly with `dhSim F` (without an outer forwarding wrapper) under DDH (#8377 / #5293). -/
theorem dhDummyWitness_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhSource F descDecoder (dhRealNetPort F descDecoder))
      (dhTarget F descDecoder DhRealQ (DhRealR F))
      (dhReal F gen) (fkeGroup F gen).toProtocol
      (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) := by
  have hw := dhWitness_of_ddh F descDecoder gen (dhRealNetPort F descDecoder) hddh
    (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSource_eligible_dummy F descDecoder)
  refine ⟨⟨isPPT_dhSim F descDecoder, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z hZ draw hdraw => ?_⟩
  refine (hw.close C Z hZ draw hdraw).congr fun κ => ?_
  have heq :
      Computational.sampled
          (exec (fkeGroup F gen).toProtocol
            (compSim (dhSim F) (dummyAdversary 2 DhRealQ (DhRealR F))) C Z) draw κ =
        Computational.sampled (exec (fkeGroup F gen).toProtocol (dhSim F) C Z) draw κ := by
    unfold Computational.sampled
    congr 1; funext aux
    rw [exec_compSim, absorbAdversary_dummy]
  rw [heq]

/-- **Computational UC emulation for arbitrary control port `control`.** Under
`F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)`, `dhReal F gen` realizes
`(fkeGroup F gen).toProtocol` on `dhSource F descDecoder control → dhTarget F descDecoder AdvQ AdvR`
in the static-corruption, pull-based, profile-restricted uniform strict-PPT word model
(#8377 / #5293; no equivalence with ITM UC [Canetti2020] is claimed). -/
theorem dh_emulatesOn_of_ddh_control (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupPartyPort F descDecoder) control
      (dhSource F descDecoder control) (dhTarget F descDecoder AdvQ AdvR)
      (dhReal F gen) (fkeGroup F gen).toProtocol :=
  fun A hA => ⟨compSim (dhSim F) A, dhWitness_of_ddh F descDecoder gen control hddh A hA⟩

/-- **Computational UC emulation for Diffie–Hellman key exchange over `fauthDuplex`.** Under
`F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)`, the composed protocol `dhReal F gen`
realizes `(fkeGroup F gen).toProtocol` with respect to `keGroupPartyPort F descDecoder` and
`dhRealNetPort F descDecoder` on `dhSource` / `dhTarget` (static-corruption, pull-based,
profile-restricted uniform strict-PPT word model, #8377 / #5293; no claim of equivalence with ITM
UC [Canetti2020]).

Corrupted sets (`C.Nonempty`) hold with exact zero distinguishing advantage via
`eval_exec_dh_eq_of_nonempty`, lifted over any strict-PPT auxiliary-input sampler `draw`; the
all-honest case (`C = ∅`) follows from `advantage_dh_sampled_le`, `isPPT_dhSampledDistinguisher`,
and negligibility of `4 / 2 ^ κ`. -/
theorem dh_emulatesOn_of_ddh (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhSource F descDecoder (dhRealNetPort F descDecoder))
      (dhTarget F descDecoder DhRealQ (DhRealR F))
      (dhReal F gen) (fkeGroup F gen).toProtocol :=
  dh_emulatesOn_of_ddh_control F descDecoder gen (dhRealNetPort F descDecoder) hddh

end Cslib.Crypto.Protocols.UC
