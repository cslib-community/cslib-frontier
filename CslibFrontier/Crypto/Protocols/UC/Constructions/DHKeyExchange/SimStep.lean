/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# State codec and step-level polynomial-time certificates for `dhSim`

Internal building blocks for
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Certificates.lean`: provides the
binary `WordCodec` for `DhSimState` using `enc_structure`, a fixed two-slot representation
`dhFlushSlots` of `dhFlushBackdoor` (avoiding dynamic lists when lowering backdoor flush loops),
and plain polynomial-time / strict-PPT certificates for each pure and sampling step of `dhSim F`
(#8377 / #5293; static-corruption pull-based word model, not Definition 6 of [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encDhExps`, `Cslib.Crypto.Protocols.UC.encAuthSlot`,
  `Cslib.Crypto.Protocols.UC.encDuplexState`, `Cslib.Crypto.Protocols.UC.encDhSimState`,
  `Cslib.Crypto.Protocols.UC.dhSimStateDecoder`, `Cslib.Crypto.Protocols.UC.dhSimWordCodec`:
  `enc_structure` binary encodings, total decoder, and `WordCodec` for `DhSimState`.
* `Cslib.Crypto.Protocols.UC.dhFlushSlots`, `Cslib.Crypto.Protocols.UC.optQueryBackdoor`:
  two-slot representation of `dhFlushBackdoor` and optional single lowered backdoor query.

## Main results

* `Cslib.Crypto.Protocols.UC.lowerWith_dhCallBackdoors_eq`: lowering `dhCallBackdoors` on
  `dhFlushBackdoor` agrees with sequencing `optQueryBackdoor` on the two entries of `dhFlushSlots`.
* `Cslib.Crypto.Protocols.UC.computable_dhSyncAuth`,
  `Cslib.Crypto.Protocols.UC.computable_duplexRouted`,
  `Cslib.Crypto.Protocols.UC.computable_dhFlushSlots`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_dhResolveExps`: uniform polynomial-time and strict-PPT
  certificates for the helper operations invoked by `dhSim F`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Binary state codec for `DhSimState` -/

/-- Binary encoding of `DhExps` in declaration field order `(exp0, exp1)` via
`encPair encNat encNat`: framed **binary** `encNat e.exp0` followed by undelimitd **binary**
`encNat e.exp1`. -/
enc_structure encDhExps : DhExps where
  exp0 : encNat, exp1 : encNat

private def dhExpsDecoder : Decoder encDhExps :=
  (Decoder.pair Decoder.nat Decoder.nat).map
    (fun p => { exp0 := p.1, exp1 := p.2 }) (fun e => (e.exp0, e.exp1))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `AuthSlot` in declaration field order `(msg, released)` via
`encPair (encOption encBits) encBool`: framed optional raw bit-string `encOption encBits t.msg`
(`none ↦ []`, `some w ↦ true :: w`, framed via `frame`) followed by the undelimitd one-bit flag
`encBool t.released = [t.released]`. Because `(encBool b).length = 1` for both `b`, toggling
`released` preserves encoded length `2 * (encOption encBits t.msg).length + 2`. -/
enc_structure encAuthSlot : AuthSlot where
  msg : (encOption encBits), released : encBool

private def authSlotDecoder : Decoder encAuthSlot :=
  (Decoder.pair (Decoder.option Decoder.bits) Decoder.bool).map
    (fun p => { msg := p.1, released := p.2 }) (fun t => (t.msg, t.released))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `DuplexState` in declaration field order `(secParam, slot0, slot1)` via
`encPair encNat (encPair encAuthSlot encAuthSlot)`: framed **binary** `encNat d.secParam` (not
unary `encUnary`), framed `encAuthSlot d.slot0`, and undelimitd `encAuthSlot d.slot1`. -/
enc_structure encDuplexState : DuplexState where
  secParam : encNat, slot0 : encAuthSlot, slot1 : encAuthSlot

private def duplexStateDecoder : Decoder encDuplexState :=
  (Decoder.pair Decoder.nat (Decoder.pair authSlotDecoder authSlotDecoder)).map
    (fun p => { secParam := p.1, slot0 := p.2.1, slot1 := p.2.2 })
    (fun d => (d.secParam, d.slot0, d.slot1))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `DhSimState` in declaration field order `(exps, auth)` via
`encPair (encOption encDhExps) encDuplexState`: framed `encOption encDhExps s.exps`
(`none ↦ []`, `some e ↦ true :: encDhExps e`) followed by undelimitd `encDuplexState s.auth`. -/
enc_structure encDhSimState : DhSimState where
  exps : (encOption encDhExps), auth : encDuplexState

/-- Total polynomial-time decoder for `encDhSimState`. -/
def dhSimStateDecoder : Decoder encDhSimState :=
  (Decoder.pair (Decoder.option dhExpsDecoder) duplexStateDecoder).map
    (fun p => { exps := p.1, auth := p.2 }) (fun s => (s.exps, s.auth))
    (fun _ => rfl) (fun _ => rfl)

/-- `WordCodec` for `DhSimState` backed by `encDhSimState` and `dhSimStateDecoder`. -/
def dhSimWordCodec : WordCodec DhSimState where
  enc := encDhSimState
  decode := dhSimStateDecoder.decode
  decode_enc := dhSimStateDecoder.decode_enc

/-- `dhSimWordCodec.enc` is `encDhSimState`. -/
@[simp] theorem dhSimWordCodec_enc : dhSimWordCodec.enc = encDhSimState := by rfl

/-- `dhSimWordCodec.decode` is `dhSimStateDecoder.decode`. -/
@[simp] theorem dhSimWordCodec_decode : dhSimWordCodec.decode = dhSimStateDecoder.decode := by
  rfl

/-! ### Two-slot representation of `dhFlushBackdoor` -/

/-- Fixed two-slot representation of the at-most-two backdoor calls produced by
`dhFlushBackdoor F C d e auth`. -/
def dhFlushSlots (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (e : DhExps) (auth : DuplexState) : Option KeBackdoor × Option KeBackdoor :=
  let c0 := decide ((0 : Fin 2) ∈ C)
  let c1 := decide ((1 : Fin 2) ∈ C)
  if !c0 && !c1 then
    (if auth.slot1.released then some (.deliver 0) else none,
     if auth.slot0.released then some (.deliver 1) else none)
  else if !c0 && c1 then
    if auth.slot1.released then
      match auth.slot1.msg.bind (deriveKey F d e.exp0) with
      | some k => (some (.setKey k), some (.deliver 0))
      | none => (none, none)
    else (none, none)
  else if c0 && !c1 then
    if auth.slot0.released then
      match auth.slot0.msg.bind (deriveKey F d e.exp1) with
      | some k => (some (.setKey k), some (.deliver 1))
      | none => (none, none)
    else (none, none)
  else (none, none)

/-- Issue at most one lowered ideal backdoor query with reply truncation `limit`, discarding the
reply. -/
def optQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (ob : Option KeBackdoor) :
    WordOracleComp Unit Unit :=
  match ob with
  | none => pure ()
  | some b =>
    (fun _ => ()) <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), (dhIdealNetPort F descDecoder).query (.inr b)))

/-- On `none`, `optQueryBackdoor` is `pure ()`. -/
@[simp] theorem optQueryBackdoor_none (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) :
    optQueryBackdoor F descDecoder limit none = pure () := by rfl

/-- On `some b`, `optQueryBackdoor` performs one truncated query on `dhIdealNetPort`. -/
@[simp] theorem optQueryBackdoor_some (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (b : KeBackdoor) :
    optQueryBackdoor F descDecoder limit (some b) =
      ((fun _ => ()) <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), (dhIdealNetPort F descDecoder).query (.inr b)))) := by rfl

private theorem dhFlushBackdoor_eq_slots (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (e : DhExps) (auth : DuplexState) :
    let slots := dhFlushSlots F C d e auth
    dhFlushBackdoor F C d e auth = slots.1.toList ++ slots.2.toList := by
  by_cases hc0 : (0 : Fin 2) ∈ C <;> by_cases hc1 : (1 : Fin 2) ∈ C
  · simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1]
  · cases hr0 : auth.slot0.released
    · simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, hr0]
    · cases hm : auth.slot0.msg.bind (deriveKey F d e.exp1) <;>
        simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, DhExps.get, hr0, hm]
  · cases hr1 : auth.slot1.released
    · simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, hr1]
    · cases hm : auth.slot1.msg.bind (deriveKey F d e.exp0) <;>
        simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, DhExps.get, hr1, hm]
  · cases hr1 : auth.slot1.released <;> cases hr0 : auth.slot0.released <;>
      simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, hr0, hr1]

private theorem lowerWith_dhCallBackdoors_toList (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (o : Option KeBackdoor) :
    ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F o.toList) =
      optQueryBackdoor F descDecoder limit o := by
  cases o with
  | none => rfl
  | some b =>
    change ProbOracleComp.lowerWith _ limit
      (((fun _ => ()) <$> queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b)) >>=
        fun _ => pure ()) = _
    rw [bind_pure]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, queryNet,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
      optQueryBackdoor_some, Functor.map_map]

/-- Lowering `dhCallBackdoors` on `dhFlushBackdoor` equals sequencing `optQueryBackdoor` on the two
optional slots of `dhFlushSlots`. -/
theorem lowerWith_dhCallBackdoors_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) :
    ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F (dhFlushBackdoor F C d e auth)) =
      (do
        let slots := dhFlushSlots F C d e auth
        optQueryBackdoor F descDecoder limit slots.1
        optQueryBackdoor F descDecoder limit slots.2) := by
  rw [dhFlushBackdoor_eq_slots]
  simp only [dhCallBackdoors, List.foldlM_append, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind]
  exact congrArg₂ (· >>= ·)
    (lowerWith_dhCallBackdoors_toList F descDecoder limit _)
    (funext fun _ => lowerWith_dhCallBackdoors_toList F descDecoder limit _)

/-! ### Polynomial-time certificates for pure `dhSim` helpers -/

private theorem computable_shareWord (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × ℕ => shareWord F p.1 p.2)
      (encPair F.encDesc encNat) encBits :=
  F.computableInPolyTime_smul_comp
    (ComputableInPolyTime.fst F.encDesc encNat)
    (ComputableInPolyTime.snd F.encDesc encNat)
    (F.computableInPolyTime_encode_generator (ComputableInPolyTime.fst F.encDesc encNat))

private theorem computable_deriveKey (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => deriveKey F p.1 p.2.1 p.2.2)
      (encPair F.encDesc (encPair encNat encBits)) (encOption encBits) := by
  let enc := encPair F.encDesc (encPair encNat encBits)
  have hd : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => p.1) enc F.encDesc := by
    unfold enc; fun_prop
  have he : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => p.2.1) enc encNat := by
    unfold enc; fun_prop
  have hw : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => p.2.2) enc encBits := by
    unfold enc; fun_prop
  exact (F.computableInPolyTime_isElem_app hd hw).ite'
    ((ComputableInPolyTime.optionSome encBits).comp (F.computableInPolyTime_smul_comp hd he hw))
    (.const none)

private theorem computable_submitSlot :
    ComputableInPolyTime (fun p : AuthSlot × List Bool => p.1.submit (fun _ => true) p.2)
      (encPair encAuthSlot encBits) encAuthSlot := by
  let enc := encPair encAuthSlot encBits
  have hs := ComputableInPolyTime.fst encAuthSlot encBits
  have hw := ComputableInPolyTime.snd encAuthSlot encBits
  have hnone : ComputableInPolyTime (fun p : AuthSlot × List Bool => p.1.msg.isNone) enc
      encBool :=
    (ComputableInPolyTime.bool_not.comp
      (encAuthSlot_msg_polyTime hs).optionIsSome).of_enc_eq fun p => by
        simp only [Function.comp_apply]
        cases p.1.msg <;> rfl
  have hnew : ComputableInPolyTime
      (fun p : AuthSlot × List Bool => ({ msg := some p.2, released := p.1.released } : AuthSlot))
      enc encAuthSlot :=
    encAuthSlot_mk_polyTime ((ComputableInPolyTime.optionSome encBits).comp hw)
      (encAuthSlot_released_polyTime hs)
  exact (hnone.ite' hnew hs).of_enc_eq fun p => by
    simp only [AuthSlot.submit, Bool.and_true]

private theorem computable_releaseSlot :
    ComputableInPolyTime AuthSlot.release encAuthSlot encAuthSlot :=
  ((encAuthSlot_msg_polyTime .id').optionIsSome.ite'
    (encAuthSlot_mk_polyTime (encAuthSlot_msg_polyTime .id') (.const true))
    .id').of_enc_eq fun ⟨m, r⟩ => by cases m <;> rfl

private theorem computable_readSlot :
    ComputableInPolyTime AuthSlot.read encAuthSlot (encOption encBits) :=
  (encAuthSlot_released_polyTime .id').ite' (encAuthSlot_msg_polyTime .id') (.const none)

/-- `dhSyncAuth` is computable in polynomial time. -/
theorem computable_dhSyncAuth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState =>
        dhSyncAuth F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encFinite (Finset (Fin 2)))
        (encPair (keBackdoorPort F descDecoder).reply (encPair encDhExps encDuplexState)))
      encDuplexState := by
  rw [keBackdoorPort_reply]
  let enc := encPair (encFinite (Finset (Fin 2)))
    (encPair (encKeGroupStatus F) (encPair encDhExps encDuplexState))
  let P := Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState
  have hC : ComputableInPolyTime (fun p : P => p.1) enc (encFinite (Finset (Fin 2))) := by
    unfold enc P; fun_prop
  have hst : ComputableInPolyTime (fun p : P => p.2.1) enc (encKeGroupStatus F) := by
    unfold enc P; fun_prop
  have he : ComputableInPolyTime (fun p : P => p.2.2.1) enc encDhExps := by unfold enc P; fun_prop
  have ha : ComputableInPolyTime (fun p : P => p.2.2.2) enc encDuplexState := by
    unfold enc P; fun_prop
  have hd := encKeGroupStatus_desc_polyTime F hst
  have hnot0 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∉ C))
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
  have hnot1 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((1 : Fin 2) ∉ C))
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
  have hc0 := (hnot0.comp hC).bool_and' (encKeGroupStatus_req0_polyTime F hst)
  have hc1 := (hnot1.comp hC).bool_and' (encKeGroupStatus_req1_polyTime F hst)
  have hs0 := encDuplexState_slot0_polyTime ha
  have hs1 := encDuplexState_slot1_polyTime ha
  have hw0 := (computable_shareWord F).comp (hd.prod (encDhExps_exp0_polyTime he))
  have hw1 := (computable_shareWord F).comp (hd.prod (encDhExps_exp1_polyTime he))
  have hn0 := hc0.ite' (computable_submitSlot.comp (hs0.prod hw0)) hs0
  have hn1 := hc1.ite' (computable_submitSlot.comp (hs1.prod hw1)) hs1
  refine (encDuplexState_mk_polyTime (encDuplexState_secParam_polyTime ha) hn0 hn1).of_enc_eq
    fun p => ?_
  by_cases h0 : (0 : Fin 2) ∈ p.1 <;> by_cases h1 : (1 : Fin 2) ∈ p.1 <;>
    cases hr0 : p.2.1.req0 <;> cases hr1 : p.2.1.req1 <;>
    simp [dhSyncAuth, KeGroupStatus.req, DuplexState.get, DuplexState.set, DhExps.get,
      h0, h1, hr0, hr1]

/-- `DuplexState.routed (fun _ _ => true)` is computable in polynomial time. -/
theorem computable_duplexRouted :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × DuplexState × RoutedNetQ 2 AuthInput DuplexBackdoor =>
        DuplexState.routed (fun _ _ => true) p.1 p.2.2 p.2.1)
      (encPair (encFinite (Finset (Fin 2))) (encPair encDuplexState duplexNetPort.query))
      (encPair duplexNetPort.reply encDuplexState) := by
  let ctxEnc := encPair (encFinite (Finset (Fin 2))) encDuplexState
  let resEnc := encPair duplexNetPort.reply encDuplexState
  let encIn := encPair (encFinite (Finset (Fin 2))) (encPair encDuplexState duplexNetPort.query)
  have hre : ComputableInPolyTime
      (fun p : Finset (Fin 2) × DuplexState × RoutedNetQ 2 AuthInput DuplexBackdoor =>
        ((p.1, p.2.1), p.2.2))
      encIn (encPair ctxEnc duplexNetPort.query) := by unfold encIn ctxEnc; fun_prop
  have hparty : ComputableInPolyTime
      (fun p : (Finset (Fin 2) × DuplexState) × (Fin 2 × AuthInput) =>
        DuplexState.routed (fun _ _ => true) p.1.1 (.inl p.2) p.1.2)
      (encPair ctxEnc duplexPartyPort.query) resEnc := by
    let pEnc := encPair ctxEnc (encPair (encFinEnum (Fin 2)) (encOption encBits))
    let P := (Finset (Fin 2) × DuplexState) × (Fin 2 × Option (List Bool))
    have hC : ComputableInPolyTime (fun p : P => p.1.1) pEnc (encFinite (Finset (Fin 2))) := by
      unfold pEnc ctxEnc P; fun_prop
    have ha : ComputableInPolyTime (fun p : P => p.1.2) pEnc encDuplexState := by
      unfold pEnc ctxEnc P; fun_prop
    have hi : ComputableInPolyTime (fun p : P => p.2.1) pEnc (encFinEnum (Fin 2)) := by
      unfold pEnc ctxEnc P; fun_prop
    have ho : ComputableInPolyTime (fun p : P => p.2.2) pEnc (encOption encBits) := by
      unfold pEnc ctxEnc P; fun_prop
    have hmem : ComputableInPolyTime (fun p : Finset (Fin 2) × Fin 2 => decide (p.2 ∈ p.1))
        (encPair (encFinite (Finset (Fin 2))) (encFinEnum (Fin 2))) encBool :=
      ComputableInPolyTime.of_finite _
    have his0 : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
        (encFinEnum (Fin 2)) encBool := ComputableInPolyTime.of_finite _
    have hsp := encDuplexState_secParam_polyTime ha
    have hs0 := encDuplexState_slot0_polyTime ha
    have hs1 := encDuplexState_slot1_polyTime ha
    let inlNone : RoutedNetR (List Bool) (Option (List Bool)) := Sum.inl none
    have hnoneRep : ComputableInPolyTime (fun _ : P => inlNone) pEnc duplexNetPort.reply :=
      .const inlNone
    have hrecvOpt : ComputableInPolyTime
        (fun p : P => if p.2.1 = 0 then p.1.2.slot1.read else p.1.2.slot0.read)
        pEnc duplexPartyPort.reply :=
      ((his0.comp hi).ite' (computable_readSlot.comp hs1)
        (computable_readSlot.comp hs0)).of_enc_eq fun p => by
        by_cases h : p.2.1 = 0 <;> simp [h]
    have hrecvRep : ComputableInPolyTime
        (fun p : P => (Sum.inl (if p.2.1 = 0 then p.1.2.slot1.read else p.1.2.slot0.read) :
          RoutedNetR (List Bool) (Option (List Bool))))
        pEnc duplexNetPort.reply :=
      (ComputableInPolyTime.sumInl duplexPartyPort.reply duplexBackdoorPort.reply).comp hrecvOpt
    have hsendSt : ComputableInPolyTime
        (fun q : P × List Bool =>
          let d := q.1.1.2
          ({ secParam := d.secParam
             slot0 := if q.1.2.1 = 0 then d.slot0.submit (fun _ => true) q.2 else d.slot0
             slot1 := if q.1.2.1 = 0 then d.slot1 else d.slot1.submit (fun _ => true) q.2 } :
            DuplexState)) (encPair pEnc encBits) encDuplexState := by
      have hf := ComputableInPolyTime.fst pEnc encBits
      have hw := ComputableInPolyTime.snd pEnc encBits
      have h0 := (his0.comp hi).comp hf
      have s0 := hs0.comp hf
      have s1 := hs1.comp hf
      exact (encDuplexState_mk_polyTime (hsp.comp hf)
        (h0.ite' (computable_submitSlot.comp (s0.prod hw)) s0)
        (h0.ite' s1 (computable_submitSlot.comp (s1.prod hw)))).of_enc_eq fun q => by
        by_cases h : q.1.2.1 = 0 <;> simp [h]
    have hbody := ho.optionElimWithInput
      (fallback := fun p : P =>
        ((Sum.inl (if p.2.1 = 0 then p.1.2.slot1.read else p.1.2.slot0.read) :
          RoutedNetR (List Bool) (Option (List Bool))), p.1.2))
      (body := fun p w =>
        (inlNone,
          { secParam := p.1.2.secParam
            slot0 := if p.2.1 = 0 then p.1.2.slot0.submit (fun _ => true) w else p.1.2.slot0
            slot1 := if p.2.1 = 0 then p.1.2.slot1 else p.1.2.slot1.submit (fun _ => true) w }))
      (hrecvRep.prod ha) ((hnoneRep.comp (ComputableInPolyTime.fst pEnc encBits)).prod hsendSt)
    have hfull := (hmem.comp (hC.prod hi)).ite' hbody (hnoneRep.prod ha)
    refine (hfull.comp (ComputableInPolyTime.of_eq
      (f := fun p : (Finset (Fin 2) × DuplexState) × (Fin 2 × AuthInput) =>
        (p.1, (p.2.1, match p.2.2 with | .recv => none | .send w => some w)))
      fun ⟨c, i, x⟩ => by
        change delimit (ctxEnc c) ++ _ = delimit (ctxEnc c) ++ _
        rw [duplexPartyPort_query]; rfl)).of_enc_eq fun ⟨⟨C, d⟩, i, x⟩ => ?_
    apply congrArg resEnc
    by_cases hm : i ∈ C <;> fin_cases i <;> cases x <;>
      simp only [DuplexState.routed, routedPure, routeNet, hm, ↓reduceIte, inlNone,
        Function.comp_apply, decide_true, decide_false, Bool.false_eq_true, Option.elim_none,
        Option.elim_some] <;> rfl
  have hback : ComputableInPolyTime
      (fun p : (Finset (Fin 2) × DuplexState) × DuplexBackdoor =>
        DuplexState.routed (fun _ _ => true) p.1.1 (.inr p.2) p.1.2)
      (encPair ctxEnc duplexBackdoorPort.query) resEnc := by
    let bEnc := encPair ctxEnc (encPair encBool encBool)
    let B := (Finset (Fin 2) × DuplexState) × (Bool × Bool)
    have ha : ComputableInPolyTime (fun p : B => p.1.2) bEnc encDuplexState := by
      unfold bEnc ctxEnc B; fun_prop
    have hisRel : ComputableInPolyTime (fun p : B => p.2.1) bEnc encBool := by
      unfold bEnc ctxEnc B; fun_prop
    have his1 : ComputableInPolyTime (fun p : B => p.2.2) bEnc encBool := by
      unfold bEnc ctxEnc B; fun_prop
    have hs0 := encDuplexState_slot0_polyTime ha
    have hs1 := encDuplexState_slot1_polyTime ha
    have hleakOpt : ComputableInPolyTime
        (fun p : B => if p.2.2 then p.1.2.slot1.msg else p.1.2.slot0.msg)
        bEnc duplexBackdoorPort.reply :=
      (his1.ite' (encAuthSlot_msg_polyTime hs1) (encAuthSlot_msg_polyTime hs0)).of_enc_eq fun p =>
        by cases p.2.2 <;> simp
    have hleakRep : ComputableInPolyTime
        (fun p : B => (Sum.inr (if p.2.2 then p.1.2.slot1.msg else p.1.2.slot0.msg) :
          RoutedNetR (List Bool) (Option (List Bool)))) bEnc duplexNetPort.reply :=
      (ComputableInPolyTime.sumInr duplexPartyPort.reply duplexBackdoorPort.reply).comp hleakOpt
    have hrelSt := encDuplexState_mk_polyTime (encDuplexState_secParam_polyTime ha)
      (his1.ite' hs0 (computable_releaseSlot.comp hs0))
      (his1.ite' (computable_releaseSlot.comp hs1) hs1)
    let inrNone : RoutedNetR (List Bool) (Option (List Bool)) := Sum.inr none
    have hfull := hisRel.ite' ((ComputableInPolyTime.const inrNone).prod hrelSt)
      (hleakRep.prod ha)
    refine (hfull.comp (ComputableInPolyTime.of_eq
      (f := fun p : (Finset (Fin 2) × DuplexState) × DuplexBackdoor =>
        (p.1, match p.2 with
          | .leak i => (false, decide (i = 1))
          | .release i => (true, decide (i = 1))))
      fun ⟨c, q⟩ => by
        change delimit (ctxEnc c) ++ _ = delimit (ctxEnc c) ++ _
        rw [duplexBackdoorPort_query]; rfl)).of_enc_eq fun ⟨⟨C, d⟩, q⟩ => ?_
    apply congrArg resEnc
    cases q with
    | leak i => fin_cases i <;> rfl
    | release i => fin_cases i <;> rfl
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun (c : Finset (Fin 2) × DuplexState) (q : Fin 2 × AuthInput) =>
      DuplexState.routed (fun _ _ => true) c.1 (.inl q) c.2)
    (right := fun (c : Finset (Fin 2) × DuplexState) (q : DuplexBackdoor) =>
      DuplexState.routed (fun _ _ => true) c.1 (.inr q) c.2)
    hparty hback
  exact (hsum.comp hre).of_enc_eq fun ⟨C, d, q⟩ => by
    apply congrArg resEnc
    cases q <;> rfl

/-- `dhFlushSlots` is computable in polynomial time. -/
theorem computable_dhFlushSlots (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × F.Desc × DhExps × DuplexState =>
        dhFlushSlots F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encFinite (Finset (Fin 2)))
        (encPair F.encDesc (encPair encDhExps encDuplexState)))
      (encPair (encOption (keBackdoorPort F descDecoder).query)
        (encOption (keBackdoorPort F descDecoder).query)) := by
  let enc := encPair (encFinite (Finset (Fin 2)))
    (encPair F.encDesc (encPair encDhExps encDuplexState))
  let optEnc := encOption (keBackdoorPort F descDecoder).query
  let outEnc := encPair optEnc optEnc
  let P := Finset (Fin 2) × F.Desc × DhExps × DuplexState
  have hC : ComputableInPolyTime (fun p : P => p.1) enc (encFinite (Finset (Fin 2))) := by
    unfold enc P; fun_prop
  have hd : ComputableInPolyTime (fun p : P => p.2.1) enc F.encDesc := by unfold enc P; fun_prop
  have he : ComputableInPolyTime (fun p : P => p.2.2.1) enc encDhExps := by unfold enc P; fun_prop
  have ha : ComputableInPolyTime (fun p : P => p.2.2.2) enc encDuplexState := by
    unfold enc P; fun_prop
  have hs0 := encDuplexState_slot0_polyTime ha
  have hs1 := encDuplexState_slot1_polyTime ha
  have hsetKey : ComputableInPolyTime KeBackdoor.setKey encBits
      (keBackdoorPort F descDecoder).query :=
    ((ComputableInPolyTime.sumInr encUnit (encSum encBool encBits)).comp
      (ComputableInPolyTime.sumInr encBool encBits)).of_enc_eq fun k => by
      simp [keBackdoorPort_query]
  let emptyPair : Option KeBackdoor × Option KeBackdoor := (none, none)
  have forCorrupt (j : Fin 2) (slotF : P → AuthSlot) (expF : P → ℕ)
      (hslot : ComputableInPolyTime slotF enc encAuthSlot)
      (hexp : ComputableInPolyTime expF enc encNat) :
      ComputableInPolyTime
        (fun p : P =>
          if (slotF p).released then
            match (slotF p).msg.bind (deriveKey F p.2.1 (expF p)) with
            | some k => (some (KeBackdoor.setKey k), some (KeBackdoor.deliver j))
            | none => emptyPair
          else emptyPair) enc outEnc := by
    have hdk : ComputableInPolyTime
        (fun p : P => (slotF p).msg.bind (deriveKey F p.2.1 (expF p))) enc (encOption encBits) := by
      have hbody : ComputableInPolyTime
          (fun q : P × List Bool => deriveKey F q.1.2.1 (expF q.1) q.2)
          (encPair enc encBits) (encOption encBits) :=
        (computable_deriveKey F).comp
          ((hd.comp (ComputableInPolyTime.fst enc encBits)).prod
            ((hexp.comp (ComputableInPolyTime.fst enc encBits)).prod
              (ComputableInPolyTime.snd enc encBits)))
      exact ((encAuthSlot_msg_polyTime hslot).optionElimWithInput
        (body := fun p w => deriveKey F p.2.1 (expF p) w) (.const none) hbody).of_enc_eq
        fun p => by cases (slotF p).msg <;> rfl
    have hsomeDel : ComputableInPolyTime
        (fun _ : P × List Bool => some (KeBackdoor.deliver j)) (encPair enc encBits) optEnc :=
      .const (some (KeBackdoor.deliver j))
    have hpair := hdk.optionElimWithInput (fallback := fun _ => emptyPair)
      (body := fun _ k => (some (KeBackdoor.setKey k), some (KeBackdoor.deliver j)))
      (.const emptyPair)
      (((ComputableInPolyTime.optionSome _).comp
        (hsetKey.comp (ComputableInPolyTime.snd enc encBits))).prod hsomeDel)
    exact ((encAuthSlot_released_polyTime hslot).ite' hpair (.const emptyPair)).of_enc_eq
      fun p => by
        change outEnc _ = outEnc _
        apply congrArg outEnc
        split_ifs
        · cases (slotF p).msg.bind (deriveKey F p.2.1 (expF p)) <;> rfl
        · rfl
  have hdel0 : ComputableInPolyTime (fun _ : P => some (KeBackdoor.deliver 0)) enc optEnc :=
    .const (some (KeBackdoor.deliver 0))
  have hdel1 : ComputableInPolyTime (fun _ : P => some (KeBackdoor.deliver 1)) enc optEnc :=
    .const (some (KeBackdoor.deliver 1))
  have hnoneB : ComputableInPolyTime (fun _ : P => (none : Option KeBackdoor)) enc optEnc :=
    .const none
  have hboth : ComputableInPolyTime
      (fun p : P =>
        (if p.2.2.2.slot1.released then some (KeBackdoor.deliver 0) else none,
         if p.2.2.2.slot0.released then some (KeBackdoor.deliver 1) else none)) enc outEnc :=
    ((encAuthSlot_released_polyTime hs1).ite' hdel0 hnoneB).prod
      ((encAuthSlot_released_polyTime hs0).ite' hdel1 hnoneB)
  have h0only := forCorrupt 0 (fun p => p.2.2.2.slot1) (fun p => p.2.2.1.exp0) hs1
    (encDhExps_exp0_polyTime he)
  have h1only := forCorrupt 1 (fun p => p.2.2.2.slot0) (fun p => p.2.2.1.exp1) hs0
    (encDhExps_exp1_polyTime he)
  refine ComputableInPolyTime.finite_cases (tag := fun p : P => p.1)
    (branch := fun tag p => dhFlushSlots F tag p.2.1 p.2.2.1 p.2.2.2) hC fun tag => ?_
  by_cases h0 : (0 : Fin 2) ∈ tag <;> by_cases h1 : (1 : Fin 2) ∈ tag
  · exact (ComputableInPolyTime.const emptyPair).of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, emptyPair, h0, h1, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · exact h1only.of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, emptyPair, h0, h1, decide_true, decide_false, Bool.not_true,
        Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · exact h0only.of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, emptyPair, h0, h1, decide_true, decide_false, Bool.not_true,
        Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · exact hboth.of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, h0, h1, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]

private theorem isPPTOn_dhSampleExps (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encPair encUnary F.encDesc) encDhExps (fun p : ℕ × F.Desc => do
      let x0 ← F.sampleExp p.1 p.2
      let x1 ← F.sampleExp p.1 p.2
      return { exp0 := x0 % F.order p.2, exp1 := x1 % F.order p.2 }) := by
  have hs0 : IsPPTOn (encPair encUnary F.encDesc) encNat
      (fun p : ℕ × F.Desc => F.sampleExp p.1 p.2) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleExp
      (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have hs1 : IsPPTOn (encPair (encPair encUnary F.encDesc) encNat) encNat
      (fun q : (ℕ × F.Desc) × ℕ => F.sampleExp q.1.1 q.1.2) :=
    hs0.preprocess (ComputableInPolyTime.fst (encPair encUnary F.encDesc) encNat)
  have hfin : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc) × ℕ) × ℕ =>
        ({ exp0 := q.1.2 % F.order q.1.1.2, exp1 := q.2 % F.order q.1.1.2 } : DhExps))
      (encPair (encPair (encPair encUnary F.encDesc) encNat) encNat) encDhExps := by
    have hf1 := ComputableInPolyTime.fst (encPair (encPair encUnary F.encDesc) encNat) encNat
    have hkd := (ComputableInPolyTime.fst (encPair encUnary F.encDesc) encNat).comp hf1
    have hq := F.computableInPolyTime_order_comp
      ((ComputableInPolyTime.snd encUnary F.encDesc).comp hkd)
    have hx0 := (ComputableInPolyTime.snd (encPair encUnary F.encDesc) encNat).comp hf1
    have hx1 := ComputableInPolyTime.snd (encPair (encPair encUnary F.encDesc) encNat) encNat
    exact encDhExps_mk_polyTime (hx0.binary_mod' hq) (hx1.binary_mod' hq)
  have hstep1 : IsPPTOn (encPair (encPair encUnary F.encDesc) encNat) encDhExps
      (fun q : (ℕ × F.Desc) × ℕ => do
        let x1 ← F.sampleExp q.1.1 q.1.2
        pure ({ exp0 := q.2 % F.order q.1.2, exp1 := x1 % F.order q.1.2 } : DhExps)) :=
    hs1.bind_with
      (second := fun (q : (ℕ × F.Desc) × ℕ) (x1 : ℕ) =>
        pure ({ exp0 := q.2 % F.order q.1.2, exp1 := x1 % F.order q.1.2 } : DhExps))
      hfin.isPPTOn
  exact hs0.bind_with
    (second := fun (p : ℕ × F.Desc) (x0 : ℕ) => do
      let x1 ← F.sampleExp p.1 p.2
      pure ({ exp0 := x0 % F.order p.2, exp1 := x1 % F.order p.2 } : DhExps))
    hstep1

/-- `dhResolveExps` is uniform strict PPT. -/
theorem isPPTOn_dhResolveExps (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encPair (encPair encUnary F.encDesc) (encOption encDhExps)) encDhExps
      (fun p : (ℕ × F.Desc) × Option DhExps => dhResolveExps F p.1.1 p.1.2 p.2) := by
  let encKD := encPair encUnary F.encDesc
  let enc := encPair encKD (encOption encDhExps)
  let zeroExps : DhExps := ⟨0, 0⟩
  have hkd := ComputableInPolyTime.fst encKD (encOption encDhExps)
  have hox := ComputableInPolyTime.snd encKD (encOption encDhExps)
  have hord := F.computableInPolyTime_order_comp
    ((ComputableInPolyTime.snd encUnary F.encDesc).comp hkd)
  have hprev := (ComputableInPolyTime.optionGetD encDhExps).comp (hox.prod (.const zeroExps))
  have hsome : IsPPTOn enc encDhExps (fun p : (ℕ × F.Desc) × Option DhExps =>
      pure ({ exp0 := (p.2.getD zeroExps).exp0 % F.order p.1.2
              exp1 := (p.2.getD zeroExps).exp1 % F.order p.1.2 } : DhExps)) :=
    (encDhExps_mk_polyTime ((encDhExps_exp0_polyTime hprev).binary_mod' hord)
      ((encDhExps_exp1_polyTime hprev).binary_mod' hord)).isPPTOn
  have hnone := (isPPTOn_dhSampleExps F).preprocess hkd
  refine (IsPPTOn.cond hox.optionIsSome hsome hnone).congr fun ⟨⟨κ, d⟩, ox⟩ => ?_
  cases ox with
  | none =>
    simp only [dhResolveExps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | some prev =>
    simp only [dhResolveExps, Option.isSome_some, ↓reduceIte, Option.getD_some]

end Cslib.Crypto.Protocols.UC
