/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT Certificates for Multi-Session Diffie–Hellman Key Exchange

This module establishes uniform strict-PPT (`PPTCertificate`, `Machine.IsPPTFamily`,
`Machine.IsReplyBounded`, `MultiDDHDistinguisher.IsPPT`, `DDHDistinguisher.IsPPT`) certificates
for the multi-session UC Diffie–Hellman simulator `dhMultiSim` and reduction machinery
`dhMultiChallenge` / `dhMultiMultiDDHDistinguisher` / `dhMultiToDDHDistinguisher` in the
static-corruption, pull-based, uniform strict-PPT word model (#11047, #8377, #6043, #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhMultiAdversaryAdmissible`: structural admissibility condition
  (`SteadyAdversaryAdmissible`) on a multi-session real-world adversary `A`.
* `Cslib.Crypto.Protocols.UC.dhMultiTriplesPort`: certified `WordPort Unit (DhMultiTriples F)`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_dhMultiSim`: `(dhMultiSim F SID).IsPPT` over
  `dhMultiIdealNetPort` and `dhMultiRealNetPort`.
* `Cslib.Crypto.Protocols.UC.dhMultiAdversaryAdmissible_dummy`: `dummyAdversary` is
  unconditionally admissible.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_dhMultiSim`: `compSim (dhMultiSim F SID) A` is strict
  PPT for every admissible `A`.
* `Cslib.Crypto.Protocols.UC.dhMultiChallenge_isPPT`,
  `Cslib.Crypto.Protocols.UC.dhMultiChallenge_isReplyBounded`: strict-PPT and reply-bound
  certificates for `dhMultiChallenge`.
* `Cslib.Crypto.Protocols.UC.isPPT_dhMultiMultiDDHDistinguisher_prog_aux`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhMultiMultiDDHDistinguisher_prog`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhMultiMultiDDHDistinguisher`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhMultiToDDHDistinguisher`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhMultiDistinguisher_of_queryBounded`: strict-PPT certificates
  for the Multi-DDH and single-DDH reduction distinguishers.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.PrimeOrderGroupFamily
open Turing.MultiTapeTM

section SimCert

private def optMultiQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (ob : Option KeBackdoor) :
    WordOracleComp Unit Unit :=
  match ob with
  | none => pure ()
  | some b =>
    (fun _ => ()) <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), (dhMultiIdealNetPort F descDecoder sidDecoder).query (.inr (.inr ⟨sid, b⟩))))

private theorem optMultiQueryBackdoor_none (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) :
    optMultiQueryBackdoor F descDecoder sidDecoder limit sid none = pure () := rfl

private theorem optMultiQueryBackdoor_some (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (b : KeBackdoor) :
    optMultiQueryBackdoor F descDecoder sidDecoder limit sid (some b) =
      ((fun _ => ()) <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), (dhMultiIdealNetPort F descDecoder sidDecoder).query (.inr (.inr ⟨sid, b⟩))))) :=
  rfl

private noncomputable def recSumHandler :
    (q : ℕ ⊕ (Unit × List Bool)) →
      StateT (List (List Bool)) ProbComp
        (probOracleSpec (fun _ : Unit × List Bool => List Bool) q) :=
  OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
    (fun q log => pure ([], log ++ [q.2]))

private theorem eval_rec_optQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (o : Option KeBackdoor) (log : List (List Bool)) :
    ((OracleComp.interpret recSumHandler (optQueryBackdoor F descDecoder 1 o)).run log).eval =
      PMF.pure ((), log ++ o.toList.map fun b =>
        (dhIdealNetPort F descDecoder).query (.inr b)) := by
  cases o with
  | none =>
    simp [optQueryBackdoor_none, OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
  | some b =>
    simp only [optQueryBackdoor_some, OracleComp.interpret_map, ProbOracleComp.query,
      OracleComp.interpret_query, recSumHandler, OracleComp.sumHandler, StateT.run_map,
      ProbComp.eval_map]
    dsimp only [StateT.run]
    simp [ProbComp.eval_pure, PMF.pure_map]

private theorem eval_rec_lowerWith_dhCallBackdoors (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (qs : List KeBackdoor) (log : List (List Bool)) :
    ((OracleComp.interpret recSumHandler (ProbOracleComp.lowerWith
      (WordInterface.net (dhIdealNetPort F descDecoder)) 1 (dhCallBackdoors F qs))).run
      log).eval =
      PMF.pure ((), log ++ qs.map fun b => (dhIdealNetPort F descDecoder).query (.inr b)) := by
  induction qs generalizing log with
  | nil =>
    simp only [dhCallBackdoors, List.foldlM_nil, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure, List.map_nil, List.append_nil]
    erw [OracleComp.interpret_pure]
    simp [StateT.run_pure, ProbComp.eval_pure]
  | cons q qs ih =>
    have hsplit : ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) 1
          (dhCallBackdoors F (q :: qs)) =
        ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) 1
          ((fun _ => ()) <$> queryNet (.inr q)) >>= fun _ =>
        ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) 1
          (dhCallBackdoors F qs) := by
      simp [dhCallBackdoors, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
    have h1 : ((OracleComp.interpret recSumHandler (ProbOracleComp.lowerWith
          (WordInterface.net (dhIdealNetPort F descDecoder)) 1
          ((fun _ => ()) <$> queryNet (.inr q)))).run log).eval =
        PMF.pure ((), log ++ [(dhIdealNetPort F descDecoder).query (.inr q)]) := by
      have h1eq : ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) 1
            ((fun _ => ()) <$> queryNet (.inr q)) =
          optQueryBackdoor F descDecoder 1 (some q) := by
        rw [optQueryBackdoor_some, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
        simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          WordInterface.net, Function.comp_apply]
        rfl
      rw [h1eq]
      exact eval_rec_optQueryBackdoor F descDecoder (some q) log
    rw [hsplit]
    erw [OracleComp.interpret_bind]
    rw [StateT.run_bind, ProbComp.eval_bind, h1, PMF.pure_bind, ih]
    simp [List.append_assoc]

private theorem dhFlushBackdoor_eq_slots_local (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) :
    let slots := dhFlushSlots F C d e auth
    dhFlushBackdoor F C d e auth = slots.1.toList ++ slots.2.toList := by
  have heq := congrArg (fun p => ((OracleComp.interpret recSumHandler p).run []).eval)
    (lowerWith_dhCallBackdoors_eq F descDecoder 1 C d e auth)
  rw [eval_rec_lowerWith_dhCallBackdoors] at heq
  erw [OracleComp.interpret_bind] at heq
  rw [StateT.run_bind, ProbComp.eval_bind] at heq
  simp only [eval_rec_optQueryBackdoor, List.nil_append, PMF.pure_bind, ← List.map_append] at heq
  have heq' := (PMF.ext_iff.mp heq) ((), (dhFlushBackdoor F C d e auth).map fun b =>
    (dhIdealNetPort F descDecoder).query (.inr b))
  simp only [PMF.pure_apply, Prod.mk.injEq, true_and] at heq'
  have heq'' : (dhFlushBackdoor F C d e auth).map (fun b =>
        (dhIdealNetPort F descDecoder).query (.inr b)) =
      ((dhFlushSlots F C d e auth).1.toList ++ (dhFlushSlots F C d e auth).2.toList).map
        (fun b => (dhIdealNetPort F descDecoder).query (.inr b)) := by
    simpa [List.map_append] using heq'
  exact List.map_injective_iff.mpr
    ((dhIdealNetPort F descDecoder).query.injective.comp Sum.inr_injective) heq''

private theorem lowerWith_dhMultiCallBackdoors_toList (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (o : Option KeBackdoor) :
    ProbOracleComp.lowerWith (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
        limit (dhMultiCallBackdoors F sid o.toList) =
      optMultiQueryBackdoor F descDecoder sidDecoder limit sid o := by
  cases o with
  | none => rfl
  | some b =>
    change ProbOracleComp.lowerWith _ limit
      (((fun _ => ()) <$>
        queryNet (NetQ := KeMultiGroupNetQ SID) (NetR := KeGroupNetR F)
          (.inr (.inr ⟨sid, b⟩))) >>= fun _ => pure ()) = _
    rw [bind_pure]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, queryNet,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
      optMultiQueryBackdoor_some, Functor.map_map]

private theorem lowerWith_dhMultiCallBackdoors_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (limit : ℕ) (sid : SID) (C : Finset (Fin 2)) (d : F.Desc)
    (e : DhExps) (auth : DuplexState) :
    ProbOracleComp.lowerWith (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
        limit (dhMultiCallBackdoors F sid (dhFlushBackdoor F C d e auth)) =
      (do
        let slots := dhFlushSlots F C d e auth
        optMultiQueryBackdoor F descDecoder sidDecoder limit sid slots.1
        optMultiQueryBackdoor F descDecoder sidDecoder limit sid slots.2) := by
  rw [dhFlushBackdoor_eq_slots_local F descDecoder C d e auth]
  simp only [dhMultiCallBackdoors, List.foldlM_append, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind]
  exact congrArg₂ (· >>= ·)
    (lowerWith_dhMultiCallBackdoors_toList F descDecoder sidDecoder limit sid _)
    (funext fun _ => lowerWith_dhMultiCallBackdoors_toList F descDecoder sidDecoder limit sid _)

private theorem isOraclePPTOn_optMultiQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Γ : Type} {encIn : Γ ↪ List Bool}
    {limit : Γ → ℕ} {sid : Γ → SID} {ob : Γ → Option KeBackdoor}
    (hlim : ComputableInPolyTime limit encIn encUnary)
    (hsid : ComputableInPolyTime sid encIn encSID)
    (hob : ComputableInPolyTime ob encIn (encSilentOption (keBackdoorPort F descDecoder).query)) :
    IsOraclePPTOn encIn encUnit (fun x =>
      optMultiQueryBackdoor F descDecoder sidDecoder (limit x) (sid x) (ob x)) := by
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  let mkQ (x : Γ) (b : KeBackdoor) : List Bool := netI.query (.inr (.inr ⟨sid x, b⟩))
  have hmkQ : ComputableInPolyTime (fun p : Γ × KeBackdoor => mkQ p.1 p.2)
      (encProd encIn (keBackdoorPort F descDecoder).query) encBits := by
    let p₁ := ComputableInPolyTime.fst encIn (keBackdoorPort F descDecoder).query
    let p₂ := ComputableInPolyTime.snd encIn (keBackdoorPort F descDecoder).query
    have hq : ComputableInPolyTime (fun p : Γ × KeBackdoor =>
        (⟨sid p.1, p.2⟩ : SubSessionBackdoor SID KeBackdoor))
        (encProd encIn (keBackdoorPort F descDecoder).query)
        (subSessionBackdoorPort sidDecoder (keBackdoorPort F descDecoder)).query :=
      ((hsid.comp p₁).prod p₂).of_enc_eq fun _ => by simp [subSessionBackdoorPort_query]
    have hq2 : ComputableInPolyTime (fun p : Γ × KeBackdoor =>
        (Sum.inr ⟨sid p.1, p.2⟩ : KeMultiBackdoor SID))
        (encProd encIn (keBackdoorPort F descDecoder).query)
        (keMultiBackdoorPort F descDecoder sidDecoder).query :=
      ((ComputableInPolyTime.sumInr encUnit
        (subSessionBackdoorPort sidDecoder (keBackdoorPort F descDecoder)).query).comp hq).of_enc_eq
        fun _ => by simp [keMultiBackdoorPort_query, subSessionBackdoorPort_query]
    exact ((ComputableInPolyTime.sumInr (keGroupMultiPartyPort F descDecoder sidDecoder).query
      (keMultiBackdoorPort F descDecoder sidDecoder).query).comp hq2).encoding_comp
  let hyes := (IsOraclePPTOn.query_take () hmkQ
    (hlim.comp (ComputableInPolyTime.fst encIn _))).map (.const (encOut := encUnit) ())
  refine (IsOraclePPTOn.optionElim
    (onSome := fun x b => optMultiQueryBackdoor F descDecoder sidDecoder (limit x) (sid x) (some b))
    hob
    ((ComputableInPolyTime.const (encIn := encIn) (encOut := encUnit) ()).isOraclePPTOn
      (Operation := Unit))
    (hyes.of_eq fun p => (optMultiQueryBackdoor_some F descDecoder sidDecoder
      (limit p.1) (sid p.1) p.2).symm)).of_eq fun x => by
    cases ob x with
    | none => exact (optMultiQueryBackdoor_none F descDecoder sidDecoder (limit x) (sid x)).symm
    | some _ => rfl

private theorem computable_dhMultiSimParamReply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime
      (fun raw : KeGroupNetR F =>
        (dhMultiRealNetPort F descDecoder sidDecoder).reply (match raw with
          | .inl _ => .inr (.inl none)
          | .inr st => .inr (.inl (some st.desc))))
      (dhMultiIdealNetPort F descDecoder sidDecoder).reply encBits := by
  have hdesc : ComputableInPolyTime KeGroupStatus.desc
      (keMultiBackdoorPort F descDecoder sidDecoder).reply F.encDesc := by
    rw [DFunLike.ext _ _ (keMultiBackdoorPort_reply F descDecoder sidDecoder)]
    exact encKeGroupStatus_desc_polyTime F .id'
  have hsome : ComputableInPolyTime
      (fun st : KeGroupStatus F => (Sum.inl (some st.desc) : DhNetR F))
      (keMultiBackdoorPort F descDecoder sidDecoder).reply
      (dhMultiRawNetPort F descDecoder sidDecoder).reply :=
    ((ComputableInPolyTime.sumInl (encSilentOption F.encDesc)
      (duplexMultiNetPort sidDecoder).reply).comp
      ((ComputableInPolyTime.optionSome F.encDesc).comp hdesc)).of_enc_eq fun st =>
      dhMultiRawNetPort_reply F descDecoder sidDecoder (.inl (some st.desc))
  exact (ComputableInPolyTime.sumElim
    (.const ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inl none))))
    ((ComputableInPolyTime.sumInr (keGroupMultiPartyPort F descDecoder sidDecoder).reply
      (dhMultiRawNetPort F descDecoder sidDecoder).reply).comp hsome).encoding_comp).of_enc_eq
      fun raw => by
    cases raw <;> rfl

private theorem computable_dhMultiSimDuplexOut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime
      (fun p : DhExps × RoutedNetR (List Bool) (Option (List Bool)) × List Bool =>
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inr p.2.1)), p.2.2))
      (encProd encDhExps (encProd (duplexMultiNetPort sidDecoder).reply encBits))
      (encProd encBits encBits) := by
  let enc := encProd encDhExps (encProd (duplexMultiNetPort sidDecoder).reply encBits)
  let P := DhExps × RoutedNetR (List Bool) (Option (List Bool)) × List Bool
  have hr : ComputableInPolyTime (fun p : P => p.2.1) enc
      (duplexMultiNetPort sidDecoder).reply := by
    unfold enc P; fun_prop
  have hs : ComputableInPolyTime (fun p : P => p.2.2) enc encBits := by
    unfold enc P; fun_prop
  have hraw : ComputableInPolyTime (fun p : P => (Sum.inr p.2.1 : DhNetR F))
      enc (dhMultiRawNetPort F descDecoder sidDecoder).reply :=
    ((ComputableInPolyTime.sumInr (encSilentOption F.encDesc)
      (duplexMultiNetPort sidDecoder).reply).comp hr).of_enc_eq fun p =>
      dhMultiRawNetPort_reply F descDecoder sidDecoder (.inr p.2.1)
  have hrep := ((ComputableInPolyTime.sumInr (keGroupMultiPartyPort F descDecoder sidDecoder).reply
    (dhMultiRawNetPort F descDecoder sidDecoder).reply).comp hraw).encoding_comp
  exact hrep.prod hs

private abbrev DhMultiDuplexArg (SID : Type) :=
  (PPTParam 2 × (Unit × List Bool) × List Bool) ×
    RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor)

private def dhMultiSimSess {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (d : DhMultiDuplexArg SID) : DhSimState :=
  (assocGet ((dhMultiSimWordCodec sidDecoder).decode d.1.2.2) (routedNetSID d.2)).getD
    { auth := { secParam := d.1.1.secParam } }

private theorem computable_dhMultiSimSess {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    ComputableInPolyTime (dhMultiSimSess sidDecoder)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
        (duplexMultiNetPort sidDecoder).query) encDhSimState := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let eD := encProd eX (duplexMultiNetPort sidDecoder).query
  have hsw1 : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hsw : ComputableInPolyTime (fun d : DhMultiDuplexArg SID => d.1.2.2) eD encBits :=
    hsw1.comp (ComputableInPolyTime.fst eX _)
  have htbl := (dhMultiSimStateDecoder sidDecoder).computableInPolyTime.comp hsw
  have hsid : ComputableInPolyTime (fun d : DhMultiDuplexArg SID => routedNetSID d.2) eD
      encSID :=
    (computable_routedNetSID sidDecoder).comp (ComputableInPolyTime.snd eX _)
  have hget := computable_assocGet htbl hsid
  have hκ : ComputableInPolyTime (fun d : DhMultiDuplexArg SID => d.1.1.secParam) eD encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
        (encPPTParam 2) encUnary).comp
        ((ComputableInPolyTime.fst (encPPTParam 2) _).comp (ComputableInPolyTime.fst eX _)))
  have hauth := encDuplexState_mk_polyTime hκ (.const ({} : AuthSlot)) (.const ({} : AuthSlot))
  exact ((ComputableInPolyTime.optionGetD encDhSimState).comp
    (hget.prod (encDhSimState_mk_polyTime (.const (none : Option DhExps)) hauth))).of_enc_eq
    fun _ => by simp [dhMultiSimSess, dhMultiSimWordCodec_decode]

private theorem dhMultiSim_onReadyTrue_step_polyTime (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    let eD := encProd eX (duplexMultiNetPort sidDecoder).query
    let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
    let eXRE := encProd eXR encDhExps
    let Q := (DhMultiDuplexArg SID × KeGroupStatus F) × DhExps
    let step := fun q : Q =>
      DuplexState.routed (fun _ _ => true) q.1.1.1.1.corrupted (routedNetToSingle q.1.1.2)
        (dhSyncAuth F q.1.1.1.1.corrupted q.1.2 q.2
          { (dhMultiSimSess sidDecoder q.1.1).auth with secParam := q.1.1.1.1.secParam })
    ComputableInPolyTime (fun q : Q => (step q).1) eXRE (duplexMultiNetPort sidDecoder).reply ∧
      ComputableInPolyTime (fun q : Q => (step q).2) eXRE encDuplexState := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let eD := encProd eX (duplexMultiNetPort sidDecoder).query
  let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
  let eXRE := encProd eXR encDhExps
  let Q := (DhMultiDuplexArg SID × KeGroupStatus F) × DhExps
  have hxr : ComputableInPolyTime (fun q : Q => q.1) eXRE eXR := ComputableInPolyTime.fst eXR _
  have he : ComputableInPolyTime (fun q : Q => q.2) eXRE encDhExps := ComputableInPolyTime.snd eXR _
  have hd : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F => p.1) eXR eD :=
    ComputableInPolyTime.fst eD _
  have hst : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F => p.2) eXR
      (keMultiBackdoorPort F descDecoder sidDecoder).reply := ComputableInPolyTime.snd eD _
  have hx : ComputableInPolyTime (fun q : Q => q.1.1.1) eXRE eX :=
    (ComputableInPolyTime.fst eX _).comp (hd.comp hxr)
  have hp : ComputableInPolyTime (fun q : Q => q.1.1.1.1) eXRE (encPPTParam 2) :=
    (ComputableInPolyTime.fst (encPPTParam 2) _).comp hx
  have hκ : ComputableInPolyTime (fun q : Q => q.1.1.1.1.secParam) eXRE encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
      (encPPTParam 2) encUnary).comp hp
  have hC : ComputableInPolyTime (fun q : Q => q.1.1.1.1.corrupted) eXRE
      (encFinite (Finset (Fin 2))) :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted)
      (encPPTParam 2) (encFinite (Finset (Fin 2)))).comp hp
  have hsauth :=
    encDhSimState_auth_polyTime (((computable_dhMultiSimSess sidDecoder).comp hd).comp hxr)
  have hauth0 := encDuplexState_mk_polyTime (ComputableInPolyTime.unary_to_binary.comp hκ)
    (encDuplexState_slot0_polyTime hsauth) (encDuplexState_slot1_polyTime hsauth)
  have hstB : ComputableInPolyTime (fun q : Q => q.1.2) eXRE (keBackdoorPort F descDecoder).reply :=
    (hst.comp hxr).of_enc_eq fun q => by simp [keMultiBackdoorPort_reply, keBackdoorPort_reply]
  have hauth1 := (computable_dhSyncAuth F descDecoder).comp (hC.prod (hstB.prod (he.prod hauth0)))
  have hstep := computable_duplexRouted.comp (hC.prod (hauth1.prod
    ((computable_routedNetToSingle sidDecoder).comp ((ComputableInPolyTime.snd eX _).comp
      (hd.comp hxr)))))
  refine ⟨?_, (ComputableInPolyTime.snd duplexNetPort.reply encDuplexState).comp hstep⟩
  rw [duplexMultiNetPort_reply_eq]
  exact (ComputableInPolyTime.fst duplexNetPort.reply encDuplexState).comp hstep

private theorem dhMultiSim_onReadyTrue_flush_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    let eD := encProd eX (duplexMultiNetPort sidDecoder).query
    let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
    IsOraclePPTOn (encProd eXR encDhExps) (encProd encBits encBits)
      (fun q : (DhMultiDuplexArg SID × KeGroupStatus F) × DhExps => do
        let auth₁ := dhSyncAuth F q.1.1.1.1.corrupted q.1.2 q.2
          { (dhMultiSimSess sidDecoder q.1.1).auth with secParam := q.1.1.1.1.secParam }
        let step := DuplexState.routed (fun _ _ => true) q.1.1.1.1.corrupted
          (routedNetToSingle q.1.1.2) auth₁
        ProbOracleComp.lowerWith (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
          q.1.1.1.1.replyBound (dhMultiCallBackdoors F (routedNetSID q.1.1.2)
            (dhFlushBackdoor F q.1.1.1.1.corrupted q.1.2.desc q.2 step.2))
        pure ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inr step.1)),
          (dhMultiSimWordCodec sidDecoder).enc (assocSet ((dhMultiSimWordCodec sidDecoder).decode
            q.1.1.1.2.2) (routedNetSID q.1.1.2) { exps := some q.2, auth := step.2 }))) := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let eD := encProd eX (duplexMultiNetPort sidDecoder).query
  let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
  let eXRE := encProd eXR encDhExps
  let Q := (DhMultiDuplexArg SID × KeGroupStatus F) × DhExps
  have hxr : ComputableInPolyTime (fun q : Q => q.1) eXRE eXR := ComputableInPolyTime.fst eXR _
  have he : ComputableInPolyTime (fun q : Q => q.2) eXRE encDhExps := ComputableInPolyTime.snd eXR _
  have hd : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F => p.1) eXR eD :=
    ComputableInPolyTime.fst eD _
  have hst : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F => p.2) eXR
      (keMultiBackdoorPort F descDecoder sidDecoder).reply := ComputableInPolyTime.snd eD _
  have hstDesc := encKeGroupStatus_desc_polyTime F
    (hst.of_enc_eq fun p => (keMultiBackdoorPort_reply F descDecoder sidDecoder p.2).symm)
  have hx : ComputableInPolyTime (fun q : Q => q.1.1.1) eXRE eX :=
    (ComputableInPolyTime.fst eX _).comp (hd.comp hxr)
  have hp : ComputableInPolyTime (fun q : Q => q.1.1.1.1) eXRE (encPPTParam 2) :=
    (ComputableInPolyTime.fst (encPPTParam 2) _).comp hx
  have hrb : ComputableInPolyTime (fun q : Q => q.1.1.1.1.replyBound) eXRE encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary).comp hp
  have hC : ComputableInPolyTime (fun q : Q => q.1.1.1.1.corrupted) eXRE
      (encFinite (Finset (Fin 2))) :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted)
      (encPPTParam 2) (encFinite (Finset (Fin 2)))).comp hp
  obtain ⟨hstep1, hstep2⟩ := dhMultiSim_onReadyTrue_step_polyTime F descDecoder sidDecoder
  have hsid : ComputableInPolyTime (fun q : Q => routedNetSID q.1.1.2) eXRE encSID :=
    (computable_routedNetSID sidDecoder).comp ((ComputableInPolyTime.snd eX _).comp (hd.comp hxr))
  have hslots := (computable_dhFlushSlots F descDecoder).comp
    (hC.prod ((hstDesc.comp hxr).prod (he.prod hstep2)))
  have hflush := ((isOraclePPTOn_optMultiQueryBackdoor F descDecoder sidDecoder hrb hsid
    ((ComputableInPolyTime.fst _ _).comp hslots)).seq
    (isOraclePPTOn_optMultiQueryBackdoor F descDecoder sidDecoder hrb hsid
      ((ComputableInPolyTime.snd _ _).comp hslots))).of_eq fun q =>
    (lowerWith_dhMultiCallBackdoors_eq F descDecoder sidDecoder q.1.1.1.1.replyBound
      (routedNetSID q.1.1.2) q.1.1.1.1.corrupted q.1.2.desc q.2 _).symm
  have hsw1 : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have htbl := (dhMultiSimStateDecoder sidDecoder).computableInPolyTime.comp (hsw1.comp hx)
  have htbl' := (computable_assocSet htbl hsid (encDhSimState_mk_polyTime
    ((ComputableInPolyTime.optionSome encDhExps).comp he) hstep2)).encoding_comp
  exact (hflush.seq (((computable_dhMultiSimDuplexOut F descDecoder sidDecoder).comp
    (he.prod (hstep1.prod htbl'))).isOraclePPTOn)).of_eq fun _ => by
      simp only [Function.comp_apply, dhMultiSimWordCodec_decode, dhMultiSimWordCodec_enc,
        dhMultiSimSess]
      rfl

private theorem dhMultiSim_onReadyTrue_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    IsOraclePPTOn
      (encProd (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
        (duplexMultiNetPort sidDecoder).query) (keMultiBackdoorPort F descDecoder sidDecoder).reply)
      (encProd encBits encBits)
      (fun xr : DhMultiDuplexArg SID × KeGroupStatus F => do
        let d := xr.1
        let st := xr.2
        let sid := routedNetSID d.2
        let tbl := (dhMultiSimWordCodec sidDecoder).decode d.1.2.2
        let sess := dhMultiSimSess sidDecoder d
        let e ← ProbOracleComp.sample (dhResolveExps F d.1.1.secParam st.desc sess.exps)
        let auth₁ := dhSyncAuth F d.1.1.corrupted st e
          { sess.auth with secParam := d.1.1.secParam }
        let step := DuplexState.routed (fun _ _ => true) d.1.1.corrupted
          (routedNetToSingle d.2) auth₁
        ProbOracleComp.lowerWith (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
          d.1.1.replyBound (dhMultiCallBackdoors F sid (dhFlushBackdoor F d.1.1.corrupted st.desc
            e step.2))
        pure ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inr step.1)),
          (dhMultiSimWordCodec sidDecoder).enc
            (assocSet tbl sid { exps := some e, auth := step.2 }))) := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let eD := encProd eX (duplexMultiNetPort sidDecoder).query
  let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
  let XR := DhMultiDuplexArg SID × KeGroupStatus F
  have hstDesc : ComputableInPolyTime (fun p : XR => p.2.desc) eXR F.encDesc :=
    encKeGroupStatus_desc_polyTime F ((ComputableInPolyTime.snd eD _).of_enc_eq fun p =>
      (keMultiBackdoorPort_reply F descDecoder sidDecoder p.2).symm)
  have hκ : ComputableInPolyTime (fun p : XR => p.1.1.1.secParam) eXR encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
      (encPPTParam 2) encUnary).comp ((ComputableInPolyTime.fst (encPPTParam 2) _).comp
      ((ComputableInPolyTime.fst eX _).comp (ComputableInPolyTime.fst eD _)))
  have hsess := (computable_dhMultiSimSess sidDecoder).comp
    (ComputableInPolyTime.fst eD (keMultiBackdoorPort F descDecoder sidDecoder).reply)
  have hres : IsOraclePPTOn (Operation := Unit) eXR encDhExps (fun p =>
      ProbOracleComp.sample (dhResolveExps F p.1.1.1.secParam p.2.desc
        (dhMultiSimSess sidDecoder p.1).exps)) :=
    ((isPPTOn_dhResolveExps F).preprocess
      ((hκ.prod hstDesc).prod (encDhSimState_exps_polyTime hsess))).isOraclePPTOn
  exact hres.bind_with (dhMultiSim_onReadyTrue_flush_isOraclePPTOn F descDecoder sidDecoder)

private theorem dhMultiSim_onReadyFalse_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
        (duplexMultiNetPort sidDecoder).query) (keMultiBackdoorPort F descDecoder sidDecoder).reply)
      (encProd encBits encBits)
      (fun xr : DhMultiDuplexArg SID × KeGroupStatus F =>
        let d := xr.1
        let sid := routedNetSID d.2
        let tbl := (dhMultiSimWordCodec sidDecoder).decode d.1.2.2
        let sess := dhMultiSimSess sidDecoder d
        let step := DuplexState.routed (fun _ _ => true) d.1.1.corrupted
          (routedNetToSingle d.2) { sess.auth with secParam := d.1.1.secParam }
        pure ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inr step.1)),
          (dhMultiSimWordCodec sidDecoder).enc
            (assocSet tbl sid { sess with auth := step.2 }))) := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let eD := encProd eX (duplexMultiNetPort sidDecoder).query
  let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
  let XR := DhMultiDuplexArg SID × KeGroupStatus F
  have hd : ComputableInPolyTime (fun p : XR => p.1) eXR eD :=
    ComputableInPolyTime.fst eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
  have hx : ComputableInPolyTime (fun p : XR => p.1.1) eXR eX :=
    (ComputableInPolyTime.fst eX _).comp hd
  have hsw1 : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hp : ComputableInPolyTime (fun p : XR => p.1.1.1) eXR (encPPTParam 2) :=
    (ComputableInPolyTime.fst (encPPTParam 2) _).comp hx
  have hκ : ComputableInPolyTime (fun p : XR => p.1.1.1.secParam) eXR encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
      (encPPTParam 2) encUnary).comp hp
  have hC : ComputableInPolyTime (fun p : XR => p.1.1.1.corrupted) eXR
      (encFinite (Finset (Fin 2))) :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted)
      (encPPTParam 2) (encFinite (Finset (Fin 2)))).comp hp
  have hsess := (computable_dhMultiSimSess sidDecoder).comp hd
  have hsauth := encDhSimState_auth_polyTime hsess
  have hauth0 := encDuplexState_mk_polyTime (ComputableInPolyTime.unary_to_binary.comp hκ)
    (encDuplexState_slot0_polyTime hsauth) (encDuplexState_slot1_polyTime hsauth)
  have hstep := computable_duplexRouted.comp (hC.prod (hauth0.prod
    ((computable_routedNetToSingle sidDecoder).comp ((ComputableInPolyTime.snd eX _).comp hd))))
  have hrep : ComputableInPolyTime
      (fun p : XR => (dhMultiRealNetPort F descDecoder sidDecoder).reply
        (.inr (.inr (DuplexState.routed (fun _ _ => true) p.1.1.1.corrupted
          (routedNetToSingle p.1.2)
          { (dhMultiSimSess sidDecoder p.1).auth with secParam := p.1.1.1.secParam }).1)))
      eXR encBits := by
    have hstep1 : ComputableInPolyTime
        (fun p : XR => (DuplexState.routed (fun _ _ => true) p.1.1.1.corrupted
          (routedNetToSingle p.1.2)
          { (dhMultiSimSess sidDecoder p.1).auth with secParam := p.1.1.1.secParam }).1)
        eXR (duplexMultiNetPort sidDecoder).reply := by
      rw [duplexMultiNetPort_reply_eq]
      exact (ComputableInPolyTime.fst duplexNetPort.reply encDuplexState).comp hstep
    have hraw : ComputableInPolyTime
        (fun p : XR => Sum.inr (DuplexState.routed (fun _ _ => true) p.1.1.1.corrupted
          (routedNetToSingle p.1.2)
          { (dhMultiSimSess sidDecoder p.1).auth with secParam := p.1.1.1.secParam }).1 :
          XR → DhNetR F)
        eXR (dhMultiRawNetPort F descDecoder sidDecoder).reply :=
      ((ComputableInPolyTime.sumInr (encSilentOption F.encDesc)
        (duplexMultiNetPort sidDecoder).reply).comp hstep1).of_enc_eq fun p =>
        dhMultiRawNetPort_reply F descDecoder sidDecoder (.inr _)
    exact ((ComputableInPolyTime.sumInr (keGroupMultiPartyPort F descDecoder sidDecoder).reply
      (dhMultiRawNetPort F descDecoder sidDecoder).reply).comp hraw).encoding_comp
  have htbl := (dhMultiSimStateDecoder sidDecoder).computableInPolyTime.comp (hsw1.comp hx)
  have hsid : ComputableInPolyTime (fun p : XR => routedNetSID p.1.2) eXR encSID :=
    (computable_routedNetSID sidDecoder).comp ((ComputableInPolyTime.snd eX _).comp hd)
  have htbl' := (computable_assocSet htbl hsid (encDhSimState_mk_polyTime
    (encDhSimState_exps_polyTime hsess)
    ((ComputableInPolyTime.snd duplexNetPort.reply encDuplexState).comp hstep))).encoding_comp
  exact (hrep.prod htbl').isOraclePPTOn.of_eq fun _ => by
    simp only [Function.comp_apply, dhMultiSimWordCodec_enc, dhMultiSimWordCodec_decode,
      dhMultiSimSess]
    rfl

private theorem dhMultiSim_onDuplex_right_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    let netI := dhMultiIdealNetPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let wc := dhMultiSimWordCodec sidDecoder
    let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    let eD := encProd eX (duplexMultiNetPort sidDecoder).query
    let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
    IsOraclePPTOn eXR (encProd encBits encBits) fun p =>
      if p.1.1.1.corrupted ≠ ∅ ∨ p.2.req0 = true ∨ p.2.req1 = true then do
        let e ← ProbOracleComp.sample (dhResolveExps F p.1.1.1.secParam p.2.desc
          (dhMultiSimSess sidDecoder p.1).exps)
        let auth₁ := dhSyncAuth F p.1.1.1.corrupted p.2 e
          {(dhMultiSimSess sidDecoder p.1).auth with secParam := p.1.1.1.secParam}
        let step := DuplexState.routed (fun _ _ => true) p.1.1.1.corrupted
          (routedNetToSingle p.1.2) auth₁
        ProbOracleComp.lowerWith (WordInterface.net netI) p.1.1.1.replyBound
          (dhMultiCallBackdoors F (routedNetSID p.1.2)
            (dhFlushBackdoor F p.1.1.1.corrupted p.2.desc e step.2))
        pure (netR.reply (.inr (.inr step.1)),
          wc.enc (assocSet (wc.decode p.1.1.2.2) (routedNetSID p.1.2)
            { exps := some e, auth := step.2 }))
      else
        let step := DuplexState.routed (fun _ _ => true) p.1.1.1.corrupted
          (routedNetToSingle p.1.2)
          {(dhMultiSimSess sidDecoder p.1).auth with secParam := p.1.1.1.secParam}
        pure (netR.reply (.inr (.inr step.1)),
          wc.enc (assocSet (wc.decode p.1.1.2.2) (routedNetSID p.1.2)
            { dhMultiSimSess sidDecoder p.1 with auth := step.2 })) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let wc := dhMultiSimWordCodec sidDecoder
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let eD := encProd eX (duplexMultiNetPort sidDecoder).query
  let eXR := encProd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply
  have hcond : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F =>
      decide (p.1.1.1.corrupted ≠ ∅) || p.2.req0 || p.2.req1) eXR encBool := by
    have hX : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F => p.1.1)
        eXR eX :=
      (ComputableInPolyTime.fst eX (duplexMultiNetPort sidDecoder).query).comp
        (ComputableInPolyTime.fst eD (keMultiBackdoorPort F descDecoder sidDecoder).reply)
    have hP : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F => p.1.1.1) eXR
        (encPPTParam 2) :=
      (ComputableInPolyTime.fst (encPPTParam 2)
        (encProd (encProd (encFinite Unit) encBits) encBits)).comp hX
    have hCne : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F =>
        decide (p.1.1.1.corrupted ≠ ∅)) eXR encBool :=
      (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 2)))
        (encOut := encBool) fun C => decide (C ≠ ∅)).comp
        ((by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted)
          (encPPTParam 2) (encFinite (Finset (Fin 2)))).comp hP)
    have hst : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × KeGroupStatus F => p.2) eXR
        (encKeGroupStatus F) :=
      (ComputableInPolyTime.snd eD (keMultiBackdoorPort F descDecoder sidDecoder).reply).of_enc_eq
        fun p => (keMultiBackdoorPort_reply F descDecoder sidDecoder p.2).symm
    exact ComputableInPolyTime.bool_or.comp ((ComputableInPolyTime.bool_or.comp
      (hCne.prod (encKeGroupStatus_req0_polyTime F hst))).prod
        (encKeGroupStatus_req1_polyTime F hst))
  refine (IsOraclePPTOn.cond hcond
    (dhMultiSim_onReadyTrue_isOraclePPTOn F descDecoder sidDecoder)
    (dhMultiSim_onReadyFalse_isOraclePPTOn F descDecoder sidDecoder)).of_eq fun p => ?_
  by_cases hc : p.1.1.1.corrupted ≠ ∅ <;> by_cases h0 : p.2.req0 = true <;>
    by_cases h1 : p.2.req1 = true <;>
    simp [hc, h0, h1, dhMultiSimWordCodec_enc, dhMultiSimWordCodec_decode]
  rfl

private theorem dhMultiSim_onDuplex_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    let netI := dhMultiIdealNetPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let wc := dhMultiSimWordCodec sidDecoder
    let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    let eD := encProd eX (duplexMultiNetPort sidDecoder).query
    IsOraclePPTOn eD (encProd encBits encBits) fun d =>
      let tbl := wc.decode d.1.2.2
      let sid := routedNetSID d.2
      let sess := dhMultiSimSess sidDecoder d
      ProbOracleComp.lowerWith (WordInterface.net netI) d.1.1.replyBound
          (queryNet (.inr (.inr ⟨sid, .status⟩))) >>= fun raw =>
        match raw with
        | .inl _ => pure (netR.reply (.inr (.inr (.inl none))), wc.enc tbl)
        | .inr st =>
          if d.1.1.corrupted ≠ ∅ ∨ st.req0 ∨ st.req1 then do
            let e ← ProbOracleComp.sample (dhResolveExps F d.1.1.secParam st.desc sess.exps)
            let auth₁ := dhSyncAuth F d.1.1.corrupted st e
              { sess.auth with secParam := d.1.1.secParam }
            let step := DuplexState.routed (fun _ _ => true) d.1.1.corrupted
              (routedNetToSingle d.2) auth₁
            ProbOracleComp.lowerWith (WordInterface.net netI) d.1.1.replyBound
              (dhMultiCallBackdoors F sid (dhFlushBackdoor F d.1.1.corrupted st.desc e step.2))
            pure (netR.reply (.inr (.inr step.1)),
              wc.enc (assocSet tbl sid { exps := some e, auth := step.2 }))
          else
            let step := DuplexState.routed (fun _ _ => true) d.1.1.corrupted
              (routedNetToSingle d.2) { sess.auth with secParam := d.1.1.secParam }
            pure (netR.reply (.inr (.inr step.1)),
              wc.enc (assocSet tbl sid { sess with auth := step.2 })) := by
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let wc := dhMultiSimWordCodec sidDecoder
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let eD := encProd eX (duplexMultiNetPort sidDecoder).query
  have hrb : ComputableInPolyTime (fun d : DhMultiDuplexArg SID => d.1.1.replyBound) eD
      encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary).comp
      ((ComputableInPolyTime.fst (encPPTParam 2) _).comp (ComputableInPolyTime.fst eX _))
  have hsid : ComputableInPolyTime (fun d : DhMultiDuplexArg SID => routedNetSID d.2) eD
      encSID :=
    (computable_routedNetSID sidDecoder).comp (ComputableInPolyTime.snd eX _)
  have hqStatus : ComputableInPolyTime
      (fun d : DhMultiDuplexArg SID => (.inr (.inr ⟨routedNetSID d.2, .status⟩) :
        KeMultiGroupNetQ SID)) eD netI.query := by
    have hsub : ComputableInPolyTime
        (fun d : DhMultiDuplexArg SID => ({ ssid := routedNetSID d.2, query := KeBackdoor.status } :
          SubSessionBackdoor SID KeBackdoor))
        eD (encSubSessionBackdoor SID KeBackdoor encSID (keBackdoorPort F descDecoder).query) :=
      encSubSessionBackdoor_mk_polyTime SID KeBackdoor encSID (keBackdoorPort F descDecoder).query
        hsid (ComputableInPolyTime.const (encOut := (keBackdoorPort F descDecoder).query)
          (KeBackdoor.status : KeBackdoor))
    exact ((ComputableInPolyTime.sumInr
      (keGroupMultiPartyPort F descDecoder sidDecoder).query _).comp
      ((ComputableInPolyTime.sumInr encUnit _).comp hsub)).of_enc_eq
      fun d => by simp [netI, WordPort.sum, keMultiBackdoorPort_query]
  refine (netI.isOraclePPTOn_netCall hqStatus hrb).bind_with ?_
  have hswD : ComputableInPolyTime (fun p : DhMultiDuplexArg SID × Option (F.Desc ⊕ List Bool) =>
      p.1.1.2.2) (encProd eD (keGroupMultiPartyPort F descDecoder sidDecoder).reply) encBits :=
    ((ComputableInPolyTime.snd (encProd (encFinite Unit) encBits) encBits).comp
      (ComputableInPolyTime.snd (encPPTParam 2) (encProd (encProd (encFinite Unit) encBits)
        encBits))).comp
      ((ComputableInPolyTime.fst eX (duplexMultiNetPort sidDecoder).query).comp
        (ComputableInPolyTime.fst eD (keGroupMultiPartyPort F descDecoder sidDecoder).reply))
  have hmiss : IsOraclePPTOn (Operation := Unit)
      (encProd eD (keGroupMultiPartyPort F descDecoder sidDecoder).reply)
      (encProd encBits encBits) (fun p =>
        pure (netR.reply (.inr (.inr (.inl none))), wc.enc (wc.decode p.1.1.2.2))) :=
    ((ComputableInPolyTime.const
      (encIn := encProd eD (keGroupMultiPartyPort F descDecoder sidDecoder).reply)
      (netR.reply (.inr (.inr (.inl none))))).prod
      ((dhMultiSimWordCodec_normalize sidDecoder).comp hswD)).isOraclePPTOn (Operation := Unit)
  exact (IsOraclePPTOn.sumElimSnd hmiss
    (dhMultiSim_onDuplex_right_isOraclePPTOn F descDecoder sidDecoder)).of_eq
    fun p => by cases p.2 <;> rfl

private theorem dhMultiSim_handle_raw_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let netI := dhMultiIdealNetPort F descDecoder sidDecoder
    let wc := dhMultiSimWordCodec sidDecoder
    let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    IsOraclePPTOn (Operation := Unit)
      (encProd eX (dhMultiRawNetPort F descDecoder sidDecoder).query)
      (encProd encBits encBits) (fun p => match p.2 with
        | .inl () =>
          (fun raw : KeGroupNetR F => (netR.reply (match raw with
            | .inl _ => .inr (.inl none)
            | .inr st => .inr (.inl (some st.desc))), wc.enc (wc.decode p.1.2.2))) <$>
            ProbOracleComp.lowerWith (WordInterface.net netI) p.1.1.replyBound
              (queryNet (.inr (.inl ())))
        | .inr d =>
          let tbl := wc.decode p.1.2.2
          let sid := routedNetSID d
          let sess := dhMultiSimSess sidDecoder (p.1, d)
          ProbOracleComp.lowerWith (WordInterface.net netI) p.1.1.replyBound
              (queryNet (.inr (.inr ⟨sid, .status⟩))) >>= fun raw =>
            match raw with
            | .inl _ => pure (netR.reply (.inr (.inr (.inl none))), wc.enc tbl)
            | .inr st =>
              if p.1.1.corrupted ≠ ∅ ∨ st.req0 ∨ st.req1 then do
                let e ← ProbOracleComp.sample (dhResolveExps F p.1.1.secParam st.desc sess.exps)
                let auth₁ := dhSyncAuth F p.1.1.corrupted st e
                  { sess.auth with secParam := p.1.1.secParam }
                let step := DuplexState.routed (fun _ _ => true) p.1.1.corrupted
                  (routedNetToSingle d) auth₁
                ProbOracleComp.lowerWith (WordInterface.net netI) p.1.1.replyBound
                  (dhMultiCallBackdoors F sid
                    (dhFlushBackdoor F p.1.1.corrupted st.desc e step.2))
                pure (netR.reply (.inr (.inr step.1)),
                  wc.enc (assocSet tbl sid { exps := some e, auth := step.2 }))
              else
                let step := DuplexState.routed (fun _ _ => true) p.1.1.corrupted
                  (routedNetToSingle d) { sess.auth with secParam := p.1.1.secParam }
                pure (netR.reply (.inr (.inr step.1)),
                  wc.enc (assocSet tbl sid { sess with auth := step.2 }))) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  let wc := dhMultiSimWordCodec sidDecoder
  let X := PPTParam 2 × (Unit × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits := by
    unfold eX X encHandlerCall
    fun_prop
  have hrb : ComputableInPolyTime (fun x : X => x.1.replyBound) eX encUnary := by
    unfold eX X encHandlerCall
    fun_prop
  have hsRe : ComputableInPolyTime (fun x : X => wc.enc (wc.decode x.2.2)) eX encBits :=
    (dhMultiSimWordCodec_normalize sidDecoder).comp hsw
  have hparams : IsOraclePPTOn eX (encProd encBits encBits) (fun x =>
      (fun raw : KeGroupNetR F => (netR.reply (match raw with
        | .inl _ => .inr (.inl none)
        | .inr st => .inr (.inl (some st.desc))), wc.enc (wc.decode x.2.2))) <$>
        ProbOracleComp.lowerWith (WordInterface.net netI) x.1.replyBound
          (queryNet (.inr (.inl ())))) :=
    (netI.isOraclePPTOn_netCall (q := fun _ : X => (.inr (.inl ()) :
      KeMultiGroupNetQ SID)) (.const _) hrb).map_with
      (((computable_dhMultiSimParamReply F descDecoder sidDecoder).comp
        (ComputableInPolyTime.snd eX netI.reply)).prod
        (hsRe.comp (ComputableInPolyTime.fst eX netI.reply)))
  rw [show (dhMultiRawNetPort F descDecoder sidDecoder).query =
      encSum encUnit (duplexMultiNetPort sidDecoder).query from
    DFunLike.ext _ _ (dhMultiRawNetPort_query F descDecoder sidDecoder)]
  exact (IsOraclePPTOn.sumElimSnd (hparams.preprocess (ComputableInPolyTime.fst eX encUnit))
    (dhMultiSim_onDuplex_isOraclePPTOn F descDecoder sidDecoder)).of_eq fun ⟨x, q⟩ => by
    cases q with
    | inl u =>
      cases u
      rfl
    | inr d => rfl

private theorem dhMultiSim_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net
        (dhMultiRealNetPort F descDecoder sidDecoder)).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dhMultiSim F SID)
        (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
        (WordInterface.net (dhMultiRealNetPort F descDecoder sidDecoder))
        (fun _ _ => dhMultiSimWordCodec sidDecoder) x.1 x.2.1 x.2.2) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  let wc := dhMultiSimWordCodec sidDecoder
  let X := PPTParam 2 × (Unit × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits := by
    unfold eX X encHandlerCall
    fun_prop
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits := by
    unfold eX X encHandlerCall
    fun_prop
  have hsRe : ComputableInPolyTime (fun x : X => wc.enc (wc.decode x.2.2)) eX encBits :=
    (dhMultiSimWordCodec_normalize sidDecoder).comp hsw
  have hparty : IsOraclePPTOn eX (encProd encBits encBits) (fun x =>
      pure (netR.reply (.inl none), wc.enc (wc.decode x.2.2))) :=
    ((ComputableInPolyTime.const (encIn := eX)
      (netR.reply (.inl none))).prod hsRe).isPPTOn.isOraclePPTOn (Operation := Unit)
  have hraw := dhMultiSim_handle_raw_isOraclePPTOn F descDecoder sidDecoder
  refine (IsOraclePPTOn.sumElim (netR.queryDecoder.computableInPolyTime.comp hreq)
    (hparty.preprocess (ComputableInPolyTime.fst eX _)) hraw).of_eq fun ⟨p, ⟨⟨⟩, req⟩, sw⟩ => ?_
  unfold wordHandle
  dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
    WordInterface.decodeQuery, execSpec, netSpec, Function.comp_apply]
  rcases netR.queryDecoder.decode req with _ | ⟨⟨⟩ | a⟩
  · simp [netR, wc, dhMultiSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure]
    rfl
  · simp only [Sum.elim_inr]
    dsimp only [dhMultiSim, StateT.run, queryNet, ProbOracleComp.lowerWith, execSpec, netSpec]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery]
    repeat erw [map_eq_bind_pure_comp]
    simp only [Function.comp_apply, bind_assoc, pure_bind]
    congr 1
    funext w
    cases netI.replyDecoder.decode (List.take p.replyBound w) <;>
      simp [ProbOracleComp.simulate_pure] <;> rfl
  · simp only [Sum.elim_inr]
    dsimp only [dhMultiSim, StateT.run, queryNet, ProbOracleComp.lowerWith, execSpec, netSpec]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery]
    repeat erw [map_eq_bind_pure_comp]
    simp only [Function.comp_apply, bind_assoc, pure_bind]
    congr 1
    funext w
    cases netI.replyDecoder.decode (List.take p.replyBound w) with
    | inl =>
      simp only [ProbOracleComp.simulate_pure]
      rfl
    | inr st =>
      dsimp only
      split_ifs
      · simp [dhMultiSimSess, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, bind_assoc]
        congr 1
      · simp only [dhMultiSimSess, ProbOracleComp.simulate_pure]
        rfl

end SimCert

section SimBoundsAndComp

private noncomputable def dhMultiSimDelta0 (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) (p : PPTParam 2) : ℕ :=
  6 * B.orderCap p.replyBound + 4 + 2 * p.secParam + 6 * (B.shareCap p.replyBound + 1)

private def dhMultiSimSess0Len (p : PPTParam 2) : ℕ :=
  2 * p.secParam + 17

private noncomputable def dhMultiSimK (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) (p : PPTParam 2) : ℕ :=
  B.descCap p.replyBound + B.shareCap p.replyBound + 2 * dhMultiSimSess0Len p +
    2 * dhMultiSimDelta0 F descDecoder B p + 30

private theorem computable_dhMultiSimK (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) :
    ComputableInPolyTime (dhMultiSimK F descDecoder B) (encPPTParam 2) encUnary := by
  have hκ : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have hrb : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary := by fun_prop
  have hdesc : ComputableInPolyTime (fun p : PPTParam 2 => B.descCap p.replyBound)
      (encPPTParam 2) encUnary := by unfold DhSimBounds.descCap; fun_prop
  have hord : ComputableInPolyTime (fun p : PPTParam 2 => B.orderCap p.replyBound)
      (encPPTParam 2) encUnary := by unfold DhSimBounds.orderCap; fun_prop
  have hsh : ComputableInPolyTime (fun p : PPTParam 2 => B.shareCap p.replyBound)
      (encPPTParam 2) encUnary := by unfold DhSimBounds.shareCap; fun_prop
  unfold dhMultiSimK dhMultiSimSess0Len dhMultiSimDelta0
  fun_prop

private theorem length_encDhSimState_init_le (p : PPTParam 2) :
    (encDhSimState ({ auth := { secParam := p.secParam } } : DhSimState)).length ≤
      dhMultiSimSess0Len p := by
  have hslot : (encAuthSlot ({} : AuthSlot)).length = 2 := by
    rw [show ({} : AuthSlot) = { msg := none, released := false } from rfl]
    simp [encAuthSlot_apply, encAuthSlotFields, encSilentOption_none, encBool_apply]
  have hnat := length_encNat_le_self p.secParam
  simp only [encDhSimState_apply, encDhSimStateFields, encDuplexState_apply, encDuplexStateFields,
    length_encProd, encSilentOption_none, List.length_nil, hslot, dhMultiSimSess0Len]
  omega

private theorem length_encElem_mem_le {α : Type} (enc : α ↪ List Bool) {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · simp only [length_encList, List.map_cons, List.sum_cons]; omega
    · have := ih hys
      simp only [length_encList, List.map_cons, List.sum_cons] at this ⊢; omega

private theorem slotLen_assocGet_le {SID : Type} [DecidableEq SID] (encSID : SID ↪ List Bool)
    (tbl : List (SID × DhSimState)) (sid : SID) (κ : ℕ) :
    let sess := (assocGet tbl sid).getD { auth := { secParam := κ } }
    max (encSilentOption encBits sess.auth.slot0.msg).length
        (encSilentOption encBits sess.auth.slot1.msg).length ≤
      (encDhMultiSimState encSID tbl).length + 1 := by
  cases hg : assocGet tbl sid with
  | none => simp
  | some v =>
    have hvmem : (sid, v) ∈ tbl := by
      rw [assocGet] at hg
      cases hf : tbl.find? (fun p => decide (p.1 = sid)) with
      | none => simp [hf] at hg
      | some p =>
        simp only [hf, Option.map_some, Option.some.injEq] at hg
        have hp1 : p.1 = sid := by simpa using List.find?_some hf
        rw [← hp1, ← hg]; exact List.mem_of_find?_eq_some hf
    have hmemEnc : (encDhSimState v).length ≤ (encDhMultiSimState encSID tbl).length := by
      have h1 := length_encElem_mem_le (encProd encSID encDhSimState) hvmem
      have h2 : (encDhSimState v).length ≤ (encProd encSID encDhSimState (sid, v)).length := by
        simp
      exact h2.trans h1
    have hs0 : (encSilentOption encBits v.auth.slot0.msg).length ≤ (encDhSimState v).length := by
      have := encAuthSlot_msg_length_le v.auth.slot0
      have := encDuplexState_slot0_length_le v.auth
      have := encDhSimState_auth_length_le v; omega
    have hs1 : (encSilentOption encBits v.auth.slot1.msg).length ≤ (encDhSimState v).length := by
      have := encAuthSlot_msg_length_le v.auth.slot1
      have := encDuplexState_slot1_length_le v.auth
      have := encDhSimState_auth_length_le v; omega
    simp only [Option.getD_some]
    exact (max_le hs0 hs1).trans (hmemEnc.trans (Nat.le_add_right _ _))

private theorem dhMultiSim_falseBranch_party_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (k : Fin 2) (inp : AuthInput)
    (ha : match inp with | .send w => w.length ≤ mw | _ => True)
    (sess0 : DhSimState) :
    let d0 : DuplexState := { sess0.auth with secParam := p.secParam }
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, inp)) d0
    DhSimRel B p mw sess0 { sess0 with auth := step.2 } ∧
      (duplexNetPort.reply step.1).length ≤
        max (encSilentOption encBits sess0.auth.slot0.msg).length
          (encSilentOption encBits sess0.auth.slot1.msg).length + 2 := by
  dsimp only
  let d0 : DuplexState := { sess0.auth with secParam := p.secParam }
  have hdget (j : Fin 2) : d0.get j = sess0.auth.get j := by fin_cases j <;> rfl
  have hmax (j : Fin 2) : (encSilentOption encBits (sess0.auth.get j).msg).length ≤
      max (encSilentOption encBits sess0.auth.slot0.msg).length
        (encSilentOption encBits sess0.auth.slot1.msg).length := by
    fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
  by_cases hk : k ∈ p.corrupted
  · cases inp with
    | send w =>
      have hw : w.length ≤ mw := ha
      have hs : DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, .send w)) d0 =
          (.inl none, d0.set k ((d0.get k).submit (fun _ => true) w)) := by
        simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
        rfl
      rw [hs]
      refine ⟨⟨.inl rfl, .inr (DuplexState.secParam_set _ _ _), fun i => ?_⟩, ?_⟩
      · by_cases hik : i = k
        · subst hik
          rw [DuplexState.get_set_self, hdget]
          cases hm : (sess0.auth.get i).msg <;> simp [AuthSlot.submit, hm, hw]
        · rw [DuplexState.get_set_of_ne _ hik, hdget]
          exact .inl rfl
      · simp [duplexNetPort, WordPort.sum, duplexPartyPort_reply, encSilentOption_none]
    | recv =>
      have hs : DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, .recv)) d0 =
          (.inl (d0.get (1 - k)).read, d0) := by
        simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
        rfl
      rw [hs]
      refine ⟨⟨.inl rfl, .inr rfl, fun i => by rw [hdget]; exact .inl rfl⟩, ?_⟩
      have hlen : (encSilentOption encBits (d0.get (1 - k)).read).length ≤
          (encSilentOption encBits (sess0.auth.get (1 - k)).msg).length := by
        rw [hdget]
        simp only [AuthSlot.read]
        split_ifs
        · exact le_rfl
        · simp [encSilentOption_none]
      have := hmax (1 - k)
      simp only [duplexNetPort, WordPort.sum, encSum_inl, duplexPartyPort_reply, List.length_cons]
      omega
  · have hs : DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, inp)) d0 =
        (.inl none, d0) := by
      simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
      rfl
    rw [hs]
    refine ⟨⟨.inl rfl, .inr rfl, fun i => by rw [hdget]; exact .inl rfl⟩, ?_⟩
    simp [duplexNetPort, WordPort.sum, duplexPartyPort_reply, encSilentOption_none]

private theorem dhMultiSim_falseBranch_backdoor_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (b : DuplexBackdoor) (sess0 : DhSimState) :
    let d0 : DuplexState := { sess0.auth with secParam := p.secParam }
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (.inr b) d0
    DhSimRel B p mw sess0 { sess0 with auth := step.2 } ∧
      (duplexNetPort.reply step.1).length ≤
        max (encSilentOption encBits sess0.auth.slot0.msg).length
          (encSilentOption encBits sess0.auth.slot1.msg).length + 2 := by
  dsimp only
  let d0 : DuplexState := { sess0.auth with secParam := p.secParam }
  have hdget (j : Fin 2) : d0.get j = sess0.auth.get j := by fin_cases j <;> rfl
  cases b with
  | leak k =>
    have hs : DuplexState.routed (fun _ _ => true) p.corrupted (.inr (.leak k)) d0 =
        (.inr (d0.get k).msg, d0) := rfl
    have hmax : (encSilentOption encBits (sess0.auth.get k).msg).length ≤
        max (encSilentOption encBits sess0.auth.slot0.msg).length
          (encSilentOption encBits sess0.auth.slot1.msg).length := by
      fin_cases k <;> [exact le_max_left _ _; exact le_max_right _ _]
    rw [hs, hdget]
    simp only [duplexNetPort, WordPort.sum, encSum_inr, duplexBackdoorPort_reply, List.length_cons]
    refine ⟨⟨.inl rfl, .inr rfl, fun i => by rw [hdget]; exact .inl rfl⟩, ?_⟩
    omega
  | release k =>
    have hs : DuplexState.routed (fun _ _ => true) p.corrupted (.inr (.release k)) d0 =
        (.inr none, d0.set k ((d0.get k).release)) := rfl
    rw [hs]
    refine ⟨⟨.inl rfl, .inr (DuplexState.secParam_set _ _ _), fun i => ?_⟩, ?_⟩
    · by_cases hik : i = k
      · subst hik
        rw [DuplexState.get_set_self, hdget]
        simp only [AuthSlot.release]
        split_ifs <;> exact .inl rfl
      · rw [DuplexState.get_set_of_ne _ hik, hdget]
        exact .inl rfl
    · simp [duplexNetPort, WordPort.sum, duplexBackdoorPort_reply, encSilentOption_none]

private theorem dhMultiSim_falseBranch_step_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (ha : match routedNetToSingle a with | .inl (_, .send w) => w.length ≤ mw | _ => True)
    (sess0 : DhSimState) :
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a)
      { sess0.auth with secParam := p.secParam }
    DhSimRel B p mw sess0 { sess0 with auth := step.2 } ∧
      ((duplexMultiNetPort sidDecoder).reply step.1).length ≤
        max (encSilentOption encBits sess0.auth.slot0.msg).length
          (encSilentOption encBits sess0.auth.slot1.msg).length + 2 := by
  dsimp only
  rw [duplexMultiNetPort_reply]
  generalize routedNetToSingle a = s at ha ⊢
  cases s with
  | inl ka =>
    rcases ka with ⟨k, inp⟩
    exact dhMultiSim_falseBranch_party_bounds F descDecoder B p mw k inp
      (by cases inp <;> exact ha) sess0
  | inr b =>
    exact dhMultiSim_falseBranch_backdoor_bounds F descDecoder B p mw b sess0

private theorem mem_support_dhCallBackdoors_nil (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (qs : List KeBackdoor) :
    () ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F qs)) := by
  induction qs with
  | nil => simp [dhCallBackdoors, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  | cons q qs ih =>
    simp only [dhCallBackdoors, List.foldlM_cons, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind]
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨(), ?_, ih⟩
    simp only [queryNet, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, WordInterface.net]
    refine OracleComp.mem_supportWith_map_iff.mpr ⟨.inl none, ?_, rfl⟩
    refine OracleComp.mem_supportWith_map_iff.mpr ⟨[], ?_, rfl⟩
    refine OracleComp.mem_supportWith_map_iff.mpr ⟨[], by simp, List.take_nil⟩

private theorem dhMultiSim_trueBranch_step_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (ha : match routedNetToSingle a with | .inl (_, .send w) => w.length ≤ mw | _ => True)
    (sess0 : DhSimState) (w : List Bool) (st : KeGroupStatus F)
    (hdec : (dhMultiIdealNetPort F descDecoder sidDecoder).replyDecoder.decode
      (List.take p.replyBound w) = .inr st)
    (e : DhExps) (he : e ∈ (dhResolveExps F p.secParam st.desc sess0.exps).eval.support) :
    let auth₁ := dhSyncAuth F p.corrupted st e { sess0.auth with secParam := p.secParam }
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a) auth₁
    DhSimRel B p mw sess0 { exps := some e, auth := step.2 } ∧
      ((duplexMultiNetPort sidDecoder).reply step.1).length ≤
        B.descCap p.replyBound + B.shareCap p.replyBound +
          max (encSilentOption encBits sess0.auth.slot0.msg).length
            (encSilentOption encBits sess0.auth.slot1.msg).length + 4 := by
  let netI1 := dhIdealNetPort F descDecoder
  let auth₁ := dhSyncAuth F p.corrupted st e { sess0.auth with secParam := p.secParam }
  let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a) auth₁
  have hdec1 : netI1.replyDecoder.decode (List.take p.replyBound w) = .inr st := by
    rw [← dhMultiIdealNetPort_replyDecoder_decode F descDecoder sidDecoder]; exact hdec
  have hsup : ((.inr (.inr step.1) : DhRealR F), { exps := some e, auth := step.2 }) ∈
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net netI1) p.replyBound
        (((dhSim F p.secParam p.corrupted).handle (.inr (.inr (routedNetToSingle a)))).run
          sess0)) := by
    simp only [dhSim, StateT.run, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net]
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨.inr st, ?_, ?_⟩
    · exact OracleComp.mem_supportWith_map_iff.mpr ⟨List.take p.replyBound w,
        OracleComp.mem_supportWith_map_iff.mpr ⟨w, by simp, rfl⟩, hdec1⟩
    · simp only [ProbOracleComp.simulate_bind]
      rw [OracleComp.mem_supportWith_bind_iff]
      refine ⟨e, by simpa [ProbOracleComp.support_sample] using he, ?_⟩
      refine OracleComp.mem_supportWith_bind_iff.mpr
        ⟨(), mem_support_dhCallBackdoors_nil F descDecoder p.replyBound _, ?_⟩
      simp [ProbOracleComp.simulate_pure, step, auth₁]
  have ha1 : match (.inr (.inr (routedNetToSingle a)) : DhRealQ) with
      | .inr (.inr (.inl (_, .send w))) => w.length ≤ mw | _ => True := by
    cases hsingle : routedNetToSingle a with
    | inl p' =>
      rw [hsingle] at ha
      rcases p' with ⟨k, ⟨⟩ | m⟩
      · trivial
      · exact ha
    | inr _ => trivial
  have hb := dhSim_step_bounds B p mw (.inr (.inr (routedNetToSingle a))) ha1 sess0 _ hsup
  refine ⟨hb.1, ?_⟩
  have hrepLen : ((duplexMultiNetPort sidDecoder).reply step.1).length ≤
      ((dhRealNetPort F descDecoder).reply (.inr (.inr step.1))).length := by
    rw [duplexMultiNetPort_reply]
    simp only [WordPort.sum, dhRealNetPort, dhRawNetPort_reply, encSum_inr, List.length_cons]
    omega
  exact hrepLen.trans hb.2

private theorem length_encDesc_le_dhMultiIdealNetPort_reply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (st : KeGroupStatus F) :
    (F.encDesc st.desc).length ≤
      ((dhMultiIdealNetPort F descDecoder sidDecoder).reply (.inr st)).length := by
  rw [dhMultiIdealNetPort_reply_inr F descDecoder sidDecoder st]
  exact length_encDesc_le_dhIdealNetPort_reply F descDecoder st

private theorem dhMultiSim_step_param_bound (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ Unit) (tbl : List (SID × DhSimState))
    (y : DhMultiRealR F × List (SID × DhSimState))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder)) p.replyBound
      (((dhMultiSim F SID p.secParam p.corrupted).handle
        (q.elim Sum.inl (fun _ => .inr (.inl ())))).run tbl))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply y.1).length ≤
        dhMultiSimK F descDecoder B p ∧ y.2 = tbl := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  rcases q with pQ | ⟨⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    refine ⟨?_, rfl⟩
    simp only [WordPort.sum, keGroupMultiPartyPort, WordPort.party, encSum_inl,
      encSilentOption_none, List.length_cons, List.length_nil]
    unfold dhMultiSimK; omega
  · simp only [Sum.elim_inr, dhMultiSim, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      WordInterface.net] at hy
    obtain ⟨_, hraw, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain ⟨_, htw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hraw
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htw
    cases hdec : netI.replyDecoder.decode (List.take p.replyBound w) with
    | inl _ =>
      rw [hdec] at hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      refine ⟨?_, rfl⟩
      simp only [WordPort.sum, encSum_inr, dhMultiRawNetPort_reply, encSum_inl,
        encSilentOption_none, List.length_cons, List.length_nil]
      unfold dhMultiSimK; omega
    | inr st =>
      rw [hdec] at hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      have hdl := (length_encDesc_le_dhMultiIdealNetPort_reply F descDecoder sidDecoder st).trans
        (by
          have heq : (netI.reply (.inr st)).length =
              ((dhIdealNetPort F descDecoder).reply
                ((dhIdealNetPort F descDecoder).replyDecoder.decode
                  (List.take p.replyBound w))).length := by
            rw [dhMultiIdealNetPort_reply_inr,
              ← dhMultiIdealNetPort_replyDecoder_decode F descDecoder sidDecoder, hdec]
          change (netI.reply (.inr st)).length ≤ B.descCap p.replyBound
          rw [heq]
          exact (B.hd _).trans (Nat.mul_le_mul_left B.cd
            (Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le _ _) 1) B.kd)))
      refine ⟨?_, rfl⟩
      simp only [WordPort.sum, encSum_inr, dhMultiRawNetPort_reply, encSum_inl,
        encSilentOption_some, List.length_cons]
      unfold dhMultiSimK; omega

private theorem dhMultiSim_step_duplex_join (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (tbl : List (SID × DhSimState)) (w : List Bool) (st : KeGroupStatus F)
    (hdec : (dhMultiIdealNetPort F descDecoder sidDecoder).replyDecoder.decode
      (List.take p.replyBound w) = .inr st)
    (y : DhMultiRealR F × List (SID × DhSimState))
    (hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder)) p.replyBound
      (let sid := routedNetSID a
       let sess := (assocGet tbl sid).getD { auth := { secParam := p.secParam } }
       if p.corrupted ≠ ∅ ∨ st.req0 ∨ st.req1 then do
         let e ← ProbOracleComp.sample (dhResolveExps F p.secParam st.desc sess.exps)
         let auth₁ := dhSyncAuth F p.corrupted st e { sess.auth with secParam := p.secParam }
         let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a) auth₁
         dhMultiCallBackdoors F sid (dhFlushBackdoor F p.corrupted st.desc e step.2)
         pure (.inr (.inr step.1), assocSet tbl sid { exps := some e, auth := step.2 })
       else
         let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a)
           { sess.auth with secParam := p.secParam }
         pure (.inr (.inr step.1), assocSet tbl sid { sess with auth := step.2 })))) :
    let sid := routedNetSID a
    let mw := match routedNetToSingle a with | .inl (_, .send msg) => msg.length | _ => 0
    let sess0 := (assocGet tbl sid).getD { auth := { secParam := p.secParam } }
    ∃ stepRel : DhMultiRealR F × DhSimState,
      y = (stepRel.1, assocSet tbl sid stepRel.2) ∧
      DhSimRel B p mw sess0 stepRel.2 ∧
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply stepRel.1).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          (B.descCap p.replyBound + B.shareCap p.replyBound + 7) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let sid := routedNetSID a
  let mw := match routedNetToSingle a with | .inl (_, .send msg) => msg.length | _ => 0
  let sess0 := (assocGet tbl sid).getD { auth := { secParam := p.secParam } }
  have hslot0 := slotLen_assocGet_le encSID tbl sid p.secParam
  have ha : match routedNetToSingle a with
      | .inl (_, .send msg) => msg.length ≤ mw | _ => True := by
    rcases h : routedNetToSingle a with ⟨j, _ | m⟩ | _ <;> simp [mw, h]
  dsimp only at hy'
  split_ifs at hy' with hcond
  · simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample] at hy'
    obtain ⟨e, he, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
    obtain ⟨_, -, hy'''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy''
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'''
    have he' : e ∈ (dhResolveExps F p.secParam st.desc sess0.exps).eval.support := by
      simpa only [ProbOracleComp.support_sample] using he
    obtain ⟨hrel, hrep⟩ := dhMultiSim_trueBranch_step_bounds F descDecoder sidDecoder B p mw
      a ha sess0 w st hdec e he'
    let auth₁ := dhSyncAuth F p.corrupted st e { sess0.auth with secParam := p.secParam }
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a) auth₁
    refine ⟨(.inr (.inr step.1), { exps := some e, auth := step.2 }), rfl, hrel, ?_⟩
    dsimp only [sid] at hslot0
    dsimp only [step, auth₁, sess0, sid] at hrep ⊢
    simp only [WordPort.sum, encSum_inr, dhMultiRawNetPort_reply, dhMultiSimWordCodec_enc,
      List.length_cons] at hrep hslot0 ⊢
    omega
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    obtain ⟨hrel, hrep⟩ := dhMultiSim_falseBranch_step_bounds F descDecoder sidDecoder B p mw
      a ha sess0
    let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a)
      { sess0.auth with secParam := p.secParam }
    refine ⟨(.inr (.inr step.1), { exps := sess0.exps, auth := step.2 }), rfl, hrel, ?_⟩
    dsimp only [sid] at hslot0
    dsimp only [step, sess0, sid] at hrep ⊢
    simp only [WordPort.sum, encSum_inr, dhMultiRawNetPort_reply, dhMultiSimWordCodec_enc,
      List.length_cons] at hrep hslot0 ⊢
    omega

private theorem dhMultiSim_step_linear_bound_duplex_ready (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (tbl : List (SID × DhSimState)) (w : List Bool) (st : KeGroupStatus F)
    (hdec : (dhMultiIdealNetPort F descDecoder sidDecoder).replyDecoder.decode
      (List.take p.replyBound w) = Sum.inr st)
    (y : DhMultiRealR F × List (SID × DhSimState))
    (hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder)) p.replyBound
      (let sid := routedNetSID a
       let sess := (assocGet tbl sid).getD { auth := { secParam := p.secParam } }
       if p.corrupted ≠ ∅ ∨ st.req0 ∨ st.req1 then do
         let e ← ProbOracleComp.sample (dhResolveExps F p.secParam st.desc sess.exps)
         let auth₁ := dhSyncAuth F p.corrupted st e { sess.auth with secParam := p.secParam }
         let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a) auth₁
         dhMultiCallBackdoors F sid (dhFlushBackdoor F p.corrupted st.desc e step.2)
         pure (Sum.inr (Sum.inr step.1), assocSet tbl sid { exps := some e, auth := step.2 })
       else
         let step := DuplexState.routed (fun _ _ => true) p.corrupted (routedNetToSingle a)
           { sess.auth with secParam := p.secParam }
         pure (Sum.inr (Sum.inr step.1), assocSet tbl sid { sess with auth := step.2 })))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply y.1).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          dhMultiSimK F descDecoder B p *
            (((dhMultiRealNetPort F descDecoder sidDecoder).query (.inr (.inr a))).length + 1) ∧
      ((dhMultiSimWordCodec sidDecoder).enc y.2).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          dhMultiSimK F descDecoder B p *
            (((dhMultiRealNetPort F descDecoder sidDecoder).query (.inr (.inr a))).length + 1) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let sid := routedNetSID a
  let mw := match routedNetToSingle a with | .inl (_, .send msg) => msg.length | _ => 0
  let v₀ : DhSimState := { auth := { secParam := p.secParam } }
  let sess0 := (assocGet tbl sid).getD v₀
  obtain ⟨hsidQ, hmwQ⟩ := length_routed_send_and_sid_le F descDecoder sidDecoder a
  have hmwQ' : mw ≤ (netR.query (.inr (.inr a))).length := hmwQ
  obtain ⟨⟨rOut, sess'⟩, hyeq, hrel, hrep⟩ :=
    dhMultiSim_step_duplex_join F descDecoder sidDecoder B p a tbl w st hdec y hy'
  have hv0 := length_encDhSimState_init_le p
  have hΔ : 6 * B.orderCap p.replyBound + 4 + 2 * p.secParam +
      6 * (max (B.shareCap p.replyBound) mw + 1) ≤
        dhMultiSimDelta0 F descDecoder B p + 6 * mw := by
    unfold dhMultiSimDelta0
    omega
  have htbl' := length_encList_assocSet_le encSID encDhSimState tbl sid v₀ sess'
    (dhMultiSimDelta0 F descDecoder B p + 6 * mw)
    (fun hnone => by
      have hs : sess0 = v₀ := by simp [sess0, hnone]
      rw [← hs]
      exact (length_encDhSimState_of_rel hrel).trans (Nat.add_le_add_left hΔ _))
    (fun v hsome => by
      have hs : sess0 = v := by simp [sess0, hsome]
      rw [← hs]
      exact (length_encDhSimState_of_rel hrel).trans (Nat.add_le_add_left hΔ _))
  have hKge : 16 ≤ dhMultiSimK F descDecoder B p := by
    unfold dhMultiSimK
    omega
  have hmul : 16 * (netR.query (.inr (.inr a))).length ≤
      dhMultiSimK F descDecoder B p * (netR.query (.inr (.inr a))).length :=
    Nat.mul_le_mul_right _ hKge
  have hmuladd : dhMultiSimK F descDecoder B p * ((netR.query (.inr (.inr a))).length + 1) =
      dhMultiSimK F descDecoder B p * (netR.query (.inr (.inr a))).length +
        dhMultiSimK F descDecoder B p := Nat.mul_succ _ _
  rw [hyeq]
  refine ⟨hrep.trans (by unfold dhMultiSimK at *; nlinarith), ?_⟩
  simp only [dhMultiSimWordCodec_enc, encDhMultiSimState]
  dsimp only [encAssocList, netR, sid, v₀] at htbl' hsidQ hmwQ' hv0 hmul hmuladd ⊢
  clear hΔ hrel hrep sess0 hmwQ
  unfold dhMultiSimK at *
  omega

private theorem dhMultiSim_step_linear_bound (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (q : DhMultiRealQ SID) (tbl : List (SID × DhSimState))
    (y : DhMultiRealR F × List (SID × DhSimState))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder)) p.replyBound
      (((dhMultiSim F SID p.secParam p.corrupted).handle q).run tbl))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply y.1).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          dhMultiSimK F descDecoder B p *
            (((dhMultiRealNetPort F descDecoder sidDecoder).query q).length + 1) ∧
      ((dhMultiSimWordCodec sidDecoder).enc y.2).length ≤
        ((dhMultiSimWordCodec sidDecoder).enc tbl).length +
          dhMultiSimK F descDecoder B p *
            (((dhMultiRealNetPort F descDecoder sidDecoder).query q).length + 1) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let netI := dhMultiIdealNetPort F descDecoder sidDecoder
  have hKle : dhMultiSimK F descDecoder B p ≤
      dhMultiSimK F descDecoder B p * ((netR.query q).length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rcases q with pQ | ⟨⟨⟩ | a⟩
  · obtain ⟨h1, h2⟩ := dhMultiSim_step_param_bound F descDecoder sidDecoder B p (.inl pQ) tbl y hy
    exact ⟨h1.trans (hKle.trans (Nat.le_add_left _ _)), h2 ▸ Nat.le_add_right _ _⟩
  · obtain ⟨h1, h2⟩ := dhMultiSim_step_param_bound F descDecoder sidDecoder B p (.inr ()) tbl y hy
    exact ⟨h1.trans (hKle.trans (Nat.le_add_left _ _)), h2 ▸ Nat.le_add_right _ _⟩
  · simp only [dhMultiSim, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      WordInterface.net] at hy
    obtain ⟨_, hraw, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain ⟨_, htw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hraw
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htw
    cases hdec : netI.replyDecoder.decode (List.take p.replyBound w) with
    | inl _ =>
      rw [hdec] at hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      have hrep : (netR.reply (.inr (.inr (.inl none)))).length ≤
          dhMultiSimK F descDecoder B p := by
        simp only [netR, WordPort.sum, encSum_inr, dhMultiRawNetPort_reply,
          duplexMultiPartyPort_reply, duplexPartyPort_reply, encSum_inl, encSilentOption_none,
          List.length_cons, List.length_nil]
        unfold dhMultiSimK
        omega
      exact ⟨hrep.trans (hKle.trans (Nat.le_add_left _ _)), Nat.le_add_right _ _⟩
    | inr st =>
      rw [hdec] at hy'
      exact dhMultiSim_step_linear_bound_duplex_ready F descDecoder sidDecoder B p a tbl w st hdec y
        hy'

private noncomputable def dhMultiSimGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) (p : PPTParam 2)
    (req : List Bool) : ℕ :=
  dhMultiSimK F descDecoder B p *
    (((dhMultiRealNetPort F descDecoder sidDecoder).query
      ((dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req)).length + 1)

private theorem polyBounded_dhMultiSimGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (B : DhSimBounds F descDecoder) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => dhMultiSimGrowth F descDecoder sidDecoder B pair.1 pair.2) := by
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let e := encProd (encPPTParam 2) encBits
  have hK := (computable_dhMultiSimK F descDecoder B).comp
    (ComputableInPolyTime.fst (encPPTParam 2) encBits)
  have hq : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => netR.query (netR.queryDecoder.decode x.2)) e encBits :=
    netR.queryDecoder.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  have hfull : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => dhMultiSimGrowth F descDecoder sidDecoder B x.1 x.2)
      e encUnary := by
    unfold dhMultiSimGrowth; fun_prop
  simpa only [encUnary_apply, List.length_replicate] using hfull.polyBounded_length

private noncomputable def dhMultiSimCertificate (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    PPTCertificate (dhMultiSim F SID)
      (WordInterface.net (dhMultiIdealNetPort F descDecoder sidDecoder))
      (WordInterface.net (dhMultiRealNetPort F descDecoder sidDecoder)) where
  codec _ _ := dhMultiSimWordCodec sidDecoder
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    ((dhMultiSimWordCodec sidDecoder).enc [])).isPPTOn.congr fun p => by
    rw [dhMultiSimWordCodec_enc]
    simp only [dhMultiSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    rfl
  handle := dhMultiSim_handle_isOraclePPTOn F descDecoder sidDecoder
  normalize := (dhMultiSimWordCodec_normalize sidDecoder).comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth := dhMultiSimGrowth F descDecoder sidDecoder (mkDhSimBounds F descDecoder)
  growth_poly := polyBounded_dhMultiSimGrowth F descDecoder sidDecoder
    (mkDhSimBounds F descDecoder)
  preserve p req s res hres := by
    obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    exact (dhMultiSim_step_linear_bound F descDecoder sidDecoder
      (mkDhSimBounds F descDecoder) p _ s y
      ((dhMultiSimWordCodec sidDecoder).decode_enc s ▸ hy0)).2

/-- `dhMultiSim F SID` is uniform strict PPT over `dhMultiIdealNetPort` and `dhMultiRealNetPort`
(#11047, #8377, #5293). -/
theorem isPPT_dhMultiSim (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    (dhMultiSim F SID).IsPPT
      (dhMultiIdealNetPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) :=
  ⟨dhMultiSimCertificate F descDecoder sidDecoder⟩

/-! ### Composed multi-session simulator strict-PPT certificate under steady admissibility -/

/-- Structural admissibility predicate (`SteadyAdversaryAdmissible`) for a multi-session
real-world Diffie–Hellman adversary `A` relative to `dhMultiRealNetPort` and `control`
(#11047, #8377, #5293). -/
abbrev DhMultiAdversaryAdmissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR) : Prop :=
  SteadyAdversaryAdmissible (dhMultiRealNetPort F descDecoder sidDecoder) control A

/-- The dummy adversary satisfies `DhMultiAdversaryAdmissible` unconditionally. -/
theorem dhMultiAdversaryAdmissible_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    DhMultiAdversaryAdmissible F descDecoder sidDecoder
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) :=
  steadyAdversaryAdmissible_dummy 2 (dhMultiRealNetPort F descDecoder sidDecoder)

/-- Every adversary `A` satisfying `DhMultiAdversaryAdmissible` yields a uniform strict-PPT
composed simulator `compSim (dhMultiSim F SID) A` over `dhMultiIdealNetPort` and `control`
(#11047, #8377, #5293). -/
theorem isPPT_compSim_dhMultiSim (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : DhMultiAdversaryAdmissible F descDecoder sidDecoder control A) :
    (compSim (dhMultiSim F SID) A).IsPPT
      (dhMultiIdealNetPort F descDecoder sidDecoder) control := by
  obtain ⟨a, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  let B := mkDhSimBounds F descDecoder
  let d := dhMultiSimCertificate F descDecoder sidDecoder
  refine a.isPPT_comp_of_steady d hsteady budget hbudget (fun p req s => hsends p req.2 s)
    (dhMultiSimK F descDecoder B) (computable_dhMultiSimK F descDecoder B) ?_
  intro p q s y hy
  exact dhMultiSim_step_linear_bound F descDecoder sidDecoder B p q s y hy

end SimBoundsAndComp

section ReductionCert

private def encDhTriple (F : DecodablePrimeOrderGroupFamily) : DhTriple F ↪ List Bool where
  toFun t := encProd encBits (encProd encBits encBits) (t.share0, t.share1, t.key)
  inj' a b h := by
    have h1 := (encProd encBits (encProd encBits encBits)).injective h
    have h2 := Prod.mk.inj h1
    have h3 := Prod.mk.inj h2.2
    cases a; cases b; simp_all

private theorem encDhTriple_apply (F : DecodablePrimeOrderGroupFamily) (t : DhTriple F) :
    encDhTriple F t = encProd encBits (encProd encBits encBits) (t.share0, t.share1, t.key) :=
  rfl

private theorem encDhTriple_share0_polyTime (F : DecodablePrimeOrderGroupFamily)
    {Γ : Type} {encIn : Γ ↪ List Bool} {f : Γ → DhTriple F}
    (hf : ComputableInPolyTime f encIn (encDhTriple F)) :
    ComputableInPolyTime (fun x => (f x).share0) encIn encBits :=
  (ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp
    ((ComputableInPolyTime.of_eq (f := fun t : DhTriple F => (t.share0, t.share1, t.key))
      (encIn := encDhTriple F) (encOut := encProd encBits (encProd encBits encBits))
      fun _ => rfl).comp hf)

private theorem encDhTriple_share1_polyTime (F : DecodablePrimeOrderGroupFamily)
    {Γ : Type} {encIn : Γ ↪ List Bool} {f : Γ → DhTriple F}
    (hf : ComputableInPolyTime f encIn (encDhTriple F)) :
    ComputableInPolyTime (fun x => (f x).share1) encIn encBits :=
  (ComputableInPolyTime.fst encBits encBits).comp
    ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
      ((ComputableInPolyTime.of_eq (f := fun t : DhTriple F => (t.share0, t.share1, t.key))
        (encIn := encDhTriple F) (encOut := encProd encBits (encProd encBits encBits))
        fun _ => rfl).comp hf))

private theorem encDhTriple_key_polyTime (F : DecodablePrimeOrderGroupFamily)
    {Γ : Type} {encIn : Γ ↪ List Bool} {f : Γ → DhTriple F}
    (hf : ComputableInPolyTime f encIn (encDhTriple F)) :
    ComputableInPolyTime (fun x => (f x).key) encIn encBits :=
  (ComputableInPolyTime.snd encBits encBits).comp
    ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
      ((ComputableInPolyTime.of_eq (f := fun t : DhTriple F => (t.share0, t.share1, t.key))
        (encIn := encDhTriple F) (encOut := encProd encBits (encProd encBits encBits))
        fun _ => rfl).comp hf))

private theorem encDhTriple_mk_polyTime (F : DecodablePrimeOrderGroupFamily)
    {Γ : Type} {encIn : Γ ↪ List Bool} {a b c : Γ → List Bool}
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits)
    (hc : ComputableInPolyTime c encIn encBits) :
    ComputableInPolyTime (fun x => ({ share0 := a x, share1 := b x, key := c x } : DhTriple F))
      encIn (encDhTriple F) :=
  (ComputableInPolyTime.of_eq
    (f := fun p : List Bool × (List Bool × List Bool) =>
      ({ share0 := p.1, share1 := p.2.1, key := p.2.2 } : DhTriple F))
    (encIn := encProd encBits (encProd encBits encBits)) (encOut := encDhTriple F)
    fun _ => rfl).comp (ha.prod (hb.prod hc))

private def dhTripleDecoder (F : DecodablePrimeOrderGroupFamily) : Decoder (encDhTriple F) :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun p => { share0 := p.1, share1 := p.2.1, key := p.2.2 })
    (fun t => (t.share0, t.share1, t.key)) (fun _ => rfl) (fun _ => rfl)

private enc_structure encDhMultiTriples (F : DecodablePrimeOrderGroupFamily) :
    DhMultiTriples F where
  desc : F.encDesc, triples : (encList (encDhTriple F)) using ((encList (encDhTriple F)).injective)

private def dhMultiTriplesDecoder (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : Decoder (encDhMultiTriples F) :=
  (Decoder.pair descDecoder (Decoder.list (dhTripleDecoder F))).map
    (fun p => { desc := p.1, triples := p.2 })
    (fun tr => (tr.desc, tr.triples)) (fun _ => rfl) (fun _ => rfl)

/-- Certified single-query `WordPort` supplying `DhMultiTriples F` to `dhMultiChallenge`. -/
def dhMultiTriplesPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort Unit (DhMultiTriples F) :=
  WordPort.ofDecoder Decoder.unit (dhMultiTriplesDecoder F descDecoder)

private instance : Finite DhSessFlags :=
  Finite.of_injective (fun f => (f.started0, f.started1, f.released0, f.released1))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl)

private enc_structure encDhSessFlags : DhSessFlags where
  started0 : encBool, started1 : encBool, released0 : encBool, released1 : encBool

private def dhSessFlagsDecoder : Decoder encDhSessFlags :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.bool Decoder.bool))).map
    (fun p => { started0 := p.1, started1 := p.2.1, released0 := p.2.2.1, released1 := p.2.2.2 })
    (fun f => (f.started0, f.started1, f.released0, f.released1)) (fun _ => rfl) (fun _ => rfl)

private abbrev encDhMultiChState {SID : Type} (encSID : SID ↪ List Bool) :=
  encProd (encList encSID) (encList (encProd encSID encDhSessFlags))

private def dhMultiChStateDecoder {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) : Decoder (encDhMultiChState encSID) :=
  Decoder.pair (Decoder.list sidDecoder) (Decoder.list (Decoder.pair sidDecoder dhSessFlagsDecoder))

private theorem list_idxOf?_eq_zipIdx {α : Type} [DecidableEq α] (l : List α) (a : α) :
    l.idxOf? a = (l.zipIdx.find? fun p => decide (p.1 = a)).map Prod.snd := by
  suffices ∀ n, (l.zipIdx n).find? (fun p => decide (p.1 = a)) =
      (l.idxOf? a).map fun k => (a, n + k) by
    simpa only [Option.map_map] using by rw [this 0]; cases l.idxOf? a <;> simp
  intro n
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      have hs : (x :: xs).idxOf? x = some 0 := List.idxOf?_eq_some_iff.mpr (by simp)
      simp [hs]
    · have hne : decide (x = a) = false := decide_eq_false hxa
      have hidx : (x :: xs).idxOf? a = (xs.idxOf? a).map (· + 1) := by
        cases h : xs.idxOf? a with
        | none =>
          refine List.idxOf?_eq_none_iff.mpr ?_
          simpa [Ne.symm hxa] using List.idxOf?_eq_none_iff.mp h
        | some k =>
          obtain ⟨hk, hget, hpre⟩ := List.idxOf?_eq_some_iff.mp h
          refine List.idxOf?_eq_some_iff.mpr ⟨by simp only [List.length_cons]; omega,
            by simpa using hget, fun j hj => ?_⟩
          cases j with
          | zero => simpa using hxa
          | succ j' => exact hpre j' (Nat.lt_of_succ_lt_succ hj)
      simp only [List.zipIdx_cons, List.find?_cons, hne, hidx, ih (n + 1)]
      cases xs.idxOf? a <;> simp ; omega

private theorem computable_SSP.allocSlotVal {SID Γ : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} {encIn : Γ ↪ List Bool}
    {m : Γ → ℕ} {seen : Γ → List SID} {sid : Γ → SID}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hseen : ComputableInPolyTime seen encIn (encList encSID))
    (hsid : ComputableInPolyTime sid encIn encSID) :
    ComputableInPolyTime (fun x =>
      let r := SSP.allocSlot (m x) (seen x) (sid x)
      (r.1.val, r.2)) encIn (encProd encUnary (encList encSID)) := by
  have hidx : ComputableInPolyTime (fun x => (seen x).idxOf? (sid x)) encIn
      (encSilentOption encUnary) := by
    simp_rw [list_idxOf?_eq_zipIdx]
    have hfind : ComputableInPolyTime
        (fun x => ((seen x).zipIdx.find? fun p => decide (p.1 = sid x))) encIn
        (encSilentOption (encProd encSID encUnary)) :=
      ComputableInPolyTime.findWithInput ((ComputableInPolyTime.zipIdx encSID).comp hseen)
        (by fun_prop)
    have hsnd : ComputableInPolyTime (fun p : Γ × (SID × ℕ) => p.2.2)
        (encProd encIn (encProd encSID encUnary)) encUnary :=
      (ComputableInPolyTime.snd encSID encUnary).comp (ComputableInPolyTime.snd encIn _)
    exact (ComputableInPolyTime.optionMapWithInput hfind hsnd).of_enc_eq fun _ => rfl
  have hnone : ComputableInPolyTime (fun x =>
      if (seen x).length < m x then ((seen x).length, seen x ++ [sid x]) else (m x, seen x))
      encIn (encProd encUnary (encList encSID)) := by
    have hlen := ComputableInPolyTime.length_list' hseen
    have hlt := ComputableInPolyTime.unary_lt' hlen hm
    have hcons : ComputableInPolyTime (fun x => [sid x]) encIn (encList encSID) :=
      (ComputableInPolyTime.cons encSID).comp (hsid.prod (.const []))
    have happ : ComputableInPolyTime (fun x => seen x ++ [sid x]) encIn (encList encSID) :=
      (ComputableInPolyTime.listAppend encSID).comp (hseen.prod hcons)
    exact (ComputableInPolyTime.ite' hlt (hlen.prod happ) (hm.prod hseen)).of_enc_eq fun _ => by
      simp only [decide_eq_true_eq]
  let fsome : Γ → ℕ → ℕ × List SID := fun x n =>
    if n < m x + 1 then (n, seen x) else (m x, seen x)
  have hsome : ComputableInPolyTime (fun p : Γ × ℕ => fsome p.1 p.2)
      (encProd encIn encUnary) (encProd encUnary (encList encSID)) := by
    have hp1 : ComputableInPolyTime (fun p : Γ × ℕ => p.1) (encProd encIn encUnary) encIn :=
      ComputableInPolyTime.fst encIn encUnary
    have hp2 : ComputableInPolyTime (fun p : Γ × ℕ => p.2) (encProd encIn encUnary) encUnary :=
      ComputableInPolyTime.snd encIn encUnary
    have h1 : ComputableInPolyTime (fun _ : Γ × ℕ => (1 : ℕ)) (encProd encIn encUnary) encUnary :=
      ComputableInPolyTime.const 1
    have hlt := ComputableInPolyTime.unary_lt' hp2 ((hm.comp hp1).unary_add' h1)
    exact (ComputableInPolyTime.ite' hlt (hp2.prod (hseen.comp hp1))
      ((hm.comp hp1).prod (hseen.comp hp1))).of_enc_eq fun _ => by
      simp only [fsome, Function.comp_apply, decide_eq_true_eq]
  refine (ComputableInPolyTime.optionElimWithInput hidx hnone hsome).of_enc_eq fun x => ?_
  dsimp only [SSP.allocSlot, Option.elim, fsome]
  cases (seen x).idxOf? (sid x) <;> dsimp only <;> split_ifs <;> rfl

private theorem computable_dhDefaultTriple (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (dhDefaultTriple F) F.encDesc (encDhTriple F) :=
  let hg := F.computableInPolyTime_encode_generator .id'
  encDhTriple_mk_polyTime F hg hg hg

private theorem computable_dhChallengeGetTriple (F : DecodablePrimeOrderGroupFamily)
    (_descDecoder : Decoder F.encDesc) {Γ : Type} {encIn : Γ ↪ List Bool}
    {tr : Γ → DhMultiTriples F} {idx : Γ → ℕ}
    (htr : ComputableInPolyTime tr encIn (encDhMultiTriples F))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => (tr x).triples.getD (idx x) (dhDefaultTriple F (tr x).desc))
      encIn (encDhTriple F) := by
  have hlist : ComputableInPolyTime (fun x => (tr x).triples) encIn (encList (encDhTriple F)) :=
    ((Decoder.list (dhTripleDecoder F)).computableInPolyTime.comp
      (encDhMultiTriples_triples_polyTime F htr)).of_enc_eq fun x => by
      simp only [Function.comp_apply, Decoder.decode_enc]
  have hopt : ComputableInPolyTime (fun x => (tr x).triples[idx x]?) encIn
      (encSilentOption (encDhTriple F)) :=
    ComputableInPolyTime.getElem? (encA := encDhTriple F) hlist hidx
  exact (hopt.optionGetDWithInput
    ((computable_dhDefaultTriple F).comp (encDhMultiTriples_desc_polyTime F htr))).of_enc_eq
    fun x => congrArg (encDhTriple F) List.getD_eq_getElem?_getD.symm

private theorem dhMultiChallenge_partyQuery_polyTime
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
    ComputableInPolyTime (fun x : X => party.queryDecoder.decode x.2.1.2) eX
      (encProd (encFinEnum (Fin 2))
        (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hreq : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits :=
    (ComputableInPolyTime.snd (encFinite iE.Channel) encBits).comp
      ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _))
  rw [show encProd (encFinEnum (Fin 2))
      (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query) =
      party.query from by
    simp only [party, WordPort.party, keGroupMultiInputPort_query]]
  exact party.queryDecoder.computableInPolyTime.comp hreq

private theorem dhMultiChallenge_partySsid_polyTime
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
    ComputableInPolyTime (fun x : X => (party.queryDecoder.decode x.2.1.2).2.ssid) eX encSID := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hq := dhMultiChallenge_partyQuery_polyTime F descDecoder sidDecoder
  have hsub : ComputableInPolyTime (fun x : X => (party.queryDecoder.decode x.2.1.2).2) eX
      (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query) :=
    (ComputableInPolyTime.snd (encFinEnum (Fin 2)) _).comp hq
  exact encSubSessionInput_ssid_polyTime SID KeGroupInput encSID
    (keGroupInputPort F descDecoder).query hsub

private theorem dhMultiChallenge_partyReply_keyBranch_fl_polyTime
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let eXT := encProd eX triplesP.reply
    let XT := (PPTParam 2 × (iE.Channel × List Bool) × List Bool) × DhMultiTriples F
    ComputableInPolyTime (fun p : XT => ((assocGet (wc.decode p.1.2.2).2
      (party.queryDecoder.decode p.1.2.1.2).2.ssid).getD {}).setStarted
      (party.queryDecoder.decode p.1.2.1.2).1) eXT encDhSessFlags := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let triplesP := dhMultiTriplesPort F descDecoder
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let eXT := encProd eX triplesP.reply
  let XT := X × DhMultiTriples F
  have hx : ComputableInPolyTime (fun p : XT => p.1) eXT eX := ComputableInPolyTime.fst eX _
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hst := (dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw
  have hq := dhMultiChallenge_partyQuery_polyTime F descDecoder sidDecoder
  have hpartyI : ComputableInPolyTime (fun x : X => (party.queryDecoder.decode x.2.1.2).1) eX
      (encFinEnum (Fin 2)) := (ComputableInPolyTime.fst (encFinEnum (Fin 2)) _).comp hq
  have hsid := dhMultiChallenge_partySsid_polyTime F descDecoder sidDecoder
  have hflags := (ComputableInPolyTime.snd (encList encSID) _).comp (hst.comp hx)
  exact (ComputableInPolyTime.of_finite (encIn := encProd encDhSessFlags (encFinEnum (Fin 2)))
      (encOut := encDhSessFlags) fun q => q.1.setStarted q.2).comp
    (((ComputableInPolyTime.optionGetD encDhSessFlags).comp
      ((computable_assocGet hflags (hsid.comp hx)).prod (.const ({} : DhSessFlags)))).prod
      (hpartyI.comp hx))

private theorem dhMultiChallenge_partyReply_keyBranch_rep_polyTime
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let eXT := encProd eX triplesP.reply
    let XT := (PPTParam 2 × (iE.Channel × List Bool) × List Bool) × DhMultiTriples F
    ∀ {t : XT → DhTriple F},
      ComputableInPolyTime t eXT (encDhTriple F) →
      ComputableInPolyTime (fun p : XT => ((assocGet (wc.decode p.1.2.2).2
        (party.queryDecoder.decode p.1.2.1.2).2.ssid).getD {}).setStarted
        (party.queryDecoder.decode p.1.2.1.2).1) eXT encDhSessFlags →
      ComputableInPolyTime (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
        (party.queryDecoder.decode x.2.1.2).1) eX (encFinEnum (Fin 2)) →
      ComputableInPolyTime (fun p : XT => p.1) eXT eX →
      ComputableInPolyTime (fun p : XT =>
        let fl₁ := ((assocGet (wc.decode p.1.2.2).2
          (party.queryDecoder.decode p.1.2.1.2).2.ssid).getD {}).setStarted
          (party.queryDecoder.decode p.1.2.1.2).1
        if fl₁.released (1 - (party.queryDecoder.decode p.1.2.1.2).1) then
          party.reply (some (.inr (t p).key)) else party.reply none) eXT encBits := by
  intro party netR iE triplesP wc eX eXT XT t ht hfl hpartyI hx
  have hrel : ComputableInPolyTime (fun p : XT => ((assocGet (wc.decode p.1.2.2).2
      (party.queryDecoder.decode p.1.2.1.2).2.ssid).getD {}).setStarted
      (party.queryDecoder.decode p.1.2.1.2).1 |>.released
        (1 - (party.queryDecoder.decode p.1.2.1.2).1)) eXT encBool :=
    (ComputableInPolyTime.of_finite (encIn := encProd encDhSessFlags (encFinEnum (Fin 2)))
      (encOut := encBool) fun q => q.1.released (1 - q.2)).comp (hfl.prod (hpartyI.comp hx))
  have hnoneRep : ComputableInPolyTime (fun _ : XT => party.reply none) eXT encBits :=
    ComputableInPolyTime.const (party.reply none)
  have hsomeRep : ComputableInPolyTime (fun p : XT =>
      party.reply (some (.inr (t p).key))) eXT encBits :=
    (((ComputableInPolyTime.optionSome (encSum F.encDesc encBits)).comp
      ((ComputableInPolyTime.sumInr F.encDesc encBits).comp
        (encDhTriple_key_polyTime F ht))).encoding_comp).of_enc_eq fun p => by
      simp [party, keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  exact (ComputableInPolyTime.ite' hrel hsomeRep hnoneRep).of_enc_eq fun _ => rfl

private theorem dhMultiChallenge_partyReply_keyBranch_polyTime (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let eXT := encProd eX triplesP.reply
    let XT := (PPTParam 2 × (iE.Channel × List Bool) × List Bool) × DhMultiTriples F
    ComputableInPolyTime (fun p : XT =>
      let (j, seen') := SSP.allocSlot (Q p.1.1.secParam) (wc.decode p.1.2.2).1
        (party.queryDecoder.decode p.1.2.1.2).2.ssid
      let fl₁ := ((assocGet (wc.decode p.1.2.2).2
          (party.queryDecoder.decode p.1.2.1.2).2.ssid).getD {}).setStarted
        (party.queryDecoder.decode p.1.2.1.2).1
      let t := p.2.triples.getD j.val (dhDefaultTriple F p.2.desc)
      (party.reply (if fl₁.released (1 - (party.queryDecoder.decode p.1.2.1.2).1) then
        some (.inr t.key) else none),
        wc.enc (seen', assocSet (wc.decode p.1.2.2).2
          (party.queryDecoder.decode p.1.2.1.2).2.ssid fl₁)))
      eXT (encProd encBits encBits) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let triplesP := dhMultiTriplesPort F descDecoder
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let eXT := encProd eX triplesP.reply
  let XT := X × DhMultiTriples F
  have hx : ComputableInPolyTime (fun p : XT => p.1) eXT eX := ComputableInPolyTime.fst eX _
  have htr : ComputableInPolyTime (fun p : XT => p.2) eXT (encDhMultiTriples F) :=
    (ComputableInPolyTime.snd eX _).of_enc_eq fun _ => rfl
  have hκ : ComputableInPolyTime (fun x : X => x.1.secParam) eX encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
      (encPPTParam 2) encUnary).comp (ComputableInPolyTime.fst (encPPTParam 2) _)
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hst := (dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw
  have hq := dhMultiChallenge_partyQuery_polyTime F descDecoder sidDecoder
  have hpartyI : ComputableInPolyTime (fun x : X => (party.queryDecoder.decode x.2.1.2).1) eX
      (encFinEnum (Fin 2)) := (ComputableInPolyTime.fst (encFinEnum (Fin 2)) _).comp hq
  have hsid := dhMultiChallenge_partySsid_polyTime F descDecoder sidDecoder
  have halloc := computable_SSP.allocSlotVal (hQ.comp (hκ.comp hx))
    ((ComputableInPolyTime.fst (encList encSID) _).comp (hst.comp hx)) (hsid.comp hx)
  have hflags := (ComputableInPolyTime.snd (encList encSID) _).comp (hst.comp hx)
  have ht := computable_dhChallengeGetTriple F descDecoder htr
    ((ComputableInPolyTime.fst encUnary (encList encSID)).comp halloc)
  have hfl := dhMultiChallenge_partyReply_keyBranch_fl_polyTime F descDecoder sidDecoder
  have hkeyRep := dhMultiChallenge_partyReply_keyBranch_rep_polyTime F descDecoder sidDecoder
    ht hfl hpartyI hx
  have hkeySt := (((ComputableInPolyTime.snd encUnary (encList encSID)).comp halloc).prod
    (computable_assocSet hflags (hsid.comp hx) hfl)).encoding_comp
  exact (hkeyRep.prod hkeySt).of_enc_eq fun p => by
    dsimp only [wc, WordCodec.ofDecoder, party]
    split_ifs <;> simp [keGroupMultiPartyPort_reply, keGroupPartyPort_reply, encOption_some,
      encOption_none, encSum_inr, List.getD_eq_getElem?_getD, encBits_apply, encAssocList]

private theorem dhMultiChallenge_partyReply_polyTime (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    ComputableInPolyTime (fun p : (PPTParam 2 × (iE.Channel × List Bool) × List Bool) ×
        DhMultiTriples F =>
      match (party.queryDecoder.decode p.1.2.1.2).2.input with
      | .params => (party.reply (some (.inl p.2.desc)), wc.enc (wc.decode p.1.2.2))
      | .key =>
        let (j, seen') := SSP.allocSlot (Q p.1.1.secParam) (wc.decode p.1.2.2).1
          (party.queryDecoder.decode p.1.2.1.2).2.ssid
        let fl₁ := ((assocGet (wc.decode p.1.2.2).2
            (party.queryDecoder.decode p.1.2.1.2).2.ssid).getD {}).setStarted
          (party.queryDecoder.decode p.1.2.1.2).1
        let t := p.2.triples.getD j.val (dhDefaultTriple F p.2.desc)
        (party.reply (if fl₁.released (1 - (party.queryDecoder.decode p.1.2.1.2).1) then
          some (.inr t.key) else none),
          wc.enc (seen', assocSet (wc.decode p.1.2.2).2
            (party.queryDecoder.decode p.1.2.1.2).2.ssid fl₁)))
      (encProd eX triplesP.reply) (encProd encBits encBits) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let triplesP := dhMultiTriplesPort F descDecoder
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let eXT := encProd eX triplesP.reply
  let XT := X × DhMultiTriples F
  have hx : ComputableInPolyTime (fun p : XT => p.1) eXT eX := ComputableInPolyTime.fst eX _
  have htr : ComputableInPolyTime (fun p : XT => p.2) eXT (encDhMultiTriples F) :=
    (ComputableInPolyTime.snd eX _).of_enc_eq fun _ => rfl
  have hreq : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits :=
    (ComputableInPolyTime.snd (encFinite iE.Channel) encBits).comp
      ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _))
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hq : ComputableInPolyTime (fun x : X => party.queryDecoder.decode x.2.1.2) eX
      (encProd (encFinEnum (Fin 2))
        (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query)) := by
    rw [show encProd (encFinEnum (Fin 2))
        (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query) =
        party.query from by
      simp only [party, WordPort.party, keGroupMultiInputPort_query]]
    exact party.queryDecoder.computableInPolyTime.comp hreq
  have hsub : ComputableInPolyTime (fun x : X => (party.queryDecoder.decode x.2.1.2).2) eX
      (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query) :=
    (ComputableInPolyTime.snd (encFinEnum (Fin 2)) _).comp hq
  have hparRep : ComputableInPolyTime (fun p : XT => party.reply (some (.inl p.2.desc)))
      eXT encBits :=
    (((ComputableInPolyTime.optionSome (encSum F.encDesc encBits)).comp
      ((ComputableInPolyTime.sumInl F.encDesc encBits).comp
        (encDhMultiTriples_desc_polyTime F htr))).encoding_comp).of_enc_eq fun p => by
      simp [party, keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  have hparSt := ((dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp
    (hsw.comp hx)).encoding_comp
  let : Finite KeGroupInput :=
    Finite.of_injective (fun i : KeGroupInput => match i with | .params => false | .key => true)
      (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)
  have hisP := (ComputableInPolyTime.of_finite (encIn := (keGroupInputPort F descDecoder).query)
    (encOut := encBool) fun i : KeGroupInput => decide (i = .params)).comp
    ((encSubSessionInput_input_polyTime SID KeGroupInput encSID _ hsub).comp hx)
  exact (ComputableInPolyTime.ite' hisP (hparRep.prod hparSt)
    (dhMultiChallenge_partyReply_keyBranch_polyTime F descDecoder sidDecoder hQ)).of_enc_eq
    fun p => by
      dsimp only [wc, WordCodec.ofDecoder, party]
      cases h : ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode
          p.1.2.1.2).2.input
      · simp only [h, Function.comp_apply, decide_true, ↓reduceIte, keGroupMultiPartyPort_reply,
          keGroupPartyPort_reply]
      · simp only [h, Function.comp_apply, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]

private theorem dhMultiChallenge_onParty_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x =>
        (fun r => (party.reply r.1, wc.enc r.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net triplesP) x.1.replyBound
            (((dhMultiChallenge F SID Q x.1.secParam x.1.corrupted).handle
              (.inl (party.queryDecoder.decode x.2.1.2))).run (wc.decode x.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let triplesP := dhMultiTriplesPort F descDecoder
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hrb : ComputableInPolyTime (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
      x.1.replyBound) eX encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary).comp (ComputableInPolyTime.fst (encPPTParam 2) _)
  have hget := triplesP.isOraclePPTOn_netCall (q := fun _ => ()) (.const _) hrb
  refine (IsOraclePPTOn.map_with hget
    (f := fun (x : PPTParam 2 × (iE.Channel × List Bool) × List Bool) (tr : DhMultiTriples F) =>
      match (party.queryDecoder.decode x.2.1.2).2.input with
      | .params => (party.reply (some (.inl tr.desc)), wc.enc (wc.decode x.2.2))
      | .key =>
        let (j, seen') := SSP.allocSlot (Q x.1.secParam) (wc.decode x.2.2).1
          (party.queryDecoder.decode x.2.1.2).2.ssid
        let fl₁ := ((assocGet (wc.decode x.2.2).2
          (party.queryDecoder.decode x.2.1.2).2.ssid).getD {}).setStarted
          (party.queryDecoder.decode x.2.1.2).1
        let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
        (party.reply (if fl₁.released (1 - (party.queryDecoder.decode x.2.1.2).1) then
          some (.inr t.key) else none),
          wc.enc (seen', assocSet (wc.decode x.2.2).2
            (party.queryDecoder.decode x.2.1.2).2.ssid fl₁)))
    (dhMultiChallenge_partyReply_polyTime F descDecoder sidDecoder hQ)).of_eq fun x => ?_
  dsimp only [party, triplesP, wc, WordCodec.ofDecoder, dhMultiChallenge, StateT.run, queryNet,
    ProbOracleComp.lowerWith]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, WordInterface.net]
  cases h : (keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode x.2.1.2 |>.2.input
  · simp only [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]; rfl
  · simp only [ProbOracleComp.simulate_pure, List.getD_eq_getElem?_getD]; rfl

private theorem dhMultiChallenge_leakYes_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    (i : Fin 2) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let eD := encProd eX (duplexMultiBackdoorPort sidDecoder).query
    IsOraclePPTOn eD (encProd encBits encBits) fun d =>
      (fun tr : DhMultiTriples F =>
        let (j, seen') := SSP.allocSlot (Q d.1.1.secParam) (wc.decode d.1.2.2).1 d.2.ssid
        let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
        (netR.reply (.inr (.inr (.inr (some (t.share i))))),
          wc.enc (seen', (wc.decode d.1.2.2).2))) <$>
        ProbOracleComp.lowerWith (WordInterface.net triplesP) d.1.1.replyBound (queryNet ()) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let triplesP := dhMultiTriplesPort F descDecoder
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let D := X × SubSessionBackdoor SID DuplexBackdoor
  let eD := encProd eX (duplexMultiBackdoorPort sidDecoder).query
  have hdx : ComputableInPolyTime (fun d : D => d.1) eD eX := ComputableInPolyTime.fst eX _
  have hκ : ComputableInPolyTime (fun x : X => x.1.secParam) eX encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
      (encPPTParam 2) encUnary).comp (ComputableInPolyTime.fst (encPPTParam 2) _)
  have hrb : ComputableInPolyTime (fun x : X => x.1.replyBound) eX encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary).comp (ComputableInPolyTime.fst (encPPTParam 2) _)
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hst := (dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw
  have hsub : ComputableInPolyTime (fun d : D => d.2) eD
      (encSubSessionBackdoor SID DuplexBackdoor encSID duplexBackdoorPort.query) :=
    (ComputableInPolyTime.snd eX _).of_enc_eq fun _ => by simp [duplexMultiBackdoorPort_query]
  have hsid := encSubSessionBackdoor_ssid_polyTime SID DuplexBackdoor encSID _ hsub
  refine ((triplesP.isOraclePPTOn_netCall (q := fun _ : X => ()) (.const _) hrb).preprocess
    hdx).map_with ?_
  let eDT := encProd eD triplesP.reply
  have hdd : ComputableInPolyTime (fun p : D × DhMultiTriples F => p.1) eDT eD :=
    ComputableInPolyTime.fst eD _
  have halloc := computable_SSP.allocSlotVal (hQ.comp (hκ.comp (hdx.comp hdd)))
    ((ComputableInPolyTime.fst (encList encSID) _).comp (hst.comp (hdx.comp hdd))) (hsid.comp hdd)
  have ht := computable_dhChallengeGetTriple F descDecoder
    ((ComputableInPolyTime.snd eD _).of_enc_eq fun _ => rfl)
    ((ComputableInPolyTime.fst encUnary (encList encSID)).comp halloc)
  have hbit : ComputableInPolyTime (fun t : DhTriple F => t.share i) (encDhTriple F) encBits := by
    fin_cases i
    · exact encDhTriple_share0_polyTime F .id'
    · exact encDhTriple_share1_polyTime F .id'
  have hs : ComputableInPolyTime
      (fun p : D × DhMultiTriples F => some ((p.2.triples.getD
        (SSP.allocSlot (Q p.1.1.1.secParam) ((dhMultiChStateDecoder sidDecoder).decode p.1.1.2.2).1
          p.1.2.ssid).1.val (dhDefaultTriple F p.2.desc)).share i))
      eDT (duplexMultiBackdoorPort sidDecoder).reply :=
    ((ComputableInPolyTime.optionSome encBits).comp (hbit.comp ht)).of_enc_eq fun _ => by
      simp [duplexMultiBackdoorPort_reply, duplexBackdoorPort_reply]
  have hsh := ((ComputableInPolyTime.sumInr party.reply _).comp
    ((ComputableInPolyTime.sumInr (encSilentOption F.encDesc)
        (duplexMultiNetPort sidDecoder).reply).comp
      ((ComputableInPolyTime.sumInr (duplexMultiPartyPort sidDecoder).reply
          (duplexMultiBackdoorPort sidDecoder).reply).comp hs))).encoding_comp
  have hstOut := (((ComputableInPolyTime.snd encUnary (encList encSID)).comp halloc).prod
    ((ComputableInPolyTime.snd (encList encSID) _).comp (hst.comp (hdx.comp hdd)))).encoding_comp
  exact (hsh.prod hstOut).of_enc_eq fun _ => by
    apply congrArg (encProd encBits encBits)
    refine Prod.ext ?_ rfl
    simp only [dhMultiRealNetPort, WordPort.sum, encSum_inr, dhMultiRawNetPort_reply,
      Function.comp_apply]

private theorem dhMultiChallenge_onLeak_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    (i : Fin 2) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let eD := encProd eX (duplexMultiBackdoorPort sidDecoder).query
    IsOraclePPTOn eD (encProd encBits encBits) fun d =>
      (fun r => (netR.reply r.1, wc.enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net triplesP) d.1.1.replyBound
          (((dhMultiChallenge F SID Q d.1.1.secParam d.1.1.corrupted).handle
            (.inr (.inr (.inr (.inr ⟨d.2.ssid, .leak i⟩))))).run (wc.decode d.1.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let D := X × SubSessionBackdoor SID DuplexBackdoor
  let eD := encProd eX (duplexMultiBackdoorPort sidDecoder).query
  have hdx : ComputableInPolyTime (fun d : D => d.1) eD eX := ComputableInPolyTime.fst eX _
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hnorm := ((dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw).encoding_comp
  have hst := (dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw
  have hsub : ComputableInPolyTime (fun d : D => d.2) eD
      (encSubSessionBackdoor SID DuplexBackdoor encSID duplexBackdoorPort.query) :=
    (ComputableInPolyTime.snd eX _).of_enc_eq fun _ => by simp [duplexMultiBackdoorPort_query]
  have hsid := encSubSessionBackdoor_ssid_polyTime SID DuplexBackdoor encSID _ hsub
  have hfl0 := (ComputableInPolyTime.optionGetD encDhSessFlags).comp
    ((computable_assocGet ((ComputableInPolyTime.snd (encList encSID) _).comp (hst.comp hdx))
      hsid).prod (.const ({} : DhSessFlags)))
  have hcond := (ComputableInPolyTime.of_finite (encIn := encDhSessFlags) (encOut := encBool)
    fun fl => fl.started i).comp hfl0
  refine (IsOraclePPTOn.cond hcond
    (dhMultiChallenge_leakYes_isOraclePPTOn F descDecoder sidDecoder hQ i)
    (((ComputableInPolyTime.const (encIn := eD)
      (netR.reply (.inr (.inr (.inr none))))).prod (hnorm.comp hdx)).isOraclePPTOn)).of_eq
    fun d => ?_
  dsimp only [dhMultiChallenge, StateT.run, Function.comp_apply, wc, WordCodec.ofDecoder]
  split_ifs
  · simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      WordInterface.net, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
      List.getD_eq_getElem?_getD]
    rfl
  · simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, map_pure]
    rfl

private theorem dhMultiChallenge_onRelease_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (i : Fin 2) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    let eD := encProd eX (duplexMultiBackdoorPort sidDecoder).query
    IsOraclePPTOn eD (encProd encBits encBits) fun d =>
      (fun r => (netR.reply r.1, wc.enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net triplesP) d.1.1.replyBound
          (((dhMultiChallenge F SID Q d.1.1.secParam d.1.1.corrupted).handle
            (.inr (.inr (.inr (.inr ⟨d.2.ssid, .release i⟩))))).run (wc.decode d.1.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let D := X × SubSessionBackdoor SID DuplexBackdoor
  let eD := encProd eX (duplexMultiBackdoorPort sidDecoder).query
  have hdx : ComputableInPolyTime (fun d : D => d.1) eD eX := ComputableInPolyTime.fst eX _
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hst := (dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw
  have hsub : ComputableInPolyTime (fun d : D => d.2) eD
      (encSubSessionBackdoor SID DuplexBackdoor encSID duplexBackdoorPort.query) :=
    (ComputableInPolyTime.snd eX _).of_enc_eq fun _ => by simp [duplexMultiBackdoorPort_query]
  have hsid := encSubSessionBackdoor_ssid_polyTime SID DuplexBackdoor encSID _ hsub
  have hfl0 := (ComputableInPolyTime.optionGetD encDhSessFlags).comp
    ((computable_assocGet ((ComputableInPolyTime.snd (encList encSID) _).comp (hst.comp hdx))
      hsid).prod (.const ({} : DhSessFlags)))
  have hcond := (ComputableInPolyTime.of_finite (encIn := encDhSessFlags) (encOut := encBool)
    fun fl => fl.started i).comp hfl0
  have hset := computable_assocSet
    ((ComputableInPolyTime.snd (encList encSID) _).comp (hst.comp hdx)) hsid
    ((ComputableInPolyTime.of_finite (encIn := encDhSessFlags) (encOut := encDhSessFlags)
      fun fl => fl.setReleased i).comp hfl0)
  have hflOut := (((ComputableInPolyTime.fst (encList encSID) _).comp (hst.comp hdx)).prod
    (ComputableInPolyTime.ite' hcond hset ((ComputableInPolyTime.snd (encList encSID) _).comp
      (hst.comp hdx)))).encoding_comp
  exact ((ComputableInPolyTime.const (encIn := eD)
    (netR.reply (.inr (.inr (.inr none))))).prod hflOut).isOraclePPTOn.of_eq fun _ => by
    simp [netR, dhMultiChallenge, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure]

private theorem dhMultiChallenge_onNetParams_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    IsOraclePPTOn eX (encProd encBits encBits) fun x =>
      (fun r => (netR.reply r.1, wc.enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net triplesP) x.1.replyBound
          (((dhMultiChallenge F SID Q x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inl ())))).run (wc.decode x.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let triplesP := dhMultiTriplesPort F descDecoder
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hrb : ComputableInPolyTime (fun x : X => x.1.replyBound) eX encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary).comp (ComputableInPolyTime.fst (encPPTParam 2) _)
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hnorm := ((dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw).encoding_comp
  have htr : ComputableInPolyTime (fun p : X × DhMultiTriples F => p.2) (encProd eX triplesP.reply)
      (encDhMultiTriples F) := (ComputableInPolyTime.snd eX _).of_enc_eq fun _ => rfl
  have hrep := ((ComputableInPolyTime.sumInr party.reply _).comp
    ((ComputableInPolyTime.sumInl (encSilentOption F.encDesc)
        (duplexMultiNetPort sidDecoder).reply).comp
      ((ComputableInPolyTime.optionSome F.encDesc).comp
        (encDhMultiTriples_desc_polyTime F htr)))).encoding_comp
  have hmap := hrep.prod (hnorm.comp (ComputableInPolyTime.fst eX _))
  refine (IsOraclePPTOn.map_with (triplesP.isOraclePPTOn_netCall (q := fun _ : X => ())
    (.const _) hrb)
    (f := fun (x : X) (tr : DhMultiTriples F) =>
      (netR.reply (.inr (.inl (some tr.desc))), wc.enc (wc.decode x.2.2)))
    (hmap.of_enc_eq fun _ => by
      simp [netR, wc, WordPort.sum, dhMultiRawNetPort_reply])).of_eq fun x => ?_
  simp [dhMultiChallenge, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]
  rfl

private theorem dhMultiChallenge_onNet_duplex_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
    IsOraclePPTOn (encProd eX (duplexMultiNetPort sidDecoder).query) (encProd encBits encBits)
      fun p =>
        (fun r => (netR.reply r.1, wc.enc r.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net triplesP) p.1.1.replyBound
            (((dhMultiChallenge F SID Q p.1.1.secParam p.1.1.corrupted).handle
              (.inr (.inr (.inr p.2)))).run (wc.decode p.1.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let triplesP := dhMultiTriplesPort F descDecoder
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hnorm := ((dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw).encoding_comp
  let : Finite DuplexBackdoor :=
    Finite.of_injective (fun b : DuplexBackdoor => match b with
      | .leak i => (Sum.inl i : Fin 2 ⊕ Fin 2) | .release i => .inr i)
      (fun a₁ a₂ h => by
        rcases a₁ with i | i <;> rcases a₂ with j | j <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> subst h <;> rfl)
  have hbq : ComputableInPolyTime (fun c : X × SubSessionBackdoor SID DuplexBackdoor => c.2.query)
      (encProd eX (duplexMultiBackdoorPort sidDecoder).query) duplexBackdoorPort.query := by
    rw [duplexMultiBackdoorPort_query sidDecoder]
    exact encSubSessionBackdoor_query_polyTime SID DuplexBackdoor encSID duplexBackdoorPort.query
      (ComputableInPolyTime.snd eX _)
  have hback : IsOraclePPTOn (encProd eX (duplexMultiBackdoorPort sidDecoder).query)
      (encProd encBits encBits) (fun d =>
        (fun r => (netR.reply r.1, wc.enc r.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net triplesP) d.1.1.replyBound
            (((dhMultiChallenge F SID Q d.1.1.secParam d.1.1.corrupted).handle
              (.inr (.inr (.inr (.inr d.2))))).run (wc.decode d.1.2.2))) :=
    (IsOraclePPTOn.finite_cases hbq
      (branch := fun (bq : DuplexBackdoor) (x : X × SubSessionBackdoor SID DuplexBackdoor) =>
        (fun r => (netR.reply r.1, wc.enc r.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net triplesP) x.1.1.replyBound
            (((dhMultiChallenge F SID Q x.1.1.secParam x.1.1.corrupted).handle
              (.inr (.inr (.inr (.inr ⟨x.2.ssid, bq⟩))))).run (wc.decode x.1.2.2)))
      fun bq => by
        rcases bq with i | i
        · exact dhMultiChallenge_onLeak_isOraclePPTOn F descDecoder sidDecoder hQ i
        · exact dhMultiChallenge_onRelease_isOraclePPTOn F descDecoder sidDecoder Q i).of_eq
      fun ⟨x, ⟨sid, bq⟩⟩ => by cases bq <;> rfl
  rw [show (duplexMultiNetPort sidDecoder).query =
      encSum (duplexMultiPartyPort sidDecoder).query
        (duplexMultiBackdoorPort sidDecoder).query from by rfl]
  exact (IsOraclePPTOn.sumElimSnd (((ComputableInPolyTime.const
    (encIn := encProd eX (duplexMultiPartyPort sidDecoder).query)
    (netR.reply (.inr (.inr (.inl none))))).prod
    (hnorm.comp (ComputableInPolyTime.fst eX
      (duplexMultiPartyPort sidDecoder).query))).isOraclePPTOn (Operation := Unit))
    hback).of_eq fun ⟨x, a⟩ => by
    rcases a with p | b <;>
      · simp only [dhMultiChallenge, StateT.run, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_pure, map_pure]
        rfl

private theorem dhMultiChallenge_onNet_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let netR := dhMultiRealNetPort F descDecoder sidDecoder
    let iE := WordInterface.exec party netR
    let triplesP := dhMultiTriplesPort F descDecoder
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x =>
        (fun r => (netR.reply r.1, wc.enc r.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net triplesP) x.1.replyBound
            (((dhMultiChallenge F SID Q x.1.secParam x.1.corrupted).handle
              (.inr (netR.queryDecoder.decode x.2.1.2))).run (wc.decode x.2.2)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let triplesP := dhMultiTriplesPort F descDecoder
  let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hreq : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits :=
    (ComputableInPolyTime.snd (encFinite iE.Channel) encBits).comp
      ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _))
  have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits :=
    (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _)
  have hnorm := ((dhMultiChStateDecoder sidDecoder).computableInPolyTime.comp hsw).encoding_comp
  have hdup := dhMultiChallenge_onNet_duplex_isOraclePPTOn F descDecoder sidDecoder hQ
  have hraw : IsOraclePPTOn (Operation := Unit)
      (encProd eX (dhMultiRawNetPort F descDecoder sidDecoder).query)
      (encProd encBits encBits) (fun p =>
        (fun r => (netR.reply r.1, wc.enc r.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net triplesP) p.1.1.replyBound
            (((dhMultiChallenge F SID Q p.1.1.secParam p.1.1.corrupted).handle
              (.inr (.inr p.2))).run (wc.decode p.1.2.2))) := by
    rw [show (dhMultiRawNetPort F descDecoder sidDecoder).query =
        encSum encUnit (duplexMultiNetPort sidDecoder).query from
      DFunLike.ext _ _ (dhMultiRawNetPort_query F descDecoder sidDecoder)]
    exact (IsOraclePPTOn.sumElimSnd ((dhMultiChallenge_onNetParams_isOraclePPTOn F descDecoder
      sidDecoder Q).preprocess (ComputableInPolyTime.fst eX encUnit)) hdup).of_eq
      fun ⟨x, (qR : Unit ⊕ RoutedNetQ 2 (SubSessionInput SID AuthInput)
        (SubSessionBackdoor SID DuplexBackdoor))⟩ => by
      rcases qR with ⟨⟩ | a <;> rfl
  exact (IsOraclePPTOn.sumElim (netR.queryDecoder.computableInPolyTime.comp hreq)
    (((ComputableInPolyTime.const (encIn := encProd eX _) (netR.reply (.inl none))).prod
      (hnorm.comp (ComputableInPolyTime.fst eX _))).isOraclePPTOn) hraw).of_eq fun x => by
    rcases hdec : netR.queryDecoder.decode x.2.1.2 with pQ | qR
    · dsimp only [Function.comp_apply]
      rw [hdec]
      simp only [Sum.elim_inl, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure]
      rw [map_eq_bind_pure_comp]
      simp only [Function.comp_apply, pure_bind]
      rfl
    · dsimp only [Function.comp_apply]
      rw [hdec]
      rcases qR with ⟨⟩ | a <;> simp only [Sum.elim_inr] <;> rfl

private theorem dhMultiChallenge_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    let iI := WordInterface.net (dhMultiTriplesPort F descDecoder)
    let iE := WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dhMultiChallenge F SID Q) iI iE
        (fun _ _ => WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)) x.1 x.2.1 x.2.2) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let iE := WordInterface.exec party netR
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have hch : ComputableInPolyTime (fun x : X => x.2.1.1) eX (encFinite iE.Channel) :=
    (ComputableInPolyTime.fst (encFinite iE.Channel) encBits).comp
      ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.snd (encPPTParam 2) _))
  have hcond : ComputableInPolyTime (fun x : X => x.2.1.1.elim (fun _ => true) (fun _ => false))
      eX encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite iE.Channel) (encOut := encBool)
      fun ch => ch.elim (fun _ => true) (fun _ => false)).comp hch
  refine (IsOraclePPTOn.cond hcond
    (dhMultiChallenge_onParty_isOraclePPTOn F descDecoder sidDecoder hQ)
    (dhMultiChallenge_onNet_isOraclePPTOn F descDecoder sidDecoder hQ)).of_eq
    fun ⟨p, ⟨ch, req⟩, sw⟩ => ?_
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl

private def dhMultiChGrowth (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (_ : PPTParam 2) (req : List Bool) : ℕ :=
  8 * max
    ((encSID
      ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode req).2.ssid).length)
    (match (dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req with
      | .inr (.inr a) => (encSID (routedNetSID a)).length
      | _ => 0) + 25

private theorem polyBounded_dhMultiChGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => dhMultiChGrowth F descDecoder sidDecoder pair.1 pair.2) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  let E := encProd (encPPTParam 2) encBits
  have hreq : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.2) E encBits :=
    ComputableInPolyTime.snd (encPPTParam 2) encBits
  have hp : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => (party.queryDecoder.decode x.2).2) E
      (encSubSessionInput SID KeGroupInput encSID (keGroupInputPort F descDecoder).query) := by
    rw [← keGroupMultiInputPort_query F descDecoder sidDecoder]
    exact (ComputableInPolyTime.snd (encFinEnum (Fin 2)) _).comp
      (party.queryDecoder.computableInPolyTime.comp hreq)
  have hs1 : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      (encSID (party.queryDecoder.decode x.2).2.ssid).length) E encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((encSubSessionInput_ssid_polyTime SID KeGroupInput encSID
        (keGroupInputPort F descDecoder).query hp).encoding_comp)
  have hraw : ComputableInPolyTime (fun q : DhMultiNetQ SID =>
      match q with | .inl () => 0 | .inr a => (encSID (routedNetSID a)).length)
      (dhMultiRawNetPort F descDecoder sidDecoder).query encUnary := by
    rw [show (dhMultiRawNetPort F descDecoder sidDecoder).query =
        encSum encUnit (duplexMultiNetPort sidDecoder).query from
      DFunLike.ext _ _ (dhMultiRawNetPort_query F descDecoder sidDecoder)]
    exact (ComputableInPolyTime.sumElim (.const 0)
      (ComputableInPolyTime.length_bits.comp
        (computable_routedNetSID sidDecoder).encoding_comp)).of_enc_eq fun q => by
      rcases q with ⟨⟩ | a <;> rfl
  have hs2 : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      match netR.queryDecoder.decode x.2 with
      | .inr (.inr a) => (encSID (routedNetSID a)).length | _ => 0) E encUnary :=
    ((ComputableInPolyTime.sumElim (.const 0) hraw).comp
      (netR.queryDecoder.computableInPolyTime.comp hreq)).of_enc_eq fun x => by
      cases hdec : netR.queryDecoder.decode x.2 with
      | inl _ => simp [hdec]
      | inr q => cases q <;> simp [hdec]
  have hfull : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      dhMultiChGrowth F descDecoder sidDecoder x.1 x.2) E encUnary := by
    unfold dhMultiChGrowth; fun_prop
  simpa only [encUnary_apply, List.length_replicate] using hfull.polyBounded_length

private theorem dhMultiChallenge_state_step_le {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) (m : ℕ)
    (seen : List SID) (flags : List (SID × DhSessFlags)) (sid : SID)
    (s' : List SID × List (SID × DhSessFlags))
    (hs1 : s'.1 = seen ∨ s'.1 = (SSP.allocSlot m seen sid).2)
    (hs2 : s'.2 = flags ∨ ∃ fl, s'.2 = assocSet flags sid fl) :
    ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc s').length ≤
      ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc (seen, flags)).length +
        (8 * (encSID sid).length + 25) := by
  have hseen : (encList encSID s'.1).length ≤
      (encList encSID seen).length + (2 * (encSID sid).length + 1) := by
    rcases hs1 with hs1 | hs1 <;> rw [hs1]
    · omega
    rcases hidx : seen.idxOf? sid with _ | k
    · dsimp only [SSP.allocSlot]; rw [hidx]; split_ifs <;> simp [length_encList]
    · dsimp only [SSP.allocSlot]; rw [hidx]
      by_cases hk : k ≤ m <;> simp [hk, length_encList]
  have hflags : (encList (encProd encSID encDhSessFlags) s'.2).length ≤
      (encList (encProd encSID encDhSessFlags) flags).length + (4 * (encSID sid).length + 23) := by
    rcases hs2 with hs2 | ⟨fl, hs2⟩ <;> rw [hs2]
    · omega
    · exact length_encList_assocSet_le encSID encDhSessFlags flags sid {} fl 0
        (fun _ => by simp) (fun _ _ => by simp)
  change (encProd (encList encSID) (encList (encProd encSID encDhSessFlags)) s').length ≤
    (encProd (encList encSID) (encList (encProd encSID encDhSessFlags)) (seen, flags)).length + _
  simp only [length_encProd]; omega

private theorem dhMultiChallenge_net_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (p : PPTParam 2) (req : List Bool)
    (seen : List SID) (flags : List (SID × DhSessFlags))
    (y : (DhMultiRealR F) × (List SID × List (SID × DhSessFlags)))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiTriplesPort F descDecoder)) p.replyBound
      (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle
        (.inr ((dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req))).run
        (seen, flags)))) :
    ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc y.2).length ≤
      ((WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)).enc (seen, flags)).length +
        dhMultiChGrowth F descDecoder sidDecoder p req := by
  rcases hdec : (dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req with
    pQ | ⟨⟨⟩ | a⟩
  · rw [hdec] at hy; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact Nat.le_add_right _ _
  · rw [hdec] at hy
    simp only [dhMultiChallenge, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] at hy
    obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    exact Nat.le_add_right _ _
  · rw [hdec] at hy
    rcases a with pA | ⟨sid, bq⟩
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact Nat.le_add_right _ _
    · cases bq with
      | leak i =>
        dsimp only [dhMultiChallenge, StateT.run] at hy
        split_ifs at hy
        · simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_pure] at hy
          obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
          have hm := Nat.le_max_right
            ((encSID ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode
              req).2.ssid).length) (encSID sid).length
          exact (dhMultiChallenge_state_step_le sidDecoder (Q p.secParam) seen flags sid _
            (.inr rfl) (.inl rfl)).trans (by unfold dhMultiChGrowth; simp [hdec, routedNetSID])
        · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          exact Nat.le_add_right _ _
      | release i =>
        dsimp only [dhMultiChallenge, StateT.run] at hy
        split_ifs at hy
        · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          have hm := Nat.le_max_right
            ((encSID ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode
              req).2.ssid).length) (encSID sid).length
          exact (dhMultiChallenge_state_step_le sidDecoder (Q p.secParam) seen flags sid _
            (.inl rfl) (.inr ⟨_, rfl⟩)).trans (by unfold dhMultiChGrowth; simp [hdec, routedNetSID])
        · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
          exact Nat.le_add_right _ _

private theorem dhMultiChallenge_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) :
    let iI := WordInterface.net (dhMultiTriplesPort F descDecoder)
    let iE := WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
    let wc := WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
    ∀ p req s res,
      res ∈ OracleComp.support (wordHandle (dhMultiChallenge F SID Q) iI iE
        (fun _ _ => wc) p req (wc.enc s)) →
      res.2.length ≤ (wc.enc s).length + dhMultiChGrowth F descDecoder sidDecoder p req.2 := by
  intro iI iE wc p ⟨ch, req⟩ ⟨seen, flags⟩ res hres
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · dsimp only [wordHandle, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.decodeQuery] at hres
    obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle
          (.inl ((keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode req))).run
          (seen, flags))) := by
      simpa only [wc.decode_enc] using hy0
    rcases hdec : (keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode req with
      ⟨i, inp⟩
    rw [hdec] at hy
    cases h : inp.input with
    | params =>
      simp only [dhMultiChallenge, h, StateT.run, queryNet, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind] at hy
      obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      exact Nat.le_add_right _ _
    | key =>
      simp only [dhMultiChallenge, h, StateT.run, queryNet, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind] at hy
      obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      have hm := Nat.le_max_left (encSID inp.ssid).length
        (match (dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req with
          | .inr (.inr a) => (encSID (routedNetSID a)).length | _ => 0)
      exact (dhMultiChallenge_state_step_le sidDecoder (Q p.secParam) seen flags inp.ssid _
        (.inr rfl) (.inr ⟨_, rfl⟩)).trans (by
          simp only [dhMultiChGrowth, hdec]; dsimp only [wc]; omega)
  · dsimp only [wordHandle, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.decodeQuery] at hres
    obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle
          (.inr ((dhMultiRealNetPort F descDecoder sidDecoder).queryDecoder.decode req))).run
          (seen, flags))) := by
      simpa only [wc.decode_enc] using hy0
    exact dhMultiChallenge_net_preserve F descDecoder sidDecoder Q p req seen flags y hy

/-- `dhMultiChallenge F SID Q` is uniform strict PPT whenever `Q` is polynomial-time computable
in unary. -/
theorem dhMultiChallenge_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    Machine.IsPPTFamily (dhMultiChallenge F SID Q)
      (WordInterface.net (dhMultiTriplesPort F descDecoder))
      (WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder)) :=
  ⟨{ codec := fun _ _ => WordCodec.ofDecoder (dhMultiChStateDecoder sidDecoder)
     init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
       (encDhMultiChState encSID ([], []))).isPPTOn
     handle := dhMultiChallenge_handle_isOraclePPTOn F descDecoder sidDecoder hQ
     normalize := WordCodec.computable_normalize_ofDecoder (dhMultiChStateDecoder sidDecoder)
     growth := dhMultiChGrowth F descDecoder sidDecoder
     growth_poly := polyBounded_dhMultiChGrowth F descDecoder sidDecoder
     preserve := dhMultiChallenge_preserve F descDecoder sidDecoder Q }⟩

private theorem dhMultiTriples_reply_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ∃ cap : ℕ → ℕ, PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
        (fun p => cap p.replyBound) ∧
      ∀ (b : ℕ) (w : List Bool) (j : ℕ),
        let tr := (dhMultiTriplesPort F descDecoder).replyDecoder.decode (List.take b w)
        let t := tr.triples.getD j (dhDefaultTriple F tr.desc)
        (F.encDesc tr.desc).length ≤ cap b ∧
          t.share0.length ≤ cap b ∧ t.share1.length ≤ cap b ∧ t.key.length ≤ cap b := by
  let dec := (dhMultiTriplesPort F descDecoder).replyDecoder
  have htr : ComputableInPolyTime dec.decode encBits (encDhMultiTriples F) :=
    dec.computableInPolyTime
  have hdef : ComputableInPolyTime (fun w => dhDefaultTriple F (dec.decode w).desc) encBits
      (encDhTriple F) :=
    (computable_dhDefaultTriple F).comp (encDhMultiTriples_desc_polyTime F htr)
  obtain ⟨c1, d1, h1⟩ := htr.polyBounded_length.exists_le
  obtain ⟨c2, d2, h2⟩ := hdef.polyBounded_length.exists_le
  let cap (b : ℕ) := c1 * (b + 1) ^ d1 + c2 * (b + 1) ^ d2
  have hcap : ComputableInPolyTime (fun p : PPTParam 2 => cap p.replyBound)
      (encPPTParam 2) encUnary := by
    have hrb : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound) (encPPTParam 2)
        encUnary := by fun_prop
    unfold cap; fun_prop
  refine ⟨cap, by simpa only [encUnary_apply, List.length_replicate] using hcap.polyBounded_length,
    fun b w j => ?_⟩
  let tw := List.take b w
  have htw : tw.length ≤ b := List.length_take_le b w
  have h1' : (encDhMultiTriples F (dec.decode tw)).length ≤ cap b :=
    (h1 tw).trans (le_trans (Nat.mul_le_mul_left c1
      (Nat.pow_le_pow_left (Nat.add_le_add_right htw 1) d1)) (Nat.le_add_right _ _))
  have h2' : (encDhTriple F (dhDefaultTriple F (dec.decode tw).desc)).length ≤ cap b :=
    (h2 tw).trans (le_trans (Nat.mul_le_mul_left c2
      (Nat.pow_le_pow_left (Nat.add_le_add_right htw 1) d2)) (Nat.le_add_left _ _))
  have hmt : (encDhMultiTriples F (dec.decode tw)).length =
      2 * (F.encDesc (dec.decode tw).desc).length + 1 +
        (encList (encDhTriple F) (dec.decode tw).triples).length := by
    simp [encDhMultiTriples_apply, encDhMultiTriplesFields]
  have htriple (t : DhTriple F) :
      t.share0.length ≤ (encDhTriple F t).length ∧
        t.share1.length ≤ (encDhTriple F t).length ∧
        t.key.length ≤ (encDhTriple F t).length := by
    simp only [encDhTriple_apply, length_encProd, encBits_apply]; omega
  have htlen : (encDhTriple F ((dec.decode tw).triples.getD j
      (dhDefaultTriple F (dec.decode tw).desc))).length ≤ cap b := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hj : j < (dec.decode tw).triples.length
    · rw [List.getElem?_eq_getElem hj, Option.getD_some]
      have hmem := length_encElem_mem_le (encDhTriple F) (List.getElem_mem hj)
      omega
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]; exact h2'
  rcases htriple _ with ⟨hs0, hs1, hk⟩
  dsimp only [dec, tw] at h1' hmt htlen
  exact ⟨by omega, hs0.trans htlen, hs1.trans htlen, hk.trans htlen⟩

private theorem dhMultiChallenge_net_isReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (cap : ℕ → ℕ)
    (hbd : ∀ (b : ℕ) (w : List Bool) (j : ℕ),
      let tr := (dhMultiTriplesPort F descDecoder).replyDecoder.decode (List.take b w)
      let t := tr.triples.getD j (dhDefaultTriple F tr.desc)
      (F.encDesc tr.desc).length ≤ cap b ∧
        t.share0.length ≤ cap b ∧ t.share1.length ≤ cap b ∧ t.key.length ≤ cap b)
    (p : PPTParam 2) (nq : DhMultiRealQ SID)
    (s : (dhMultiChallenge F SID Q p.secParam p.corrupted).State)
    (r : DhMultiRealR F) (s' : (dhMultiChallenge F SID Q p.secParam p.corrupted).State)
    (hr : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dhMultiTriplesPort F descDecoder)) p.replyBound
      (((dhMultiChallenge F SID Q p.secParam p.corrupted).handle (.inr nq)).run s))) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply r).length ≤ cap p.replyBound + 5 := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  rcases nq with _ | ⟨⟨⟩ | ⟨_ | ⟨sid, bq⟩⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    simp [WordPort.sum, keGroupMultiPartyPort, WordPort.party, encSilentOption_none]
  · simp only [dhMultiChallenge, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      WordInterface.net, ProbOracleComp.simulate_pure] at hr
    obtain ⟨_, hq, hr'⟩ := OracleComp.mem_supportWith_bind_iff.mp hr
    obtain ⟨_, htw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr')
    have hb := (hbd p.replyBound w 0).1
    simp only [WordPort.sum, dhMultiRawNetPort_reply, encSum_inr, encSum_inl,
      encSilentOption_some, List.length_cons] at hb ⊢
    omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    simp [WordPort.sum, dhMultiRawNetPort_reply, duplexPartyPort_reply, encSum_inl, encSum_inr,
      encSilentOption_none, List.length_cons, List.length_nil]
  · cases bq with
    | leak i =>
      dsimp only [dhMultiChallenge, StateT.run] at hr
      split_ifs at hr
      · simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
          ProbOracleComp.simulate_pure] at hr
        obtain ⟨_, hq, hr'⟩ := OracleComp.mem_supportWith_bind_iff.mp hr
        obtain ⟨_, htw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
        obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr')
        have hb := hbd p.replyBound w (SSP.allocSlot (Q p.secParam) s.1 sid).1.val
        let t := ((dhMultiTriplesPort F descDecoder).replyDecoder.decode
          (List.take p.replyBound w)).triples.getD (SSP.allocSlot (Q p.secParam) s.1 sid).1.val
          (dhDefaultTriple F ((dhMultiTriplesPort F descDecoder).replyDecoder.decode
            (List.take p.replyBound w)).desc)
        have hsh0 : (t.share i).length ≤ cap p.replyBound := by
          fin_cases i <;> [exact hb.2.1; exact hb.2.2.1]
        simp only [WordPort.sum, dhMultiRawNetPort_reply, duplexMultiBackdoorPort_reply,
          duplexBackdoorPort_reply, encSum_inr, encSilentOption_some, encBits_apply,
          List.length_cons, t] at hsh0 ⊢
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
        simp [WordPort.sum, dhMultiRawNetPort_reply, duplexBackdoorPort_reply, encSum_inr,
          encSilentOption_none, List.length_cons, List.length_nil]
    | release i =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
      simp [WordPort.sum, dhMultiRawNetPort_reply, duplexBackdoorPort_reply, encSum_inr,
        encSilentOption_none, List.length_cons, List.length_nil]

/-- `dhMultiChallenge F SID Q` is unconditionally `Machine.IsReplyBounded` against
`dhMultiTriplesPort`. -/
theorem dhMultiChallenge_isReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) :
    Machine.IsReplyBounded (dhMultiChallenge F SID Q)
      (WordInterface.net (dhMultiTriplesPort F descDecoder))
      (WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder)) := by
  obtain ⟨cap, hcap, hbd⟩ := dhMultiTriples_reply_bounds F descDecoder
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let netR := dhMultiRealNetPort F descDecoder sidDecoder
  refine ⟨fun p => cap p.replyBound + 5, hcap.add (PolyBounded.const 5), fun p q s ⟨r, s'⟩ hr => ?_⟩
  rcases q with ⟨i, inp⟩ | nq
  · cases h : inp.input with
    | params =>
      simp only [dhMultiChallenge, h, StateT.run, queryNet, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        WordInterface.net, ProbOracleComp.simulate_pure] at hr
      obtain ⟨_, hq, hr'⟩ := OracleComp.mem_supportWith_bind_iff.mp hr
      obtain ⟨_, htw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
      obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr')
      have hb := (hbd p.replyBound w 0).1
      rw [show (WordInterface.exec party netR).reply (.inl (i, inp))
          (some (.inl ((dhMultiTriplesPort F descDecoder).replyDecoder.decode
            (List.take p.replyBound w)).desc)) =
        party.reply (some (.inl ((dhMultiTriplesPort F descDecoder).replyDecoder.decode
          (List.take p.replyBound w)).desc)) from rfl]
      simp only [party, keGroupMultiPartyPort_reply, keGroupPartyPort_reply,
        encSilentOption_some, encSum_inl, List.length_cons] at hb ⊢
      omega
    | key =>
      simp only [dhMultiChallenge, h, StateT.run, queryNet, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        WordInterface.net, ProbOracleComp.simulate_pure] at hr
      obtain ⟨_, hq, hr'⟩ := OracleComp.mem_supportWith_bind_iff.mp hr
      obtain ⟨_, htw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
      obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr')
      have hb := (hbd p.replyBound w (SSP.allocSlot (Q p.secParam) s.1 inp.ssid).1.val).2.2.2
      rw [show (WordInterface.exec party netR).reply (.inl (i, inp)) _ = party.reply _ from rfl]
      simp only [party, keGroupMultiPartyPort_reply, keGroupPartyPort_reply] at ⊢
      split_ifs <;> simp only [encSilentOption_some, encSilentOption_none, encSum_inr,
        encBits_apply, List.length_cons, List.length_nil] at hb ⊢ <;> omega
  · exact dhMultiChallenge_net_isReplyBounded F descDecoder sidDecoder Q cap hbd p nq s r s' hr

private theorem computable_dhMultiTriples_of_input (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput =>
        ({ desc := x.groupParameters
           triples := x.blocks.map (dhTripleOfBlock F x.groupParameters) } : DhMultiTriples F))
      F.toPrimeOrderGroupFamily.encMultiDDHInput (encDhMultiTriples F) := by
  let decBlocks : Decoder (encList (encProd encBits (encList (encProd encBits encBits)))) :=
    Decoder.list (Decoder.pair Decoder.bits (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)))
  have hraw : ComputableInPolyTime
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput =>
        decBlocks.decode (encList (F.toPrimeOrderGroupFamily.encMultiDDHBlock x.groupParameters)
          x.blocks))
      F.toPrimeOrderGroupFamily.encMultiDDHInput
      (encList (encProd encBits (encList (encProd encBits encBits)))) :=
    decBlocks.computableInPolyTime.comp
      (F.toPrimeOrderGroupFamily.encMultiDDHInput_blocks_polyTime .id')
  have hgen : ComputableInPolyTime
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput =>
        (F.encode x.groupParameters (F.generator x.groupParameters),
         F.encode x.groupParameters (F.generator x.groupParameters)))
      F.toPrimeOrderGroupFamily.encMultiDDHInput (encProd encBits encBits) := by
    have hg := F.computableInPolyTime_encode_generator
      (F.toPrimeOrderGroupFamily.encMultiDDHInput_groupParameters_polyTime .id')
    exact hg.prod hg
  let step : (List Bool × List Bool) × (List Bool × List (List Bool × List Bool)) → DhTriple F :=
    fun z => let p := z.2.2.head?.getD z.1; { share0 := z.2.1, share1 := p.1, key := p.2 }
  have hstep : ComputableInPolyTime step
      (encProd (encProd encBits encBits) (encProd encBits (encList (encProd encBits encBits))))
      (encDhTriple F) := by
    let E := encProd (encProd encBits encBits) (encProd encBits (encList (encProd encBits encBits)))
    have hp : ComputableInPolyTime (fun z : (List Bool × List Bool) × List Bool ×
        List (List Bool × List Bool) => z.2.2.head?.getD z.1) E (encProd encBits encBits) := by
      unfold E; fun_prop
    exact encDhTriple_mk_polyTime F
      ((ComputableInPolyTime.fst encBits _).comp
        (ComputableInPolyTime.snd (encProd encBits encBits) _))
      ((ComputableInPolyTime.fst encBits encBits).comp hp)
      ((ComputableInPolyTime.snd encBits encBits).comp hp)
  have hmap : ComputableInPolyTime
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput =>
        (decBlocks.decode (encList (F.toPrimeOrderGroupFamily.encMultiDDHBlock x.groupParameters)
          x.blocks)).map fun b => step
            ((F.encode x.groupParameters (F.generator x.groupParameters),
              F.encode x.groupParameters (F.generator x.groupParameters)), b))
      F.toPrimeOrderGroupFamily.encMultiDDHInput (encList (encDhTriple F)) :=
    ComputableInPolyTime.mapWith hstep hgen hraw
  have hmk := encDhMultiTriples_mk_polyTime F
    (F.toPrimeOrderGroupFamily.encMultiDDHInput_groupParameters_polyTime .id') hmap.encoding_comp
  refine hmk.of_enc_eq fun x => ?_
  have hdec : decBlocks.decode (encList (F.toPrimeOrderGroupFamily.encMultiDDHBlock
      x.groupParameters) x.blocks) =
      x.blocks.map fun b =>
        (F.encode x.groupParameters b.1,
          b.2.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) := by
    rw [F.toPrimeOrderGroupFamily.encList_encMultiDDHBlock, decBlocks.decode_enc]
  rw [hdec, List.map_map]
  congr 1; congr 1
  refine List.map_congr_left fun b _ => ?_
  cases hb : b.2 <;> simp [step, dhTripleOfBlock, hb]

/-- Any strict-PPT oracle program `prog` (in `(κ, aux)`) lowered against `dhMultiChallenge` yields
a strict-PPT `MultiDDHDistinguisher_prog` uniform over `(MultiDDHInput, aux)`. -/
theorem isPPT_dhMultiMultiDDHDistinguisher_prog_aux (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    (prog : ℕ → List Bool → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool)
    (hprog : Environment.IsPPT prog (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)) :
    IsPPTOn (encProd F.toPrimeOrderGroupFamily.encMultiDDHInput encBits) encBool
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput × List Bool =>
        dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => prog κ x.2)
          x.1.secParam x.1.groupParameters x.1.blocks) := by
  have hctx := hprog.isOraclePPTOn_lowerWith_link
    (dhMultiChallenge_isPPT F descDecoder sidDecoder hQ)
    (dhMultiChallenge_isReplyBounded F descDecoder sidDecoder Q) ∅
  have hsec := F.toPrimeOrderGroupFamily.encMultiDDHInput_secParam_polyTime .id'
  have hrun := (dhMultiTriplesPort F descDecoder).isPPTOn_run_constReply
    (K := fun κ aux => (dhMultiChallenge F SID Q κ ∅).link (prog κ aux)) hctx
    (hsec.comp (ComputableInPolyTime.fst _ encBits))
    (ComputableInPolyTime.snd _ encBits)
    ((computable_dhMultiTriples_of_input F).comp (ComputableInPolyTime.fst _ encBits))
  exact hrun.congr fun _ => rfl

/-- Fixed-`aux` specialization of `isPPT_dhMultiMultiDDHDistinguisher_prog_aux`. -/
theorem isPPT_dhMultiMultiDDHDistinguisher_prog (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    (prog : ℕ → List Bool → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool)
    (hprog : Environment.IsPPT prog (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder))
    (aux : List Bool) :
    (dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => prog κ aux)).IsPPT := by
  have h : IsPPTOn F.toPrimeOrderGroupFamily.encMultiDDHInput encBool
      (fun x : F.toPrimeOrderGroupFamily.MultiDDHInput =>
        dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => prog κ aux)
          x.secParam x.groupParameters x.blocks) :=
    ((isPPT_dhMultiMultiDDHDistinguisher_prog_aux F descDecoder sidDecoder Q hQ prog
        hprog).preprocess
      (ComputableInPolyTime.id'.prod (.const aux))).congr fun x =>
      congrArg (fun p => ProbComp.eval (p x.secParam x.groupParameters x.blocks))
        (congrArg (dhMultiMultiDDHDistinguisherProg F SID Q) rfl)
  exact (MultiDDHDistinguisher.isPPT_iff _).mpr h

/-- Strict-PPT certificate for `dhMultiMultiDDHDistinguisher F SID Q A Z aux` under strict-PPT
`A`, `Z`, `Q`, and `AdversaryCap` at `C = ∅`. -/
theorem isPPT_dhMultiMultiDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A ∅ Z)
    (aux : List Bool) :
    (dhMultiMultiDDHDistinguisher F SID Q A Z aux).IsPPT := by
  obtain ⟨capA, hcapPoly, hcapReach⟩ := hcapA
  have hAZ := hZ.link_of_reachable (hA.liftAdversary
    (party := keGroupMultiPartyPort F descDecoder sidDecoder)) ∅ capA hcapPoly hcapReach
  exact isPPT_dhMultiMultiDDHDistinguisher_prog F descDecoder sidDecoder Q hQ
    (fun κ z => absorbAdversary ∅ A Z κ z) hAZ aux

private theorem computable_encode_dhShiftRerandomizeBlock_out (F : PrimeOrderGroupFamily) :
    let E1 := encProd F.encDDHInput encNat
    let E2 := encProd E1 encNat
    let E3 := encProd E2 encNat
    ComputableInPolyTime
      (fun q : ((F.DDHInput × ℕ) × ℕ) × ℕ =>
        let p := F.ddhShift q.1.1.1.groupParameters q.1.1.1.leftPublic q.1.1.1.rightPublic
          q.1.1.1.candidateShared q.1.1.2
        (F.encode q.1.1.1.groupParameters p.1,
         [(F.encode q.1.1.1.groupParameters
            (F.ddhFixedURerandomize q.1.1.1.groupParameters p.1 q.1.1.1.rightPublic p.2
              q.1.2 q.2).1,
           F.encode q.1.1.1.groupParameters
            (F.ddhFixedURerandomize q.1.1.1.groupParameters p.1 q.1.1.1.rightPublic p.2
              q.1.2 q.2).2)]))
      E3 (encProd encBits (encList (encProd encBits encBits))) := by
  let E1 := encProd F.encDDHInput encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encNat
  have hshift : ComputableInPolyTime
      (fun q : F.DDHInput × ℕ =>
        (F.encode q.1.groupParameters
          (F.ddhShift q.1.groupParameters q.1.leftPublic q.1.rightPublic
            q.1.candidateShared q.2).1,
         F.encode q.1.groupParameters
          (F.ddhShift q.1.groupParameters q.1.leftPublic q.1.rightPublic
            q.1.candidateShared q.2).2))
      E1 (encProd encBits encBits) := by
    unfold E1
    fun_prop
  have hp : ComputableInPolyTime (fun q : ((F.DDHInput × ℕ) × ℕ) × ℕ =>
      (F.encode q.1.1.1.groupParameters (F.ddhShift q.1.1.1.groupParameters
        q.1.1.1.leftPublic q.1.1.1.rightPublic q.1.1.1.candidateShared q.1.1.2).1,
       F.encode q.1.1.1.groupParameters (F.ddhShift q.1.1.1.groupParameters
        q.1.1.1.leftPublic q.1.1.1.rightPublic q.1.1.1.candidateShared q.1.1.2).2))
      E3 (encProd encBits encBits) := hshift.comp (by unfold E3 E2 E1; fun_prop)
  have hr : ComputableInPolyTime (fun q : ((F.DDHInput × ℕ) × ℕ) × ℕ =>
      (F.encode q.1.1.1.groupParameters (F.ddhFixedURerandomize q.1.1.1.groupParameters
        (F.ddhShift q.1.1.1.groupParameters q.1.1.1.leftPublic q.1.1.1.rightPublic
          q.1.1.1.candidateShared q.1.1.2).1
        q.1.1.1.rightPublic
        (F.ddhShift q.1.1.1.groupParameters q.1.1.1.leftPublic q.1.1.1.rightPublic
          q.1.1.1.candidateShared q.1.1.2).2
        q.1.2 q.2).1,
       F.encode q.1.1.1.groupParameters (F.ddhFixedURerandomize q.1.1.1.groupParameters
        (F.ddhShift q.1.1.1.groupParameters q.1.1.1.leftPublic q.1.1.1.rightPublic
          q.1.1.1.candidateShared q.1.1.2).1
        q.1.1.1.rightPublic
        (F.ddhShift q.1.1.1.groupParameters q.1.1.1.leftPublic q.1.1.1.rightPublic
          q.1.1.1.candidateShared q.1.1.2).2
        q.1.2 q.2).2)) E3 (encProd encBits encBits) := by
    unfold E3 E2 E1
    fun_prop
  exact hp.fst'.prod ((ComputableInPolyTime.cons (encProd encBits encBits)).comp
    (hr.prod (.const [])))

private theorem isPPTOn_encode_dhShiftRerandomizeBlock_ddhInput (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encDDHInput (encProd encBits (encList (encProd encBits encBits))) fun x =>
      (fun (b : F.Carrier x.groupParameters ×
          List (F.Carrier x.groupParameters × F.Carrier x.groupParameters)) =>
        (F.encode x.groupParameters b.1,
          b.2.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2))) <$>
        dhShiftRerandomizeBlock F x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared := by
  let E1 := encProd F.encDDHInput encNat
  let E2 := encProd E1 encNat
  have hs1 : IsPPTOn F.encDDHInput encNat (fun x => F.sampleExp x.secParam x.groupParameters) :=
    F.isPPTOn_sampleExp
      (F.encDDHInput_secParam_polyTime .id') (F.encDDHInput_groupParameters_polyTime .id')
  have hs2 : IsPPTOn E1 encNat (fun q => F.sampleExp q.1.secParam q.1.groupParameters) :=
    F.isPPTOn_sampleExp
      (show ComputableInPolyTime (fun q : F.DDHInput × ℕ => q.1.secParam) E1 encUnary by
        unfold E1
        fun_prop)
      (show ComputableInPolyTime (fun q : F.DDHInput × ℕ => q.1.groupParameters) E1 F.encDesc by
        unfold E1
        fun_prop)
  have hs3 : IsPPTOn E2 encNat (fun q => F.sampleExp q.1.1.secParam q.1.1.groupParameters) :=
    F.isPPTOn_sampleExp
      (show ComputableInPolyTime (fun q : (F.DDHInput × ℕ) × ℕ => q.1.1.secParam) E2 encUnary by
        unfold E2 E1
        fun_prop)
      (show ComputableInPolyTime (fun q : (F.DDHInput × ℕ) × ℕ => q.1.1.groupParameters) E2
          F.encDesc by
        unfold E2 E1
        fun_prop)
  have hrerand := computable_encode_dhShiftRerandomizeBlock_out F
  refine (hs1.bind_pair (hs2.bind_pair (hs3.bind_pair hrerand.isPPTOn))).congr fun x => ?_
  unfold dhShiftRerandomizeBlock
  simp [map_bind, ProbComp.eval_bind]

/-- `dhMultiToDDHDistinguisher` is uniform strict PPT whenever `secretCount` is polynomial-time
computable in unary and `D` is strict PPT. -/
theorem isPPT_dhMultiToDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    {secretCount : ℕ → ℕ} (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    {D : F.toPrimeOrderGroupFamily.MultiDDHDistinguisher} (hD : D.IsPPT) :
    (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily secretCount D).IsPPT := by
  let F₀ := F.toPrimeOrderGroupFamily
  have hD' : IsPPTOn F₀.encMultiDDHInput encBool fun x =>
      D x.secParam x.groupParameters x.blocks :=
    (MultiDDHDistinguisher.isPPT_iff D).mp hD
  obtain ⟨W, hW, hWD⟩ := hD'.exists_bool_factor F₀.encMultiDDHInput_apply
  have hrep : IsPPTOn F₀.encDDHInput
      (encList (encProd encBits (encList (encProd encBits encBits)))) fun x =>
      OracleComp.replicate (secretCount x.secParam)
        ((fun (b : F₀.Carrier x.groupParameters ×
            List (F₀.Carrier x.groupParameters × F₀.Carrier x.groupParameters)) =>
          (F₀.encode x.groupParameters b.1,
            b.2.map fun p =>
              (F₀.encode x.groupParameters p.1, F₀.encode x.groupParameters p.2))) <$>
          dhShiftRerandomizeBlock F₀ x.secParam x.groupParameters
            x.leftPublic x.rightPublic x.candidateShared) :=
    (isPPTOn_encode_dhShiftRerandomizeBlock_ddhInput F₀).replicate (hsecret.comp (by fun_prop))
  have hpost : IsPPTOn
      (encProd F₀.encDDHInput (encList (encProd encBits (encList (encProd encBits encBits)))))
      encBool
      (fun (p : F₀.DDHInput × List (List Bool × List (List Bool × List Bool))) =>
        W (p.1.secParam, p.1.groupParameters,
           encList (encProd encBits (encList (encProd encBits encBits))) p.2)) :=
    hW.preprocess (by fun_prop)
  refine (hrep.bind_pair hpost).congr fun x => ?_
  have hfun (blocks : List (F₀.Carrier x.groupParameters ×
      List (F₀.Carrier x.groupParameters × F₀.Carrier x.groupParameters))) :
      D x.secParam x.groupParameters blocks =
        W (x.secParam, x.groupParameters,
           encList (encProd encBits (encList (encProd encBits encBits)))
             (blocks.map fun b =>
               (F₀.encode x.groupParameters b.1,
                 b.2.map fun p =>
                   (F₀.encode x.groupParameters p.1, F₀.encode x.groupParameters p.2)))) := by
    rw [← F₀.encList_encMultiDDHBlock x.groupParameters blocks]
    exact hWD ⟨x.secParam, x.groupParameters, blocks⟩
  unfold dhMultiToDDHDistinguisher
  dsimp only [F₀] at hfun ⊢
  simp [OracleComp.replicate_map, hfun, ProbComp.eval_bind]

/-- Strict-PPT certificate for `dhMultiDistinguisherOfQueryBounded` at any fixed `aux`. -/
theorem isPPT_dhMultiDistinguisher_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (Q : ℕ → ℕ) (hQ : ComputableInPolyTime Q encUnary encUnary)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A ∅ Z)
    (aux : List Bool) :
    (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux).IsPPT :=
  isPPT_dhMultiToDDHDistinguisher F (hQ.unary_add' (.const 1))
    (isPPT_dhMultiMultiDDHDistinguisher F descDecoder sidDecoder Q hQ hA hZ hcapA aux)

end ReductionCert

end Cslib.Crypto.Protocols.UC
