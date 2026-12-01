/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Strict-PPT certificates for the UC Diffie–Hellman simulator

This module certifies the dummy-adversary simulator `dhSim F` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Defs.lean` in the uniform strict-PPT
word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377 / #5293; static-corruption,
pull-based word model, not Definition 6 of [Canetti2020]).

Unlike a call-bounded query bound (which would require a global bound on
`(encNat (F.order d)).length` because `Machine.IsBounded` leaves oracle replies unconstrained),
`isPPT_dhSim` imposes **no** global descriptor or order bound (given a total polynomial-time
decoder `descDecoder : Decoder F.encDesc`): every `KeGroupStatus F` returned by `fkeGroup`'s
backdoor is truncated to `PPTParam.replyBound` bits before decoding through
`dhIdealNetPort F descDecoder`, so the binary encoded lengths of the decoded descriptor, group
order, reduced exponents, and generated public shares are all bounded by polynomials in
`PPTParam.replyBound` (with fair-coin exponent sampling cost also depending on `κ`), while any
corrupted party's `send w` payload is bounded by the incoming request word length.

Because `fauthDuplex (fun _ _ => true)` accepts arbitrary `send w` payloads and returns stored
slot words on `leak` / `recv`, `dhSim F` is not globally `Machine.IsReplyBounded` over arbitrary
pre-states. To certify `compSim (dhSim F) A` via `PPTCertificate.compOfReachable` without assuming
anything about `dhSim` or `compSim`, we state the structural predicate structure
`DhAdversaryAdmissible` solely in terms of `A`: reply-bound-independent state growth (`steady`)
plus a uniform polynomial-time computable upper bound `sendCap κ req` on duplex `send` payloads
emitted by `A`'s unlowered handler (`sends`). See `DhAdversaryAdmissible`'s docstring for the exact
classes of stateful and active adversaries excluded by these two clauses; the dummy adversary
satisfies them unconditionally (`dhAdversaryAdmissible_dummy`), so `dhDummyWitness_of_ddh` and
`dhSource_tests_dummy` in `Realize.lean` cover every strict-PPT environment unconditionally.
Removing this admissibility restriction for general adversaries is tracked in #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhAdversaryAdmissible`: structural admissibility structure on a
  real-world Diffie–Hellman adversary `A` (stating only properties of `A`, not `dhSim`).

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_dhSim`: `(dhSim F).IsPPT` over `dhIdealNetPort` and
  `dhRealNetPort`.
* `Cslib.Crypto.Protocols.UC.dhAdversaryAdmissible_dummy`: `dummyAdversary 2 DhRealQ (DhRealR F)`
  satisfies `DhAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_dhSim`: `compSim (dhSim F) A` is strict PPT for every
  `A` satisfying `DhAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Private step-computability helpers for `dhSim` -/

private def dhSimQTag : DhRealQ → Option Bool
  | .inl _ => none
  | .inr (.inl ()) => some false
  | .inr (.inr _) => some true

private def dhSimDefaultDup : RoutedNetQ 2 AuthInput DuplexBackdoor := .inr (.leak 0)

private def dhSimGetDup : DhRealQ → RoutedNetQ 2 AuthInput DuplexBackdoor
  | .inr (.inr a) => a
  | _ => dhSimDefaultDup

private theorem computable_dhSimQTag (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime dhSimQTag (dhRealNetPort F descDecoder).query
      (encFinite (Option Bool)) := by
  have hraw : ComputableInPolyTime (fun q : DhNetQ => dhSimQTag (.inr q))
      (dhRawNetPort F descDecoder).query (encFinite (Option Bool)) :=
    ((ComputableInPolyTime.sumElim (encA := encUnit) (encB := duplexNetPort.query)
        (.const (some false)) (.const (some true))).comp
      (ComputableInPolyTime.of_eq (f := id)
        fun q => (dhRawNetPort_query F descDecoder q).symm)).of_enc_eq fun q => by
      rcases q with ⟨⟩ | _ <;> rfl
  exact (ComputableInPolyTime.sumElim (.const none) hraw).of_enc_eq fun q => by
    rcases q with _ | (⟨⟩ | _) <;> rfl

private theorem computable_dhSimGetDup (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime dhSimGetDup (dhRealNetPort F descDecoder).query duplexNetPort.query := by
  have hraw : ComputableInPolyTime (fun q : DhNetQ => dhSimGetDup (.inr q))
      (dhRawNetPort F descDecoder).query duplexNetPort.query :=
    ((ComputableInPolyTime.sumElim (encA := encUnit) (encB := duplexNetPort.query)
        (.const dhSimDefaultDup) .id').comp
      (ComputableInPolyTime.of_eq (f := id)
        fun q => (dhRawNetPort_query F descDecoder q).symm)).of_enc_eq fun q => by
      rcases q with ⟨⟩ | _ <;> rfl
  exact (ComputableInPolyTime.sumElim (.const dhSimDefaultDup) hraw).of_enc_eq fun q => by
    rcases q with _ | (⟨⟩ | _) <;> rfl

private theorem isOraclePPTOn_optQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {lim : α → ℕ} {ob : α → Option KeBackdoor}
    (hlim : ComputableInPolyTime lim enc encUnary)
    (hob : ComputableInPolyTime ob enc (encOption (keBackdoorPort F descDecoder).query)) :
    IsOraclePPTOn enc encUnit (fun a => optQueryBackdoor F descDecoder (lim a) (ob a)) := by
  have hkb := (ComputableInPolyTime.optionGetD (keBackdoorPort F descDecoder).query).comp
    (hob.prod (.const KeBackdoor.status))
  have hword : ComputableInPolyTime
      (fun a => (dhIdealNetPort F descDecoder).query (.inr ((ob a).getD KeBackdoor.status)))
      enc encBits :=
    ((ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).query
      (keBackdoorPort F descDecoder).query).comp hkb).encoding_comp
  have hyes := (IsOraclePPTOn.query_take () hword hlim).map (.const (encOut := encUnit) ())
  have hno : IsOraclePPTOn (Operation := Unit) enc encUnit (fun _ => pure ()) :=
    (ComputableInPolyTime.const (encIn := enc) (encOut := encUnit) ()).isPPTOn.isOraclePPTOn
  refine (IsOraclePPTOn.cond hob.optionIsSome hyes hno).congr fun a σ o t => ?_
  cases h : ob a with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, optQueryBackdoor_none]
  | some b =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, optQueryBackdoor_some]

private theorem computable_dhSimParamReply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun raw : KeGroupNetR F =>
        (dhRealNetPort F descDecoder).reply (match raw with
          | .inl _ => .inr (.inl none)
          | .inr st => .inr (.inl (some st.desc))))
      (dhIdealNetPort F descDecoder).reply encBits := by
  have hdesc : ComputableInPolyTime KeGroupStatus.desc
      (keBackdoorPort F descDecoder).reply F.encDesc := by
    rw [keBackdoorPort_reply]
    exact encKeGroupStatus_desc_polyTime F .id'
  have hsome : ComputableInPolyTime
      (fun st : KeGroupStatus F => (Sum.inl (some st.desc) : DhNetR F))
      (keBackdoorPort F descDecoder).reply (dhRawNetPort F descDecoder).reply :=
    ((ComputableInPolyTime.sumInl (encOption F.encDesc) duplexNetPort.reply).comp
      ((ComputableInPolyTime.optionSome F.encDesc).comp hdesc)).of_enc_eq fun st =>
      dhRawNetPort_reply F descDecoder (.inl (some st.desc))
  exact (ComputableInPolyTime.sumElim
    (.const ((dhRealNetPort F descDecoder).reply (.inr (.inl none))))
    ((ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).reply
      (dhRawNetPort F descDecoder).reply).comp hsome).encoding_comp).of_enc_eq fun raw => by
    cases raw <;> rfl

private theorem computable_dhSimDuplexOut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun p : DhExps × RoutedNetR (List Bool) (Option (List Bool)) × DuplexState =>
        ((dhRealNetPort F descDecoder).reply (.inr (.inr p.2.1)),
          encDhSimState { exps := some p.1, auth := p.2.2 }))
      (encProd encDhExps (encProd duplexNetPort.reply encDuplexState))
      (encProd encBits encBits) := by
  let enc := encProd encDhExps (encProd duplexNetPort.reply encDuplexState)
  let P := DhExps × RoutedNetR (List Bool) (Option (List Bool)) × DuplexState
  have he : ComputableInPolyTime (fun p : P => p.1) enc encDhExps := by unfold enc P; fun_prop
  have hr : ComputableInPolyTime (fun p : P => p.2.1) enc duplexNetPort.reply := by
    unfold enc P; fun_prop
  have hd : ComputableInPolyTime (fun p : P => p.2.2) enc encDuplexState := by
    unfold enc P; fun_prop
  have hraw : ComputableInPolyTime (fun p : P => (Sum.inr p.2.1 : DhNetR F))
      enc (dhRawNetPort F descDecoder).reply :=
    ((ComputableInPolyTime.sumInr (encOption F.encDesc) duplexNetPort.reply).comp hr).of_enc_eq
      fun p => dhRawNetPort_reply F descDecoder (.inr p.2.1)
  have hrep := ((ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).reply
    (dhRawNetPort F descDecoder).reply).comp hraw).encoding_comp
  have hst := (encDhSimState_mk_polyTime ((ComputableInPolyTime.optionSome encDhExps).comp he)
    hd).encoding_comp
  exact hrep.prod hst

/-! ### Strict-PPT certificate for `dhSim` -/

private theorem dhSim_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dhSim F)
        (WordInterface.net (dhIdealNetPort F descDecoder))
        (WordInterface.net (dhRealNetPort F descDecoder))
        (fun _ _ => dhSimWordCodec) x.1 x.2.1 x.2.2) := by
  let realP := dhRealNetPort F descDecoder
  let idealP := dhIdealNetPort F descDecoder
  let X := PPTParam 2 × (Unit × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits := by
    unfold eX X encHandlerCall; fun_prop
  have hstW : ComputableInPolyTime (fun x : X => x.2.2) eX encBits := by
    unfold eX X encHandlerCall; fun_prop
  have hrb : ComputableInPolyTime (fun x : X => x.1.replyBound) eX encUnary := by
    unfold eX X encHandlerCall; fun_prop
  have hκ : ComputableInPolyTime (fun x : X => x.1.secParam) eX encUnary := by
    unfold eX X encHandlerCall; fun_prop
  have hC : ComputableInPolyTime (fun x : X => x.1.corrupted) eX (encFinite (Finset (Fin 2))) := by
    unfold eX X encHandlerCall; fun_prop
  have hq := realP.queryDecoder.computableInPolyTime.comp hreq
  have hs := dhSimStateDecoder.computableInPolyTime.comp hstW
  let getStatus (x : X) : WordOracleComp Unit (KeGroupNetR F) :=
    idealP.replyDecoder.decode <$>
      (List.take x.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), idealP.query (.inr .status)))
  have hgetStatus : IsOraclePPTOn eX idealP.reply getStatus :=
    (IsOraclePPTOn.query_take () (.const (idealP.query (.inr .status))) hrb).map
      idealP.replyDecoder.computableInPolyTime
  let defaultSt : KeGroupStatus F := { desc := descDecoder.decode [], req0 := false, req1 := false }
  let branch0 : X → WordOracleComp Unit (List Bool × List Bool) := fun x =>
    pure (realP.reply (.inl none), encDhSimState (dhSimStateDecoder.decode x.2.2))
  have hb0 : IsOraclePPTOn eX (encProd encBits encBits) branch0 :=
    ((ComputableInPolyTime.const (realP.reply (.inl none))).prod hs.encoding_comp)
      |>.isPPTOn.isOraclePPTOn
  let branch1 : X → WordOracleComp Unit (List Bool × List Bool) := fun x => do
    let raw ← getStatus x
    pure (realP.reply (match raw with
        | .inl _ => .inr (.inl none)
        | .inr st => .inr (.inl (some st.desc))),
      encDhSimState (dhSimStateDecoder.decode x.2.2))
  have hb1 : IsOraclePPTOn eX (encProd encBits encBits) branch1 :=
    (hgetStatus.map_with
      (f := fun (x : X) (raw : KeGroupNetR F) =>
        (realP.reply (match raw with
            | .inl _ => .inr (.inl none)
            | .inr st => .inr (.inl (some st.desc))),
          encDhSimState (dhSimStateDecoder.decode x.2.2)))
      (((computable_dhSimParamReply F descDecoder).comp
          (ComputableInPolyTime.snd eX idealP.reply)).prod
        (hs.encoding_comp.comp (ComputableInPolyTime.fst eX idealP.reply)))).congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [branch1, map_eq_bind_pure_comp]; rfl)
  let onStatus (xr : X × KeGroupNetR F) : WordOracleComp Unit (List Bool × List Bool) :=
    let x := xr.1
    let s := dhSimStateDecoder.decode x.2.2
    let a := dhSimGetDup (realP.queryDecoder.decode x.2.1.2)
    if xr.2.isRight then
      let st := xr.2.getRight?.getD defaultSt
      do
        let e ← ProbOracleComp.sample (dhResolveExps F x.1.secParam st.desc s.exps)
        let auth₁ := dhSyncAuth F x.1.corrupted st e { s.auth with secParam := x.1.secParam }
        let step := DuplexState.routed (fun _ _ => true) x.1.corrupted a auth₁
        let slots := dhFlushSlots F x.1.corrupted st.desc e step.2
        optQueryBackdoor F descDecoder x.1.replyBound slots.1
        optQueryBackdoor F descDecoder x.1.replyBound slots.2
        pure (realP.reply (.inr (.inr step.1)), encDhSimState { exps := some e, auth := step.2 })
    else
      pure (realP.reply (.inr (.inr (.inl none))), encDhSimState s)
  have honStatus : IsOraclePPTOn (encProd eX idealP.reply) (encProd encBits encBits) onStatus := by
    let eXR := encProd eX idealP.reply
    have hx := ComputableInPolyTime.fst eX idealP.reply
    have hr := ComputableInPolyTime.snd eX idealP.reply
    have hgetR := ComputableInPolyTime.sumGetRight? hr
    have hisR : ComputableInPolyTime (fun p : X × KeGroupNetR F => p.2.isRight) eXR encBool :=
      hgetR.optionIsSome.of_enc_eq fun p => by cases p.2 <;> rfl
    have hstVal : ComputableInPolyTime
        (fun p : X × KeGroupNetR F => p.2.getRight?.getD defaultSt) eXR
        (keBackdoorPort F descDecoder).reply :=
      (ComputableInPolyTime.optionGetD _).comp (hgetR.prod (.const defaultSt))
    have hstDesc : ComputableInPolyTime
        (fun p : X × KeGroupNetR F => (p.2.getRight?.getD defaultSt).desc) eXR F.encDesc := by
      have hstVal' : ComputableInPolyTime
          (fun p : X × KeGroupNetR F => p.2.getRight?.getD defaultSt) eXR (encKeGroupStatus F) := by
        simpa only [keBackdoorPort_reply] using hstVal
      exact encKeGroupStatus_desc_polyTime F hstVal'
    have hsx := hs.comp hx
    have hres : IsOraclePPTOn (Operation := Unit) eXR encDhExps (fun p =>
        ProbOracleComp.sample (dhResolveExps F p.1.1.secParam
          (p.2.getRight?.getD defaultSt).desc (dhSimStateDecoder.decode p.1.2.2).exps)) :=
      ((isPPTOn_dhResolveExps F).preprocess
        (((hκ.comp hx).prod hstDesc).prod (encDhSimState_exps_polyTime hsx))).isOraclePPTOn
    let eXRE := encProd eXR encDhExps
    let Q := (X × KeGroupNetR F) × DhExps
    have hxr := ComputableInPolyTime.fst eXR encDhExps
    have he := ComputableInPolyTime.snd eXR encDhExps
    have hsauth := encDhSimState_auth_polyTime (hsx.comp hxr)
    have hauth0 : ComputableInPolyTime
        (fun q : Q => ({ (dhSimStateDecoder.decode q.1.1.2.2).auth with
          secParam := q.1.1.1.secParam } : DuplexState)) eXRE encDuplexState :=
      encDuplexState_mk_polyTime (ComputableInPolyTime.unary_to_binary.comp ((hκ.comp hx).comp hxr))
        (encDuplexState_slot0_polyTime hsauth) (encDuplexState_slot1_polyTime hsauth)
    have hauth1 := (computable_dhSyncAuth F descDecoder).comp
      (((hC.comp hx).comp hxr).prod ((hstVal.comp hxr).prod (he.prod hauth0)))
    have hstep := computable_duplexRouted.comp
      (((hC.comp hx).comp hxr).prod
        (hauth1.prod (((computable_dhSimGetDup F descDecoder).comp hq).comp (hx.comp hxr))))
    have hstep2 := (ComputableInPolyTime.snd duplexNetPort.reply encDuplexState).comp hstep
    have hslots := (computable_dhFlushSlots F descDecoder).comp
      (((hC.comp hx).comp hxr).prod ((hstDesc.comp hxr).prod (he.prod hstep2)))
    have hq0 := isOraclePPTOn_optQueryBackdoor F descDecoder ((hrb.comp hx).comp hxr)
      ((ComputableInPolyTime.fst _ _).comp hslots)
    have hq1 := isOraclePPTOn_optQueryBackdoor F descDecoder ((hrb.comp hx).comp hxr)
      ((ComputableInPolyTime.snd _ _).comp hslots)
    let stepOf (q : Q) :=
      DuplexState.routed (fun _ _ => true) q.1.1.1.corrupted
        (dhSimGetDup (realP.queryDecoder.decode q.1.1.2.1.2))
        (dhSyncAuth F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt) q.2
          { (dhSimStateDecoder.decode q.1.1.2.2).auth with secParam := q.1.1.1.secParam })
    have hseq := hq0.bind_with
      (second := fun (q : Q) (_ : Unit) =>
        optQueryBackdoor F descDecoder q.1.1.1.replyBound
          (dhFlushSlots F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt).desc q.2
            (stepOf q).2).2)
      (hq1.preprocess (ComputableInPolyTime.fst eXRE encUnit))
    have hafter : IsOraclePPTOn eXRE (encProd encBits encBits) (fun q =>
        let slots := dhFlushSlots F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt).desc q.2
          (stepOf q).2
        do
          optQueryBackdoor F descDecoder q.1.1.1.replyBound slots.1
          optQueryBackdoor F descDecoder q.1.1.1.replyBound slots.2
          pure (realP.reply (.inr (.inr (stepOf q).1)),
            encDhSimState { exps := some q.2, auth := (stepOf q).2 })) :=
      (hseq.map_with
        (f := fun (q : Q) (_ : Unit) =>
          (realP.reply (.inr (.inr (stepOf q).1)),
            encDhSimState { exps := some q.2, auth := (stepOf q).2 }))
        (((computable_dhSimDuplexOut F descDecoder).comp (he.prod hstep)).comp
          (ComputableInPolyTime.fst eXRE encUnit))).congr fun _ _ o t =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
          simp only [map_eq_bind_pure_comp, bind_assoc]; rfl)
    have hno : IsOraclePPTOn (Operation := Unit) eXR (encProd encBits encBits) (fun p =>
        pure (realP.reply (.inr (.inr (.inl none))),
          encDhSimState (dhSimStateDecoder.decode p.1.2.2))) :=
      ((ComputableInPolyTime.const (realP.reply (.inr (.inr (.inl none))))).prod
        hsx.encoding_comp).isPPTOn.isOraclePPTOn
    exact IsOraclePPTOn.cond hisR (hres.bind_with hafter) hno
  let branches : Option Bool → X → WordOracleComp Unit (List Bool × List Bool)
    | none => branch0
    | some false => branch1
    | some true => fun x => getStatus x >>= fun raw => onStatus (x, raw)
  have hall := IsOraclePPTOn.finite_cases (branch := branches)
    ((computable_dhSimQTag F descDecoder).comp hq) fun c => by
    rcases c with _ | (_ | _)
    · exact hb0
    · exact hb1
    · exact hgetStatus.bind_with honStatus
  refine hall.congr fun x _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  rcases x with ⟨p, ⟨⟨⟩, req⟩, sw⟩
  change branches (dhSimQTag (realP.queryDecoder.decode req)) (p, ((), req), sw) =
    wordHandle (dhSim F) (WordInterface.net idealP) (WordInterface.net realP)
      (fun _ _ => dhSimWordCodec) p ((), req) sw
  unfold wordHandle
  dsimp only [WordInterface.net]
  generalize hqd : realP.queryDecoder.decode req = q
  rcases q with pQ | ⟨⟨⟩ | a⟩
  · simp only [branches, dhSimQTag, branch0, dhSim, dhSimWordCodec_enc, dhSimWordCodec_decode,
      StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    rfl
  · simp only [branches, dhSimQTag, branch1, getStatus, dhSim, dhSimWordCodec_enc,
      dhSimWordCodec_decode, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun w => ?_)
    simp only [pure_bind, Function.comp_apply]
    change _ = (fun result : DhRealR F × DhSimState =>
        (realP.reply result.1, encDhSimState result.2)) <$>
      ProbOracleComp.simulate ((WordInterface.net idealP).lowerQuery p.replyBound)
        (match idealP.replyDecoder.decode (List.take p.replyBound w) with
          | .inl _ => pure (.inr (.inl none), dhSimStateDecoder.decode sw)
          | .inr st => pure (.inr (.inl (some st.desc)), dhSimStateDecoder.decode sw))
    cases idealP.replyDecoder.decode (List.take p.replyBound w) <;> rfl
  · simp only [branches, dhSimQTag, onStatus, getStatus, dhSimGetDup, hqd, dhSim,
      dhSimWordCodec_enc, dhSimWordCodec_decode, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun w => ?_)
    simp only [pure_bind, Function.comp_apply]
    change _ = (fun result : DhRealR F × DhSimState =>
        (realP.reply result.1, encDhSimState result.2)) <$>
      ProbOracleComp.simulate ((WordInterface.net idealP).lowerQuery p.replyBound) _
    cases hraw : idealP.replyDecoder.decode (List.take p.replyBound w) with
    | inl _ => simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]; rfl
    | inr st =>
      simp only [Sum.isRight_inr, ↓reduceIte, Sum.getRight?_inr, Option.getD_some,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, map_eq_bind_pure_comp,
        bind_assoc]
      refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun e => ?_)
      have hcb := lowerWith_dhCallBackdoors_eq F descDecoder p.replyBound p.corrupted st.desc e
        (DuplexState.routed (fun _ _ => true) p.corrupted a
          (dhSyncAuth F p.corrupted st e
            { (dhSimStateDecoder.decode sw).auth with secParam := p.secParam })).2
      rw [ProbOracleComp.lowerWith] at hcb
      rw [hcb]
      simp only [ProbOracleComp.simulate_pure, pure_bind]
      exact (bind_assoc _ _ _).symm

private abbrev sendPred (mw : ℕ) : DhRealQ → Prop
  | .inr (.inr (.inl (_, .send w))) => w.length ≤ mw
  | _ => True

private theorem sendPred_decode_dhRealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) :
    sendPred req.length ((dhRealNetPort F descDecoder).queryDecoder.decode req) := by
  cases h : (dhRealNetPort F descDecoder).queryDecoder.decode req with
  | inl _ => trivial
  | inr r =>
    rcases r with _ | (⟨i, w | _⟩ | _)
    · trivial
    · exact length_send_le_of_decode_dhRealNetPort F descDecoder req i w h
    · trivial
    · trivial

private noncomputable def dhSimGrowth {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (mw : ℕ → List Bool → ℕ)
    (p : PPTParam 2) (req : List Bool) : ℕ :=
  6 * B.orderCap p.replyBound + 4 + 2 * p.secParam +
    6 * (max (B.shareCap p.replyBound) (mw p.secParam req) + 1)

private theorem polyBounded_dhSimGrowth {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (mw : ℕ → List Bool → ℕ)
    (hmw : ComputableInPolyTime (fun x : ℕ × List Bool => mw x.1 x.2)
      (encProd encUnary encBits) encUnary) :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => dhSimGrowth B mw pair.1 pair.2) := by
  let enc := encProd (encPPTParam 2) encBits
  have hκ : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam) enc
      encUnary := by unfold enc; fun_prop
  have hrb : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.replyBound) enc
      encUnary := by unfold enc; fun_prop
  have hreq : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.2) enc encBits := by
    unfold enc; fun_prop
  have hmw' := hmw.comp (hκ.prod hreq)
  have hdesc : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.descCap x.1.replyBound)
      enc encUnary := by unfold DhSimBounds.descCap; fun_prop
  have hord : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.orderCap x.1.replyBound)
      enc encUnary := by unfold DhSimBounds.orderCap; fun_prop
  have hsh : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.shareCap x.1.replyBound)
      enc encUnary := by unfold DhSimBounds.shareCap; fun_prop
  have hup : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        6 * B.orderCap x.1.replyBound + 4 + 2 * x.1.secParam +
          6 * (B.shareCap x.1.replyBound + mw x.1.secParam x.2 + 1)) enc encUnary := by fun_prop
  have hupP := hup.polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hupP
  exact hupP.mono fun x => by dsimp only [dhSimGrowth]; omega

private theorem dhSim_init_isPPTOn (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encPPTParam 2) encBits fun p =>
      dhSimWordCodec.enc <$> (dhSim F p.secParam p.corrupted).init := by
  have hκb : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hdup := encDuplexState_mk_polyTime hκb (.const ({} : AuthSlot)) (.const ({} : AuthSlot))
  have hinit := (encDhSimState_mk_polyTime (.const (none : Option DhExps)) hdup).encoding_comp
  exact hinit.isPPTOn.congr fun p => by
    simp only [dhSim, dhSimWordCodec_enc, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem dhSim_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (p : PPTParam 2) (request : Unit × List Bool)
    (s : (dhSim F p.secParam p.corrupted).State) (result : List Bool × List Bool)
    (hresult : result ∈ OracleComp.support
      (wordHandle (dhSim F) (WordInterface.net (dhIdealNetPort F descDecoder))
        (WordInterface.net (dhRealNetPort F descDecoder))
        (fun _ _ => dhSimWordCodec) p request (dhSimWordCodec.enc s))) :
    result.2.length ≤ (dhSimWordCodec.enc s).length +
      dhSimGrowth (mkDhSimBounds F descDecoder) (fun _ req => req.length) p request.2 := by
  unfold wordHandle at hresult
  dsimp only at hresult
  obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
  let sD : DhSimState := s
  have hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) p.replyBound
        (((dhSim F p.secParam p.corrupted).handle
          ((dhRealNetPort F descDecoder).queryDecoder.decode request.2)).run sD)) :=
    (dhSimWordCodec.decode_enc sD) ▸ hy0
  change (dhSimWordCodec.enc y.2).length ≤ (dhSimWordCodec.enc sD).length +
    dhSimGrowth (mkDhSimBounds F descDecoder) (fun _ req => req.length) p request.2
  rw [dhSimWordCodec_enc]
  exact length_encDhSimState_of_rel
    (dhSim_step_bounds (mkDhSimBounds F descDecoder) p request.2.length _
      (sendPred_decode_dhRealNetPort F descDecoder request.2) sD y hy).1

private noncomputable def dhSimCertificate (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    PPTCertificate (dhSim F)
      (WordInterface.net (dhIdealNetPort F descDecoder))
      (WordInterface.net (dhRealNetPort F descDecoder)) where
  codec _ _ := dhSimWordCodec
  init := dhSim_init_isPPTOn F
  handle := dhSim_handle_isOraclePPTOn F descDecoder
  normalize := (dhSimStateDecoder.computableInPolyTime.encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)).of_enc_eq fun _ => by
    simp only [Function.comp_apply, dhSimWordCodec_enc, dhSimWordCodec_decode]; rfl
  growth := dhSimGrowth (mkDhSimBounds F descDecoder) (fun _ req => req.length)
  growth_poly := polyBounded_dhSimGrowth (mkDhSimBounds F descDecoder) (fun _ req => req.length)
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))
  preserve := dhSim_preserve F descDecoder

/-- `dhSim F` is uniform strict PPT over `dhIdealNetPort F descDecoder` and
`dhRealNetPort F descDecoder` (static-corruption pull-based word model, #8377 / #5293). -/
theorem isPPT_dhSim (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    (dhSim F).IsPPT (dhIdealNetPort F descDecoder) (dhRealNetPort F descDecoder) :=
  ⟨dhSimCertificate F descDecoder⟩

/-! ### Composed simulator strict-PPT certificate under structural adversary admissibility -/

/-- Structural admissibility predicate for a real-world Diffie–Hellman adversary `A` relative to
`dhRealNetPort F descDecoder` and control port `control` (#8377 / #5293).

This condition constrains only `A` itself (it does not mention `dhSim` or `compSim`) and is used to
certify `compSim (dhSim F) A` against the parameter-free authenticated duplex channel
`fauthDuplex (fun _ _ => true)` via `PPTCertificate.compOfReachable`.

**Scope and excluded adversaries:**
* `steady` (per-activation additive state growth independent of `PPTParam.replyBound`) excludes
  stateful adversaries that store the sampled group description `d` or leaked peer shares across
  activations.
* `sends` (`QueriesSatisfy` on the unlowered handler quantified over all states `s` and all
  untruncated oracle replies) excludes even stateless active corrupted-party adversaries that read
  `d` and send `shareWord F d b` (when group-element encodings grow with `d`) or replay a leaked
  share `m`.

Note that `dhDummyWitness_of_ddh` and `dhSource_tests_dummy` in `Realize.lean` already cover every
strict-PPT environment `Z` and strict-PPT sampler `draw` unconditionally against `dummyAdversary`
(including active environments that observe `d` and inject corrupted shares). Removing this
admissibility restriction for general adversaries is tracked in #5293. -/
structure DhAdversaryAdmissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR) :
    Prop where
  /-- `A` admits a strict-PPT certificate whose per-activation additive state-growth bound does not
  increase with `PPTParam.replyBound` (matching `PPTCertificate.exists_steady_of_subsingleton`). -/
  steady : ∃ cert : PPTCertificate A (WordInterface.net (dhRealNetPort F descDecoder))
      (WordInterface.net control),
    ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
      cert.growth ⟨p.secParam, b, p.corrupted⟩ req ≤ cert.growth p req
  /-- Every duplex-channel `send w` query emitted by `A`'s unlowered handler on a decoded control
  request `req` (from any state `s` and under any untruncated oracle replies) has payload length at
  most `sendCap κ req` for a uniform polynomial-time computable `sendCap : ℕ → List Bool → ℕ`. -/
  sends : ∃ sendCap : ℕ → List Bool → ℕ,
    ComputableInPolyTime (fun x : ℕ × List Bool => sendCap x.1 x.2)
      (encProd encUnary encBits) encUnary ∧
    ∀ κ C (req : List Bool) (s : (A κ C).State),
      (((A κ C).handle (control.queryDecoder.decode req)).run s).QueriesSatisfy fun nq =>
        match nq with
        | .inr (.inr (.inl (_, .send w))) => w.length ≤ sendCap κ req
        | _ => True

/-- The dummy adversary satisfies `DhAdversaryAdmissible` unconditionally, with zero state growth
and `sendCap _ req := req.length`. -/
theorem dhAdversaryAdmissible_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    DhAdversaryAdmissible F descDecoder (dhRealNetPort F descDecoder)
      (dummyAdversary 2 DhRealQ (DhRealR F)) where
  steady := by
    obtain ⟨c⟩ := Adversary.isPPT_dummyAdversary 2 (dhRealNetPort F descDecoder)
    exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends :=
    ⟨fun _ req => req.length,
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits),
      fun _ _ req _ =>
        OracleComp.QueriesSatisfy.bind
          (OracleComp.QueriesSatisfy.query (sendPred_decode_dhRealNetPort F descDecoder req))
          (fun _ => OracleComp.QueriesSatisfy.pure _)⟩

private theorem dhSim_runFrom_repliesFit {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    {α σ : Type} (o : Unit × List Bool → StateT σ PMF (List Bool))
    (s0 s : DhSimState) (hrel : DhSimRel B p mw s0 s) (t : σ)
    (prog : ProbOracleComp (netSpec DhRealQ (DhRealR F)) α)
    (hqs : prog.QueriesSatisfy (sendPred mw)) :
    RepliesFitOn (dhSim F p.secParam p.corrupted)
      (WordInterface.net (dhIdealNetPort F descDecoder))
      (WordInterface.net (dhRealNetPort F descDecoder))
      p.replyBound
      (B.descCap p.replyBound + 2 * B.shareCap p.replyBound + mw +
        (encDhSimState s0).length + 5) o prog s t := by
  induction prog generalizing s t with
  | pure a =>
    let sM : (dhSim F p.secParam p.corrupted).State := s
    exact RepliesFitOn.pure a sM t
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hqs
    cases op with
    | inl k => exact .coin fun a => ih a s hrel t (hqs.2 a)
    | inr q =>
      have hstep (x : (DhRealR F × DhSimState) × σ)
          (hx : x ∈ (ProbOracleComp.runWith o
            (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder))
              p.replyBound (((dhSim F p.secParam p.corrupted).handle q).run s)) t).support) :=
        dhSim_step_bounds B p mw q hqs.1 s x.1 (ProbOracleComp.mem_support_of_mem o hx)
      have hmax := slotLen_le_of_rel hrel
      refine .query (fun x hx => ?_)
        (fun x hx => ih x.1.1 x.1.2 (hrel.trans (hstep x hx).1) x.2 (hqs.2 x.1.1))
      have hlen := (hstep x hx).2
      change ((dhRealNetPort F descDecoder).reply x.1.1).length ≤ _
      omega

private theorem dhSim_runFrom_support {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw L : ℕ)
    {α : Type} (s0 s : DhSimState) (hrel : DhSimRel B p mw s0 s)
    (hL : B.descCap p.replyBound + 2 * B.shareCap p.replyBound + mw +
      (encDhSimState s0).length + 5 ≤ L)
    (prog : ProbOracleComp (netSpec DhRealQ (DhRealR F)) α)
    (hqs : prog.QueriesSatisfy (sendPred mw))
    (x : α × DhSimState)
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) p.replyBound
        ((dhSim F p.secParam p.corrupted).runFrom prog s))) :
    x.1 ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhRealNetPort F descDecoder)) L prog) ∧
      DhSimRel B p mw s0 x.2 := by
  let iI := WordInterface.net (dhIdealNetPort F descDecoder)
  let iJ := WordInterface.net (dhRealNetPort F descDecoder)
  induction prog generalizing s x with
  | pure a =>
    change x ∈ OracleComp.support (pure (a, s) : WordOracleComp Unit _) at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], hrel⟩
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hqs
    cases op with
    | inl k =>
      let M := dhSim F p.secParam p.corrupted
      let sM : M.State := s
      have hrun : M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) sM =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u => M.runFrom (cont u) sM := by
        rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      have hx1 : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u =>
            (dhSim F p.secParam p.corrupted).runFrom (cont u) s)) :=
        hrun ▸ hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hx1
      obtain ⟨u, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hx1
      obtain ⟨hu', hrel'⟩ := ih u s hrel (hqs.2 u) x hu
      refine ⟨?_, hrel'⟩
      change x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample]
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨u, by simp [PMF.uniformOfFintype_apply], hu'⟩
    | inr q =>
      let M := dhSim F p.secParam p.corrupted
      let sM : M.State := s
      have hrun : M.runFrom (ProbOracleComp.query q >>= cont) sM =
          (M.handle q).run sM >>= fun y => M.runFrom (cont y.1) y.2 := by
        rw [Machine.runFrom_bind, Machine.runFrom_query]
      have hx1 : x ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
          (((dhSim F p.secParam p.corrupted).handle q).run s >>= fun y =>
            (dhSim F p.secParam p.corrupted).runFrom (cont y.1) y.2)) :=
        hrun ▸ hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hx1
      obtain ⟨y, hy, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx1
      obtain ⟨hstepRel, hstepLen⟩ := dhSim_step_bounds B p mw q hqs.1 s y hy
      have hmax := slotLen_le_of_rel hrel
      have hfit : (iJ.reply q y.1).length ≤ L := by
        change ((dhRealNetPort F descDecoder).reply y.1).length ≤ L
        omega
      obtain ⟨hout, hend⟩ := ih y.1 y.2 (hrel.trans hstepRel) (hqs.2 y.1) x hx'
      refine ⟨?_, hend⟩
      change x.1 ∈ OracleComp.support
        (ProbOracleComp.lowerWith iJ L (ProbOracleComp.query q >>= cont))
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨y.1, WordInterface.mem_support_lowerWith_query iJ q y.1 L hfit, hout⟩

/-- Every adversary `A` satisfying `DhAdversaryAdmissible` yields a uniform strict-PPT composed
simulator `compSim (dhSim F) A` over `dhIdealNetPort F descDecoder` and `control`
(static-corruption pull-based word model, #8377 / #5293). -/
theorem isPPT_compSim_dhSim (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    (hA : DhAdversaryAdmissible F descDecoder control A) :
    (compSim (dhSim F) A).IsPPT (dhIdealNetPort F descDecoder) control := by
  obtain ⟨a, hsteady⟩ := hA.steady
  obtain ⟨sendCap, hsendPoly, hsend⟩ := hA.sends
  let d := dhSimCertificate F descDecoder
  let B := mkDhSimBounds F descDecoder
  let iE := WordInterface.net control
  let X := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let cap (x : X) : ℕ :=
    B.descCap x.1.replyBound + 2 * B.shareCap x.1.replyBound +
      sendCap x.1.secParam x.2.1.2 +
      (encDhSimState (dhSimStateDecoder.decode (dropDelimited x.2.2))).length + 5
  have hcap : ComputableInPolyTime cap eX encUnary := by
    have hκ : ComputableInPolyTime (fun x : X => x.1.secParam) eX encUnary := by
      unfold eX X encHandlerCall; fun_prop
    have hrb : ComputableInPolyTime (fun x : X => x.1.replyBound) eX encUnary := by
      unfold eX X encHandlerCall; fun_prop
    have hreq : ComputableInPolyTime (fun x : X => x.2.1.2) eX encBits := by
      unfold eX X encHandlerCall; fun_prop
    have hsw : ComputableInPolyTime (fun x : X => x.2.2) eX encBits := by
      unfold eX X encHandlerCall; fun_prop
    have hsdLen := ComputableInPolyTime.length_bits.comp
      (dhSimStateDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.dropDelimited.comp hsw))
    have hsc := hsendPoly.comp (hκ.prod hreq)
    have hdc : ComputableInPolyTime (fun x : X => B.descCap x.1.replyBound) eX encUnary := by
      unfold DhSimBounds.descCap; fun_prop
    have hsh : ComputableInPolyTime (fun x : X => B.shareCap x.1.replyBound) eX encUnary := by
      unfold DhSimBounds.shareCap; fun_prop
    unfold cap
    fun_prop
  let base (p : PPTParam 2) : PPTParam 2 := ⟨p.secParam, 0, p.corrupted⟩
  let growth (p : PPTParam 2) (req : List Bool) : ℕ :=
    2 * a.growth (base p) req + dhSimGrowth B sendCap p req
  have hgrowth : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => growth pair.1 pair.2) := by
    let enc := encProd (encPPTParam 2) encBits
    have hbase : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => (base x.1, x.2)) enc enc :=
      by unfold base enc; fun_prop
    have haG : PolyBounded (fun x => (enc x).length) (fun x => 2 * a.growth (base x.1) x.2) :=
      (PolyBounded.const 2).mul (a.growth_poly.comp hbase.polyBounded_length)
    exact haG.add (polyBounded_dhSimGrowth B sendCap hsendPoly)
  refine ⟨PPTCertificate.compOfReachable a d cap hcap ?_ growth hgrowth ?_⟩
  · intro ⟨p, ⟨_, req⟩, sw⟩ _ o t
    have hsd : (d.codec p.secParam p.corrupted).decode (dropDelimited sw) =
        dhSimStateDecoder.decode (dropDelimited sw) :=
      congrFun dhSimWordCodec_decode (dropDelimited sw)
    change RepliesFitOn _ _ _ _ _ _ _ ((d.codec p.secParam p.corrupted).decode (dropDelimited sw)) t
    rw [hsd]
    exact dhSim_runFrom_repliesFit B p (sendCap p.secParam req) o _ _ (DhSimRel.refl _ _ _ _) t _
      (hsend p.secParam p.corrupted req _)
  · intro p req st codec w r hr
    let q := iE.decodeQuery req.1 req.2
    simp only [w, codec, wordHandle, Machine.comp, StateT.run,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hr
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    erw [WordCodec.decode_enc] at hv
    let L := B.descCap p.replyBound + 2 * B.shareCap p.replyBound +
      sendCap p.secParam req.2 + (encDhSimState st.2).length + 5
    have hleaf := dhSim_runFrom_support B p (sendCap p.secParam req.2) L st.2 st.2
      (DhSimRel.refl _ _ _ _) le_rfl (((A p.secParam p.corrupted).handle q).run st.1)
      (hsend p.secParam p.corrupted req.2 st.1) v hv
    have hcaller := a.preserve ⟨p.secParam, L, p.corrupted⟩ req st.1
      (iE.reply q v.1.1, (a.codec p.secParam p.corrupted).enc v.1.2) (by
        unfold wordHandle
        rw [WordCodec.decode_enc]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨v.1, hleaf.1, rfl⟩)
    have hstLe := hsteady (base p) L req.2
    have hcallee := length_encDhSimState_of_rel hleaf.2
    have henc' (t1 : (A p.secParam p.corrupted).State) (t2 : DhSimState) :
        ((a.codec.comp d.codec p.secParam p.corrupted).enc (t1, t2)).length =
          2 * ((a.codec p.secParam p.corrupted).enc t1).length + 1 + (encDhSimState t2).length := by
      have hlp := @length_encProd _ _ (a.codec p.secParam p.corrupted).enc
        (d.codec p.secParam p.corrupted).enc (t1, t2)
      have h2 : (d.codec p.secParam p.corrupted).enc t2 = encDhSimState t2 :=
        DFunLike.congr_fun dhSimWordCodec_enc t2
      exact hlp.trans (congrArg (fun x =>
        2 * ((a.codec p.secParam p.corrupted).enc t1).length + 1 + x.length) h2)
    have hlhs := henc' v.1.2 v.2
    have hrhs := henc' st.1 st.2
    change ((a.codec.comp d.codec p.secParam p.corrupted).enc (v.1.2, v.2)).length ≤
      ((a.codec.comp d.codec p.secParam p.corrupted).enc (st.1, st.2)).length + growth p req.2
    dsimp only [growth, dhSimGrowth]
    dsimp only [base] at hstLe ⊢
    change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length +
        a.growth ⟨p.secParam, L, p.corrupted⟩ req.2 at hcaller
    omega

end Cslib.Crypto.Protocols.UC
