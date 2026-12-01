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
`dhSimCertificate` imposes **no** global descriptor or order bound (given a total polynomial-time
decoder `descDecoder : Decoder F.encDesc`): every `KeGroupStatus F` returned by `fkeGroup`'s
backdoor is truncated to `PPTParam.replyBound` bits before decoding through
`dhIdealNetPort F descDecoder`, so the binary encoded lengths of the decoded descriptor, group
order, reduced exponents, and generated public shares are all bounded by polynomials in
`PPTParam.replyBound` (with fair-coin exponent sampling cost also depending on `κ`), while any
corrupted party's `send w` payload is bounded by the incoming request word length.

Because `fauthDuplex (fun _ _ => true)` accepts arbitrary `send w` payloads and returns stored
slot words on `leak` / `recv`, `dhSim F` is not globally `Machine.IsReplyBounded` over arbitrary
pre-states. To certify `compSim (dhSim F) A` via `PPTCertificate.compOfReachable` without assuming
anything about `dhSim` or `compSim`, we state the structural predicate `DhAdversaryAdmissible`
solely in terms of `A`: reply-bound-independent state growth plus a uniform polynomial-time
computable upper bound `sendCap κ req` on duplex `send` payloads emitted by `A`. The dummy
adversary satisfies this predicate unconditionally (`dhAdversaryAdmissible_dummy`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhSimCertificate`: strict-PPT `PPTCertificate` for `dhSim F` over
  `dhIdealNetPort` and `dhRealNetPort` (given a total polynomial-time `descDecoder`; no global
  order bound).
* `Cslib.Crypto.Protocols.UC.DhAdversaryAdmissible`: structural admissibility predicate on a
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

/-! ### Strict-PPT certificate for `dhSim` -/

private theorem dhSim_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encPair encBits encBits)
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
  have hq : ComputableInPolyTime (fun x : X => realP.queryDecoder.decode x.2.1.2) eX
      realP.query := realP.queryDecoder.computableInPolyTime.comp hreq
  have hs : ComputableInPolyTime (fun x : X => dhSimStateDecoder.decode x.2.2) eX
      encDhSimState := dhSimStateDecoder.computableInPolyTime.comp hstW
  let qTag : DhRealQ → Option Bool
    | .inl _ => none
    | .inr (.inl ()) => some false
    | .inr (.inr _) => some true
  have htag : ComputableInPolyTime (fun x : X => qTag (realP.queryDecoder.decode x.2.1.2)) eX
      (encFinite (Option Bool)) := by
    have hraw : ComputableInPolyTime (fun q : DhNetQ => qTag (.inr q))
        (dhRawNetPort F descDecoder).query (encFinite (Option Bool)) :=
      ((ComputableInPolyTime.sumElim
          (encA := encUnit) (encB := duplexNetPort.query)
          (ComputableInPolyTime.const (some false)) (ComputableInPolyTime.const (some true))).comp
        (ComputableInPolyTime.of_eq (f := id)
          fun q => (dhRawNetPort_query F descDecoder q).symm)).of_enc_eq fun q => by
        rcases q with ⟨⟩ | _ <;> rfl
    have ht : ComputableInPolyTime qTag realP.query (encFinite (Option Bool)) :=
      (ComputableInPolyTime.sumElim (.const none) hraw).of_enc_eq fun q => by
        rcases q with _ | (⟨⟩ | _) <;> rfl
    exact ht.comp hq
  let getStatus (x : X) : WordOracleComp Unit (KeGroupNetR F) :=
    idealP.replyDecoder.decode <$>
      (List.take x.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), idealP.query (.inr .status)))
  have hgetStatus : IsOraclePPTOn eX idealP.reply getStatus :=
    (IsOraclePPTOn.query_take () (.const (idealP.query (.inr .status))) hrb).map
      idealP.replyDecoder.computableInPolyTime
  let defaultSt : KeGroupStatus F := { desc := descDecoder.decode [], req0 := false, req1 := false }
  let defaultDup : RoutedNetQ 2 AuthInput DuplexBackdoor := .inr (.leak 0)
  let getDup : DhRealQ → RoutedNetQ 2 AuthInput DuplexBackdoor
    | .inr (.inr a) => a
    | _ => defaultDup
  have hdup : ComputableInPolyTime (fun x : X => getDup (realP.queryDecoder.decode x.2.1.2)) eX
      duplexNetPort.query := by
    have hraw : ComputableInPolyTime (fun q : DhNetQ => getDup (.inr q))
        (dhRawNetPort F descDecoder).query duplexNetPort.query :=
      ((ComputableInPolyTime.sumElim (encA := encUnit) (encB := duplexNetPort.query)
          (.const defaultDup) ComputableInPolyTime.id').comp
        (ComputableInPolyTime.of_eq (f := id)
          fun q => (dhRawNetPort_query F descDecoder q).symm)).of_enc_eq fun q => by
        rcases q with ⟨⟩ | _ <;> rfl
    have hd : ComputableInPolyTime getDup realP.query duplexNetPort.query :=
      (ComputableInPolyTime.sumElim (.const defaultDup) hraw).of_enc_eq fun q => by
        rcases q with _ | (⟨⟩ | _) <;> rfl
    exact hd.comp hq
  let branch0 : X → WordOracleComp Unit (List Bool × List Bool) := fun x =>
    pure (realP.reply (.inl none), encDhSimState (dhSimStateDecoder.decode x.2.2))
  have hb0 : IsOraclePPTOn eX (encPair encBits encBits) branch0 :=
    ((ComputableInPolyTime.const (realP.reply (.inl none))).prod hs.encoding_comp)
      |>.isPPTOn.isOraclePPTOn
  let branch1 : X → WordOracleComp Unit (List Bool × List Bool) := fun x => do
    let raw ← getStatus x
    match raw with
    | .inl _ =>
      pure (realP.reply (.inr (.inl none)), encDhSimState (dhSimStateDecoder.decode x.2.2))
    | .inr st =>
      pure (realP.reply (.inr (.inl (some st.desc))),
        encDhSimState (dhSimStateDecoder.decode x.2.2))
  have hb1 : IsOraclePPTOn eX (encPair encBits encBits) branch1 := by
    have hsomeDesc : ComputableInPolyTime
        (fun st : KeGroupStatus F => (Sum.inl (some st.desc) : DhNetR F))
        (keBackdoorPort F descDecoder).reply (dhRawNetPort F descDecoder).reply :=
      ((ComputableInPolyTime.sumInl (encOption F.encDesc) duplexNetPort.reply).comp
        ((ComputableInPolyTime.optionSome F.encDesc).comp
          (computable_statusDesc F descDecoder))).of_enc_eq fun st =>
        dhRawNetPort_reply F descDecoder (.inl (some st.desc))
    have hrep : ComputableInPolyTime
        (fun raw : KeGroupNetR F =>
          realP.reply (match raw with
            | .inl _ => .inr (.inl none)
            | .inr st => .inr (.inl (some st.desc)))) idealP.reply encBits :=
      (ComputableInPolyTime.sumElim
        (.const (realP.reply (.inr (.inl none))))
        ((ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).reply
          (dhRawNetPort F descDecoder).reply).comp hsomeDesc).encoding_comp).of_enc_eq fun raw => by
        cases raw <;> rfl
    refine (hgetStatus.map_with
      (f := fun (x : X) (raw : KeGroupNetR F) =>
        (realP.reply (match raw with
          | .inl _ => .inr (.inl none)
          | .inr st => .inr (.inl (some st.desc))),
          encDhSimState (dhSimStateDecoder.decode x.2.2)))
      ((hrep.comp (ComputableInPolyTime.snd eX idealP.reply)).prod
        (hs.encoding_comp.comp (ComputableInPolyTime.fst eX idealP.reply)))).congr
      fun x σ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [branch1, map_eq_bind_pure_comp]
    exact congrArg (getStatus x >>= ·) (funext fun r => by cases r <;> rfl)
  have mkOptQuery : ∀ {α : Type} {enc : α ↪ List Bool}
      (lim : α → ℕ) (ob : α → Option KeBackdoor),
      ComputableInPolyTime lim enc encUnary →
      ComputableInPolyTime ob enc (encOption (keBackdoorPort F descDecoder).query) →
      IsOraclePPTOn enc encUnit (fun a => optQueryBackdoor F descDecoder (lim a) (ob a)) := by
    intro α enc lim ob hlim hob
    have hkb : ComputableInPolyTime (fun a => (ob a).getD KeBackdoor.status) enc
        (keBackdoorPort F descDecoder).query :=
      (ComputableInPolyTime.optionGetD (keBackdoorPort F descDecoder).query).comp
        (hob.prod (.const KeBackdoor.status))
    have hword : ComputableInPolyTime
        (fun a => idealP.query (.inr ((ob a).getD KeBackdoor.status))) enc encBits :=
      ((ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).query
        (keBackdoorPort F descDecoder).query).comp hkb).encoding_comp
    have hyes : IsOraclePPTOn enc encUnit (fun a =>
        (fun _ => ()) <$> (List.take (lim a) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), idealP.query (.inr ((ob a).getD KeBackdoor.status))))) :=
      (IsOraclePPTOn.query_take () hword hlim).map (.const ())
    have hno : IsOraclePPTOn (Operation := Unit) enc encUnit (fun _ => pure ()) :=
      (ComputableInPolyTime.const (encIn := enc) (encOut := encUnit) ()).isPPTOn.isOraclePPTOn
    refine (IsOraclePPTOn.cond hob.optionIsSome hyes hno).congr fun a σ o t => ?_
    cases h : ob a with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, optQueryBackdoor_none]
    | some b =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, optQueryBackdoor_some]
      rfl
  let onStatus (xr : X × KeGroupNetR F) : WordOracleComp Unit (List Bool × List Bool) :=
    let x := xr.1
    let s := dhSimStateDecoder.decode x.2.2
    let a := getDup (realP.queryDecoder.decode x.2.1.2)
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
  have honStatus : IsOraclePPTOn (encPair eX idealP.reply) (encPair encBits encBits) onStatus := by
    let eXR := encPair eX idealP.reply
    have hx : ComputableInPolyTime (fun p : X × KeGroupNetR F => p.1) eXR eX :=
      ComputableInPolyTime.fst eX idealP.reply
    have hr : ComputableInPolyTime (fun p : X × KeGroupNetR F => p.2) eXR idealP.reply :=
      ComputableInPolyTime.snd eX idealP.reply
    have hgetR := ComputableInPolyTime.sumGetRight? hr
    have hisR : ComputableInPolyTime (fun p : X × KeGroupNetR F => p.2.isRight) eXR encBool :=
      hgetR.optionIsSome.of_enc_eq fun p => by cases p.2 <;> rfl
    have hstVal : ComputableInPolyTime
        (fun p : X × KeGroupNetR F => p.2.getRight?.getD defaultSt) eXR
        (keBackdoorPort F descDecoder).reply :=
      (ComputableInPolyTime.optionGetD _).comp (hgetR.prod (.const defaultSt))
    have hsexps : ComputableInPolyTime
        (fun p : X × KeGroupNetR F => (dhSimStateDecoder.decode p.1.2.2).exps) eXR
        (encOption encDhExps) :=
      ((ComputableInPolyTime.fst (encOption encDhExps) encDuplexState).comp
        (ComputableInPolyTime.of_eq (f := fun s : DhSimState => (s.exps, s.auth))
          fun _ => rfl)).comp (hs.comp hx)
    have hsauth : ComputableInPolyTime
        (fun p : X × KeGroupNetR F => (dhSimStateDecoder.decode p.1.2.2).auth) eXR
        encDuplexState :=
      ((ComputableInPolyTime.snd (encOption encDhExps) encDuplexState).comp
        (ComputableInPolyTime.of_eq (f := fun s : DhSimState => (s.exps, s.auth))
          fun _ => rfl)).comp (hs.comp hx)
    have hres : IsOraclePPTOn (Operation := Unit) eXR encDhExps (fun p =>
        ProbOracleComp.sample (dhResolveExps F p.1.1.secParam
          (p.2.getRight?.getD defaultSt).desc (dhSimStateDecoder.decode p.1.2.2).exps)) :=
      ((isPPTOn_dhResolveExps F).preprocess
        (((hκ.comp hx).prod ((computable_statusDesc F descDecoder).comp hstVal)).prod hsexps))
        |>.isOraclePPTOn
    let eXRE := encPair eXR encDhExps
    let Q := (X × KeGroupNetR F) × DhExps
    have hxr : ComputableInPolyTime (fun q : Q => q.1) eXRE eXR :=
      ComputableInPolyTime.fst eXR encDhExps
    have he : ComputableInPolyTime (fun q : Q => q.2) eXRE encDhExps :=
      ComputableInPolyTime.snd eXR encDhExps
    have hκBin : ComputableInPolyTime (fun q : Q => q.1.1.1.secParam) eXRE encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((hκ.comp hx).comp hxr)
    have hauth0 : ComputableInPolyTime
        (fun q : Q => ({ (dhSimStateDecoder.decode q.1.1.2.2).auth with
          secParam := q.1.1.1.secParam } : DuplexState)) eXRE encDuplexState :=
      computable_mkDuplex hκBin
        (computable_duplexSlot0.comp (hsauth.comp hxr))
        (computable_duplexSlot1.comp (hsauth.comp hxr))
    let stepOf (q : Q) :=
      DuplexState.routed (fun _ _ => true) q.1.1.1.corrupted
        (getDup (realP.queryDecoder.decode q.1.1.2.1.2))
        (dhSyncAuth F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt) q.2
          { (dhSimStateDecoder.decode q.1.1.2.2).auth with secParam := q.1.1.1.secParam })
    have hauth1 := (computable_dhSyncAuth F descDecoder).comp
      (((hC.comp hx).comp hxr).prod ((hstVal.comp hxr).prod (he.prod hauth0)))
    have hstep : ComputableInPolyTime stepOf eXRE (encPair duplexNetPort.reply encDuplexState) :=
      computable_duplexRouted.comp
        (((hC.comp hx).comp hxr).prod (hauth1.prod ((hdup.comp hx).comp hxr)))
    have hstep1 := (ComputableInPolyTime.fst duplexNetPort.reply encDuplexState).comp hstep
    have hstep2 := (ComputableInPolyTime.snd duplexNetPort.reply encDuplexState).comp hstep
    have hslots := (computable_dhFlushSlots F descDecoder).comp
      (((hC.comp hx).comp hxr).prod
        (((computable_statusDesc F descDecoder).comp (hstVal.comp hxr)).prod (he.prod hstep2)))
    have hq0 := mkOptQuery (fun q : Q => q.1.1.1.replyBound)
      (fun q => (dhFlushSlots F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt).desc q.2
        (stepOf q).2).1)
      ((hrb.comp hx).comp hxr) ((ComputableInPolyTime.fst _ _).comp hslots)
    have hq1 := mkOptQuery (fun q : Q => q.1.1.1.replyBound)
      (fun q => (dhFlushSlots F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt).desc q.2
        (stepOf q).2).2)
      ((hrb.comp hx).comp hxr) ((ComputableInPolyTime.snd _ _).comp hslots)
    have hrawRep : ComputableInPolyTime (fun q : Q => (Sum.inr (stepOf q).1 : DhNetR F))
        eXRE (dhRawNetPort F descDecoder).reply :=
      ((ComputableInPolyTime.sumInr (encOption F.encDesc) duplexNetPort.reply).comp hstep1)
        |>.of_enc_eq fun q => dhRawNetPort_reply F descDecoder (.inr (stepOf q).1)
    have houtRep : ComputableInPolyTime (fun q : Q => realP.reply (.inr (.inr (stepOf q).1)))
        eXRE encBits :=
      ((ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).reply
        (dhRawNetPort F descDecoder).reply).comp hrawRep).encoding_comp
    have houtSt : ComputableInPolyTime
        (fun q : Q => encDhSimState { exps := some q.2, auth := (stepOf q).2 }) eXRE encBits :=
      (((ComputableInPolyTime.optionSome encDhExps).comp he).prod hstep2).encoding_comp
        |>.of_enc_eq fun _ => rfl
    have hafter : IsOraclePPTOn eXRE (encPair encBits encBits) (fun q =>
        let slots := dhFlushSlots F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt).desc q.2
          (stepOf q).2
        do
          optQueryBackdoor F descDecoder q.1.1.1.replyBound slots.1
          optQueryBackdoor F descDecoder q.1.1.1.replyBound slots.2
          pure (realP.reply (.inr (.inr (stepOf q).1)),
            encDhSimState { exps := some q.2, auth := (stepOf q).2 })) := by
      have hseq := hq0.bind_with
        (second := fun (q : Q) (_ : Unit) =>
          optQueryBackdoor F descDecoder q.1.1.1.replyBound
            (dhFlushSlots F q.1.1.1.corrupted (q.1.2.getRight?.getD defaultSt).desc q.2
              (stepOf q).2).2)
        (hq1.preprocess (ComputableInPolyTime.fst eXRE encUnit))
      refine (hseq.map_with
        (f := fun (q : Q) (_ : Unit) =>
          (realP.reply (.inr (.inr (stepOf q).1)),
            encDhSimState { exps := some q.2, auth := (stepOf q).2 }))
        ((houtRep.prod houtSt).comp (ComputableInPolyTime.fst eXRE encUnit))).congr
        fun q σ o t => ?_
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [map_eq_bind_pure_comp, bind_assoc]
      rfl
    have hno : IsOraclePPTOn (Operation := Unit) eXR (encPair encBits encBits) (fun p =>
        pure (realP.reply (.inr (.inr (.inl none))),
          encDhSimState (dhSimStateDecoder.decode p.1.2.2))) :=
      ((ComputableInPolyTime.const (realP.reply (.inr (.inr (.inl none))))).prod
        (hs.encoding_comp.comp hx)).isPPTOn.isOraclePPTOn
    exact IsOraclePPTOn.cond hisR (hres.bind_with hafter) hno
  let branches : Option Bool → X → WordOracleComp Unit (List Bool × List Bool)
    | none => branch0
    | some false => branch1
    | some true => fun x => getStatus x >>= fun raw => onStatus (x, raw)
  have hall := IsOraclePPTOn.finite_cases (branch := branches) htag fun c => by
    rcases c with _ | (_ | _)
    · exact hb0
    · exact hb1
    · exact hgetStatus.bind_with honStatus
  refine hall.congr fun x σ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  rcases x with ⟨p, ⟨⟨⟩, req⟩, sw⟩
  change branches (qTag (realP.queryDecoder.decode req)) (p, ((), req), sw) =
    wordHandle (dhSim F) (WordInterface.net idealP) (WordInterface.net realP)
      (fun _ _ => dhSimWordCodec) p ((), req) sw
  unfold wordHandle
  dsimp only [WordInterface.net]
  generalize hqd : realP.queryDecoder.decode req = q
  rcases q with pQ | ⟨⟨⟩ | a⟩
  · simp only [branches, qTag, branch0, dhSim, dhSimWordCodec_enc, dhSimWordCodec_decode,
      StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    rfl
  · simp only [branches, qTag, branch1, getStatus, dhSim, dhSimWordCodec_enc, dhSimWordCodec_decode,
      StateT.run, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_eq_bind_pure_comp, bind_assoc]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun w => ?_)
    simp only [pure_bind, Function.comp_apply]
    change _ = (fun result : DhRealR F × DhSimState =>
        (realP.reply result.1, encDhSimState result.2)) <$>
      ProbOracleComp.simulate ((WordInterface.net idealP).lowerQuery p.replyBound)
        (match idealP.replyDecoder.decode (List.take p.replyBound w) with
          | .inl _ => pure (.inr (.inl none), dhSimStateDecoder.decode sw)
          | .inr st => pure (.inr (.inl (some st.desc)), dhSimStateDecoder.decode sw))
    cases idealP.replyDecoder.decode (List.take p.replyBound w) <;> rfl
  · simp only [branches, qTag, onStatus, getStatus, getDup, hqd, dhSim, dhSimWordCodec_enc,
      dhSimWordCodec_decode, StateT.run, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun w => ?_)
    simp only [pure_bind, Function.comp_apply]
    change _ = (fun result : DhRealR F × DhSimState =>
        (realP.reply result.1, encDhSimState result.2)) <$>
      ProbOracleComp.simulate ((WordInterface.net idealP).lowerQuery p.replyBound) _
    cases hraw : idealP.replyDecoder.decode (List.take p.replyBound w) with
    | inl _ =>
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      rfl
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

/-- Uniform strict-PPT certificate (`PPTCertificate`) for the Diffie–Hellman dummy-adversary
simulator `dhSim F` over `dhIdealNetPort F descDecoder` and `dhRealNetPort F descDecoder` in the
static-corruption pull-based word model (#8377 / #5293; not Definition 6 of [Canetti2020]), given
a total polynomial-time decoder `descDecoder : Decoder F.encDesc`.

No global bound on `F.order d` is assumed: per-activation oracle replies are truncated to
`PPTParam.replyBound` bits before decoding, so the binary encoded lengths of the decoded
descriptor, group order, reduced exponents, and generated public shares are all bounded by
polynomials in `PPTParam.replyBound` (with fair-coin sampling cost also depending on `κ`), while
any corrupted `send w` payload is bounded by the incoming request word length. -/
noncomputable def dhSimCertificate (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    PPTCertificate (dhSim F)
      (WordInterface.net (dhIdealNetPort F descDecoder))
      (WordInterface.net (dhRealNetPort F descDecoder)) := by
  let B := mkDhSimBounds F descDecoder
  let growth (p : PPTParam 2) (req : List Bool) : ℕ :=
    6 * B.orderCap p.replyBound + 4 + 2 * p.secParam +
      3 * (max (B.shareCap p.replyBound) req.length + 1)
  have hgrowth : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encPair (encPPTParam 2) encBits pair).length)
      (fun pair => growth pair.1 pair.2) := by
    let enc := encPair (encPPTParam 2) encBits
    have hκ : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam) enc
        encUnary := by unfold enc; fun_prop
    have hrb : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.replyBound) enc
        encUnary := by unfold enc; fun_prop
    have hrl : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.2.length) enc
        encUnary := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
    have hdesc : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.descCap x.1.replyBound)
        enc encUnary := by unfold DhSimBounds.descCap; fun_prop
    have hord : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.orderCap x.1.replyBound)
        enc encUnary := by unfold DhSimBounds.orderCap; fun_prop
    have hsh : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.shareCap x.1.replyBound)
        enc encUnary := by unfold DhSimBounds.shareCap; fun_prop
    have hup : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          6 * B.orderCap x.1.replyBound + 4 + 2 * x.1.secParam +
            3 * (B.shareCap x.1.replyBound + x.2.length + 1)) enc encUnary := by fun_prop
    have hupP := hup.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hupP
    exact hupP.mono fun x => by dsimp only [growth]; omega
  refine
    { codec := fun _ _ => dhSimWordCodec
      init := ?_
      handle := dhSim_handle_isOraclePPTOn F descDecoder
      normalize := (dhSimStateDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits)).of_enc_eq fun x => by
        simp only [Function.comp_apply, dhSimWordCodec_enc, dhSimWordCodec_decode]
        rfl
      growth := growth
      growth_poly := hgrowth
      preserve := ?_ }
  · have hinit : ComputableInPolyTime
        (fun p : PPTParam 2 => encDhSimState { auth := { secParam := p.secParam } })
        (encPPTParam 2) encBits := by
      have hκb : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hdup := computable_mkDuplex hκb (.const ({} : AuthSlot)) (.const ({} : AuthSlot))
      exact (((ComputableInPolyTime.const (none : Option DhExps)).prod hdup).encoding_comp)
        |>.of_enc_eq fun _ => rfl
    exact hinit.isPPTOn.congr fun p => by
      simp only [dhSim, dhSimWordCodec_enc, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
  · intro p request s result hresult
    unfold wordHandle at hresult
    dsimp only at hresult
    obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    let sD : DhSimState := s
    let P : DhSimState → Prop := fun t =>
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) p.replyBound
          (((dhSim F p.secParam p.corrupted).handle
            ((WordInterface.net (dhRealNetPort F descDecoder)).decodeQuery request.1 request.2)).run
              t))
    have hy : P sD :=
      (dhSimWordCodec.decode_enc sD) ▸ (hy0 : P (dhSimWordCodec.decode (dhSimWordCodec.enc sD)))
    have hq : match (dhRealNetPort F descDecoder).queryDecoder.decode request.2 with
        | .inr (.inr (.inl (_, .send w))) => w.length ≤ request.2.length
        | _ => True := by
      cases h : (dhRealNetPort F descDecoder).queryDecoder.decode request.2 with
      | inl _ => trivial
      | inr r =>
        cases r with
        | inl _ => trivial
        | inr a =>
          cases a with
          | inr _ => trivial
          | inl px =>
            rcases px with ⟨i, x⟩
            cases x with
            | recv => trivial
            | send w => exact length_send_le_of_decode_dhRealNetPort F descDecoder request.2 i w h
    have hlen := length_encDhSimState_of_rel (dhSim_step_bounds B p request.2.length _ hq sD y hy).1
    change (dhSimWordCodec.enc y.2).length ≤ (dhSimWordCodec.enc sD).length + growth p request.2
    rw [dhSimWordCodec_enc]
    exact hlen

/-- `dhSim F` is uniform strict PPT over `dhIdealNetPort F descDecoder` and
`dhRealNetPort F descDecoder` (static-corruption pull-based word model, #8377 / #5293). -/
theorem isPPT_dhSim (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    (dhSim F).IsPPT (dhIdealNetPort F descDecoder) (dhRealNetPort F descDecoder) :=
  ⟨dhSimCertificate F descDecoder⟩

/-! ### Composed simulator strict-PPT certificate under structural adversary admissibility -/

/-- Structural admissibility predicate for a real-world Diffie–Hellman adversary `A` relative to
`dhRealNetPort F descDecoder` and control port `control` (#8377 / #5293):

1. `A` admits a strict-PPT certificate whose per-activation additive state-growth bound is
   independent of `PPTParam.replyBound` (for example, an already strict-PPT adversary with a
   constant-length state encoding such as `dummyAdversary 2 DhRealQ (DhRealR F)`; the separate
   send-length bound in item 2 is still required).
2. Every duplex-channel `send w` query emitted by `A` on a decoded control request `req` has
   payload length at most `sendCap κ req` for a uniform polynomial-time computable function
   `sendCap : ℕ → List Bool → ℕ`.

This condition constrains only `A` itself (it does not mention `dhSim` or `compSim`) and is used to
certify `compSim (dhSim F) A` against the parameter-free authenticated duplex channel
`fauthDuplex (fun _ _ => true)` via `PPTCertificate.compOfReachable`. -/
@[expose] def DhAdversaryAdmissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR) : Prop :=
  (∃ cert : PPTCertificate A (WordInterface.net (dhRealNetPort F descDecoder))
      (WordInterface.net control),
    ∀ κ b₁ b₂ C req, cert.growth ⟨κ, b₁, C⟩ req = cert.growth ⟨κ, b₂, C⟩ req) ∧
  (∃ sendCap : ℕ → List Bool → ℕ,
    ComputableInPolyTime (fun x : ℕ × List Bool => sendCap x.1 x.2)
      (encPair encUnary encBits) encUnary ∧
    ∀ κ C (req : List Bool) (s : (A κ C).State),
      (((A κ C).handle (control.queryDecoder.decode req)).run s).QueriesSatisfy fun nq =>
        match nq with
        | .inr (.inr (.inl (_, .send w))) => w.length ≤ sendCap κ req
        | _ => True)

/-- The dummy adversary satisfies `DhAdversaryAdmissible` unconditionally, with zero state growth
and `sendCap _ req := req.length`. -/
theorem dhAdversaryAdmissible_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    DhAdversaryAdmissible F descDecoder (dhRealNetPort F descDecoder)
      (dummyAdversary 2 DhRealQ (DhRealR F)) := by
  let netP := dhRealNetPort F descDecoder
  have hcert := Adversary.isPPT_dummyAdversary 2 netP
  refine ⟨?_, fun _ req => req.length,
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits), ?_⟩
  · obtain ⟨c⟩ := hcert
    refine ⟨{ c with
      growth := fun _ _ => 0
      growth_poly := PolyBounded.const 0
      preserve := fun p req s result hr => by
        have hs : result.2 = (c.codec p.secParam p.corrupted).enc s := by
          unfold wordHandle at hr
          obtain ⟨y, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
          have hsub : Subsingleton (dummyAdversary 2 DhRealQ (DhRealR F)
              p.secParam p.corrupted).State := inferInstanceAs (Subsingleton PUnit)
          exact congrArg (c.codec p.secParam p.corrupted).enc (hsub.elim y.2 s)
        rw [hs, Nat.add_zero] }, fun _ _ _ _ _ => rfl⟩
  · intro κ C req s
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query ?_)
      (fun _ => OracleComp.QueriesSatisfy.pure _)
    dsimp only [Sum.elim]
    cases h : netP.queryDecoder.decode req with
    | inl _ => trivial
    | inr r =>
      cases r with
      | inl _ => trivial
      | inr a =>
        cases a with
        | inr _ => trivial
        | inl px =>
          rcases px with ⟨i, x⟩
          cases x with
          | recv => trivial
          | send w => exact length_send_le_of_decode_dhRealNetPort F descDecoder req i w h

private abbrev sendPred (mw : ℕ) : DhRealQ → Prop
  | .inr (.inr (.inl (_, .send w))) => w.length ≤ mw
  | _ => True

private theorem slotLen_le_of_rel {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {B : DhSimBounds F descDecoder} {p : PPTParam 2} {mw : ℕ}
    {s0 s : DhSimState} (hrel : DhSimRel B p mw s0 s) :
    max (optWordLen s.auth.slot0.msg) (optWordLen s.auth.slot1.msg) ≤
      max (B.shareCap p.replyBound) mw + (encDhSimState s0).length := by
  have hslot (i : Fin 2) : optWordLen (s.auth.get i).msg ≤
      max (B.shareCap p.replyBound) mw + (encDhSimState s0).length := by
    rcases hrel.2.2 i with heq | ⟨m, heq, hm⟩
    · rw [heq]; have := optWordLen_le_encDhSimState s0 i; omega
    · rw [heq]; dsimp only [optWordLen]; omega
  exact max_le (hslot 0) (hslot 1)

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
  rcases hA with ⟨⟨a, hindep⟩, ⟨sendCap, hsendPoly, hsend⟩⟩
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
    have hsdLen : ComputableInPolyTime
        (fun x : X => (encDhSimState (dhSimStateDecoder.decode (dropDelimited x.2.2))).length)
        eX encUnary :=
      ComputableInPolyTime.length_bits.comp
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
    2 * a.growth (base p) req +
      (6 * B.orderCap p.replyBound + 4 + 2 * p.secParam +
        3 * (max (B.shareCap p.replyBound) (sendCap p.secParam req) + 1))
  have hgrowth : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encPair (encPPTParam 2) encBits pair).length)
      (fun pair => growth pair.1 pair.2) := by
    let enc := encPair (encPPTParam 2) encBits
    have hκ : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam) enc
        encUnary := by unfold enc; fun_prop
    have hrb : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.replyBound) enc
        encUnary := by unfold enc; fun_prop
    have hreq : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.2) enc encBits := by
      unfold enc; fun_prop
    have hbase : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => (base x.1, x.2)) enc enc :=
      by unfold base enc; fun_prop
    have haG : PolyBounded (fun x => (enc x).length) (fun x => 2 * a.growth (base x.1) x.2) :=
      (PolyBounded.const 2).mul (a.growth_poly.comp hbase.polyBounded_length)
    have hsc := hsendPoly.comp (hκ.prod hreq)
    have hdc : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.descCap x.1.replyBound)
        enc encUnary := by unfold DhSimBounds.descCap; fun_prop
    have hoc : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.orderCap x.1.replyBound)
        enc encUnary := by unfold DhSimBounds.orderCap; fun_prop
    have hsh : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.shareCap x.1.replyBound)
        enc encUnary := by unfold DhSimBounds.shareCap; fun_prop
    have hdUp : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          6 * B.orderCap x.1.replyBound + 4 + 2 * x.1.secParam +
            3 * (B.shareCap x.1.replyBound + sendCap x.1.secParam x.2 + 1)) enc encUnary := by
      fun_prop
    have hdG := hdUp.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hdG
    exact (haG.add hdG).mono fun x => by dsimp only [growth]; omega
  refine ⟨PPTCertificate.compOfReachable a d cap hcap ?_ growth hgrowth ?_⟩
  · intro x σ o t
    rcases x with ⟨p, ⟨ch, req⟩, sw⟩
    have hsd : (d.codec p.secParam p.corrupted).decode (dropDelimited sw) =
        dhSimStateDecoder.decode (dropDelimited sw) :=
      congrFun dhSimWordCodec_decode (dropDelimited sw)
    change RepliesFitOn _ _ _ _ _ _ _
      ((d.codec p.secParam p.corrupted).decode (dropDelimited sw)) t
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
    change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length +
        a.growth ⟨p.secParam, L, p.corrupted⟩ req.2 at hcaller
    rw [hindep p.secParam L 0 p.corrupted req.2] at hcaller
    have hcallee := length_encDhSimState_of_rel hleaf.2
    have henc : (d.codec p.secParam p.corrupted).enc = encDhSimState := dhSimWordCodec_enc
    have henc' (t1 : (A p.secParam p.corrupted).State) (t2 : DhSimState) :
        ((a.codec.comp d.codec p.secParam p.corrupted).enc (t1, t2)).length =
          2 * ((a.codec p.secParam p.corrupted).enc t1).length + 1 + (encDhSimState t2).length := by
      have hlp := @length_encPair _ _ (a.codec p.secParam p.corrupted).enc
        (d.codec p.secParam p.corrupted).enc (t1, t2)
      have h2 : (d.codec p.secParam p.corrupted).enc t2 = encDhSimState t2 :=
        DFunLike.congr_fun henc t2
      exact hlp.trans (congrArg (fun x => 2 * ((a.codec p.secParam p.corrupted).enc t1).length +
        1 + x.length) h2)
    have hlhs := henc' v.1.2 v.2
    have hrhs := henc' st.1 st.2
    change ((a.codec.comp d.codec p.secParam p.corrupted).enc (v.1.2, v.2)).length ≤
      ((a.codec.comp d.codec p.secParam p.corrupted).enc (st.1, st.2)).length + growth p req.2
    dsimp only [growth, base]
    omega

end Cslib.Crypto.Protocols.UC
