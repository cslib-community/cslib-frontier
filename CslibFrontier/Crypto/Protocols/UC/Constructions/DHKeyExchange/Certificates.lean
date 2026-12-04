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
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import CslibFrontier.Crypto.Protocols.UC.PortCodec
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
pre-states. To certify `compSim (dhSim F) A` via `PPTCertificate.isPPT_comp_of_stepRel` without
assuming anything about `dhSim` or `compSim`, we state the structural predicate structure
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

private theorem isOraclePPTOn_optQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {lim : α → ℕ} {ob : α → Option KeBackdoor}
    (hlim : ComputableInPolyTime lim enc encUnary)
    (hob : ComputableInPolyTime ob enc (encSilentOption (keBackdoorPort F descDecoder).query)) :
    IsOraclePPTOn enc encUnit (fun a => optQueryBackdoor F descDecoder (lim a) (ob a)) := by
  have hword : ComputableInPolyTime
      (fun p : α × KeBackdoor => (dhIdealNetPort F descDecoder).query (.inr p.2))
      (encProd enc (keBackdoorPort F descDecoder).query) encBits :=
    ((ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).query
      (keBackdoorPort F descDecoder).query).comp
      (ComputableInPolyTime.snd enc (keBackdoorPort F descDecoder).query)).encoding_comp
  have hyes := (IsOraclePPTOn.query_take () hword
    (hlim.comp (ComputableInPolyTime.fst enc _))).map (.const (encOut := encUnit) ())
  refine (IsOraclePPTOn.optionElim
    (onSome := fun a b => optQueryBackdoor F descDecoder (lim a) (some b)) hob
    ((ComputableInPolyTime.const (encIn := enc) (encOut := encUnit) ()).isOraclePPTOn
      (Operation := Unit))
    (hyes.of_eq fun p => (optQueryBackdoor_some F descDecoder (lim p.1) p.2).symm)).of_eq
      fun a => by cases ob a with
        | none => exact (optQueryBackdoor_none F descDecoder (lim a)).symm
        | some _ => rfl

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
    ((ComputableInPolyTime.sumInl (encSilentOption F.encDesc) duplexNetPort.reply).comp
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
    ((ComputableInPolyTime.sumInr (encSilentOption F.encDesc) duplexNetPort.reply).comp
      hr).of_enc_eq fun p => dhRawNetPort_reply F descDecoder (.inr p.2.1)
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
  let getStatus (x : X) :=
    ProbOracleComp.lowerWith (WordInterface.net idealP) x.1.replyBound
      (queryNet (.inr .status : KeGroupNetQ))
  have hgetStatus : IsOraclePPTOn eX idealP.reply getStatus :=
    idealP.isOraclePPTOn_netCall (q := fun _ => .inr .status) (.const _) hrb
  let onParty : X → WordOracleComp Unit (List Bool × List Bool) := fun x =>
    pure (realP.reply (.inl none), encDhSimState (dhSimStateDecoder.decode x.2.2))
  have hparty : IsOraclePPTOn eX (encProd encBits encBits) onParty :=
    ((ComputableInPolyTime.const (realP.reply (.inl none))).prod hs.encoding_comp)
      |>.isPPTOn.isOraclePPTOn
  let onParams (x : X) :=
    (fun raw : KeGroupNetR F => (realP.reply (match raw with
        | .inl _ => .inr (.inl none)
        | .inr st => .inr (.inl (some st.desc))), encDhSimState (dhSimStateDecoder.decode x.2.2)))
      <$> getStatus x
  have hparams : IsOraclePPTOn eX (encProd encBits encBits) onParams :=
    hgetStatus.map_with (((computable_dhSimParamReply F descDecoder).comp
      (ComputableInPolyTime.snd eX idealP.reply)).prod
      (hs.encoding_comp.comp (ComputableInPolyTime.fst eX idealP.reply)))
  let D := X × RoutedNetQ 2 AuthInput DuplexBackdoor
  let eD := encProd eX duplexNetPort.query
  have hdx := ComputableInPolyTime.fst eX duplexNetPort.query
  let param (d : D) := d.1.1
  let state (d : D) := dhSimStateDecoder.decode d.1.2.2
  let stepOf (d : D) (st : KeGroupStatus F) (e : DhExps) :=
    DuplexState.routed (fun _ _ => true) (param d).corrupted d.2
      (dhSyncAuth F (param d).corrupted st e
        { (state d).auth with secParam := (param d).secParam })
  let after (d : D) (st : KeGroupStatus F) (e : DhExps) :=
    let step := stepOf d st e
    (fun _ => (realP.reply (.inr (.inr step.1)), encDhSimState { exps := some e, auth := step.2 }))
      <$> ProbOracleComp.lowerWith (WordInterface.net idealP) (param d).replyBound
        (dhCallBackdoors F (dhFlushBackdoor F (param d).corrupted st.desc e step.2))
  let onMissing (xr : D × Option (F.Desc ⊕ List Bool)) : WordOracleComp Unit _ :=
    pure (realP.reply (.inr (.inr (.inl none))), encDhSimState (state xr.1))
  let onReady (xr : D × KeGroupStatus F) : WordOracleComp Unit _ := do
    let e ← ProbOracleComp.sample (dhResolveExps F (param xr.1).secParam xr.2.desc
      (state xr.1).exps)
    after xr.1 xr.2 e
  let onStatus (xr : D × KeGroupNetR F) :=
    xr.2.elim (fun v => onMissing (xr.1, v)) (fun st => onReady (xr.1, st))
  have honStatus : IsOraclePPTOn (encProd eD idealP.reply) (encProd encBits encBits) onStatus := by
    apply IsOraclePPTOn.sumElimSnd (onLeft := onMissing) (onRight := onReady)
    · exact ((ComputableInPolyTime.const (realP.reply (.inr (.inr (.inl none))))).prod
        ((hs.comp hdx).encoding_comp.comp (ComputableInPolyTime.fst eD _))).isOraclePPTOn
    let eXR := encProd eD (keBackdoorPort F descDecoder).reply
    have hd := ComputableInPolyTime.fst eD (keBackdoorPort F descDecoder).reply
    have hx := hdx.comp hd
    have hstVal := ComputableInPolyTime.snd eD (keBackdoorPort F descDecoder).reply
    have hstDesc : ComputableInPolyTime (fun p : D × KeGroupStatus F => p.2.desc) eXR F.encDesc :=
      encKeGroupStatus_desc_polyTime F (by simpa only [eXR, keBackdoorPort_reply] using hstVal)
    have hsx := hs.comp hx
    have hres : IsOraclePPTOn (Operation := Unit) eXR encDhExps (fun p =>
        ProbOracleComp.sample (dhResolveExps F (param p.1).secParam p.2.desc
          (state p.1).exps)) :=
      ((isPPTOn_dhResolveExps F).preprocess
        (((hκ.comp hx).prod hstDesc).prod (encDhSimState_exps_polyTime hsx))).isOraclePPTOn
    apply hres.bind_with
    let eXRE := encProd eXR encDhExps
    let Q := (D × KeGroupStatus F) × DhExps
    have hxr := ComputableInPolyTime.fst eXR encDhExps
    have he := ComputableInPolyTime.snd eXR encDhExps
    have hsauth := encDhSimState_auth_polyTime (hsx.comp hxr)
    have hauth0 : ComputableInPolyTime
        (fun q : Q => ({ (state q.1.1).auth with
          secParam := (param q.1.1).secParam } : DuplexState)) eXRE encDuplexState :=
      encDuplexState_mk_polyTime (ComputableInPolyTime.unary_to_binary.comp ((hκ.comp hx).comp hxr))
        (encDuplexState_slot0_polyTime hsauth) (encDuplexState_slot1_polyTime hsauth)
    have hauth1 := (computable_dhSyncAuth F descDecoder).comp
      (((hC.comp hx).comp hxr).prod ((hstVal.comp hxr).prod (he.prod hauth0)))
    have hstep := computable_duplexRouted.comp
      (((hC.comp hx).comp hxr).prod
        (hauth1.prod ((ComputableInPolyTime.snd eX duplexNetPort.query).comp (hd.comp hxr))))
    have hstep2 := (ComputableInPolyTime.snd duplexNetPort.reply encDuplexState).comp hstep
    have hslots := (computable_dhFlushSlots F descDecoder).comp
      (((hC.comp hx).comp hxr).prod ((hstDesc.comp hxr).prod (he.prod hstep2)))
    have hq0 := isOraclePPTOn_optQueryBackdoor F descDecoder ((hrb.comp hx).comp hxr)
      ((ComputableInPolyTime.fst _ _).comp hslots)
    have hq1 := isOraclePPTOn_optQueryBackdoor F descDecoder ((hrb.comp hx).comp hxr)
      ((ComputableInPolyTime.snd _ _).comp hslots)
    have hflush := (hq0.seq hq1).of_eq fun q =>
      (lowerWith_dhCallBackdoors_eq F descDecoder (param q.1.1).replyBound (param q.1.1).corrupted
        q.1.2.desc q.2 (stepOf q.1.1 q.1.2 q.2).2).symm
    exact hflush.map_discard ((computable_dhSimDuplexOut F descDecoder).comp (he.prod hstep))
  let duplex (d : D) := getStatus d.1 >>= fun raw => onStatus (d, raw)
  have hduplex : IsOraclePPTOn eD (encProd encBits encBits) duplex :=
    (hgetStatus.preprocess hdx).bind_with honStatus
  let onRaw (p : X × DhNetQ) :=
    p.2.elim (fun _ => onParams p.1) (fun a => duplex (p.1, a))
  have hraw : IsOraclePPTOn (encProd eX (dhRawNetPort F descDecoder).query)
      (encProd encBits encBits) onRaw := by
    rw [show (dhRawNetPort F descDecoder).query = encSum encUnit duplexNetPort.query from
      DFunLike.ext _ _ (dhRawNetPort_query F descDecoder)]
    exact IsOraclePPTOn.sumElimSnd (onLeft := fun p : X × Unit => onParams p.1) (onRight := duplex)
      (hparams.preprocess (ComputableInPolyTime.fst eX encUnit)) hduplex
  refine (IsOraclePPTOn.sumElim (onLeft := fun p => onParty p.1) (onRight := onRaw) hq
    (hparty.preprocess (ComputableInPolyTime.fst eX _)) hraw).of_eq fun x => ?_
  rcases x with ⟨p, ⟨⟨⟩, req⟩, sw⟩
  unfold wordHandle
  dsimp only [WordInterface.net, Function.comp_apply]
  rcases realP.queryDecoder.decode req with pQ | ⟨⟨⟩ | a⟩
  all_goals
    simp only [dhSim, dhSimWordCodec_enc, dhSimWordCodec_decode, StateT.run]
    change _ = (fun r : DhRealR F × DhSimState => (realP.reply r.1, encDhSimState r.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net idealP) p.replyBound _
  · simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    rfl
  · simp only [Sum.elim, onRaw, onParams, getStatus, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, map_eq_bind_pure_comp, bind_assoc]
    apply congrArg (getStatus (p, ((), req), sw) >>= ·)
    funext raw
    cases raw <;> rfl
  · simp only [Sum.elim, onRaw, duplex, getStatus, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, map_bind]
    apply congrArg (getStatus (p, ((), req), sw) >>= ·)
    funext raw
    cases raw with
    | inl _ => rfl
    | inr st =>
      simp only [onStatus, Sum.elim_inr, onReady, after, stepOf, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, ProbOracleComp.lowerWith,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      rfl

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
`fauthDuplex (fun _ _ => true)` via `PPTCertificate.isPPT_comp_of_stepRel`.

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
  have henc (p : PPTParam 2) (t : (dhSim F p.secParam p.corrupted).State) :
      ((d.codec p.secParam p.corrupted).enc t).length = (encDhSimState t).length :=
    congrArg List.length (DFunLike.congr_fun dhSimWordCodec_enc t)
  have hreplyExtra : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        B.descCap x.1.replyBound + 2 * B.shareCap x.1.replyBound +
          sendCap x.1.secParam x.2 + 5)
      (encProd (encPPTParam 2) encBits) encUnary := by
    let e := encProd (encPPTParam 2) encBits
    have hsc := hsendPoly.comp ((by fun_prop :
      ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam) e encUnary).prod
      (ComputableInPolyTime.snd _ _))
    have hdc : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.descCap x.1.replyBound)
        e encUnary := by unfold DhSimBounds.descCap; fun_prop
    have hsh : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => B.shareCap x.1.replyBound)
        e encUnary := by unfold DhSimBounds.shareCap; fun_prop
    fun_prop
  refine a.isPPT_comp_of_stepRel d hsteady
    (fun p req => sendPred (sendCap p.secParam req.2))
    (fun p req => hsend p.secParam p.corrupted req.2)
    (fun p req => DhSimRel B p (sendCap p.secParam req.2))
    (fun p _ => DhSimRel.refl B p _) (fun _ _ => DhSimRel.trans)
    (fun p w => B.descCap p.replyBound + 2 * B.shareCap p.replyBound + sendCap p.secParam w + 5)
    hreplyExtra ?_ (dhSimGrowth B sendCap) (polyBounded_dhSimGrowth B sendCap hsendPoly) ?_
  · intro p req q s₀ s y hq hrel hy
    have hs := dhSim_step_bounds B p (sendCap p.secParam req.2) q hq s y hy
    have hmax := slotLen_le_of_rel hrel
    have h0 := henc p s₀
    exact ⟨hs.1, by change ((dhRealNetPort F descDecoder).reply y.1).length ≤ _; omega⟩
  · intro p _ _ _ hrel; rw [henc, henc]; exact length_encDhSimState_of_rel hrel

end Cslib.Crypto.Protocols.UC
