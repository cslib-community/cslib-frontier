/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.RealizePPT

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

/-! ### Strict-PPT certificate for `dhSim` -/

private theorem isOraclePPTOn_optQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encUnary (encSilentOption (keBackdoorPort F descDecoder).query)) encUnit
      (fun a : ℕ × Option KeBackdoor => optQueryBackdoor F descDecoder a.1 a.2) := by
  have hbase : IsOraclePPTOn (Operation := Unit)
      (encProd encUnary (encSilentOption (keBackdoorPort F descDecoder).query)) encUnit
      (fun a : ℕ × Option KeBackdoor =>
        match a.2 with
        | none => pure ()
        | some b =>
          (fun _ => ()) <$> (List.take a.1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), (dhIdealNetPort F descDecoder).query (.inr b)))) := by
    have hInr : ComputableInPolyTime
        (fun b : KeBackdoor => (dhIdealNetPort F descDecoder).query (.inr b))
        (keBackdoorPort F descDecoder).query encBits :=
      (ComputableInPolyTime.sumInr (keGroupPartyPort F descDecoder).query
        (keBackdoorPort F descDecoder).query).encoding_comp
    realize_ppt
  exact hbase.congr fun ⟨_, o⟩ _ _ _ => by
    cases o with
    | none => simp only [optQueryBackdoor_none]
    | some b => simp only [optQueryBackdoor_some]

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
  let step (x : PPTParam 2 × (Unit × List Bool) × List Bool) :
      WordOracleComp Unit (List Bool × List Bool) :=
    let s := dhSimStateDecoder.decode x.2.2
    match realP.queryDecoder.decode x.2.1.2 with
    | .inl _ => pure (realP.reply (.inl none), encDhSimState s)
    | .inr (.inl ()) => do
      let raw ← ProbOracleComp.lowerWith (WordInterface.net idealP) x.1.replyBound
        (queryNet (.inr .status))
      pure (realP.reply (match raw with
          | .inl _ => .inr (.inl none)
          | .inr st => .inr (.inl (some st.desc))),
        encDhSimState s)
    | .inr (.inr a) => do
      let raw ← ProbOracleComp.lowerWith (WordInterface.net idealP) x.1.replyBound
        (queryNet (.inr .status))
      match raw with
      | .inl _ => pure (realP.reply (.inr (.inr (.inl none))), encDhSimState s)
      | .inr st => do
        let e ← ProbOracleComp.sample (dhResolveExps F x.1.secParam st.desc s.exps)
        let auth₁ := dhSyncAuth F x.1.corrupted st e
          { s.auth with secParam := x.1.secParam }
        let r := DuplexState.routed (fun _ _ => true) x.1.corrupted a auth₁
        let slots := dhFlushSlots F x.1.corrupted st.desc e r.2
        optQueryBackdoor F descDecoder x.1.replyBound slots.1
        optQueryBackdoor F descDecoder x.1.replyBound slots.2
        pure (realP.reply (.inr (.inr r.1)), encDhSimState { exps := some e, auth := r.2 })
  have hstep : IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits) step := by
    have hres := isPPTOn_dhResolveExps F
    have hsync := computable_dhSyncAuth F descDecoder
    have hdup := computable_duplexRouted
    have hflush := computable_dhFlushSlots F descDecoder
    have hopt := isOraclePPTOn_optQueryBackdoor F descDecoder
    have hdesc : ComputableInPolyTime KeGroupStatus.desc
        (keBackdoorPort F descDecoder).reply F.encDesc := by
      rw [keBackdoorPort_reply]; exact encKeGroupStatus_desc_polyTime F .id'
    have hrawQ : (dhRawNetPort F descDecoder).query = encSum encUnit duplexNetPort.query :=
      DFunLike.ext _ _ (dhRawNetPort_query F descDecoder)
    have hrawR : (dhRawNetPort F descDecoder).reply =
        encSum (encSilentOption F.encDesc) duplexNetPort.reply :=
      DFunLike.ext _ _ (dhRawNetPort_reply F descDecoder)
    have hrawInl : ComputableInPolyTime (fun o : Option F.Desc => (Sum.inl o : DhNetR F))
        (encSilentOption F.encDesc) (dhRawNetPort F descDecoder).reply := by
      rw [hrawR]; realize_ppt
    have hrawInr : ComputableInPolyTime
        (fun r : RoutedNetR (List Bool) (Option (List Bool)) => (Sum.inr r : DhNetR F))
        duplexNetPort.reply (dhRawNetPort F descDecoder).reply := by
      rw [hrawR]; realize_ppt
    have hqReal : ComputableInPolyTime (fun w => realP.queryDecoder.decode w) encBits
        (encSum (keGroupPartyPort F descDecoder).query (encSum encUnit duplexNetPort.query)) := by
      rw [← hrawQ]; exact realP.queryDecoder.computableInPolyTime
    realize_ppt [step]
  refine hstep.congr fun ⟨p, ⟨⟨⟩, req⟩, sw⟩ _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  simp only [step, wordHandle, WordInterface.net, dhSimWordCodec_enc, dhSimWordCodec_decode]
  generalize realP.queryDecoder.decode req = q
  rcases q with pQ | ⟨⟨⟩ | a⟩
  · simp only [dhSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]; rfl
  · simp only [dhSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, queryNet,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun w => ?_)
    change _ = (fun result : DhRealR F × DhSimState =>
        (realP.reply result.1, encDhSimState result.2)) <$>
      ProbOracleComp.simulate ((WordInterface.net idealP).lowerQuery p.replyBound)
        (match idealP.replyDecoder.decode (List.take p.replyBound w) with
          | .inl _ => pure (.inr (.inl none), dhSimStateDecoder.decode sw)
          | .inr st => pure (.inr (.inl (some st.desc)), dhSimStateDecoder.decode sw))
    cases idealP.replyDecoder.decode (List.take p.replyBound w) <;> rfl
  · simp only [dhSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, queryNet,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun w => ?_)
    change _ = (fun result : DhRealR F × DhSimState =>
        (realP.reply result.1, encDhSimState result.2)) <$>
      ProbOracleComp.simulate ((WordInterface.net idealP).lowerQuery p.replyBound) _
    cases idealP.replyDecoder.decode (List.take p.replyBound w) with
    | inl _ => rfl
    | inr st =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind]
      refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun e => ?_)
      have hcb := lowerWith_dhCallBackdoors_eq F descDecoder p.replyBound p.corrupted st.desc e
        (DuplexState.routed (fun _ _ => true) p.corrupted a
          (dhSyncAuth F p.corrupted st e
            { (dhSimStateDecoder.decode sw).auth with secParam := p.secParam })).2
      simp only [ProbOracleComp.lowerWith, WordInterface.net] at hcb
      rw [← bind_assoc]
      exact congrArg (· >>= _) hcb.symm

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
  have hup : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        6 * B.orderCap x.1.replyBound + 4 + 2 * x.1.secParam +
          6 * (B.shareCap x.1.replyBound + mw x.1.secParam x.2 + 1))
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt [DhSimBounds.orderCap, DhSimBounds.shareCap, DhSimBounds.descCap]
  have hupP := hup.polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hupP
  exact hupP.mono fun x => by dsimp only [dhSimGrowth]; omega

private theorem dhSim_init_isPPTOn (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encPPTParam 2) encBits fun p =>
      dhSimWordCodec.enc <$> (dhSim F p.secParam p.corrupted).init := by
  have hinit : ComputableInPolyTime
      (fun p : PPTParam 2 => encDhSimState { exps := none, auth := { secParam := p.secParam } })
      (encPPTParam 2) encBits := by realize_ppt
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
    realize_ppt [DhSimBounds.shareCap, DhSimBounds.descCap]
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
