/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.PPT
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word ports, session interface, and hybrid absorption for dynamic-SID UC

Library infrastructure toward #5293 and #6043 (no cited result): equips dynamic-SID hybrid
protocols (`Cslib.Crypto.Protocols.UC.DynHybridProtocol`) with total word-port presentations
(`WordPort.dynParty`, `WordPort.dynNet`), the dynamic session word interface
(`WordInterface.dynSession`), a strict-PPT predicate (`DynHybridProtocol.IsPPT`), and strict-PPT
closure for `absorbDynHybrid`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPort.dynParty`, `Cslib.Crypto.Protocols.UC.WordPort.dynNet`:
  canonical total word ports for dynamic-SID party calls and composed network messages.
* `Cslib.Crypto.Protocols.UC.WordInterface.dynSession`: word-interface presentation for
  `SSP.dynSessionSpec SID E`.
* `Cslib.Crypto.Protocols.UC.DynHybridProtocol.IsPPT`: strict-PPT predicate for dynamic-SID
  hybrid protocols.

## Main results

* `Cslib.Crypto.Protocols.UC.DynHybridProtocol.IsPPT.absorbDynHybrid`: absorbing a reply-bounded
  strict-PPT dynamic-SID hybrid protocol into a strict-PPT environment yields a strict-PPT
  `SSP.Distinguisher` over `WordInterface.dynSession`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Total word ports and dynamic session interface -/

section Ports

private def dynSessionCallEquiv (SID : Type) (n : ℕ) (SubIn : Type) :
    DynSessionCall SID n SubIn ≃ SID × (Fin n × SubIn) where
  toFun c := (c.sid, (c.party, c.input))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def dynNetQEquiv (SID NetQ SubQ : Type) :
    DynNetQ SID NetQ SubQ ≃ NetQ ⊕ SID × SubQ where
  toFun := DynNetQ.split
  invFun
    | .inl q => .outer q
    | .inr (sid, q) => .sub sid q
  left_inv
    | .outer _ => rfl
    | .sub _ _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr (_, _) => rfl

/-- Library construction (no cited definition): canonical total `WordPort` for dynamic-SID
subroutine party calls `DynSessionCall SID n SubIn` / `Option SubOut`. -/
noncomputable def WordPort.dynParty {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) :
    WordPort (DynSessionCall SID n SubIn) (Option SubOut) :=
  WordPort.ofEquiv (dynSessionCallEquiv SID n SubIn) (Decoder.pair dSID subParty.queryDecoder)
    (Equiv.refl _) subParty.replyDecoder

/-- Library construction (no cited definition): canonical total `WordPort` for dynamic-SID
composed network traffic `DynNetQ SID NetQ SubQ` / `NetR ⊕ SubR`. -/
noncomputable def WordPort.dynNet {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {NetQ NetR SubQ SubR : Type}
    (net : WordPort NetQ NetR) (subNet : WordPort SubQ SubR) :
    WordPort (DynNetQ SID NetQ SubQ) (NetR ⊕ SubR) :=
  WordPort.ofEquiv (dynNetQEquiv SID NetQ SubQ)
    (Decoder.sum net.queryDecoder (Decoder.pair dSID subNet.queryDecoder))
    (Equiv.refl _) (Decoder.sum net.replyDecoder subNet.replyDecoder)

/-- Library construction (no cited definition): a dynamic-SID hybrid protocol is strict PPT in
this library's word model when it admits a `PPTCertificate` from `WordPort.dynParty` to
`WordInterface.protocol party net`. -/
@[expose] def DynHybridProtocol.IsPPT {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) : Prop :=
  Machine.IsPPTFamily ρ
    (WordInterface.net (WordPort.dynParty dSID subParty))
    (WordInterface.protocol party net)

/-- Library construction (no cited definition): word-interface presentation for
`SSP.dynSessionSpec SID E`, framing the encoded session identifier ahead of the inner request
word while keeping the inner channel set `iE.Channel`. -/
noncomputable abbrev WordInterface.dynSession {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {ι : Type} {E : ι → Type} (iE : WordInterface E) :
    WordInterface (SSP.dynSessionSpec SID E) where
  Channel := iE.Channel
  channel q := iE.channel q.2
  request q := encProd encSID encBits (q.1, iE.request q.2)
  decodeQuery c w := (dSID.decode (undelimit w), iE.decodeQuery c (dropDelimited w))
  decodeQuery_request q := Prod.ext
    (by simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dSID.decode_enc])
    (by simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append,
      iE.decodeQuery_request])
  reply q := iE.reply q.2
  decodeReply q := iE.decodeReply q.2
  decodeReply_reply q r := iE.decodeReply_reply q.2 r
  replyNormalize := iE.replyNormalize
  reply_decodeReply q w := iE.reply_decodeReply q.2 w
  computable_replyNormalize := iE.computable_replyNormalize
  requestNormalize c w :=
    encProd encSID encBits (dSID.decode (undelimit w), iE.requestNormalize c (dropDelimited w))
  request_decodeQuery c w :=
    ⟨(iE.request_decodeQuery c (dropDelimited w)).1, by
      simp only [encProd_apply, encBits_apply, (iE.request_decodeQuery c (dropDelimited w)).2]⟩
  computable_requestNormalize := by
    have hsid := dSID.computableInPolyTime.encoding_comp
    have hreq := iE.computable_requestNormalize
    realize_ppt

end Ports

/-! ### Strict-PPT wrapping and absorption for dynamic-SID hybrid protocols -/

section Wrap

private noncomputable def liftDynPartyPortMap {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut NQ NR : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) :
    WordInterface.PortMap (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)) where
  queryMap q := (q.sid, .inl (q.party, q.input))
  replyBack _ r := r
  channelMap _ := .inl ()
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_liftDynPartyPortMap {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    (liftDynPartyPortMap dSID subParty subNet).adapt prog = liftDynParty prog :=
  (OracleComp.substitute_eq_interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (fun j : DynSessionCall SID n SubIn =>
        (fun r => r) <$> ProbOracleComp.query
          (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
          (j.sid, .inl (j.party, j.input))))
    prog).trans
    (congrArg (OracleComp.interpret · prog)
      (funext fun | .inl _ => rfl | .inr _ => id_map _))

private theorem liftDynParty_map {SID : Type} {n : ℕ} {SubIn SubOut NQ NR α β : Type}
    (f : α → β) (prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    liftDynParty (NQ := NQ) (NR := NR) (f <$> prog) =
      f <$> liftDynParty (NQ := NQ) (NR := NR) prog :=
  OracleComp.interpret_map _ _ _

private theorem support_lowerWith_liftDynParty {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (limit : ℕ) (prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) :
    OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)) limit
        (liftDynParty (NQ := NQ) (NR := NR) prog)) =
      OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (WordPort.dynParty dSID subParty)) limit prog) :=
  adapt_liftDynPartyPortMap dSID subParty subNet prog ▸
    (liftDynPartyPortMap dSID subParty subNet).support_lowerWith_adapt (fun _ _ => rfl) limit prog

private theorem map_lowerWith_dynHybridWrap_handle_outer
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (encSt : M.State → List Bool) (rb : ℕ) (q : NetQ) (s : M.State) :
    ((fun result => ((WordInterface.protocol party (WordPort.dynNet dSID net subNet)).reply
        (.inr (.outer q)) result.1, encSt result.2)) <$>
      ProbOracleComp.lowerWith
        (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)) rb
        (((dynHybridWrap (NQ := NQ) (NR := NR) M).handle (.inr (.outer q))).run s)) =
      ((fun res => (false :: net.reply res.1, encSt res.2)) <$>
        ProbOracleComp.lowerWith
          (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)) rb
          (liftDynParty ((M.handle (.inr q)).run s))) := by
  change (fun result : (NetR ⊕ NR) × M.State =>
      (encSum net.reply subNet.reply result.1, encSt result.2)) <$>
    ProbOracleComp.lowerWith _ rb
      (liftDynParty ((Sum.inl <$> M.handle (.inr q)).run s)) = _
  rw [StateT.run_map, liftDynParty_map, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map, Functor.map_map]
  rfl

private theorem certifiedStep_dynHybridWrap_subNet
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} (subNet : WordPort NQ NR)
    (cert : PPTCertificate ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net)) :
    let iIn := WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)
    let iOut := WordInterface.protocol party (WordPort.dynNet dSID net subNet)
    CertifiedStep cert iIn (chOut := iOut.Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p _ w state =>
        (fun r => (true :: subNet.reply r,
            (cert.codec p.secParam p.corrupted).enc
              ((cert.codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
              (dSID.decode (undelimit w.tail),
                .inr (subNet.queryDecoder.decode (dropDelimited w.tail))))) := by
  intro iIn iOut
  have hnorm := cert.normalize
  have hq : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam n) (encFinite iOut.Channel) encBits) encBits
      (fun x =>
        iIn.reply (iIn.decodeQuery (.inr ()) x.2.1.2.tail) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (iIn.decodeQuery (.inr ()) x.2.1.2.tail))) :=
    iIn.isOraclePPTOn_lowerWith_decodeQuery
      (ch := fun _ : PPTParam n × (iOut.Channel × List Bool) × List Bool => (.inr () : iIn.Channel))
      (word := fun x => x.2.1.2.tail) (limit := fun x => x.1.replyBound)
      (by unfold encHandlerCall; realize_ppt)
      (by unfold encHandlerCall; realize_ppt)
      (by unfold encHandlerCall; realize_ppt)
  have hppt := hq.map_with (f := fun x r => (true :: r,
      (cert.codec x.1.secParam x.1.corrupted).enc
        ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
      (by unfold encHandlerCall; realize_ppt)
  refine ⟨hppt.congr fun x _ _ _ => ?_, fun p _ w s res hres => ?_⟩
  · simp only [Functor.map_map]; rfl
  · supp_cases hres [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery] with ⟨_, ⟨_, -, rfl⟩, rfl⟩
    rw [(cert.codec p.secParam p.corrupted).decode_enc]
    exact Nat.le_add_right _ _

private theorem certifiedStep_dynHybridWrap_net
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} (subNet : WordPort NQ NR)
    (cert : PPTCertificate ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net)) :
    let iIn := WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)
    let iOut := WordInterface.protocol party (WordPort.dynNet dSID net subNet)
    CertifiedStep cert iIn (chOut := iOut.Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p _ w state =>
        wordHandle (fun κ C => dynHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
          iIn iOut cert.codec p (.inr (), w) state) := by
  intro iIn iOut
  let pm := liftDynPartyPortMap dSID subParty subNet
  let g (p : PPTParam n) (w : List Bool) : ℕ := cert.growth p w + cert.growth p w.tail
  have hadapt := CertifiedStep.adapt (chOut := iOut.Channel) (g := g) cert pm id
    ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
    (fun p _ w => List.length_take_le p.replyBound w) (.inr ()) List.tail
    ComputableInPolyTime.bitsTail (fun _ _ => by dsimp only [g, id_eq]; omega)
  have hfalse : CertifiedStep cert iIn (chOut := iOut.Channel) g
      (fun p _ w state =>
        (fun res => (false :: net.reply res.1, (cert.codec p.secParam p.corrupted).enc res.2)) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (liftDynParty (((ρ p.secParam p.corrupted).handle
              (.inr (net.queryDecoder.decode w.tail))).run
              ((cert.codec p.secParam p.corrupted).decode state)))) := by
    refine ⟨(hadapt.ppt.map (f := fun r => (false :: r.1, r.2)) (by realize_ppt)).congr
        fun x _ _ _ => ?_, fun p ch w s res hres => ?_⟩
    · have hpm := adapt_liftDynPartyPortMap dSID subParty subNet
        (((ρ x.1.secParam x.1.corrupted).handle
          (.inr (net.queryDecoder.decode x.2.1.2.tail))).run
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))
      exact (congrArg (fun prog => ProbOracleComp.runWith _
        ((fun r => (false :: r.1, r.2)) <$>
          (fun result : NetR × (ρ x.1.secParam x.1.corrupted).State =>
            (net.reply result.1, (cert.codec x.1.secParam x.1.corrupted).enc result.2)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound prog) _) hpm).trans
        (by simp only [Functor.map_map])
    · obtain ⟨⟨r, st⟩, hst, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      have hpm := adapt_liftDynPartyPortMap dSID subParty subNet
        (((ρ p.secParam p.corrupted).handle
          (.inr (net.queryDecoder.decode w.tail))).run
          ((cert.codec p.secParam p.corrupted).decode ((cert.codec p.secParam p.corrupted).enc s)))
      exact hadapt.preserve p ch w s (net.reply r, (cert.codec p.secParam p.corrupted).enc st)
        ((congrArg (fun prog => (net.reply r, (cert.codec p.secParam p.corrupted).enc st) ∈
            OracleComp.support ((fun result : NetR × (ρ p.secParam p.corrupted).State =>
              (net.reply result.1, (cert.codec p.secParam p.corrupted).enc result.2)) <$>
              ProbOracleComp.lowerWith iIn p.replyBound prog)) hpm).mpr
          (OracleComp.mem_supportWith_map_iff.mpr ⟨(r, st), hst, rfl⟩))
  have htrue := certifiedStep_dynHybridWrap_subNet dSID subNet cert
  have hhead : ComputableInPolyTime
      (fun x : PPTParam n × (iOut.Channel × List Bool) × List Bool => x.2.1.2.headD false)
      (encHandlerCall (encPPTParam n) (encFinite iOut.Channel) encBits) encBool := by
    unfold encHandlerCall; realize_ppt
  have hq (w : List Bool) : iOut.decodeQuery (.inr ()) w =
      .inr (if w.headD false then
        DynNetQ.sub (dSID.decode (undelimit w.tail))
          (subNet.queryDecoder.decode (dropDelimited w.tail))
      else DynNetQ.outer (net.queryDecoder.decode w.tail)) := by
    dsimp only [iOut, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordPort.dynNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
      Decoder.map, Decoder.sum, Decoder.pair, dynNetQEquiv, Equiv.coe_fn_symm_mk]
    cases w.headD false <;> rfl
  have houterEq (p : PPTParam n) (q : NetQ) (st : List Bool) :
      ((fun result => (iOut.reply (.inr (.outer q)) result.1,
          (cert.codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith iIn p.replyBound
          (((dynHybridWrap (NQ := NQ) (NR := NR) (ρ p.secParam p.corrupted)).handle
            (.inr (.outer q))).run ((cert.codec p.secParam p.corrupted).decode st))) =
      ((fun res => (false :: net.reply res.1, (cert.codec p.secParam p.corrupted).enc res.2)) <$>
        ProbOracleComp.lowerWith iIn p.replyBound
          (liftDynParty (((ρ p.secParam p.corrupted).handle (.inr q)).run
            ((cert.codec p.secParam p.corrupted).decode st)))) :=
    map_lowerWith_dynHybridWrap_handle_outer dSID party net subParty subNet
      (ρ p.secParam p.corrupted) (cert.codec p.secParam p.corrupted).enc p.replyBound q
      ((cert.codec p.secParam p.corrupted).decode st)
  refine ⟨(IsOraclePPTOn.cond hhead htrue.ppt hfalse.ppt).congr fun x _ _ _ => ?_,
    fun p ch w s res hres => ?_⟩
  · dsimp only [wordHandle]; rw [hq]
    cases hw : x.2.1.2.headD false
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact congrArg (fun prog => ProbOracleComp.runWith _ prog _) (houterEq _ _ _).symm
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [dynHybridWrap, hybridWrapWith, DynNetQ.split, StateT.run, StateT.lift]
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        bind_pure_comp, Functor.map_map]; rfl
  · dsimp only [wordHandle] at hres; rw [hq] at hres
    cases hw : w.headD false
    · rw [hw, ite_eq_right Bool.false_ne_true] at hres
      exact hfalse.preserve p ch w s res (by rw [← houterEq]; exact hres)
    · rw [hw, ite_eq_left rfl] at hres
      dsimp only [dynHybridWrap, hybridWrapWith, DynNetQ.split, StateT.run, StateT.lift] at hres
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        bind_pure_comp, Functor.map_map] at hres
      exact htrue.preserve p ch w s res hres

private theorem dynHybridWrap_isPPT
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} (subNet : WordPort NQ NR)
    (hρ : ρ.IsPPT dSID party net subParty) :
    Machine.IsPPTFamily (fun κ C => dynHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet))
      (WordInterface.protocol party (WordPort.dynNet dSID net subNet)) := by
  obtain ⟨cert⟩ := hρ
  let iIn := WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)
  let iOut := WordInterface.protocol party (WordPort.dynNet dSID net subNet)
  let pm := liftDynPartyPortMap dSID subParty subNet
  let g (p : PPTParam n) (w : List Bool) : ℕ := cert.growth p w + cert.growth p w.tail
  have hstep : CertifiedStep cert iIn (chOut := iOut.Channel) g
      (fun p ch w state =>
        wordHandle (fun κ C => dynHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
          iIn iOut cert.codec p (ch, w) state) := by
    refine CertifiedStep.byChannel fun ch => ?_
    rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · have hparty := CertifiedStep.adapt (chOut := iOut.Channel) (g := g) cert pm id
        ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
        (fun p _ w => List.length_take_le p.replyBound w) (.inl ()) id ComputableInPolyTime.id'
        (fun _ _ => by dsimp only [g, id_eq]; omega)
      exact hparty.congr fun p _ w state => by
        have hpm := adapt_liftDynPartyPortMap dSID subParty subNet
          (((ρ p.secParam p.corrupted).handle (.inl (party.queryDecoder.decode w))).run
            ((cert.codec p.secParam p.corrupted).decode state))
        exact (congrArg (fun prog =>
          (fun result : Option Out × (ρ p.secParam p.corrupted).State =>
            (party.reply result.1, (cert.codec p.secParam p.corrupted).enc result.2)) <$>
          ProbOracleComp.lowerWith iIn p.replyBound prog) hpm).symm
    · exact certifiedStep_dynHybridWrap_net dSID subNet cert
  exact ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := g
    growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
    handle := hstep.ppt
    preserve := fun p req s res hres => hstep.preserve p req.1 req.2 s res hres }⟩

private theorem dynHybridWrap_isReplyBounded
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} (subNet : WordPort NQ NR)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net)) :
    Machine.IsReplyBounded (fun κ C => dynHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet))
      (WordInterface.protocol party (WordPort.dynNet dSID net subNet)) := by
  let iIn := WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)
  obtain ⟨bM, hbM, hleM⟩ := hρR
  obtain ⟨bIn, hbIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bM p + bIn p + 2, by growth_poly [hbM, hbIn], fun p q s ⟨rx, sx⟩ hx => ?_⟩
  rcases q with ⟨i, x⟩ | qNet
  · dsimp only [dynHybridWrap, hybridWrapWith, StateT.run] at hx
    rw [support_lowerWith_liftDynParty dSID subParty subNet] at hx
    have h1 := hleM p (.inl (i, x)) s (rx, sx) hx
    change (party.reply rx).length ≤ bM p at h1
    change (party.reply rx).length ≤ bM p + bIn p + 2; omega
  · cases qNet with
    | outer q =>
      let rx' : NetR ⊕ NR := rx
      let sx' : (ρ p.secParam p.corrupted).State := sx
      let s' : (ρ p.secParam p.corrupted).State := s
      have hx' : (rx', sx') ∈
          OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound
            (liftDynParty ((Sum.inl <$> (ρ p.secParam p.corrupted).handle (.inr q)).run s'))) := hx
      rw [StateT.run_map, liftDynParty_map, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map] at hx'
      obtain ⟨y, hy, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hx'
      obtain ⟨hry, _⟩ := Prod.mk.inj hEq
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound _) at hy
      rw [support_lowerWith_liftDynParty dSID subParty subNet] at hy
      have h1 := hleM p (.inr q) s' y hy
      change (net.reply y.1).length ≤ bM p at h1
      change (encSum net.reply subNet.reply rx').length ≤ _
      rw [← hry, encSum_inl]; simp only [List.length_cons]; omega
    | sub sid q =>
      dsimp only [dynHybridWrap, hybridWrapWith, DynNetQ.split, StateT.run, StateT.lift] at hx
      rw [bind_map_left, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query] at hx
      simp only [ProbOracleComp.simulate_pure] at hx
      supp_cases hx [WordInterface.lowerQuery] with ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, hEq⟩
      obtain ⟨rfl, _⟩ := hEq
      have h1 := hleIn p (sid, .inr q) w
      change (true :: subNet.reply
        (subNet.replyDecoder.decode (List.take p.replyBound w))).length ≤ _
      dsimp only [iIn, WordInterface.dynSession, WordInterface.protocol, WordInterface.sum,
        WordInterface.net] at h1
      simp only [List.length_cons]; omega

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a reply-bounded
strict-PPT dynamic-SID hybrid protocol into a strict-PPT environment (`absorbDynHybrid`) yields a
strict-PPT `SSP.Distinguisher` over `WordInterface.dynSession`. -/
theorem DynHybridProtocol.IsPPT.absorbDynHybrid
    {SID : Type} {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.dynNet dSID net (WordPort.sum subParty nq))))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net)) :
    SSP.Distinguisher.IsPPT (absorbDynHybrid C ρ Z)
      (WordInterface.dynSession dSID (WordInterface.exec subParty (WordPort.sum subParty nq))) :=
  Machine.isOraclePPTOn_lowerWith_link hZ
    ((dynHybridWrap_isPPT dSID (WordPort.sum subParty nq) hρ).routeCorrupt hparty)
    (dynHybridWrap_isReplyBounded dSID (WordPort.sum subParty nq) hρR).routeCorrupt C

end Wrap

end Cslib.Crypto.Protocols.UC
