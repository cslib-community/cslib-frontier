/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Strict-PPT and reply-bound closure for `hybridSim`

This module provides reusable strict-PPT and global reply-bound combinators for the single-child
composition simulator wrapper `hybridSim` (`CslibFrontier.Crypto.Protocols.UC.Composition`),
lifting a subroutine simulator's `PPTCertificate`, `Adversary.IsPPT`, or `Machine.IsReplyBounded`
to the composed outer routed network port `WordPort.sum party (WordPort.sum raw (WordPort.sum sub
subNet))` (which is definitionally `Computational.outerNetPort party raw sub subNet`).

Every construction and theorem here is library infrastructure for Frontier's word model (toward
#6043 and #8377; not Definition 6 of [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PPTCertificate.hybridSim`: constructive `PPTCertificate` combinator
  lifting a subroutine simulator's certificate through `hybridSim`, preserving the state codec and
  evaluating the subroutine's additive growth bound at `replyBound + c₀` on stripped subroutine
  requests.

## Main results

* `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.hybridSim`: `hybridSim` preserves `Adversary.IsPPT`
  for every subroutine simulator and outer port family (with no `Nonempty` requirement on port
  types).
* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.hybridSim`: `hybridSim` preserves global
  `Machine.IsReplyBounded`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM

section HybridSimCombinator

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}

private abbrev HybridSimArg (n : ℕ) : Type := PPTParam n × (Unit × List Bool) × List Bool

private noncomputable abbrev encHybridSimArg (n : ℕ) : HybridSimArg n ↪ List Bool :=
  encHandlerCall (encPPTParam n) (encFinite Unit) encBits

private theorem computable_hybridSimArg_param :
    ComputableInPolyTime (fun x : HybridSimArg n => x.1) (encHybridSimArg n) (encPPTParam n) :=
  ComputableInPolyTime.fst _ _

private theorem computable_hybridSimArg_word :
    ComputableInPolyTime (fun x : HybridSimArg n => x.2.1.2) (encHybridSimArg n) encBits := by
  unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop

private theorem computable_hybridSimArg_state :
    ComputableInPolyTime (fun x : HybridSimArg n => x.2.2) (encHybridSimArg n) encBits := by
  unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop

private theorem computable_hybridSimArg_limit :
    ComputableInPolyTime (fun x : HybridSimArg n => x.1.replyBound)
      (encHybridSimArg n) encUnary := by
  unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop

private def subNetPortMap {NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) :
    WordInterface.PortMap (WordInterface.net (WordPort.sum sub subNet))
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet)))) where
  queryMap q := .inr (.inr q)
  replyBack _ r := subReply r
  channelMap _ := ()
  wordMap _ w := true :: true :: w
  replyMap _ w :=
    if w.headD false && w.tail.headD false then w.tail.tail
    else (WordPort.sum sub subNet).reply (.inl none)
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ w := by
    have hnone : (WordPort.sum sub subNet).replyDecoder.decode
        ((WordPort.sum sub subNet).reply (.inl none)) = .inl none :=
      (WordPort.sum sub subNet).replyDecoder.decode_enc (.inl none)
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩ <;>
      first
      | (change (WordPort.sum sub subNet).replyDecoder.decode
            ((WordPort.sum sub subNet).reply (.inl none)) = .inl none; exact hnone)
      | rfl
  wordMap_poly :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
        (ComputableInPolyTime.snd _ _))
  replyMap_poly := by
    have hw : ComputableInPolyTime (fun x : Unit × List Bool => x.2)
        (encProd (encFinite Unit) encBits) encBits := ComputableInPolyTime.snd _ _
    have h1 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hw
    have h2 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.bitsTail.comp hw)
    exact ComputableInPolyTime.ite (h1.bool_and' h2)
      (ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.bitsTail.comp hw))
      (ComputableInPolyTime.const _)

private theorem support_lowerWith_portMap_subset {ιJ ιK α : Type}
    {J : ιJ → Type} {K : ιK → Type} {iJ : WordInterface J} {iK : WordInterface K}
    (m : WordInterface.PortMap iJ iK) {b b' : ℕ}
    (hfit : ∀ c w, (m.replyMap c (List.take b w)).length ≤ b') (prog : ProbOracleComp J α) :
    OracleComp.support (ProbOracleComp.lowerWith iK b (m.adapt prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith iJ b' prog) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, WordInterface.PortMap.adapt,
    ProbOracleComp.simulate_simulate, ProbOracleComp.simulate, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.substitute_eq_interpret]
  unfold OracleComp.support
  rw [OracleComp.supportWith_interpret, OracleComp.supportWith_interpret]
  refine OracleComp.supportWith_mono (fun | .inl _ => subset_rfl | .inr j => ?_) prog
  intro v hv
  simp only [OracleComp.sumHandler, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, Functor.map_map, OracleComp.mem_supportWith_map_iff,
    ProbOracleComp.supportWith_query, Set.mem_univ, true_and] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨m.replyMap (iJ.channel j) (List.take b w), ?_⟩
  rw [List.take_of_length_le (hfit (iJ.channel j) w), m.decodeReply_replyMap j]

private theorem support_lowerWith_liftSubNet {NQ NR α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (b : ℕ) (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    let c₀ := ((WordPort.sum sub subNet).reply (.inl none)).length
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet)))) b
      (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) prog)) ⊆
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (WordPort.sum sub subNet)) (b + c₀) prog) := by
  intro c₀
  have hEq : liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) prog =
      (subNetPortMap party raw sub subNet).adapt prog :=
    (OracleComp.substitute_eq_interpret _ prog).symm
  rw [hEq]
  exact support_lowerWith_portMap_subset (subNetPortMap party raw sub subNet) (fun _ w => by
    dsimp only [subNetPortMap, c₀]; split_ifs
    · have := List.length_take_le b w; simp only [List.length_tail]; omega
    · exact Nat.le_add_left _ _) prog

private def passQueryWord (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (w : List Bool) : List Bool :=
  if w.headD false then true :: false :: raw.query (raw.queryDecoder.decode w.tail.tail)
  else false :: party.query (party.queryDecoder.decode w.tail)

private theorem computable_passQueryWord (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) :
    ComputableInPolyTime (passQueryWord party raw) encBits encBits :=
  ComputableInPolyTime.ite
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)
    (ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.bitsCons (.const false)
        (raw.queryDecoder.computableInPolyTime.encoding_comp.comp
          (ComputableInPolyTime.bitsTail.comp ComputableInPolyTime.bitsTail))))
    (ComputableInPolyTime.bitsCons (.const false)
      (party.queryDecoder.computableInPolyTime.encoding_comp.comp ComputableInPolyTime.bitsTail))

private def outerReplyWord (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (u : List Bool) : List Bool :=
  if u.headD false then
    if u.tail.headD false then false :: party.reply none
    else true :: false :: raw.reply (raw.replyDecoder.decode u.tail.tail)
  else false :: party.reply (party.replyDecoder.decode u.tail)

private theorem computable_outerReplyWord (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) :
    ComputableInPolyTime (outerReplyWord party raw) encBits encBits :=
  ComputableInPolyTime.ite
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)
    (ComputableInPolyTime.ite
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        ComputableInPolyTime.bitsTail)
      (ComputableInPolyTime.const (false :: party.reply none))
      (ComputableInPolyTime.bitsCons (.const true)
        (ComputableInPolyTime.bitsCons (.const false)
          (raw.replyDecoder.computableInPolyTime.encoding_comp.comp
            (ComputableInPolyTime.bitsTail.comp ComputableInPolyTime.bitsTail)))))
    (ComputableInPolyTime.bitsCons (.const false)
      (party.replyDecoder.computableInPolyTime.encoding_comp.comp ComputableInPolyTime.bitsTail))

private theorem outerReplyWord_eq (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂) (u : List Bool) :
    outerReplyWord party raw u =
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))).reply
        (outerReply
          ((WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))).replyDecoder.decode
            u)) := by
  rcases u with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> rfl

private theorem hybridSim_pass_ppt
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    IsOraclePPTOn (encHybridSimArg n) (encProd encBits encBits) (fun x : HybridSimArg n =>
      (fun u : List Bool =>
        (outerReplyWord party raw u,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
        (List.take x.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), passQueryWord party raw x.2.1.2))) :=
  (IsOraclePPTOn.query_take ()
    ((computable_passQueryWord party raw).comp computable_hybridSimArg_word)
    computable_hybridSimArg_limit).map_with
    (f := fun (x : HybridSimArg n) (u : List Bool) =>
      (outerReplyWord party raw u,
        (cert.codec x.1.secParam x.1.corrupted).enc
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
    (((computable_outerReplyWord party raw).comp (ComputableInPolyTime.snd _ _)).prod
      ((cert.normalize.comp
        (computable_hybridSimArg_param.prod computable_hybridSimArg_state)).comp
        (ComputableInPolyTime.fst _ _)))

private theorem hybridSim_pass_eq
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (w sw : List Bool)
    (q₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
    (hqw : (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))).query q₂ =
      passQueryWord party raw w)
    (hh : ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S p.secParam p.corrupted).handle
        ((WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))).queryDecoder.decode
          w)).run ((cert.codec p.secParam p.corrupted).decode sw) =
      (fun r => (outerReply r, (cert.codec p.secParam p.corrupted).decode sw)) <$> queryNet q₂) :
    let net₁ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))
    let net₂ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))
    (fun u : List Bool =>
      (outerReplyWord party raw u,
        (cert.codec p.secParam p.corrupted).enc
          ((cert.codec p.secParam p.corrupted).decode sw))) <$>
      (List.take p.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), passQueryWord party raw w)) =
    wordHandle (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net net₂) (WordInterface.net net₁) cert.codec p ((), w) sw := by
  intro net₁ net₂
  dsimp only [wordHandle]
  have hqdec : (WordInterface.net net₁).decodeQuery () w = net₁.queryDecoder.decode w := rfl
  rw [hqdec, hh]
  dsimp only [ProbOracleComp.lowerWith]
  let f1 : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) →
      RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × (S p.secParam p.corrupted).State :=
    fun r => (outerReply (NR₁ := NR₁) r, (cert.codec p.secParam p.corrupted).decode sw)
  let f2 : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × (S p.secParam p.corrupted).State →
      List Bool × List Bool :=
    fun y => (net₁.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)
  have h1 := ProbOracleComp.simulate_map ((WordInterface.net net₂).lowerQuery p.replyBound) f1
    (queryNet q₂)
  have h2 := ProbOracleComp.simulate_query ((WordInterface.net net₂).lowerQuery p.replyBound)
    (q := q₂)
  have hR : f2 <$> ProbOracleComp.simulate ((WordInterface.net net₂).lowerQuery p.replyBound)
        (f1 <$> queryNet q₂) =
      (fun u : List Bool =>
        (net₁.reply (outerReply (NR₁ := NR₁) (net₂.replyDecoder.decode u)),
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode sw))) <$>
        (List.take p.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), net₂.query q₂)) :=
    (congrArg (Functor.map f2) h1).trans
      ((Functor.map_map f1 f2 _).trans
        ((congrArg (Functor.map (f2 ∘ f1)) h2).trans
          ((Functor.map_map net₂.replyDecoder.decode (f2 ∘ f1) _))))
  refine Eq.trans ?_ hR.symm
  rw [hqw]
  refine congrArg (fun f => f <$> _) (funext fun u => ?_)
  exact Prod.ext (outerReplyWord_eq party raw sub subNet₁ subNet₂ u) rfl

private theorem hybridSim_sub_ppt
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let subPort₁ := WordPort.sum sub subNet₁
    let net₂ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))
    let pm := subNetPortMap party raw sub subNet₂
    IsOraclePPTOn (encHybridSimArg n) (encProd encBits encBits) (fun x : HybridSimArg n =>
      ProbOracleComp.lowerWith (WordInterface.net net₂) x.1.replyBound
        (pm.adapt ((fun y => (true :: true :: subPort₁.reply y.1,
          (cert.codec x.1.secParam x.1.corrupted).enc y.2)) <$>
          (((S x.1.secParam x.1.corrupted).handle (subPort₁.queryDecoder.decode x.2.1.2.tail.tail)
            ).run ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))))) := by
  intro subPort₁ net₂ pm
  let subPort₂ := WordPort.sum sub subNet₂
  let c₀ := (subPort₂.reply (.inl none)).length
  have htag2 : ComputableInPolyTime
      (fun out : List Bool × List Bool => (true :: true :: out.1, out.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.bitsCons (.const true) (ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _)
  have hprepSub : ComputableInPolyTime
      (fun x : HybridSimArg n =>
        (⟨x.1.secParam, x.1.replyBound + c₀, x.1.corrupted⟩, ((), x.2.1.2.tail.tail), x.2.2))
      (encHybridSimArg n)
      (encHandlerCall (encPPTParam n) (encFinite (WordInterface.net subPort₁).Channel)
        encBits) := by
    unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop
  have hpre : IsOraclePPTOn (encHybridSimArg n) (encProd encBits encBits) (fun x : HybridSimArg n =>
      ProbOracleComp.lowerWith (WordInterface.net subPort₂) (x.1.replyBound + c₀)
        ((fun y => (true :: true :: subPort₁.reply y.1,
          (cert.codec x.1.secParam x.1.corrupted).enc y.2)) <$>
          (((S x.1.secParam x.1.corrupted).handle
            (subPort₁.queryDecoder.decode x.2.1.2.tail.tail)).run
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))) :=
    ((cert.handle.preprocess hprepSub).map htag2).congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t)
        ((Functor.map_map _ _ _).trans (ProbOracleComp.simulate_map _ _ _).symm)
  exact WordInterface.isOraclePPTOn_lowerWith_adapt pm hpre computable_hybridSimArg_limit
    fun x _ w => by
      dsimp only [pm, subNetPortMap, c₀]; split_ifs
      · have := List.length_take_le x.1.replyBound w; simp only [List.length_tail]; omega
      · exact Nat.le_add_left _ _

private theorem hybridSim_sub_eq
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (u sw : List Bool) :
    let subPort₁ := WordPort.sum sub subNet₁
    let net₁ := WordPort.sum party (WordPort.sum raw subPort₁)
    let net₂ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))
    let pm := subNetPortMap party raw sub subNet₂
    ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
      (pm.adapt ((fun y => (true :: true :: subPort₁.reply y.1,
        (cert.codec p.secParam p.corrupted).enc y.2)) <$>
        (((S p.secParam p.corrupted).handle (subPort₁.queryDecoder.decode u)).run
          ((cert.codec p.secParam p.corrupted).decode sw)))) =
    wordHandle (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net net₂) (WordInterface.net net₁) cert.codec
      p ((), true :: true :: u) sw := by
  intro subPort₁ net₁ net₂ pm
  let base := ((S p.secParam p.corrupted).handle (subPort₁.queryDecoder.decode u)).run
    ((cert.codec p.secParam p.corrupted).decode sw)
  let ftag : RoutedNetR SubOut NR₁ × (S p.secParam p.corrupted).State → List Bool × List Bool :=
    fun y => (true :: true :: subPort₁.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)
  let fenc : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × (S p.secParam p.corrupted).State →
      List Bool × List Bool :=
    fun y => (net₁.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)
  have hhandle :
      ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S p.secParam p.corrupted).handle (.inr (.inr (subPort₁.queryDecoder.decode u)))).run
        ((cert.codec p.secParam p.corrupted).decode sw) =
      Prod.map (fun r => (.inr (.inr r) : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) id <$>
        pm.adapt base :=
    (OracleComp.interpret_bind _ _ _).trans
      ((bind_congr fun _ => OracleComp.interpret_pure _ _).trans
        ((map_eq_bind_pure_comp _
          (Prod.map (fun r => (.inr (.inr r) : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) id)
          _).symm.trans (congrArg _ (OracleComp.substitute_eq_interpret _ _).symm)))
  dsimp only [wordHandle, WordInterface.net]
  have hqdec : net₁.queryDecoder.decode (true :: true :: u) =
      .inr (.inr (subPort₁.queryDecoder.decode u)) := rfl
  rw [hqdec, hhandle]
  dsimp only [ProbOracleComp.lowerWith]
  have hL := (congrArg (ProbOracleComp.simulate ((WordInterface.net net₂).lowerQuery p.replyBound))
    (ProbOracleComp.simulate_map _ ftag base)).trans
    (ProbOracleComp.simulate_map _ ftag (pm.adapt base))
  have hR := (congrArg (Functor.map fenc) (ProbOracleComp.simulate_map
    ((WordInterface.net net₂).lowerQuery p.replyBound)
    (Prod.map (fun r => (.inr (.inr r) : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) id)
    (pm.adapt base))).trans (Functor.map_map _ fenc _)
  exact hL.trans hR.symm

private theorem hybridSim_growth_poly
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    PolyBounded (fun pair : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits pair).length)
      (fun pair => cert.growth ⟨pair.1.secParam, pair.1.replyBound + c₀, pair.1.corrupted⟩
        pair.2.tail.tail) := by
  intro c₀
  have hshift : ComputableInPolyTime
      (fun pair : PPTParam n × List Bool =>
        ((⟨pair.1.secParam, pair.1.replyBound + c₀, pair.1.corrupted⟩ : PPTParam n),
          pair.2.tail.tail))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by fun_prop
  exact cert.growth_poly.comp hshift.polyBounded_length

private theorem hybridSim_handle_ppt
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let net₁ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))
    let net₂ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))
    IsOraclePPTOn (encHybridSimArg n) (encProd encBits encBits) (fun x : HybridSimArg n =>
      wordHandle (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
        (WordInterface.net net₂) (WordInterface.net net₁) cert.codec x.1 x.2.1 x.2.2) := by
  intro net₁ net₂
  have h1 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    (computable_hybridSimArg_word (n := n))
  have h2 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    (ComputableInPolyTime.bitsTail.comp (computable_hybridSimArg_word (n := n)))
  refine (IsOraclePPTOn.cond (h1.bool_and' h2)
    (hybridSim_sub_ppt party raw sub subNet₁ subNet₂ cert)
    (hybridSim_pass_ppt party raw sub subNet₁ subNet₂ cert)).congr fun x _ o t => ?_
  rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
  refine congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  case cons.true.cons.true =>
    simp only [Function.comp_def, List.headD, List.tail, Bool.true_and, ↓reduceIte]
    exact hybridSim_sub_eq party raw sub subNet₁ subNet₂ cert p u sw
  all_goals
    simp only [Function.comp_def, List.headD, List.tail, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    exact hybridSim_pass_eq party raw sub subNet₁ subNet₂ cert p _ sw _ rfl
      ((StateT.run_lift _ _).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _)))

private theorem hybridSim_preserve
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let subPort₂ := WordPort.sum sub subNet₂
    let net₁ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))
    let net₂ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))
    let c₀ := (subPort₂.reply (.inl none)).length
    ∀ (p : PPTParam n) (req : Unit × List Bool) (s : (S p.secParam p.corrupted).State)
      (res : List Bool × List Bool),
      res ∈ OracleComp.support
        (wordHandle (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
          (WordInterface.net net₂) (WordInterface.net net₁) cert.codec p req
          ((cert.codec p.secParam p.corrupted).enc s)) →
      res.2.length ≤ ((cert.codec p.secParam p.corrupted).enc s).length +
        cert.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ req.2.tail.tail := by
  intro subPort₂ net₁ net₂ c₀ p ⟨⟨⟩, w⟩ s res hres
  have hpass {w' : List Bool} {q₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂)}
      (hqw : net₂.query q₂ = passQueryWord party raw w')
      (hh : ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          S p.secParam p.corrupted).handle (net₁.queryDecoder.decode w')).run
          ((cert.codec p.secParam p.corrupted).decode ((cert.codec p.secParam p.corrupted).enc s)) =
        (fun r => (outerReply r,
          (cert.codec p.secParam p.corrupted).decode
            ((cert.codec p.secParam p.corrupted).enc s))) <$> queryNet q₂)
      (hres' : res ∈ OracleComp.support
        (wordHandle (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
          (WordInterface.net net₂) (WordInterface.net net₁) cert.codec p ((), w')
          ((cert.codec p.secParam p.corrupted).enc s))) :
      res.2.length ≤ ((cert.codec p.secParam p.corrupted).enc s).length +
        cert.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ w'.tail.tail := by
    have heq := hybridSim_pass_eq party raw sub subNet₁ subNet₂ cert p w'
      ((cert.codec p.secParam p.corrupted).enc s) q₂ hqw hh
    have hmem := (congrArg (fun prog => res ∈ OracleComp.support prog) heq).mpr hres'
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
    rw [(cert.codec p.secParam p.corrupted).decode_enc]
    exact Nat.le_add_right _ _
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  case cons.true.cons.true =>
    have heq := hybridSim_sub_eq party raw sub subNet₁ subNet₂ cert p u
      ((cert.codec p.secParam p.corrupted).enc s)
    have hmem0 := (congrArg (fun prog => res ∈ OracleComp.support prog) heq).mpr hres
    have hsub := support_lowerWith_portMap_subset (subNetPortMap party raw sub subNet₂)
      (b := p.replyBound) (b' := p.replyBound + c₀) (fun _ w' => by
        dsimp only [subNetPortMap, c₀]; split_ifs
        · have := List.length_take_le p.replyBound w'; simp only [List.length_tail]; omega
        · exact Nat.le_add_left _ _) _ hmem0
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hsub
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsub
    have hmem : ((WordPort.sum sub subNet₁).reply y.1,
        (cert.codec p.secParam p.corrupted).enc y.2) ∈
      OracleComp.support (wordHandle S (WordInterface.net subPort₂)
        (WordInterface.net (WordPort.sum sub subNet₁)) cert.codec
        ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ ((), u)
        ((cert.codec p.secParam p.corrupted).enc s)) := by
      rw [wordHandle, OracleComp.mem_supportWith_map_iff]
      exact ⟨y, hy, rfl⟩
    exact cert.preserve ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ ((), u) s
      ((WordPort.sum sub subNet₁).reply y.1,
        (cert.codec p.secParam p.corrupted).enc y.2) hmem
  all_goals
    exact hpass rfl
      ((StateT.run_lift _ _).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _))) hres

/-- Library construction (no cited definition): lift a subroutine simulator's `PPTCertificate`
through `hybridSim` to the composed outer routed network port, preserving the state codec. -/
@[expose] def PPTCertificate.hybridSim
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    PPTCertificate (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))))
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁)))) where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth p w :=
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    cert.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ w.tail.tail
  growth_poly := by exact hybridSim_growth_poly sub subNet₁ subNet₂ cert
  handle := by exact hybridSim_handle_ppt party raw sub subNet₁ subNet₂ cert
  preserve := by exact hybridSim_preserve party raw sub subNet₁ subNet₂ cert

/-- Library infrastructure (no cited result), toward #6043: `hybridSim` preserves
`Adversary.IsPPT` for any subroutine simulator and outer port family. -/
theorem Adversary.IsPPT.hybridSim
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : S.IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁)) :
    (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).IsPPT
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂)))
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))) :=
  let ⟨cert⟩ := hS
  ⟨cert.hybridSim party raw sub subNet₁ subNet₂⟩

/-- Library infrastructure (no cited result), toward #6043: `hybridSim` preserves global
`Machine.IsReplyBounded`; forwarded outer replies are bounded by `outerReplyWord` on the
`replyBound`-truncated reply word, and subroutine replies add 2 sum-tag bits. -/
theorem Machine.IsReplyBounded.hybridSim
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    Machine.IsReplyBounded (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))))
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁)))) := by
  let subPort₁ := WordPort.sum sub subNet₁
  let subPort₂ := WordPort.sum sub subNet₂
  let net₁ := WordPort.sum party (WordPort.sum raw subPort₁)
  let net₂ := WordPort.sum party (WordPort.sum raw subPort₂)
  let c₀ := (subPort₂.reply (.inl none)).length
  obtain ⟨bS, hbS, hleS⟩ := hS
  obtain ⟨c, d, hcd⟩ := (computable_outerReplyWord party raw).polyBounded_length.exists_le
  have hshift : ComputableInPolyTime
      (fun p : PPTParam n => (⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ : PPTParam n))
      (encPPTParam n) (encPPTParam n) := by fun_prop
  have hbShift : PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => bS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩) :=
    hbS.comp hshift.polyBounded_length
  have hbOut : PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => c * (p.replyBound + 1) ^ d) := by
    have hcomp : ComputableInPolyTime (fun p : PPTParam n => c * (p.replyBound + 1) ^ d)
        (encPPTParam n) encUnary := by fun_prop
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hcomp.polyBounded_length
  refine ⟨fun p => bS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ + 2 + c * (p.replyBound + 1) ^ d,
    (hbShift.add (PolyBounded.const 2)).add hbOut, fun p q s y hy => ?_⟩
  have hpass {q₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂)}
      (hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
        ((fun r => (outerReply (NR₁ := NR₁) r, s)) <$> queryNet q₂))) :
      (net₁.reply y.1).length ≤ c * (p.replyBound + 1) ^ d := by
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query] at hy'
    dsimp only [WordInterface.lowerQuery, WordInterface.net] at hy'
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
    obtain ⟨t, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    rw [← outerReplyWord_eq party raw sub subNet₁ subNet₂]
    have hle := hcd (List.take p.replyBound w)
    have htlen := List.length_take_le p.replyBound w
    simp only [encBits_apply] at hle
    exact hle.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  rcases q with qp | qm | qs
  · rw [show ((UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S p.secParam p.corrupted).handle (.inl qp)).run s =
        (fun r => (outerReply (NR₁ := NR₁) r, s)) <$> queryNet (.inl qp) from
      (StateT.run_lift _ _).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _))] at hy
    exact (hpass hy).trans (Nat.le_add_left _ _)
  · rw [show ((UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S p.secParam p.corrupted).handle (.inr (.inl qm))).run s =
        (fun r => (outerReply (NR₁ := NR₁) r, s)) <$> queryNet (.inr (.inl qm)) from
      (StateT.run_lift _ _).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _))] at hy
    exact (hpass hy).trans (Nat.le_add_left _ _)
  · dsimp only [UC.hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map] at hy
    rw [liftSubNet, OracleComp.interpret_bind] at hy
    simp only [OracleComp.interpret_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hy
    obtain ⟨z, hz, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    have hz' : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net subPort₂)
        (p.replyBound + c₀) (((S p.secParam p.corrupted).handle qs).run s)) :=
      support_lowerWith_liftSubNet party raw sub subNet₂ p.replyBound _ hz
    have hlen := hleS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ qs s z hz'
    dsimp only [WordInterface.net] at hlen
    change (true :: true :: (WordPort.sum sub subNet₁).reply z.1).length ≤ _
    simp only [List.length_cons] at hlen ⊢
    omega

end HybridSimCombinator

end Cslib.Crypto.Protocols.UC
