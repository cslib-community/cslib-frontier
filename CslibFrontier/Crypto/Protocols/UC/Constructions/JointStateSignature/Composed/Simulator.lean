/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.HybridCert
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Plain-model dummy simulator and execution-law equivalence for JUC signatures

Defines the state record `JucPlainSimState` and explicit plain-model dummy simulator
`jucSigPlainDummySim m S` (clamping key words via shared `clampWord` and maintaining an amortized
unary `pendingSignLen` reserve so rejected deliveries preserve the cached reserve). Cross-module
internal helpers consumed by `SimulatorCert` and `Realize` (`keyBound`, `computable_keyBound`,
`plainFwdR`, `optSignLen`, `compSim_hybridSim_sigSim_isPPT`, `eval_exec_compSim_plainDummySim_eq`)
live under `Cslib.Crypto.Protocols.UC.JucPlainInternal`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Strict PPT of `hybridSim (sigSim S)` (opaque `sigSimCertificate`) -/

section HybridSimPPT

private def subNetPortMap {n : ℕ} {I O N B J K XQ XR : Type}
    (party : WordPort (Fin n × I) (Option O)) (raw : WordPort N B)
    (sub : WordPort (Fin n × J) (Option K)) (subNet : WordPort XQ XR) :
    WordInterface.PortMap (WordInterface.net (WordPort.sum sub subNet))
      (WordInterface.net (Computational.outerNetPort party raw sub subNet)) where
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

private theorem support_lowerWith_liftSubNet {n : ℕ} {I O N B J K XQ XR α : Type}
    (party : WordPort (Fin n × I) (Option O)) (raw : WordPort N B)
    (sub : WordPort (Fin n × J) (Option K)) (subNet : WordPort XQ XR)
    (b : ℕ) (prog : ProbOracleComp (netSpec (RoutedNetQ n J XQ) (RoutedNetR K XR)) α) :
    let c₀ := ((WordPort.sum sub subNet).reply (.inl none)).length
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (Computational.outerNetPort party raw sub subNet)) b
      (liftSubNet (In := I) (Out := O) (NetQ := N) (NetR := B) prog)) ⊆
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (WordPort.sum sub subNet)) (b + c₀) prog) := by
  intro c₀
  have hEq : liftSubNet (In := I) (Out := O) (NetQ := N) (NetR := B) prog =
      (subNetPortMap party raw sub subNet).adapt prog :=
    (OracleComp.substitute_eq_interpret _ prog).symm
  rw [hEq]
  exact (subNetPortMap party raw sub subNet).support_lowerWith_adapt_subset (fun _ w => by
    dsimp only [subNetPortMap, c₀]; split_ifs
    · have := List.length_take_le b w; simp only [List.length_tail]; omega
    · omega) prog

private theorem sigSim_handle_snd_eq (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigNetQ) (k : List Bool × List Bool) :
    ((sigSim S κ C).handle q).run k =
      (fun r => (r.1, k)) <$> ((sigSim S κ C).handle q).run k := by
  rcases q with p | (_ | _ | _)
  · simp [sigSim, StateT.run]
  · simp [sigSim, StateT.run]
  · simp only [sigSim, StateT.run, map_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | (_ | (_ | msg) | _ | _) <;> simp [map_bind, map_pure]
  · simp only [sigSim, StateT.run, map_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | (_ | _ | (_ | ⟨pk, msg, sig⟩) | _) <;> simp [map_pure]

private theorem hybridSim_sigSim_snd_eq (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (s : List Bool × List Bool)
    (y : JucPlainRoutedR × (List Bool × List Bool))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m))
      p.replyBound (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle q).run s))) :
    y.2 = s := by
  have hpass {q' : JucPlainRoutedQ m} (h : ∃ fq,
      (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle q').run s) =
      (fun r => (outerReply r, s)) <$> queryNet fq)
      (hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m))
        p.replyBound (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle q').run
          s))) : y.2 = s := by
    obtain ⟨fq, hfq⟩ := h
    rw [hfq] at hy'; dsimp only [ProbOracleComp.lowerWith] at hy'
    have hy'' := (congrArg (fun p => y ∈ OracleComp.support p)
      (ProbOracleComp.simulate_map ((WordInterface.net (jucRealNetPort m)).lowerQuery p.replyBound)
        (fun r : JucRoutedR => (outerReply r, s)) (queryNet fq))).mp hy'
    obtain ⟨_, -, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy''
    exact congrArg Prod.snd heq.symm
  rcases q with p' | q' | q'
  · exact hpass ⟨.inl p', rfl⟩ hy
  · exact hpass ⟨.inr (.inl q'), rfl⟩ hy
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map] at hy
    rw [liftSubNet, OracleComp.interpret_bind] at hy
    simp only [OracleComp.interpret_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hy
    obtain ⟨z, hz, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    have hz' : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
        (p.replyBound + (sigIdealNetPort.reply (.inl none)).length)
        (((sigSim S p.secParam p.corrupted).handle q').run s)) :=
      support_lowerWith_liftSubNet (jucPartyPort m) (jucTickPort m) sigPartyPort
        sigBackPort p.replyBound _ hz
    dsimp only [ProbOracleComp.lowerWith] at hz'
    rw [sigSim_handle_snd_eq S p.secParam p.corrupted q' s] at hz'
    have hz'' := (congrArg (fun p => z ∈ OracleComp.support p)
      (ProbOracleComp.simulate_map ((WordInterface.net sigIdealNetPort).lowerQuery
          (p.replyBound + (sigIdealNetPort.reply (.inl none)).length))
        (fun y : RoutedNetR SigOutput Unit × (List Bool × List Bool) => (y.1, s))
        (((sigSim S p.secParam p.corrupted).handle q').run s))).mp hz'
    obtain ⟨_, -, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hz''
    exact congrArg Prod.snd heq.symm

private abbrev HybridSimArg := PPTParam 2 × (Unit × List Bool) × List Bool

private noncomputable abbrev encHybridSimArg : HybridSimArg ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite Unit) encBits

private theorem computable_hybridSimArg_w :
    ComputableInPolyTime (fun x : HybridSimArg => x.2.1.2) encHybridSimArg encBits := by
  unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop

private theorem computable_hybridSimArg_lim :
    ComputableInPolyTime (fun x : HybridSimArg => x.1.replyBound) encHybridSimArg encUnary := by
  unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop

private def hybridSimFwdQ (m : ℕ) [NeZero m] : JucPlainRoutedQ m → JucRoutedQ m :=
  Sum.elim Sum.inl (Sum.elim (fun q => .inr (.inl q)) fun _ => .inl (0, ⟨0, .keyGen⟩))

private theorem hybridSim_sigSim_pass (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let cert := sigSimCertificate S
    let net₁ := jucSigPlainNetPort m; let net₂ := jucRealNetPort m
    IsOraclePPTOn encHybridSimArg (encProd encBits encBits) (fun x : HybridSimArg =>
      (fun r : JucRoutedR =>
        (net₁.reply (outerReply r),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
        (net₂.replyDecoder.decode <$> (List.take x.1.replyBound <$>
          ProbOracleComp.query
            ((), net₂.query (hybridSimFwdQ m (net₁.queryDecoder.decode x.2.1.2)))))) := by
  let cert := sigSimCertificate S
  let net₁ := jucSigPlainNetPort m; let net₂ := jucRealNetPort m
  have hpw : ComputableInPolyTime (fun x : HybridSimArg => (x.1, x.2.2)) encHybridSimArg
      (encProd (encPPTParam 2) encBits) := by
    unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop
  have houter : ComputableInPolyTime (outerReply (Out := SigOutput) (NetR := Unit)
      (SubOut := SigOutput) (NR₁ := Unit) (NR₂ := SigBackR)) net₂.reply net₁.reply :=
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.sumInl _ _))
        (ComputableInPolyTime.const (encOut := net₁.reply) (.inl none)))).of_enc_eq
      fun r => by rcases r with _ | (_ | _) <;> rfl
  have hfwd : ComputableInPolyTime
      (fun x : HybridSimArg => net₂.query (hybridSimFwdQ m (net₁.queryDecoder.decode x.2.1.2)))
      encHybridSimArg encBits :=
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.sumInl _ _))
        (ComputableInPolyTime.const (encOut := net₂.query) (.inl (0, ⟨0, .keyGen⟩))))).comp
      (net₁.queryDecoder.computableInPolyTime.comp computable_hybridSimArg_w)).encoding_comp
  exact ((IsOraclePPTOn.query_take () hfwd computable_hybridSimArg_lim).map
    net₂.replyDecoder.computableInPolyTime).map_with
      (f := fun (x : HybridSimArg) (r : JucRoutedR) =>
        (net₁.reply (outerReply r),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
      ((houter.comp (ComputableInPolyTime.snd _ _)).encoding_comp.prod
        ((cert.normalize.comp hpw).comp (ComputableInPolyTime.fst _ _)))

private theorem hybridSim_sigSim_sub (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let cert := sigSimCertificate S
    let pm := subNetPortMap (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort
    IsOraclePPTOn encHybridSimArg (encProd encBits encBits) (fun x : HybridSimArg =>
      ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m)) x.1.replyBound
        (pm.adapt ((fun y => (true :: true :: sigRealNetPort.reply y.1,
          (cert.codec x.1.secParam x.1.corrupted).enc y.2)) <$>
          (((sigSim S x.1.secParam x.1.corrupted).handle
            (sigRealNetPort.queryDecoder.decode x.2.1.2.tail.tail)).run
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))))) := by
  let cert := sigSimCertificate S
  let c₀ := (sigIdealNetPort.reply (.inl none)).length
  have htag2 : ComputableInPolyTime
      (fun out : List Bool × List Bool => (true :: true :: out.1, out.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.bitsCons (.const true) (ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _)
  have hprepSub : ComputableInPolyTime
      (fun x : HybridSimArg =>
        (⟨x.1.secParam, x.1.replyBound + c₀, x.1.corrupted⟩, ((), x.2.1.2.tail.tail), x.2.2))
      encHybridSimArg
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net sigRealNetPort).Channel)
        encBits) := by unfold encHybridSimArg HybridSimArg encHandlerCall; fun_prop
  have hpre : IsOraclePPTOn encHybridSimArg (encProd encBits encBits) (fun x : HybridSimArg =>
      ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort) (x.1.replyBound + c₀)
        ((fun y => (true :: true :: sigRealNetPort.reply y.1,
          (cert.codec x.1.secParam x.1.corrupted).enc y.2)) <$>
          (((sigSim S x.1.secParam x.1.corrupted).handle
            (sigRealNetPort.queryDecoder.decode x.2.1.2.tail.tail)).run
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))) :=
    ((cert.handle.preprocess hprepSub).map htag2).congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t)
        ((Functor.map_map _ _ _).trans (ProbOracleComp.simulate_map _ _ _).symm)
  exact WordInterface.isOraclePPTOn_lowerWith_adapt
    (subNetPortMap (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort) hpre
    computable_hybridSimArg_lim fun x _ w => by
      dsimp only [subNetPortMap, c₀]; split_ifs
      · have := List.length_take_le x.1.replyBound w; simp only [List.length_tail]; omega
      · exact Nat.le_add_left _ _

private theorem hybridSim_sigSim_sub_eq (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (u sw : List Bool) :
    let cert := sigSimCertificate S
    let pm := subNetPortMap (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort
    ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m)) p.replyBound
        (pm.adapt ((fun y => (true :: true :: sigRealNetPort.reply y.1,
          (cert.codec p.secParam p.corrupted).enc y.2)) <$>
          (((sigSim S p.secParam p.corrupted).handle (sigRealNetPort.queryDecoder.decode u)).run
            ((cert.codec p.secParam p.corrupted).decode sw)))) =
      (fun y => ((jucSigPlainNetPort m).reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m)) p.replyBound
          (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
            (.inr (.inr (sigRealNetPort.queryDecoder.decode u)))).run
            ((cert.codec p.secParam p.corrupted).decode sw)) := by
  intro cert pm
  let base := ((sigSim S p.secParam p.corrupted).handle
    (sigRealNetPort.queryDecoder.decode u)).run ((cert.codec p.secParam p.corrupted).decode sw)
  let ftag : RoutedNetR SigOutput Unit × (sigSim S p.secParam p.corrupted).State →
      List Bool × List Bool := fun y =>
    (true :: true :: sigRealNetPort.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)
  let fenc : JucPlainRoutedR × (sigSim S p.secParam p.corrupted).State →
      List Bool × List Bool := fun y =>
    ((jucSigPlainNetPort m).reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)
  have hhandle :
      (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
        (.inr (.inr (sigRealNetPort.queryDecoder.decode u)))).run
        ((cert.codec p.secParam p.corrupted).decode sw)) =
      Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id <$> pm.adapt base :=
    (OracleComp.interpret_bind _ _ _).trans
      ((bind_congr fun _ => OracleComp.interpret_pure _ _).trans
        ((map_eq_bind_pure_comp _
          (Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id) _).symm.trans
          (congrArg _ (OracleComp.substitute_eq_interpret _ _).symm)))
  rw [hhandle]
  dsimp only [ProbOracleComp.lowerWith]
  have hL := (congrArg (ProbOracleComp.simulate
      ((WordInterface.net (jucRealNetPort m)).lowerQuery p.replyBound))
      (ProbOracleComp.simulate_map _ ftag base)).trans
    (ProbOracleComp.simulate_map _ ftag (pm.adapt base))
  have hR := (congrArg (Functor.map fenc) (ProbOracleComp.simulate_map
      ((WordInterface.net (jucRealNetPort m)).lowerQuery p.replyBound)
      (Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id) (pm.adapt base))).trans
    (Functor.map_map _ fenc _)
  exact hL.trans hR.symm

private theorem hybridSim_sigSim_pass_eq (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (w sw : List Bool) (q₂ : JucRoutedQ m)
    (hfq : hybridSimFwdQ m ((jucSigPlainNetPort m).queryDecoder.decode w) = q₂)
    (hh : (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
        ((jucSigPlainNetPort m).queryDecoder.decode w)).run
        (((sigSimCertificate S).codec p.secParam p.corrupted).decode sw)) =
      (fun r => (outerReply r, ((sigSimCertificate S).codec p.secParam p.corrupted).decode sw)) <$>
        queryNet q₂) :
    let cert := sigSimCertificate S
    let net₁ := jucSigPlainNetPort m; let net₂ := jucRealNetPort m
    (fun r : JucRoutedR =>
        (net₁.reply (outerReply r),
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode sw))) <$>
      (net₂.replyDecoder.decode <$> (List.take p.replyBound <$>
        ProbOracleComp.query
          ((), net₂.query (hybridSimFwdQ m (net₁.queryDecoder.decode w))))) =
    (fun y => (net₁.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
        (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
          ((WordInterface.net net₁).decodeQuery () w)).run
          ((cert.codec p.secParam p.corrupted).decode sw)) := by
  intro cert net₁ net₂
  rw [hfq]
  have hq : (WordInterface.net net₁).decodeQuery () w = net₁.queryDecoder.decode w := rfl
  rw [hq, hh]
  dsimp only [ProbOracleComp.lowerWith]
  have h1 := ProbOracleComp.simulate_map ((WordInterface.net net₂).lowerQuery p.replyBound)
    (fun r : JucRoutedR =>
      ((outerReply r : JucPlainRoutedR), (cert.codec p.secParam p.corrupted).decode sw))
    (queryNet q₂)
  have h2 := ProbOracleComp.simulate_query ((WordInterface.net net₂).lowerQuery p.replyBound)
    (q := q₂)
  exact (congrArg _ h2.symm).trans
    ((Functor.map_map _
      (fun y : JucPlainRoutedR × (sigSim S p.secParam p.corrupted).State =>
        (net₁.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)) _).symm.trans
      (congrArg _ h1.symm))

private theorem hybridSim_sigSim_isPPT (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    ∃ cert : PPTCertificate
      (hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S))
      (WordInterface.net (jucRealNetPort m)) (WordInterface.net (jucSigPlainNetPort m)),
      ∀ (p : PPTParam 2) (q : JucPlainRoutedQ m) (s : List Bool × List Bool)
        (y : JucPlainRoutedR × (List Bool × List Bool)),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m))
          p.replyBound (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit) (sigSim S)
            p.secParam p.corrupted).handle q).run s)) →
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length := by
  let cert := sigSimCertificate S
  let net₁ := jucSigPlainNetPort m; let net₂ := jucRealNetPort m
  have h1 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    computable_hybridSimArg_w
  have h2 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    (ComputableInPolyTime.bitsTail.comp computable_hybridSimArg_w)
  refine ⟨{
    codec := cert.codec, init := cert.init, normalize := cert.normalize
    growth := fun _ _ => 0, growth_poly := PolyBounded.const 0
    handle := (IsOraclePPTOn.cond (h1.bool_and' h2)
        (hybridSim_sigSim_sub m S) (hybridSim_sigSim_pass m S)).congr fun x _ o t => by
      rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
      refine congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
      rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
      case cons.true.cons.true =>
        simp only [List.headD, List.tail, Bool.true_and, ↓reduceIte, Function.comp_def, wordHandle]
        have hqdec : (WordInterface.net net₁).decodeQuery () (true :: true :: u) =
            .inr (.inr (sigRealNetPort.queryDecoder.decode u)) := rfl
        rw [hqdec]; exact hybridSim_sigSim_sub_eq m S p u sw
      all_goals
        simp only [List.headD, List.tail, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Function.comp_def, wordHandle]
        exact hybridSim_sigSim_pass_eq m S p _ sw _ rfl rfl
    preserve := fun p req s res hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      replace hy := (congrArg (fun st : List Bool × List Bool =>
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
          (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
            ((WordInterface.net net₁).decodeQuery req.1 req.2)).run st)))
        ((cert.codec p.secParam p.corrupted).decode_enc s)).mp hy
      have hs := hybridSim_sigSim_snd_eq m S p _ s y hy
      dsimp only at hs ⊢; rw [hs]; exact Nat.le_add_right _ _ },
    fun p q s y hy => by
      have hs := hybridSim_sigSim_snd_eq m S p q s y hy
      dsimp only at hs ⊢; rw [hs]⟩

/-- Internal certificate (consumed by `Realize`): `compSim (hybridSim (sigSim S)) A` is
strict-PPT whenever `A` is strict-PPT. -/
theorem JucPlainInternal.compSim_hybridSim_sigSim_isPPT (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control) :
    (compSim (hybridSim (sigSim S)) A).IsPPT (jucRealNetPort m) control := by
  obtain ⟨a⟩ := hA
  obtain ⟨hcert, hng⟩ := hybridSim_sigSim_isPPT m S
  obtain ⟨bD, hbD_poly, hbD⟩ := sigSim_isReplyBounded S
  obtain ⟨bO, hbO_poly, hbO⟩ := WordInterface.exists_polyBounded_reply_take (n := 2)
    (WordInterface.net (jucRealNetPort m))
  let c₀ := (sigIdealNetPort.reply (.inl none)).length
  let c₁ := ((jucSigPlainNetPort m).reply (.inl none)).length
  have hshift : ComputableInPolyTime
      (fun p : PPTParam 2 => (⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ : PPTParam 2))
      (encPPTParam 2) (encPPTParam 2) := by fun_prop
  refine a.isPPT_comp_of_replyBounded_nongrowing hcert
    ⟨fun p => bD ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ + bO p + c₁ + 2,
      (((hbD_poly.comp hshift.polyBounded_length).add hbO_poly).add (.const c₁)).add (.const 2),
      fun p q s x hx => ?_⟩ hng
  have hpass : ∀ (q₂ : JucRoutedQ m) (w : List Bool),
      ((jucSigPlainNetPort m).reply (outerReply
        ((jucRealNetPort m).replyDecoder.decode (List.take p.replyBound w)))).length ≤
        bO p + c₁ := fun q₂ w => by
    have h1 : ((jucRealNetPort m).reply
        ((jucRealNetPort m).replyDecoder.decode (List.take p.replyBound w))).length ≤ bO p :=
      hbO p q₂ w
    rcases hr : (jucRealNetPort m).replyDecoder.decode (List.take p.replyBound w) with o | (b | _)
    · rw [hr] at h1; change (false :: (jucPartyPort m).reply o).length ≤ _
      change (false :: (jucPartyPort m).reply o).length ≤ _ at h1; omega
    · rw [hr] at h1; change (true :: false :: (jucTickPort m).reply b).length ≤ _
      change (true :: false :: (jucTickPort m).reply b).length ≤ _ at h1; omega
    · change c₁ ≤ _; omega
  have hpassStep {q' : JucPlainRoutedQ m} (fq : JucRoutedQ m)
      (heq : (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle q').run s) =
        (fun r => (outerReply r, s)) <$> queryNet fq)
      (hx' : x ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m))
        p.replyBound (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle q').run
          s))) :
      ((WordInterface.net (jucSigPlainNetPort m)).reply q' x.1).length ≤
        bD ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ + bO p + c₁ + 2 := by
    rw [heq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery] at hx'
    obtain ⟨_, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx'
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    have := hpass fq w; dsimp only [WordInterface.net]; omega
  rcases q with p' | q' | q'
  · exact hpassStep (.inl p') rfl hx
  · exact hpassStep (.inr (.inl q')) rfl hx
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map] at hx
    rw [liftSubNet, OracleComp.interpret_bind] at hx
    simp only [OracleComp.interpret_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hx
    obtain ⟨z, hz, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have h1 := hbD ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ q' s z
      (support_lowerWith_liftSubNet (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort
        p.replyBound _ hz)
    dsimp only [WordInterface.net] at h1
    change (true :: true :: sigRealNetPort.reply z.1).length ≤ _
    simp only [List.length_cons]; omega

end HybridSimPPT

/-! ### Plain-model dummy simulator via opaque `jucSigSimCertificate` and amortized potential -/

/-- State of `jucSigPlainDummySim m S`: inner `jucSigSim` state, sampled signature key pair, and
cached unary length reserve `pendingSignLen` (`0` when no signature is pending, `msg.length + 1`
when `msg` is pending) used to amortize superlinear signature-length growth across `.tickSign`
activations. -/
structure JucPlainSimState where
  /-- Inner `jucSigSim` state tracking `fsig` verification key, pending slots, and tables. -/
  sigState : SigState
  /-- Public verification key sampled by `S.keyGen κ`. -/
  pk : List Bool
  /-- Secret signing key sampled by `S.keyGen κ`. -/
  sk : List Bool
  /-- Amortized unary pending-signature length reserve (`0` or `msg.length + 1`). -/
  pendingSignLen : ℕ

section PlainDummySim

private theorem exists_key_bound (S : WordSignatureScheme) :
    ∃ ck dk : ℕ, ∀ κ (k : List Bool × List Bool), k ∈ (S.keyGen κ).eval.support →
      k.1.length ≤ ck * (κ + 1) ^ dk ∧ k.2.length ≤ ck * (κ + 1) ^ dk := by
  obtain ⟨ck, dk, hck⟩ := S.keyGen_ppt.length_le
  refine ⟨ck, dk, fun κ k hk => ?_⟩
  have h := hck κ k hk
  simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate] at h
  exact ⟨by omega, by omega⟩

/-- Internal polynomial key-length bound extracted from `S.keyGen_ppt`. -/
noncomputable def JucPlainInternal.keyBound (S : WordSignatureScheme) (κ : ℕ) : ℕ :=
  let b := exists_key_bound S; b.choose * (κ + 1) ^ b.choose_spec.choose

/-- Internal polytime computability of `JucPlainInternal.keyBound S` in unary. -/
theorem JucPlainInternal.computable_keyBound (S : WordSignatureScheme) :
    ComputableInPolyTime (JucPlainInternal.keyBound S) encUnary encUnary := by
  unfold JucPlainInternal.keyBound; fun_prop

private theorem keyGen_le_keyBound (S : WordSignatureScheme) {κ : ℕ} {k : List Bool × List Bool}
    (hk : k ∈ (S.keyGen κ).eval.support) :
    k.1.length ≤ JucPlainInternal.keyBound S κ ∧ k.2.length ≤ JucPlainInternal.keyBound S κ :=
  (exists_key_bound S).choose_spec.choose_spec κ k hk

/-- Internal reply map from `JucRoutedR` to `JucPlainRoutedR` for forwarded activations. -/
@[expose] def JucPlainInternal.plainFwdR : JucRoutedR → JucPlainRoutedR
  | .inl o => .inl o
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr (.inl o)) => .inr (.inr (.inl o))
  | .inr (.inr (.inr _)) => .inr (.inr (.inl none))

/-- Internal unary cache encoding `none ↦ 0` and `some msg ↦ msg.length + 1`. -/
@[expose] def JucPlainInternal.optSignLen : Option (List Bool) → ℕ
  | none => 0
  | some msg => msg.length + 1

/-- Plain-model simulator for `dummyAdversary` against `jucSigPlainProtocol m S`. Identically
distributed to `compSim (jucSigSim m) (hybridSim (sigSim S))` on every execution, while clamping
key words at `JucPlainInternal.keyBound S κ` and caching `pendingSign` length so its strict-PPT
certificate invokes `jucSigSimCertificate m` as an opaque codec/certificate with an amortized
unary potential (while operational equivalence inspects `jucSigSim`). -/
@[expose] noncomputable def jucSigPlainDummySim (m : ℕ) (S : WordSignatureScheme) :
    ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR :=
  fun κ C =>
    let jcall (q : JucRoutedQ m) (e : SigState) := ((jucSigSim m κ C).handle q).run e
    let runFwd (fq : JucRoutedQ m) :
        StateT JucPlainSimState
          (ProbOracleComp (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR)))
          JucPlainRoutedR := fun st => do
      let (r0, e0) ← jcall (.inr (.inr (.inr .pollSign))) st.sigState
      let (r, e1) ← jcall fq e0
      let (r1, e2) ← jcall (.inr (.inr (.inr .pollSign))) e1
      let cs' := if (signRequest (subReply r0)).isNone then
          JucPlainInternal.optSignLen (signRequest (subReply r1))
        else st.pendingSignLen
      return (JucPlainInternal.plainFwdR r, { st with sigState := e2, pendingSignLen := cs' })
    { State := JucPlainSimState
      init := do
        let keys ← S.keyGen κ
        return ⟨{ signerCorrupt := decide ((0 : Fin 2) ∈ C) }, keys.1, keys.2, 0⟩
      handle
        | .inl p => runFwd (.inl p)
        | .inr (.inl jn) => runFwd (.inr (.inl jn))
        | .inr (.inr (.inl p)) => runFwd (.inr (.inr (.inl p)))
        | .inr (.inr (.inr .tickKeyGen)) => fun st => do
          let pk := clampWord (JucPlainInternal.keyBound S κ) st.pk
          let (_, e') ← jcall (.inr (.inr (.inr (.deliverKeyGen pk)))) st.sigState
          return (.inr (.inr (.inr ())), { st with sigState := e' })
        | .inr (.inr (.inr .tickSign)) => fun st => do
          let (r0, e0) ← jcall (.inr (.inr (.inr .pollSign))) st.sigState
          match signRequest (subReply r0) with
          | some msg =>
            if msg.length + 1 ≤ st.pendingSignLen then do
              let sig ← ProbOracleComp.sample
                (S.sign (clampWord (JucPlainInternal.keyBound S κ) st.sk) msg)
              let (_, e') ← jcall (.inr (.inr (.inr (.deliverSign sig)))) e0
              let (r1, e'') ← jcall (.inr (.inr (.inr .pollSign))) e'
              let cs' := if (signRequest (subReply r1)).isNone then 0 else st.pendingSignLen
              return (.inr (.inr (.inr ())), { st with sigState := e'', pendingSignLen := cs' })
            else return (.inr (.inr (.inr ())), { st with sigState := e0 })
          | none => return (.inr (.inr (.inr ())), { st with sigState := e0 })
        | .inr (.inr (.inr .tickVerify)) => fun st => do
          let (r0, e0) ← jcall (.inr (.inr (.inr .pollVerify))) st.sigState
          match verifyRequest (subReply r0) with
          | some (pk, msg, sig) => do
            let (_, e') ← jcall (.inr (.inr (.inr (.deliverVerify (S.verify pk msg sig))))) e0
            return (.inr (.inr (.inr ())), { st with sigState := e' })
          | none => return (.inr (.inr (.inr ())), { st with sigState := e0 }) }

/-! ### Execution-law bridge via `Machine.runFrom_map_state` -/

open JucPlainInternal (keyBound plainFwdR optSignLen)

private def liftPlainState (keys : List Bool × List Bool) (e : SigState) : JucPlainSimState :=
  ⟨e, keys.1, keys.2, optSignLen e.pendingSign⟩

private theorem compSim_jucSig_handle_run (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : JucPlainRoutedQ m) (keys : List Bool × List Bool) (e : SigState) :
    ((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e) =
      (fun p => (p.1.1, (p.1.2, p.2))) <$>
        (jucSigSim m κ C).runFrom
          (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle q).run keys) e := rfl

private theorem compSim_jucSig_run_pass (m κ : ℕ)
    (C : Finset (Fin 2)) (fq : JucRoutedQ m) (keys : List Bool × List Bool) (e : SigState) :
    (fun p : (JucPlainRoutedR × (List Bool × List Bool)) × SigState => (p.1.1, (p.1.2, p.2))) <$>
      (jucSigSim m κ C).runFrom
        (queryNet fq >>= fun a => pure (outerReply a, keys)) e =
      (fun y : JucRoutedR × SigState => (outerReply y.1, (keys, y.2))) <$>
        ((jucSigSim m κ C).handle fq).run e := by
  let sE : (jucSigSim m κ C).State := e
  change (fun p : (JucPlainRoutedR × (List Bool × List Bool)) × (jucSigSim m κ C).State =>
      (p.1.1, (p.1.2, p.2))) <$>
    (jucSigSim m κ C).runFrom (queryNet fq >>= fun a => pure (outerReply a, keys)) sE = _
  rw [Machine.runFrom_bind, queryNet, Machine.runFrom_query]
  simp only [Machine.runFrom_pure, map_bind, map_pure]
  exact (map_eq_bind_pure_comp (m := ProbOracleComp _)
    (fun y : JucRoutedR × (jucSigSim m κ C).State => (outerReply y.1, (keys, y.2))) _).symm

private theorem jucSim_runFrom_liftSubNet_query (m κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 SigInput SigBackQ) {α : Type}
    (k : RoutedNetR SigOutput SigBackR → ProbOracleComp (netSpec (JucRoutedQ m) JucRoutedR) α)
    (e : SigState) :
    (jucSigSim m κ C).runFrom
      (liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (queryNet sq) >>= k) e =
      ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= fun y =>
        (jucSigSim m κ C).runFrom (k (subReply y.1)) y.2 := by
  let sE : (jucSigSim m κ C).State := e
  have hq : liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit)
      (queryNet sq : ProbOracleComp
        (netSpec (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR))
        (RoutedNetR SigOutput SigBackR)) =
      (subReply : JucRoutedR → RoutedNetR SigOutput SigBackR) <$>
        (queryNet (.inr (.inr sq)) : ProbOracleComp (netSpec (JucRoutedQ m) JucRoutedR)
          JucRoutedR) :=
    OracleComp.interpret_query _ (Sum.inr sq)
  change (jucSigSim m κ C).runFrom
    (liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (queryNet sq) >>= k) sE = _
  rw [hq, bind_map_left, Machine.runFrom_bind, queryNet, Machine.runFrom_query]

private theorem compSim_hybridSim_sigSim_keys_eq (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : JucPlainRoutedQ m) (keys : List Bool × List Bool) (e : SigState) :
    (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e)) =
      (fun y => (y.1, (keys, y.2.2))) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e)) := by
  let fk : JucPlainRoutedR × ((List Bool × List Bool) × SigState) →
      JucPlainRoutedR × ((List Bool × List Bool) × SigState) := fun y => (y.1, (keys, y.2.2))
  rw [compSim_jucSig_handle_run]
  rcases q with pr | jn | sq
  · refine (compSim_jucSig_run_pass m κ C (.inl pr) keys e).trans ?_
    exact (Functor.map_map _ fk _).symm.trans
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inl pr) keys e).symm)
  · refine (compSim_jucSig_run_pass m κ C (.inr (.inl jn)) keys e).trans ?_
    exact (Functor.map_map _ fk _).symm.trans
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl jn)) keys e).symm)
  · have hsub : ((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle (.inr (.inr sq))).run keys =
        Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id <$>
          liftSubNet (((sigSim S κ C).handle sq).run keys) :=
      (OracleComp.interpret_bind _ _ _).trans
        ((bind_congr fun _ => OracleComp.interpret_pure _ _).trans
          (map_eq_bind_pure_comp _ _ _).symm)
    rw [hsub]
    let p₀ := liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (((sigSim S κ C).handle sq).run keys)
    have hR : (fun p : (JucPlainRoutedR × (List Bool × List Bool)) × SigState =>
          (p.1.1, (p.1.2, p.2))) <$>
        (jucSigSim m κ C).runFrom
          (Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id <$> p₀) e =
        (fun p : (RoutedNetR SigOutput Unit × (List Bool × List Bool)) × SigState =>
          ((.inr (.inr p.1.1) : JucPlainRoutedR), (p.1.2, p.2))) <$>
          (jucSigSim m κ C).runFrom p₀ e :=
      (congrArg _ (Machine.runFrom_map (jucSigSim m κ C) _ p₀ e)).trans (Functor.map_map _ _ _)
    have hp₀ : p₀ = (fun y : RoutedNetR SigOutput Unit × (List Bool × List Bool) =>
        (y.1, keys)) <$> p₀ :=
      (congrArg liftSubNet (sigSim_handle_snd_eq S κ C sq keys)).trans
        (OracleComp.interpret_map _ _ _)
    have hL : (fun p : (RoutedNetR SigOutput Unit × (List Bool × List Bool)) × SigState =>
          ((.inr (.inr p.1.1) : JucPlainRoutedR), (p.1.2, p.2))) <$>
          (jucSigSim m κ C).runFrom p₀ e =
        (fun p : (RoutedNetR SigOutput Unit × (List Bool × List Bool)) × SigState =>
          ((.inr (.inr p.1.1) : JucPlainRoutedR), (keys, p.2))) <$>
          (jucSigSim m κ C).runFrom p₀ e :=
      (congrArg (fun p => (fun q : (RoutedNetR SigOutput Unit × (List Bool × List Bool)) ×
          SigState => ((.inr (.inr q.1.1) : JucPlainRoutedR), (q.1.2, q.2))) <$>
          (jucSigSim m κ C).runFrom p e) hp₀).trans
        ((congrArg _ (Machine.runFrom_map (jucSigSim m κ C) _ p₀ e)).trans (Functor.map_map _ _ _))
    exact hR.trans (hL.trans ((Functor.map_map _ fk _).symm.trans (congrArg _ hR.symm)))

private theorem compSim_jucSig_run_sub_query (m κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 SigInput SigBackQ)
    (f : RoutedNetR SigOutput SigBackR → RoutedNetR SigOutput Unit)
    (keys : List Bool × List Bool) (e : SigState) :
    (fun p : (JucPlainRoutedR × (List Bool × List Bool)) × SigState => (p.1.1, (p.1.2, p.2))) <$>
      (jucSigSim m κ C).runFrom
        (liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (NetQ := JucNetQ m) (NetR := Unit)
          ((queryNet sq >>= fun r => pure (f r, keys)) >>= fun y =>
            pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2))) e =
      ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= fun y =>
        pure (.inr (.inr (f (subReply y.1))), (keys, y.2)) := by
  have hi : liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit)
      ((queryNet sq >>= fun r => pure (f r, keys)) >>= fun y =>
        pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2)) =
      liftSubNet (queryNet sq) >>= fun r => pure (.inr (.inr (f r)), keys) := by
    simp only [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_pure,
      bind_assoc, pure_bind]
  refine (congrArg _ (congrArg (fun p => (jucSigSim m κ C).runFrom p e) hi)).trans ?_
  refine (congrArg _ (jucSim_runFrom_liftSubNet_query m κ C sq _ e)).trans ?_
  refine (map_bind _ _ _).trans (bind_congr fun y => ?_)
  exact (congrArg _ (Machine.runFrom_pure _ _ _)).trans (map_pure _ _)

private theorem jucSigSim_inr_inr_bind {α : Type} (m κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 SigInput SigBackQ) (e : SigState)
    (f g : JucRoutedR × SigState → ProbOracleComp (netSpec (JucIdealQ m)
      (RoutedNetR SigOutput SigBackR)) α)
    (h : f (.inr (.inr (sigRoutedNet C sq e).1), (sigRoutedNet C sq e).2) =
      g (.inr (.inr (sigRoutedNet C sq e).1), (sigRoutedNet C sq e).2)) :
    ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= f =
      ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= g := by
  simp only [jucSigSim, StateT.run]
  cases jucForward (m := m) C e sq <;>
    simp only [bind_assoc, pure_bind, h]

private theorem sigRoutedCall_pendingSign_of_some (C : Finset (Fin 2)) (i : Fin 2)
    (x : SigInput) {e : SigState} {msg : List Bool} (he : e.pendingSign = some msg) :
    (sigRoutedCall C i x e).2.pendingSign = some msg := by
  by_cases hc : i ∈ C
  · simp only [sigRoutedCall, hc, ↓reduceIte, he]
  · simp only [sigRoutedCall, hc, ↓reduceIte, fsigOnInput]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
        simp only [SigSlots.onInput, ↓reduceIte, SigSlots.onSigner, he,
          Option.isNone_some, Bool.and_false, Bool.false_eq_true]
      split_ifs <;> first | rfl | exact he
    · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
        simp only [SigSlots.onInput, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
          SigSlots.onVerifier, he]
      split_ifs <;> first | rfl | exact he

private theorem compSim_jucSig_run_tickSign (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool) (e : SigState) :
    (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
      (.inr (.inr (.inr .tickSign)))).run (keys, e)) =
      match e.pendingSign with
      | none => pure (.inr (.inr (.inr ())), (keys, e))
      | some msg =>
        ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
          ((jucSigSim m κ C).handle (.inr (.inr (.inr (.deliverSign sig))))).run e >>= fun y =>
            pure (.inr (.inr (.inr ())), (keys, y.2)) := by
  rw [compSim_jucSig_handle_run]
  have hq1 : ((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle
      (.inr (.inr (.inr .tickSign)))).run keys =
      liftSubNet (queryNet (.inr .pollSign)) >>= fun r =>
        liftSubNet ((match signRequest r with
          | none => pure (.inr (), keys)
          | some msg => do
            let sig ← ProbOracleComp.sample (S.sign keys.2 msg)
            let _ ← queryNet (.inr (.deliverSign sig))
            pure (.inr (), keys)) >>= fun y =>
          pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2)) :=
    (OracleComp.interpret_bind _ _ _).trans
      ((congrArg (fun p => p >>= _) (OracleComp.interpret_bind _ _ _)).trans
        ((bind_assoc _ _ _).trans (bind_congr fun r => by
          rcases r with _ | (_ | (_ | _) | (_ | _) | _) <;>
            exact (OracleComp.interpret_bind _ _ _).symm)))
  refine (congrArg _ (congrArg (fun p => (jucSigSim m κ C).runFrom p e) hq1)).trans ?_
  refine (congrArg _ (jucSim_runFrom_liftSubNet_query m κ C (.inr .pollSign) _ e)).trans ?_
  have hpoll : ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e =
      pure (.inr (.inr (.inr (.signPending e.pendingSign))), e) := rfl
  refine (congrArg _ ((congrArg (fun p => p >>= _) hpoll).trans (pure_bind _ _))).trans ?_
  dsimp only [subReply, signRequest]
  cases he : e.pendingSign with
  | none =>
    simp only [pure_bind, liftSubNet, OracleComp.interpret_pure]; rfl
  | some msg =>
    have hsamp : liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit)
        (((ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
          (queryNet (.inr (.deliverSign sig)) :
            ProbOracleComp (netSpec (RoutedNetQ 2 SigInput SigBackQ)
              (RoutedNetR SigOutput SigBackR)) _) >>= fun _ => pure (.inr (), keys)) >>= fun y =>
          pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2))) =
        ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
          liftSubNet (queryNet (.inr (.deliverSign sig))) >>= fun _ =>
            pure (.inr (.inr (.inr ())), keys) := by
      simp only [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_pure,
        bind_assoc, pure_bind]
      congr 1
      exact (ProbOracleComp.interpret_sample _ _ _).trans
        (OracleComp.substitute_eq_interpret _ _).symm
    refine (congrArg _ (congrArg (fun p => (jucSigSim m κ C).runFrom p e) hsamp)).trans ?_
    refine (congrArg _ (Machine.runFrom_bind (jucSigSim m κ C) _ _ e)).trans ?_
    refine (congrArg _ ((congrArg (fun p => p >>= _)
      (Machine.runFrom_sample (jucSigSim m κ C) (S.sign keys.2 msg) e)).trans
      (bind_map_left _ _ _))).trans ?_
    refine (map_bind (m := ProbOracleComp _) _ _ _).trans (bind_congr fun sig => ?_)
    refine (congrArg _ (jucSim_runFrom_liftSubNet_query m κ C (.inr (.deliverSign sig)) _ e)).trans
      ?_
    refine (map_bind (m := ProbOracleComp _) _ _ _).trans (bind_congr fun y => ?_)
    exact (congrArg _ (Machine.runFrom_pure (jucSigSim m κ C) _ y.2)).trans rfl

private theorem plainDummySim_handle_lift_tickSign (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool)
    (hsk : keys.2.length ≤ keyBound S κ) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr .tickSign)))).run
        (liftPlainState keys e) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inr .tickSign)))).run (keys, e)) := by
  rw [compSim_jucSig_run_tickSign]
  have hp0 : ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e =
      pure (.inr (.inr (.inr (.signPending e.pendingSign))), e) := rfl
  refine (congrArg (fun p => p >>= _) hp0).trans ((pure_bind _ _).trans ?_)
  clear hp0
  rcases e with ⟨⟨kgp, ps, so, pv, vo⟩, sc, vk, sp, vt⟩
  dsimp only [subReply, signRequest, liftPlainState]
  cases ps with
  | none => exact (map_pure _ _).symm
  | some msg =>
    let e : SigState := ⟨⟨kgp, some msg, so, pv, vo⟩, sc, vk, sp, vt⟩
    simp only [optSignLen, le_refl, ↓reduceIte, clampWord_of_le hsk]
    refine Eq.trans ?_ (map_bind _ _ _).symm
    refine bind_congr fun sig => ?_
    refine Eq.trans ?_ (map_bind _ _ _).symm
    refine jucSigSim_inr_inr_bind m κ C (.inr (.deliverSign sig)) e _ _ ?_
    have hp1 : ∀ s : SigState, ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run s =
        pure (.inr (.inr (.inr (.signPending s.pendingSign))), s) := fun _ => rfl
    refine (congrArg (fun p => p >>= _) (hp1 _)).trans ((pure_bind _ _).trans ?_)
    refine Eq.trans ?_ (map_pure _ _).symm
    dsimp only [subReply, signRequest, Prod.map, id_eq, liftPlainState]
    simp only [sigRoutedNet_inr, fsigOnBackdoor, e]
    cases e.acceptsSig msg sig <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Option.isNone_some]

private theorem compSim_jucSig_run_tickVerify (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool) (e : SigState) :
    (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
      (.inr (.inr (.inr .tickVerify)))).run (keys, e)) =
      match e.pendingVerify with
      | none => pure (.inr (.inr (.inr ())), (keys, e))
      | some trip =>
        ((jucSigSim m κ C).handle
            (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run e >>=
          fun y => pure (.inr (.inr (.inr ())), (keys, y.2)) := by
  rw [compSim_jucSig_handle_run]
  have hq1 : ((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle
      (.inr (.inr (.inr .tickVerify)))).run keys =
      liftSubNet (queryNet (.inr .pollVerify)) >>= fun r =>
        liftSubNet ((match verifyRequest r with
          | none => pure (.inr (), keys)
          | some (pk, msg, sig) =>
            queryNet (.inr (.deliverVerify (S.verify pk msg sig))) >>= fun _ =>
              pure (.inr (), keys)) >>= fun y =>
          pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2)) :=
    (OracleComp.interpret_bind _ _ _).trans
      ((congrArg (fun p => p >>= _) (OracleComp.interpret_bind _ _ _)).trans
        ((bind_assoc _ _ _).trans (bind_congr fun r => by
          rcases r with _ | (_ | (_ | _) | (_ | _) | _) <;>
            exact (OracleComp.interpret_bind _ _ _).symm)))
  refine (congrArg _ (congrArg (fun p => (jucSigSim m κ C).runFrom p e) hq1)).trans ?_
  refine (congrArg _ (jucSim_runFrom_liftSubNet_query m κ C (.inr .pollVerify) _ e)).trans ?_
  have hpv : ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollVerify)))).run e =
      pure (.inr (.inr (.inr (.verifyPending e.pendingVerify))), e) := rfl
  refine (congrArg _ ((congrArg (fun p => p >>= _) hpv).trans (pure_bind _ _))).trans ?_
  dsimp only [subReply, verifyRequest]
  cases e.pendingVerify with
  | none =>
    simp only [pure_bind, liftSubNet, OracleComp.interpret_pure]; rfl
  | some trip =>
    exact compSim_jucSig_run_sub_query m κ C
      (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2))) (fun _ => .inr ()) keys e

private theorem plainDummySim_handle_lift_ticks (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (tk : SigNetQ) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr tk)))).run (liftPlainState keys e) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inr tk)))).run (keys, e)) := by
  cases tk with
  | tickKeyGen =>
    have hps : (sigRoutedNet C (.inr (.deliverKeyGen keys.1)) e).2.pendingSign = e.pendingSign := by
      by_cases hc : e.signerCorrupt <;> cases e.vk <;>
        simp only [sigRoutedNet_inr, fsigOnBackdoor, hc]
      all_goals split_ifs
      all_goals rfl
    have hR := compSim_jucSig_run_sub_query m κ C (.inr (.deliverKeyGen keys.1))
      (fun _ => .inr ()) keys e
    refine Eq.trans ?_ (congrArg _ hR.symm)
    dsimp only [jucSigPlainDummySim, StateT.run, liftPlainState]
    rw [clampWord_of_le hpk]
    refine Eq.trans ?_ (map_bind _ _ _).symm
    refine jucSigSim_inr_inr_bind m κ C (.inr (.deliverKeyGen keys.1)) e _ _ ?_
    refine Eq.trans ?_ (map_pure _ _).symm
    dsimp only [Prod.map, id_eq, liftPlainState]; rw [hps]
  | tickSign => exact plainDummySim_handle_lift_tickSign m S κ C keys hsk e
  | tickVerify =>
    have hL : ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr .tickVerify)))).run
        (liftPlainState keys e) =
        match e.pendingVerify with
        | none => pure (.inr (.inr (.inr ())), liftPlainState keys e)
        | some trip =>
          ((jucSigSim m κ C).handle
              (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run e >>=
            fun y =>
              pure (.inr (.inr (.inr ())), ⟨y.2, keys.1, keys.2, optSignLen e.pendingSign⟩) := by
      have hpv : ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollVerify)))).run e =
          pure (.inr (.inr (.inr (.verifyPending e.pendingVerify))), e) := rfl
      refine (congrArg (fun p => p >>= _) hpv).trans ((pure_bind _ _).trans ?_)
      dsimp only [subReply, verifyRequest, liftPlainState]
      cases e.pendingVerify <;> rfl
    rw [hL, compSim_jucSig_run_tickVerify m S κ C keys e]
    cases he : e.pendingVerify with
    | none => exact (map_pure _ _).symm
    | some trip =>
      rcases trip with ⟨pk, msg, sig⟩
      have hps : (sigRoutedNet C
          (.inr (.deliverVerify (S.verify pk msg sig))) e).2.pendingSign =
          e.pendingSign := by simp only [sigRoutedNet_inr, fsigOnBackdoor, he]
      refine Eq.trans ?_ (map_bind _ _ _).symm
      refine jucSigSim_inr_inr_bind m κ C
        (.inr (.deliverVerify (S.verify pk msg sig))) e _ _ ?_
      refine Eq.trans ?_ (map_pure _ _).symm
      dsimp only [Prod.map, id_eq, liftPlainState]; rw [hps]
      rfl

private theorem plainDummySim_runFwd_eq (m : ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (keys : List Bool × List Bool) (e : SigState) (fq : JucRoutedQ m) :
    (do
      let (r0, e0) ← ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e
      let (r, e1) ← ((jucSigSim m κ C).handle fq).run e0
      let (r1, e2) ← ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e1
      let cs' := if (signRequest (subReply r0)).isNone then
          optSignLen (signRequest (subReply r1))
        else optSignLen e.pendingSign
      return (plainFwdR r, (⟨e2, keys.1, keys.2, cs'⟩ : JucPlainSimState))) =
    ((jucSigSim m κ C).handle fq).run e >>= fun y =>
      pure (plainFwdR y.1, ⟨y.2, keys.1, keys.2,
        if e.pendingSign.isNone then optSignLen y.2.pendingSign
        else optSignLen e.pendingSign⟩) := by
  have hp0 : ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e =
      pure (.inr (.inr (.inr (.signPending e.pendingSign))), e) := rfl
  refine (congrArg (fun p => p >>= _) hp0).trans ((pure_bind _ _).trans (bind_congr fun y => ?_))
  have hp1 : ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run y.2 =
      pure (.inr (.inr (.inr (.signPending y.2.pendingSign))), y.2) := rfl
  exact (congrArg (fun p => p >>= _) hp1).trans (pure_bind _ _)

private theorem optSignLen_ite_eq {e e' : SigState}
    (h : ∀ msg, e.pendingSign = some msg → e'.pendingSign = some msg) :
    (if e.pendingSign.isNone then optSignLen e'.pendingSign else optSignLen e.pendingSign) =
      optSignLen e'.pendingSign := by
  cases he : e.pendingSign with
  | none => simp only [Option.isNone_none, ↓reduceIte]
  | some msg => simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, h msg he]

private theorem optSignLen_ite_submit {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    {e : SigState} (hu : ¬(e.unanswered i).isSome = true)
    (r : RoutedNetR SigOutput SigBackR) :
    (if e.pendingSign.isNone then
      optSignLen ((jucReported r).elim e
        fun inp => (sigRoutedCall C i (tagInput j inp) e).2).pendingSign
    else optSignLen e.pendingSign) =
      optSignLen ((jucReported r).elim e
        fun inp => (sigRoutedCall C i (tagInput j inp) e).2).pendingSign :=
  optSignLen_ite_eq fun _ he => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [SigSlots.unanswered, he] at hu
    · cases jucReported r with
      | none => exact he
      | some inp => exact sigRoutedCall_pendingSign_of_some C 1 (tagInput j inp) he

private theorem plainDummySim_handle_lift_fwd (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : JucPlainRoutedQ m) (keys : List Bool × List Bool) (e : SigState)
    (hnotTick : ∀ tk, q ≠ .inr (.inr (.inr tk))) :
    ((jucSigPlainDummySim m S κ C).handle q).run (liftPlainState keys e) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e)) := by
  have hstay : (if e.pendingSign.isNone then optSignLen e.pendingSign
      else optSignLen e.pendingSign) = optSignLen e.pendingSign :=
    optSignLen_ite_eq fun _ h => h
  rcases q with pr | (j | ⟨i, j⟩) | (⟨i, x⟩ | tk)
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inl pr)).trans ?_
    refine Eq.trans ?_ (congrArg _ (compSim_jucSig_run_pass m κ C (.inl pr) keys e).symm)
    simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run, bind_assoc,
      pure_bind, plainFwdR, outerReply, Prod.map_apply, id_eq, liftPlainState, hstay]
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inl (.key j)))).trans ?_
    refine Eq.trans ?_
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl (.key j))) keys e).symm)
    simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run, bind_assoc]
    refine bind_congr fun r => ?_
    by_cases hr : r = Sum.inr (SigBackR.keyGenPending true)
    · have hps := optSignLen_ite_eq (e := e) (e' := (sigRoutedCall C 0 .keyGen e).2)
        fun _ => sigRoutedCall_pendingSign_of_some C 0 .keyGen
      simp only [hr, ↓reduceIte]
      cases sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 <;>
        simp only [bind_assoc, pure_bind, hps, plainFwdR, outerReply, Prod.map_apply, id_eq,
          liftPlainState]
    · simp only [hr, ↓reduceIte, pure_bind, plainFwdR, outerReply, Prod.map_apply, id_eq,
        liftPlainState, hstay]
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inl (.submit i j)))).trans ?_
    refine Eq.trans ?_
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl (.submit i j))) keys e).symm)
    simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run]
    by_cases hu : (e.unanswered i).isSome
    · simp only [hu, ↓reduceIte, pure_bind, plainFwdR, outerReply, Prod.map_apply, id_eq,
        liftPlainState, hstay]
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine bind_congr fun r => ?_
      have hps := optSignLen_ite_submit C i j hu r
      dsimp only [plainFwdR, outerReply, Prod.map, id_eq, liftPlainState]
      cases hr' : jucReported r with
      | none => simp only [Option.map_none, Option.elim_none, hstay]
      | some inp =>
        simp only [hr', Option.elim_some] at hps
        simp only [Option.map_some, Option.elim_some, hps]
  · have hps := optSignLen_ite_eq (e' := (sigRoutedNet C (.inl (i, x)) e).2) fun _ he => by
      by_cases hc : i ∈ C
      · have h0 := sigRoutedCall_pendingSign_of_some (∅ : Finset (Fin 2)) i x he
        simp only [sigRoutedCall, Finset.notMem_empty, ↓reduceIte] at h0
        rw [sigRoutedNet_inl]; simp only [hc, ↓reduceIte]; exact h0
      · rw [sigRoutedNet_inl]; simp only [hc, ↓reduceIte]; exact he
    refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inr (.inl (i, x))))).trans ?_
    have hR := compSim_jucSig_run_sub_query m κ C (.inl (i, x))
      (fun r => match r with | .inl o => .inl o | .inr _ => .inl none) keys e
    refine Eq.trans ?_ (congrArg _ hR.symm)
    refine Eq.trans ?_ (map_bind _ _ _).symm
    refine jucSigSim_inr_inr_bind m κ C (.inl (i, x)) e _ _ ?_
    refine Eq.trans ?_ (map_pure _ _).symm
    dsimp only [Prod.map, id_eq, liftPlainState]; rw [hps]
    by_cases hc : i ∈ C <;> simp only [sigRoutedNet_inl, hc, ↓reduceIte, plainFwdR, subReply]
  · exact (hnotTick tk rfl).elim

private theorem liftRight_compSim_keys_eq (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : JucPlainRoutedQ m) (keys : List Bool × List Bool) (s : SigState) :
    let L := partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
    let p₀ := ((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle nq).run (keys, s)
    Machine.liftRightProgram (L := L) p₀ =
      (fun y : JucPlainRoutedR × ((List Bool × List Bool) × SigState) =>
        (y.1, (keys, y.2.2))) <$> Machine.liftRightProgram (L := L) p₀ :=
  (congrArg (Machine.liftRightProgram (L := partySpec 2 (SubSessionInput (Fin m) SigInput)
    SigOutput)) (compSim_hybridSim_sigSim_keys_eq m S κ C nq keys s)).trans
    (OracleComp.interpret_map _ _ _)

private theorem runFrom_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ)
    {α : Type} (prog : ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR)
      α) (e : SigState) :
    Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (jucSigPlainDummySim m S κ C)).runFrom prog (liftPlainState keys e) =
      Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).runFrom prog (keys, e) := by
  let M₁ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
    (jucSigPlainDummySim m S κ C)
  let M₂ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
    (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)
  let L := partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
  let M₂' : Machine
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucIdealQ m)
        (RoutedNetR SigOutput SigBackR))
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m)
        JucPlainRoutedR) :=
    { State := SigState
      init := pure { signerCorrupt := decide ((0 : Fin 2) ∈ C) }
      handle q s := Prod.map id Prod.snd <$> (M₂.handle q).run (keys, s) }
  have hM₁ : ∀ q (s : M₂'.State), (M₁.handle q).run (liftPlainState keys s) =
      Prod.map id (liftPlainState keys) <$> (M₂'.handle q).run s := by
    intro q s; rcases q with pq | nq
    · change (fun r => (r, liftPlainState keys s)) <$> ProbOracleComp.query (Sum.inl pq) =
        Prod.map id (liftPlainState keys) <$>
          (Prod.map id Prod.snd <$> ((fun r => (r, (keys, s))) <$>
            ProbOracleComp.query (Sum.inl pq)))
      rw [Functor.map_map, Functor.map_map]; rfl
    · have hstep : ((jucSigPlainDummySim m S κ C).handle nq).run (liftPlainState keys s) =
          Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
            (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle nq).run (keys, s)) := by
        rcases nq with _ | _ | (_ | tk)
        case inr.inr.inr => exact plainDummySim_handle_lift_ticks m S κ C tk keys hpk hsk s
        all_goals exact plainDummySim_handle_lift_fwd m S κ C _ keys s (fun _ h => nomatch h)
      let p₀ := ((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle nq).run (keys, s)
      have h1 : Machine.liftRightProgram (L := L)
            (((jucSigPlainDummySim m S κ C).handle nq).run (liftPlainState keys s)) =
          Prod.map id (fun st : (List Bool × List Bool) × SigState =>
              liftPlainState st.1 st.2) <$> Machine.liftRightProgram (L := L) p₀ :=
        (congrArg (Machine.liftRightProgram (L := L)) hstep).trans (OracleComp.interpret_map _ _ _)
      exact h1.trans ((congrArg _ (liftRight_compSim_keys_eq m S κ C nq keys s)).trans
        ((Functor.map_map _ _ _).trans
          (Functor.map_map (Prod.map id Prod.snd) (Prod.map id (liftPlainState keys)) _).symm))
  have hM₂ : ∀ q (s : M₂'.State), (M₂.handle q).run (keys, s) =
      Prod.map id (Prod.mk keys) <$> (M₂'.handle q).run s := by
    intro q s; rcases q with pq | nq
    · change (fun r => (r, (keys, s))) <$> ProbOracleComp.query (Sum.inl pq) =
        Prod.map id (Prod.mk keys) <$>
          (Prod.map id Prod.snd <$> ((fun r => (r, (keys, s))) <$>
            ProbOracleComp.query (Sum.inl pq)))
      rw [Functor.map_map, Functor.map_map]; rfl
    · exact (liftRight_compSim_keys_eq m S κ C nq keys s).trans
        (Functor.map_map (Prod.map id Prod.snd) (Prod.map id (Prod.mk keys)) _).symm
  have h1 := Machine.runFrom_map_state M₁ M₂' (liftPlainState keys) hM₁ prog e
  have h2 := Machine.runFrom_map_state M₂ M₂' (Prod.mk keys) hM₂ prog e
  exact (congrArg (Functor.map Prod.fst) h1).trans
    ((Functor.map_map (Prod.map id (liftPlainState keys)) Prod.fst _).trans
      ((Functor.map_map (Prod.map id (Prod.mk keys)) Prod.fst _).symm.trans
        (congrArg (Functor.map Prod.fst) h2).symm))

private theorem eval_exec_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) (κ : ℕ) (z : List Bool) :
    (exec (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S) C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigSim m) (hybridSim (sigSim S))) C Z κ z).eval := by
  rw [exec, exec, execMachine, execMachine, Machine.run, Machine.run,
    Machine.link_comp, Machine.link_comp]
  have hlink : ∀ {ιJ : Type} {J : ιJ → Type} (M : Machine OracleSpec.empty J)
      (p : ProbOracleComp J Bool),
      (Machine.closeProgram (M.link p)).eval =
        M.init.eval.bind fun s0 => (Machine.closeProgram (Prod.fst <$> M.runFrom p s0)).eval := by
    intro ιJ J M p
    simp [Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
  have hinit1 : (liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (jucSigPlainDummySim m S κ C)).link (Z κ z) =
      ProbOracleComp.sample (S.keyGen κ) >>= fun keys =>
        Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (jucSigPlainDummySim m S κ C)).runFrom (Z κ z)
          (liftPlainState keys { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) := by
    simp [Machine.link, liftAdversary, Machine.liftRight, jucSigPlainDummySim, jucSigSim,
      liftPlainState, optSignLen]
  have hinit2 : (liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).link (Z κ z) =
      ProbOracleComp.sample (S.keyGen κ) >>= fun keys =>
        Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).runFrom (Z κ z)
          (keys, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) := by
    simp [Machine.link, liftAdversary, Machine.liftRight, compSim, Machine.comp, hybridSim,
      hybridSimMachine, sigSim, jucSigSim, pure_bind]
  rw [hinit1, hinit2, hlink, hlink]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  simp only [Machine.runFrom_bind, Machine.runFrom_sample, map_bind, bind_map_left,
    Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have ⟨hpk, hsk⟩ := keyGen_le_keyBound S hkeys
  exact congrArg (fun prog => (Machine.closeProgram (Prod.fst <$>
    (corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C)).runFrom prog s0)).eval)
    (runFrom_plainDummySim_eq m S κ C keys hpk hsk (Z κ z)
      { signerCorrupt := decide ((0 : Fin 2) ∈ C) })

/-- Internal execution-law equivalence (consumed by `Realize`):
`compSim (jucSigPlainDummySim m S) A` induces the exact same output PMF as
`compSim (jucSigSim m) (compSim (hybridSim (sigSim S)) A)` for every outer adversary `A`, corruption
set `C`, environment `Z`, `κ`, and `z`. -/
theorem JucPlainInternal.eval_exec_compSim_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigSim m) (compSim (hybridSim (sigSim S)) A)) C Z κ z).eval := by
  rw [exec_compSim, eval_exec_plainDummySim_eq, exec_compSim, exec_compSim]
  congr 2; funext κ' z'
  simp [absorbAdversary, compSim, liftAdversary, Machine.liftRight_comp, Machine.link_comp]

end PlainDummySim

end Cslib.Crypto.Protocols.UC
