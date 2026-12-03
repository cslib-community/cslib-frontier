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
# Lifted child simulator, plain-model dummy simulator, and execution-law equivalence

Certifies `compSim (hybridSim (sigSim S)) A` using `sigSimCertificate S`, defines the explicit
plain-model simulator `jucSigPlainDummySim m S` (clamping keys at `keyBound S κ` and running a
post-delivery `pollSign` check so rejected deliveries keep the cached pending-sign length), and
proves exact output-distribution equality with
`compSim (jucSigSim m) (compSim (hybridSim (sigSim S)) A)` for all initialized executions without
assuming `S.EUFCMA`.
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
  intro c₀ x hx
  induction prog generalizing x with
  | pure a =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    simp [ProbOracleComp.lowerWith, OracleComp.support]
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith _ b
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u => liftSubNet (cont u))) at hx
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hx
      obtain ⟨u, hu, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨u, hu, ih u hx'⟩
    | inr q =>
      change x ∈ OracleComp.support (ProbOracleComp.lowerWith _ b
        ((subReply <$> queryNet (.inr (.inr q))) >>= fun r => liftSubNet (cont r))) at hx
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery] at hx
      obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      obtain ⟨_, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
      obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
      let w' := (subNetPortMap party raw sub subNet).replyMap () (List.take b w)
      have hlen : w'.length ≤ b + c₀ := by
        dsimp only [w', subNetPortMap, c₀]; split_ifs
        · have := List.length_take_le b w; simp; omega
        · omega
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨_, ?_, ih _ hx'⟩
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨w',
        OracleComp.mem_supportWith_map_iff.mpr ⟨w', by simp [ProbOracleComp.query],
          List.take_of_length_le hlen⟩,
        (subNetPortMap party raw sub subNet).decodeReply_replyMap q (List.take b w)⟩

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
  rcases q with p' | q' | q'
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, liftM, monadLift, MonadLift.monadLift,
      StateT.lift, Functor.map] at hy
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hy
    obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    exact congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hy')
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, liftM, monadLift, MonadLift.monadLift,
      StateT.lift, Functor.map] at hy
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hy
    obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    exact congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hy')
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map] at hy
    rw [liftSubNet, OracleComp.interpret_bind] at hy
    simp only [OracleComp.interpret_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hy
    obtain ⟨z, hz, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    have hz' : z ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
          (p.replyBound + (sigIdealNetPort.reply (.inl none)).length)
          (((sigSim S p.secParam p.corrupted).handle q').run s)) :=
      support_lowerWith_liftSubNet (jucPartyPort m) (jucTickPort m) sigPartyPort
        sigBackPort p.replyBound _ hz
    rw [sigSim_handle_snd_eq S p.secParam p.corrupted q' s] at hz'
    have hmap := ProbOracleComp.simulate_map
      ((WordInterface.net sigIdealNetPort).lowerQuery
        (p.replyBound + (sigIdealNetPort.reply (.inl none)).length))
      (fun y : RoutedNetR SigOutput Unit × (List Bool × List Bool) => (y.1, s))
      (((sigSim S p.secParam p.corrupted).handle q').run s)
    have hz'' : z ∈ OracleComp.support ((fun y => (y.1, s)) <$>
        ProbOracleComp.simulate ((WordInterface.net sigIdealNetPort).lowerQuery
          (p.replyBound + (sigIdealNetPort.reply (.inl none)).length))
          (((sigSim S p.secParam p.corrupted).handle q').run s)) :=
      (congrArg (fun prog => z ∈ OracleComp.support prog) hmap).mp hz'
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
    let T := PPTParam 2 × (Unit × List Bool) × List Bool
    let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    IsOraclePPTOn E (encProd encBits encBits) (fun x : T =>
      (fun r : JucRoutedR =>
        (net₁.reply (outerReply r),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
        (net₂.replyDecoder.decode <$> (List.take x.1.replyBound <$>
          ProbOracleComp.query
            ((), net₂.query (hybridSimFwdQ m (net₁.queryDecoder.decode x.2.1.2)))))) := by
  let cert := sigSimCertificate S
  let net₁ := jucSigPlainNetPort m; let net₂ := jucRealNetPort m
  let T := PPTParam 2 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hw : ComputableInPolyTime (fun x : T => x.2.1.2) E encBits := computable_hybridSimArg_w
  have hlim : ComputableInPolyTime (fun x : T => x.1.replyBound) E encUnary :=
    computable_hybridSimArg_lim
  have hpw : ComputableInPolyTime (fun x : T => (x.1, x.2.2)) E
      (encProd (encPPTParam 2) encBits) := by unfold E T encHandlerCall; fun_prop
  have houter : ComputableInPolyTime (outerReply (Out := SigOutput) (NetR := Unit)
      (SubOut := SigOutput) (NR₁ := Unit) (NR₂ := SigBackR)) net₂.reply net₁.reply :=
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.sumInl _ _))
        (ComputableInPolyTime.const (encOut := net₁.reply) (.inl none)))).of_enc_eq
      fun r => by rcases r with _ | (_ | _) <;> rfl
  have hfwd : ComputableInPolyTime
      (fun x : T => net₂.query (hybridSimFwdQ m (net₁.queryDecoder.decode x.2.1.2)))
      E encBits :=
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.sumInl _ _))
        (ComputableInPolyTime.const (encOut := net₂.query) (.inl (0, ⟨0, .keyGen⟩))))).comp
      (net₁.queryDecoder.computableInPolyTime.comp hw)).encoding_comp
  exact ((IsOraclePPTOn.query_take () hfwd hlim).map
    net₂.replyDecoder.computableInPolyTime).map_with
      (f := fun (x : T) (r : JucRoutedR) =>
        (net₁.reply (outerReply r),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
      ((houter.comp (ComputableInPolyTime.snd _ _)).encoding_comp.prod
        ((cert.normalize.comp hpw).comp (ComputableInPolyTime.fst _ _)))

private theorem hybridSim_sigSim_sub (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let cert := sigSimCertificate S
    let T := PPTParam 2 × (Unit × List Bool) × List Bool
    let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    let pm := subNetPortMap (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort
    IsOraclePPTOn E (encProd encBits encBits) (fun x : T =>
      ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m)) x.1.replyBound
        (pm.adapt ((fun y => (true :: true :: sigRealNetPort.reply y.1,
          (cert.codec x.1.secParam x.1.corrupted).enc y.2)) <$>
          (((sigSim S x.1.secParam x.1.corrupted).handle
            (sigRealNetPort.queryDecoder.decode x.2.1.2.tail.tail)).run
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))))) := by
  let cert := sigSimCertificate S
  let c₀ := (sigIdealNetPort.reply (.inl none)).length
  let T := PPTParam 2 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime (fun x : T => x.1.replyBound) E encUnary :=
    computable_hybridSimArg_lim
  have htag2 : ComputableInPolyTime
      (fun out : List Bool × List Bool => (true :: true :: out.1, out.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.bitsCons (.const true) (ComputableInPolyTime.bitsCons (.const true)
      (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _)
  have hprepSub : ComputableInPolyTime
      (fun x : T =>
        (⟨x.1.secParam, x.1.replyBound + c₀, x.1.corrupted⟩, ((), x.2.1.2.tail.tail), x.2.2))
      E (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net sigRealNetPort).Channel)
        encBits) := by unfold E T encHandlerCall; fun_prop
  have hpre : IsOraclePPTOn E (encProd encBits encBits) (fun x : T =>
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
    (subNetPortMap (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort) hpre hlim
    fun x _ w => by
      dsimp only [subNetPortMap, c₀]; split_ifs
      · have := List.length_take_le x.1.replyBound w; simp; omega
      · exact Nat.le_add_left _ _

private theorem hybridSim_sigSim_pass_eq (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {τ : Type} (o : Unit × List Bool → StateT τ PMF (List Bool)) (t : τ)
    (p : PPTParam 2) (sw : List Bool) (q₁ : JucPlainRoutedQ m) (q₂ : JucRoutedQ m)
    (hfq : hybridSimFwdQ m q₁ = q₂)
    (hh : ((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle q₁).run
          (((sigSimCertificate S).codec p.secParam p.corrupted).decode sw) =
        (fun r => (outerReply r,
          ((sigSimCertificate S).codec p.secParam p.corrupted).decode sw)) <$>
          queryNet q₂) :
    let cert := sigSimCertificate S
    let net₁ := jucSigPlainNetPort m; let net₂ := jucRealNetPort m
    ProbOracleComp.runWith o
      ((fun r => (net₁.reply (outerReply r),
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode sw))) <$>
        (net₂.replyDecoder.decode <$> (List.take p.replyBound <$>
          ProbOracleComp.query ((), net₂.query (hybridSimFwdQ m q₁))))) t =
    ProbOracleComp.runWith o
      ((fun y => (net₁.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
          (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
            q₁).run ((cert.codec p.secParam p.corrupted).decode sw))) t := by
  intro cert net₁ net₂
  rw [hfq, hh]
  refine congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  have h1 := ProbOracleComp.simulate_map ((WordInterface.net net₂).lowerQuery p.replyBound)
    (fun r : JucRoutedR =>
      ((outerReply r : JucPlainRoutedR), (cert.codec p.secParam p.corrupted).decode sw))
    (queryNet q₂ : ProbOracleComp (netSpec (JucRoutedQ m) JucRoutedR) JucRoutedR)
  have h2 := ProbOracleComp.simulate_query ((WordInterface.net net₂).lowerQuery p.replyBound) q₂
  exact (congrArg _ h2.symm).trans
    ((Functor.map_map _
      (fun y : JucPlainRoutedR × (sigSim S p.secParam p.corrupted).State =>
        (net₁.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)) _).symm.trans
      (congrArg _ h1.symm))

private theorem hybridSim_sigSim_handle_sub (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (u sw : List Bool) :
    let cert := sigSimCertificate S
    (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
      (.inr (.inr (sigRealNetPort.queryDecoder.decode u)))).run
      ((cert.codec p.secParam p.corrupted).decode sw)) =
      Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id <$>
        (subNetPortMap (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort).adapt
          (((sigSim S p.secParam p.corrupted).handle
            (sigRealNetPort.queryDecoder.decode u)).run
            ((cert.codec p.secParam p.corrupted).decode sw)) :=
  (OracleComp.interpret_bind _ _ _).trans
    ((bind_congr fun _ => OracleComp.interpret_pure _ _).trans
      ((map_eq_bind_pure_comp _
        (Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id) _).symm.trans
        (congrArg _ (OracleComp.substitute_eq_interpret _ _).symm)))

private theorem hybridSim_sigSim_sub_sim (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (u sw : List Bool) :
    let cert := sigSimCertificate S
    let pm := subNetPortMap (jucPartyPort m) (jucTickPort m) sigPartyPort sigBackPort
    let base := ((sigSim S p.secParam p.corrupted).handle
      (sigRealNetPort.queryDecoder.decode u)).run
      ((cert.codec p.secParam p.corrupted).decode sw)
    let ftag : RoutedNetR SigOutput Unit × (sigSim S p.secParam p.corrupted).State →
        List Bool × List Bool := fun y =>
      (true :: true :: sigRealNetPort.reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)
    let fenc : JucPlainRoutedR × (sigSim S p.secParam p.corrupted).State →
        List Bool × List Bool := fun y =>
      ((jucSigPlainNetPort m).reply y.1, (cert.codec p.secParam p.corrupted).enc y.2)
    ProbOracleComp.simulate ((WordInterface.net (jucRealNetPort m)).lowerQuery p.replyBound)
        (pm.adapt (ftag <$> base)) =
      fenc <$> ProbOracleComp.simulate
        ((WordInterface.net (jucRealNetPort m)).lowerQuery p.replyBound)
        (Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id <$> pm.adapt base) := by
  intro cert pm base ftag fenc
  have hL := (congrArg (ProbOracleComp.simulate
      ((WordInterface.net (jucRealNetPort m)).lowerQuery p.replyBound))
      (ProbOracleComp.simulate_map _ ftag base)).trans
    (ProbOracleComp.simulate_map _ ftag (pm.adapt base))
  have hR := (congrArg (Functor.map fenc) (ProbOracleComp.simulate_map
      ((WordInterface.net (jucRealNetPort m)).lowerQuery p.replyBound)
      (Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id) (pm.adapt base))).trans
    (Functor.map_map _ fenc _)
  exact hL.trans hR.symm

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
  let net₁ := jucSigPlainNetPort m
  let T := PPTParam 2 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hw : ComputableInPolyTime (fun x : T => x.2.1.2) E encBits := computable_hybridSimArg_w
  have h1 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hw
  have h2 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    (ComputableInPolyTime.bitsTail.comp hw)
  refine ⟨{
    codec := cert.codec, init := cert.init, normalize := cert.normalize
    growth := fun _ _ => 0, growth_poly := PolyBounded.const 0
    handle := (IsOraclePPTOn.cond (h1.bool_and' h2)
        (hybridSim_sigSim_sub m S) (hybridSim_sigSim_pass m S)).congr fun x _ o t => by
      rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
      rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
      case cons.true.cons.true =>
        simp only [List.headD, List.tail, Bool.true_and, ↓reduceIte, Function.comp_def]
        have hqdec : (WordInterface.net net₁).decodeQuery () (true :: true :: u) =
            .inr (.inr (sigRealNetPort.queryDecoder.decode u)) := rfl
        dsimp only [wordHandle]; rw [hqdec, hybridSim_sigSim_handle_sub m S p u sw]
        exact congrArg (fun prog => ProbOracleComp.runWith o prog t)
          (hybridSim_sigSim_sub_sim m S p u sw)
      all_goals
        simp only [List.headD, List.tail, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Function.comp_def, wordHandle]
        exact hybridSim_sigSim_pass_eq m S o t p sw _ _ rfl (by simp [hybridSimFwdQ,
          jucSigPlainNetPort, Computational.outerNetPort, WordPort.sum, Decoder.sum,
          hybridSim, hybridSimMachine, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map])
    preserve := fun p req s res hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      replace hy := (congrArg (fun st : List Bool × List Bool =>
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m))
          p.replyBound (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle
            ((WordInterface.net net₁).decodeQuery req.1 req.2)).run st)))
        ((cert.codec p.secParam p.corrupted).decode_enc s)).mp hy
      have hs := hybridSim_sigSim_snd_eq m S p _ s y hy
      dsimp only at hs ⊢; rw [hs]; omega },
    fun p q s y hy => by
      have hs := hybridSim_sigSim_snd_eq m S p q s y hy
      dsimp only at hs ⊢; rw [hs]⟩

/-- Internal certificate (consumed by `Realize`): `compSim (hybridSim (sigSim S)) A` is
strict-PPT whenever `A` is strict-PPT. -/
theorem compSim_hybridSim_sigSim_isPPT (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} {control : WordPort Q R}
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
  rcases q with p' | q' | q'
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, liftM, monadLift, MonadLift.monadLift,
      StateT.lift] at hx
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery] at hx
    obtain ⟨_, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨_, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have := hpass (.inl p') w; dsimp only [WordInterface.net]; omega
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, liftM, monadLift, MonadLift.monadLift,
      StateT.lift] at hx
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery] at hx
    obtain ⟨_, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨_, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have := hpass (.inr (.inl q')) w; dsimp only [WordInterface.net]; omega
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

section PlainDummySim

private theorem exists_key_sign_bounds (S : WordSignatureScheme) :
    ∃ (ck dk cs ds : ℕ),
      (∀ κ (k : List Bool × List Bool), k ∈ (S.keyGen κ).eval.support →
        k.1.length ≤ ck * (κ + 1) ^ dk ∧ k.2.length ≤ ck * (κ + 1) ^ dk) ∧
      (∀ (sk msg sig : List Bool), sig ∈ (S.sign sk msg).eval.support →
        sig.length ≤ cs * (2 * sk.length + msg.length + 2) ^ ds) := by
  obtain ⟨ck, dk, hck⟩ := S.keyGen_ppt.length_le
  obtain ⟨cs, ds, hcs⟩ := S.sign_ppt.length_le
  refine ⟨ck, dk, cs, ds, fun κ k hk => ?_, fun sk msg sig hsig => ?_⟩
  · have h := hck κ k hk
    simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate] at h
    exact ⟨by omega, by omega⟩
  · have h := hcs (sk, msg) sig hsig
    simp only [length_encProd, encBits_apply] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- Internal polynomial key-length bound extracted from `S.keyGen_ppt`. -/
noncomputable def keyBound (S : WordSignatureScheme) (κ : ℕ) : ℕ :=
  let b := exists_key_sign_bounds S; b.choose * (κ + 1) ^ b.choose_spec.choose

/-- Internal polynomial signature-length bound extracted from `S.sign_ppt` for keys within
`keyBound S κ`. -/
noncomputable def signBound (S : WordSignatureScheme) (κ l : ℕ) : ℕ :=
  let b := exists_key_sign_bounds S
  b.choose_spec.choose_spec.choose *
    (2 * keyBound S κ + l + 2) ^ b.choose_spec.choose_spec.choose_spec.choose

/-- Internal polytime computability of `keyBound S` in unary. -/
theorem computable_keyBound (S : WordSignatureScheme) :
    ComputableInPolyTime (keyBound S) encUnary encUnary := by unfold keyBound; fun_prop

/-- Internal polytime computability of `signBound S` in unary. -/
theorem computable_signBound (S : WordSignatureScheme) :
    ComputableInPolyTime (fun p : ℕ × ℕ => signBound S p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have hk := (computable_keyBound S).comp (ComputableInPolyTime.fst encUnary encUnary)
  unfold signBound; fun_prop

private theorem keyGen_le_keyBound (S : WordSignatureScheme) {κ : ℕ} {k : List Bool × List Bool}
    (hk : k ∈ (S.keyGen κ).eval.support) :
    k.1.length ≤ keyBound S κ ∧ k.2.length ≤ keyBound S κ :=
  (exists_key_sign_bounds S).choose_spec.choose_spec.choose_spec.choose_spec.1 κ k hk

/-- Internal support length bound for `S.sign` on keys bounded by `keyBound S κ`. -/
theorem sign_le_signBound (S : WordSignatureScheme) {κ : ℕ} {sk msg sig : List Bool}
    (hsk : sk.length ≤ keyBound S κ) (hsig : sig ∈ (S.sign sk msg).eval.support) :
    sig.length ≤ signBound S κ msg.length :=
  ((exists_key_sign_bounds S).choose_spec.choose_spec.choose_spec.choose_spec.2 sk msg sig
    hsig).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/-- Internal monotonicity of `signBound S κ` in the message length parameter. -/
theorem signBound_mono (S : WordSignatureScheme) (κ : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    signBound S κ l₁ ≤ signBound S κ l₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Internal word clamping at length `B` (returns `[]` when exceeded). -/
@[expose] def JucPlainInternal.clampWord (B : ℕ) (w : List Bool) : List Bool :=
  if w.length ≤ B then w else []

open JucPlainInternal (clampWord)

/-- Internal extractor for pending signature requests from `JucRoutedR`. -/
@[expose] def extractSign : JucRoutedR → Option (List Bool)
  | .inr (.inr r) => signRequest r
  | _ => none

/-- Internal extractor for pending verification triples from `JucRoutedR`. -/
@[expose] def extractVerify : JucRoutedR → Option (List Bool × List Bool × List Bool)
  | .inr (.inr r) => verifyRequest r
  | _ => none

/-- Internal reply map from `JucRoutedR` to `JucPlainRoutedR` for forwarded activations. -/
@[expose] def plainFwdR : JucRoutedR → JucPlainRoutedR
  | .inl o => .inl o
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr (.inl o)) => .inr (.inr (.inl o))
  | .inr (.inr (.inr _)) => .inr (.inr (.inl none))

/-- Internal query map from `JucPlainRoutedQ m` to `JucRoutedQ m` for forwarded activations. -/
@[expose] def plainFwdQ {m : ℕ} : JucPlainRoutedQ m → JucRoutedQ m
  | .inl p => .inl p
  | .inr (.inl jn) => .inr (.inl jn)
  | .inr (.inr (.inl p)) => .inr (.inr (.inl p))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr .pollSign))

/-- Internal unary cache encoding `none ↦ 0` and `some msg ↦ msg.length + 1`. -/
@[expose] def optSignLen : Option (List Bool) → ℕ
  | none => 0
  | some msg => msg.length + 1

/-- Plain-model simulator for `dummyAdversary` against `jucSigPlainProtocol m S`. Identically
distributed to `compSim (jucSigSim m) (hybridSim (sigSim S))` on every execution, while clamping
key words at `keyBound S κ` and caching `pendingSign` length so its strict-PPT certificate invokes
`jucSigSimCertificate m` as an opaque codec/certificate with an amortized unary potential
(while operational equivalence inspects `jucSigSim`). -/
@[expose] noncomputable def jucSigPlainDummySim (m : ℕ) (S : WordSignatureScheme) :
    ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR :=
  fun κ C =>
    let jcall (q : JucRoutedQ m) (e : SigState) := ((jucSigSim m κ C).handle q).run e
    let runFwd (fq : JucRoutedQ m) :
        StateT ((SigState × (List Bool × List Bool)) × ℕ)
          (ProbOracleComp (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR)))
          JucPlainRoutedR := fun ((e, keys), cs) => do
      let (r0, e0) ← jcall (.inr (.inr (.inr .pollSign))) e
      let (r, e1) ← jcall fq e0
      let (r1, e2) ← jcall (.inr (.inr (.inr .pollSign))) e1
      let cs' := if (extractSign r0).isNone then optSignLen (extractSign r1) else cs
      return (plainFwdR r, ((e2, keys), cs'))
    { State := (SigState × (List Bool × List Bool)) × ℕ
      init := do
        let keys ← S.keyGen κ
        return (({ signerCorrupt := decide ((0 : Fin 2) ∈ C) }, keys), 0)
      handle
        | .inl p => runFwd (.inl p)
        | .inr (.inl jn) => runFwd (.inr (.inl jn))
        | .inr (.inr (.inl p)) => runFwd (.inr (.inr (.inl p)))
        | .inr (.inr (.inr .tickKeyGen)) => fun ((e, keys), cs) => do
          let pk := clampWord (keyBound S κ) keys.1
          let (_, e') ← jcall (.inr (.inr (.inr (.deliverKeyGen pk)))) e
          return (.inr (.inr (.inr ())), ((e', keys), cs))
        | .inr (.inr (.inr .tickSign)) => fun ((e, keys), cs) => do
          let (r0, e0) ← jcall (.inr (.inr (.inr .pollSign))) e
          match extractSign r0 with
          | some msg =>
            if msg.length + 1 ≤ cs then do
              let sig ← ProbOracleComp.sample (S.sign (clampWord (keyBound S κ) keys.2) msg)
              let (_, e') ← jcall (.inr (.inr (.inr (.deliverSign sig)))) e0
              let (r1, e'') ← jcall (.inr (.inr (.inr .pollSign))) e'
              let cs' := if (extractSign r1).isNone then 0 else cs
              return (.inr (.inr (.inr ())), ((e'', keys), cs'))
            else return (.inr (.inr (.inr ())), ((e0, keys), cs))
          | none => return (.inr (.inr (.inr ())), ((e0, keys), cs))
        | .inr (.inr (.inr .tickVerify)) => fun ((e, keys), cs) => do
          let (r0, e0) ← jcall (.inr (.inr (.inr .pollVerify))) e
          match extractVerify r0 with
          | some (pk, msg, sig) => do
            let (_, e') ← jcall (.inr (.inr (.inr (.deliverVerify (S.verify pk msg sig))))) e0
            return (.inr (.inr (.inr ())), ((e', keys), cs))
          | none => return (.inr (.inr (.inr ())), ((e0, keys), cs)) }

/-- Internal operational identity: `jucSigSim` answers `pollSign` purely without querying the
ideal port or mutating state. -/
theorem jucSigSim_handle_pollSign (m κ : ℕ) (C : Finset (Fin 2)) (e : SigState) :
    ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e =
      pure (.inr (.inr (.inr (.signPending e.pendingSign))), e) := rfl

/-- Internal un-`.run` form of `jucSigSim_handle_pollSign`. -/
theorem jucSigSim_handle_pollSign' (m κ : ℕ) (C : Finset (Fin 2)) (e : SigState) :
    (jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign))) e =
      pure (.inr (.inr (.inr (.signPending e.pendingSign))), e) := rfl

/-- Internal operational identity: `jucSigSim` answers `pollVerify` purely without querying the
ideal port or mutating state. -/
theorem jucSigSim_handle_pollVerify (m κ : ℕ) (C : Finset (Fin 2)) (e : SigState) :
    ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollVerify)))).run e =
      pure (.inr (.inr (.inr (.verifyPending e.pendingVerify))), e) := rfl

/-- Internal un-`.run` form of `jucSigSim_handle_pollVerify`. -/
theorem jucSigSim_handle_pollVerify' (m κ : ℕ) (C : Finset (Fin 2)) (e : SigState) :
    (jucSigSim m κ C).handle (.inr (.inr (.inr .pollVerify))) e =
      pure (.inr (.inr (.inr (.verifyPending e.pendingVerify))), e) := rfl


/-! ### Execution-law bridge, profiles, and end-to-end composition theorems -/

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

private theorem hybridSim_sigSim_sub_run (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (sq : RoutedNetQ 2 SigInput SigNetQ) (keys : List Bool × List Bool) :
    ((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle (.inr (.inr sq))).run keys =
      Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id <$>
        liftSubNet (((sigSim S κ C).handle sq).run keys) :=
  (OracleComp.interpret_bind _ _ _).trans
    ((bind_congr fun _ => OracleComp.interpret_pure _ _).trans (map_eq_bind_pure_comp _ _ _).symm)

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
  rcases q with pr | jn | sq
  · exact (compSim_jucSig_run_pass m κ C (.inl pr) keys e).trans
      ((Functor.map_map _ fk _).symm.trans
        (congrArg (Functor.map fk) (compSim_jucSig_run_pass m κ C (.inl pr) keys e).symm))
  · exact (compSim_jucSig_run_pass m κ C (.inr (.inl jn)) keys e).trans
      ((Functor.map_map _ fk _).symm.trans
        (congrArg (Functor.map fk) (compSim_jucSig_run_pass m κ C (.inr (.inl jn)) keys e).symm))
  · rw [compSim_jucSig_handle_run, hybridSim_sigSim_sub_run]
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

private theorem freeM_map_pure {P : PFunctor} {α β : Type} (f : α → β) (x : α) :
    PFunctor.FreeM.map (P := P) f (pure x) = pure (f x) := rfl

private theorem freeM_map_bind {P : PFunctor} {α β γ : Type} (f : β → γ)
    (m : PFunctor.FreeM P α) (g : α → PFunctor.FreeM P β) :
    PFunctor.FreeM.map f (m >>= g) = m >>= fun x => PFunctor.FreeM.map f (g x) :=
  map_bind f m g

private theorem freeM_pure_bind {P : PFunctor} {α β : Type} (x : α) (g : α → PFunctor.FreeM P β) :
    PFunctor.FreeM.bind (pure x) g = g x := rfl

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
      liftSubNet (queryNet sq) >>= fun r =>
        pure (.inr (.inr (f r)), keys) :=
    (OracleComp.interpret_bind _ _ _).trans
      ((congrArg (fun p => p >>= _) (OracleComp.interpret_bind _ _ _)).trans
        ((bind_assoc _ _ _).trans (bind_congr fun _ =>
          (congrArg (fun p => p >>= _) (OracleComp.interpret_pure _ _)).trans
            ((pure_bind _ _).trans (OracleComp.interpret_pure _ _)))))
  refine (congrArg _ (congrArg (fun p => (jucSigSim m κ C).runFrom p e) hi)).trans ?_
  refine (congrArg _ (jucSim_runFrom_liftSubNet_query m κ C sq _ e)).trans ?_
  refine (map_bind _ _ _).trans (bind_congr fun y => ?_)
  exact (congrArg _ (Machine.runFrom_pure _ _ _)).trans (map_pure _ _)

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
  refine (congrArg _ ((congrArg (fun p => p >>= _) (jucSigSim_handle_pollSign m κ C e)).trans
    (pure_bind _ _))).trans ?_
  dsimp only [subReply, signRequest]
  cases he : e.pendingSign with
  | none =>
    exact (congrArg _ ((congrArg (fun p => (jucSigSim m κ C).runFrom p e)
      ((OracleComp.interpret_bind _ _ _).trans
        ((congrArg (fun p => p >>= _) (OracleComp.interpret_pure _ _)).trans
          ((pure_bind _ _).trans (OracleComp.interpret_pure _ _))))).trans
      (Machine.runFrom_pure (jucSigSim m κ C) _ e))).trans rfl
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
            pure (.inr (.inr (.inr ())), keys) :=
      (OracleComp.interpret_bind _ _ _).trans
        ((congrArg (fun p => p >>= _) (OracleComp.interpret_bind _ _ _)).trans
          ((bind_assoc _ _ _).trans
            ((congrArg (fun p => p >>= _)
              ((ProbOracleComp.interpret_sample _ _ _).trans
                (OracleComp.substitute_eq_interpret _ _).symm)).trans
              (bind_congr fun _ =>
                (congrArg (fun p => p >>= _) (OracleComp.interpret_bind _ _ _)).trans
                  ((bind_assoc _ _ _).trans (bind_congr fun _ =>
                    (congrArg (fun p => p >>= _) (OracleComp.interpret_pure _ _)).trans
                      ((pure_bind _ _).trans (OracleComp.interpret_pure _ _))))))))
    refine (congrArg _ (congrArg (fun p => (jucSigSim m κ C).runFrom p e) hsamp)).trans ?_
    refine (congrArg _ (Machine.runFrom_bind (jucSigSim m κ C) _ _ e)).trans ?_
    refine (congrArg _ ((congrArg (fun p => p >>= _)
      (Machine.runFrom_sample (jucSigSim m κ C) (S.sign keys.2 msg) e)).trans
      (bind_map_left _ _ _))).trans ?_
    refine (freeM_map_bind _ _ _).trans (bind_congr fun sig => ?_)
    refine (congrArg _ (jucSim_runFrom_liftSubNet_query m κ C (.inr (.deliverSign sig)) _ e)).trans
      ?_
    refine (freeM_map_bind _ _ _).trans (bind_congr fun y => ?_)
    exact (congrArg _ (Machine.runFrom_pure (jucSigSim m κ C) _ y.2)).trans rfl

private theorem plainDummySim_handle_lift_tickSign (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool)
    (hsk : keys.2.length ≤ keyBound S κ) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr .tickSign)))).run
        ((e, keys), optSignLen e.pendingSign) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState =>
        ((st.2, st.1), optSignLen st.2.pendingSign)) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inr .tickSign)))).run (keys, e)) := by
  have hcsk : clampWord (keyBound S κ) keys.2 = keys.2 := by unfold clampWord; simp [hsk]
  have hL : ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr .tickSign)))).run
      ((e, keys), optSignLen e.pendingSign) =
      match e.pendingSign with
      | none => pure (.inr (.inr (.inr ())), ((e, keys), 0))
      | some msg =>
        ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
          ((jucSigSim m κ C).handle (.inr (.inr (.inr (.deliverSign sig))))).run e >>= fun y =>
            pure (.inr (.inr (.inr ())),
              ((y.2, keys), if y.2.pendingSign.isNone then 0 else msg.length + 1)) := by
    refine (congrArg (fun p => p >>= _) (jucSigSim_handle_pollSign m κ C e)).trans ?_
    refine (pure_bind _ _).trans ?_
    dsimp only [extractSign, signRequest]
    cases he : e.pendingSign with
    | none => rfl
    | some msg =>
      simp only [optSignLen, le_refl, ↓reduceIte, hcsk]
      refine bind_congr fun sig => bind_congr fun y => ?_
      exact (congrArg (fun p => p >>= _) (jucSigSim_handle_pollSign m κ C y.2)).trans
        (pure_bind _ _)
  rw [hL, compSim_jucSig_run_tickSign]
  cases he : e.pendingSign with
  | none =>
    refine Eq.trans ?_ (map_pure _ _).symm
    dsimp only [Prod.map, id_eq]
    rw [he]; rfl
  | some msg =>
    refine Eq.trans ?_ (map_bind _ _ _).symm
    refine bind_congr fun sig => ?_
    refine Eq.trans ?_ (map_bind _ _ _).symm
    simp only [jucSigSim, StateT.run]
    cases jucForward (m := m) C e (.inr (.deliverSign sig)) with
    | none =>
      simp only [pure_bind, sigRoutedNet_inr, fsigOnBackdoor]
      refine Eq.trans ?_ (map_pure _ _).symm
      dsimp only [Prod.map, id_eq]
      rw [he]
      cases hacc : e.acceptsSig msg sig <;> (simp [hacc, he, optSignLen]; rfl)
    | some b =>
      simp only [bind_assoc, pure_bind, sigRoutedNet_inr, fsigOnBackdoor]
      refine bind_congr fun _ => Eq.trans ?_ (map_pure _ _).symm
      dsimp only [Prod.map, id_eq]
      rw [he]
      cases hacc : e.acceptsSig msg sig <;> (simp [hacc, he, optSignLen]; rfl)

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
  refine (congrArg _ ((congrArg (fun p => p >>= _)
    (jucSigSim_handle_pollVerify m κ C e)).trans (pure_bind _ _))).trans ?_
  dsimp only [subReply, verifyRequest]
  cases he : e.pendingVerify with
  | none =>
    exact (congrArg _ ((congrArg (fun p => (jucSigSim m κ C).runFrom p e)
      ((OracleComp.interpret_bind _ _ _).trans
        ((congrArg (fun p => p >>= _) (OracleComp.interpret_pure _ _)).trans
          ((pure_bind _ _).trans (OracleComp.interpret_pure _ _))))).trans
      (Machine.runFrom_pure (jucSigSim m κ C) _ e))).trans rfl
  | some trip =>
    exact compSim_jucSig_run_sub_query m κ C
      (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2))) (fun _ => .inr ()) keys e

private theorem plainDummySim_handle_lift_tickVerify (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr .tickVerify)))).run
        ((e, keys), optSignLen e.pendingSign) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState =>
        ((st.2, st.1), optSignLen st.2.pendingSign)) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inr .tickVerify)))).run (keys, e)) := by
  have hL : ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr .tickVerify)))).run
      ((e, keys), optSignLen e.pendingSign) =
      match e.pendingVerify with
      | none => pure (.inr (.inr (.inr ())), ((e, keys), optSignLen e.pendingSign))
      | some trip =>
        ((jucSigSim m κ C).handle
            (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run e >>=
          fun y => pure (.inr (.inr (.inr ())), ((y.2, keys), optSignLen e.pendingSign)) := by
    refine (congrArg (fun p => p >>= _) (jucSigSim_handle_pollVerify m κ C e)).trans ?_
    refine (pure_bind _ _).trans ?_
    dsimp only [extractVerify, verifyRequest]
    cases e.pendingVerify <;> rfl
  rw [hL, compSim_jucSig_run_tickVerify m S κ C keys e]
  cases he : e.pendingVerify with
  | none => exact (map_pure _ _).symm
  | some trip =>
    have hps : (sigRoutedNet C
        (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2))) e).2.pendingSign =
        e.pendingSign := by simp [sigRoutedNet_inr, fsigOnBackdoor, he]
    refine Eq.trans ?_ (map_bind _ _ _).symm
    simp only [jucSigSim, StateT.run]
    cases jucForward (m := m) C e
        (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2))) with
    | none =>
      simp only [pure_bind]
      refine Eq.trans ?_ (map_pure _ _).symm
      dsimp only [Prod.map, id_eq]; rw [hps]; rfl
    | some b =>
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun _ => Eq.trans ?_ (map_pure _ _).symm
      dsimp only [Prod.map, id_eq]; rw [hps]; rfl

private theorem plainDummySim_handle_lift_ticks (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (tk : SigNetQ) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr tk)))).run
        ((e, keys), optSignLen e.pendingSign) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState =>
        ((st.2, st.1), optSignLen st.2.pendingSign)) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inr tk)))).run (keys, e)) := by
  have hcpk : clampWord (keyBound S κ) keys.1 = keys.1 := by unfold clampWord; simp [hpk]
  cases tk with
  | tickKeyGen =>
    have hps : (sigRoutedNet C (.inr (.deliverKeyGen keys.1)) e).2.pendingSign = e.pendingSign := by
      by_cases hc : e.signerCorrupt <;> cases e.vk <;>
        simp [sigRoutedNet_inr, fsigOnBackdoor, hc] <;> split_ifs <;> rfl
    have hR := compSim_jucSig_run_sub_query m κ C (.inr (.deliverKeyGen keys.1))
      (fun _ => .inr ()) keys e
    refine Eq.trans ?_ (congrArg _ hR.symm)
    dsimp only [jucSigPlainDummySim, StateT.run]
    rw [hcpk]
    simp only [map_bind, map_pure, Prod.map_apply, id_eq, jucSigSim]
    cases jucForward (m := m) C e (.inr (.deliverKeyGen keys.1)) <;>
      simp [hps]
  | tickSign => exact plainDummySim_handle_lift_tickSign m S κ C keys hsk e
  | tickVerify => exact plainDummySim_handle_lift_tickVerify m S κ C keys e

private theorem plainDummySim_runFwd_eq (m : ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (keys : List Bool × List Bool) (e : SigState) (fq : JucRoutedQ m) :
    (do
      let (r0, e0) ← ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e
      let (r, e1) ← ((jucSigSim m κ C).handle fq).run e0
      let (r1, e2) ← ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e1
      let cs' := if (extractSign r0).isNone then optSignLen (extractSign r1)
        else optSignLen e.pendingSign
      return (plainFwdR r, ((e2, keys), cs'))) =
    ((jucSigSim m κ C).handle fq).run e >>= fun y =>
      pure (plainFwdR y.1, ((y.2, keys),
        if e.pendingSign.isNone then optSignLen y.2.pendingSign
        else optSignLen e.pendingSign)) :=
  (congrArg (fun p => p >>= _) (jucSigSim_handle_pollSign m κ C e)).trans
    ((pure_bind _ _).trans (bind_congr fun y =>
      (congrArg (fun p => p >>= _) (jucSigSim_handle_pollSign m κ C y.2)).trans (pure_bind _ _)))

private theorem plainDummySim_handle_lift_submit (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m) (keys : List Bool × List Bool) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inl (.submit i j)))).run
        ((e, keys), optSignLen e.pendingSign) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState =>
        ((st.2, st.1), optSignLen st.2.pendingSign)) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inl (.submit i j)))).run (keys, e)) := by
  refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inl (.submit i j)))).trans ?_
  refine Eq.trans ?_
    (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl (.submit i j))) keys e).symm)
  simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run]
  by_cases hu : (e.unanswered i).isSome
  · simp only [hu, ↓reduceIte, pure_bind]
    cases he : e.pendingSign <;>
      simp [he, plainFwdR, outerReply, Prod.map]
  · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    refine bind_congr fun r => ?_
    cases he : e.pendingSign with
    | none => simp [plainFwdR, outerReply, Prod.map]
    | some msg =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · simp [SigSlots.unanswered, he] at hu
      · rcases r with _ | (_ | (_ | _) | (_ | ⟨_, _, _⟩) | _) <;>
          simp [jucReported, tagInput, sigRoutedCall, fsigOnInput, SigSlots.onInput,
            SigSlots.onVerifier, he, plainFwdR, outerReply, Prod.map]
        by_cases hc : (1 : Fin 2) ∈ C <;> simp [hc, he]
        split_ifs <;> simp [he]

private theorem plainDummySim_handle_lift_subParty (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput) (keys : List Bool × List Bool) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inl (i, x))))).run
        ((e, keys), optSignLen e.pendingSign) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState =>
        ((st.2, st.1), optSignLen st.2.pendingSign)) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inl (i, x))))).run (keys, e)) := by
  rw [compSim_jucSig_handle_run]
  have hps : (if e.pendingSign.isNone then
      optSignLen (sigRoutedNet C (.inl (i, x)) e).2.pendingSign else optSignLen e.pendingSign) =
      optSignLen (sigRoutedNet C (.inl (i, x)) e).2.pendingSign := by
    cases he : e.pendingSign with
    | none => simp
    | some msg =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      congr 1; by_cases hc : i ∈ C
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
            simp [sigRoutedNet_inl, hc, fsigOnInput, SigSlots.onInput, SigSlots.onSigner, he]
          split_ifs <;> simp [he]
        · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
            simp [sigRoutedNet_inl, hc, fsigOnInput, SigSlots.onInput, SigSlots.onVerifier, he]
          split_ifs <;> simp [he]
      · simp [sigRoutedNet_inl, hc, he]
  refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inr (.inl (i, x))))).trans ?_
  have hR := compSim_jucSig_run_sub_query m κ C (.inl (i, x))
    (fun r => match r with | .inl o => .inl o | .inr _ => .inl none) keys e
  refine Eq.trans ?_ (congrArg _ hR.symm)
  simp only [map_bind, map_pure, jucSigSim, StateT.run]
  cases jucForward (m := m) C e (.inl (i, x)) <;>
    · simp only [bind_assoc, pure_bind, hps, Prod.map_apply, id_eq]
      by_cases hc : i ∈ C <;> simp [sigRoutedNet_inl, hc, plainFwdR, subReply]

private theorem plainDummySim_handle_lift (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : JucPlainRoutedQ m) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle q).run ((e, keys), optSignLen e.pendingSign) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState =>
        ((st.2, st.1), optSignLen st.2.pendingSign)) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e)) := by
  rcases q with pr | (j | ⟨i, j⟩) | (⟨i, x⟩ | tk)
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inl pr)).trans ?_
    refine Eq.trans ?_ (congrArg _ (compSim_jucSig_run_pass m κ C (.inl pr) keys e).symm)
    simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run,
      bind_assoc, pure_bind, plainFwdR]
    refine bind_congr fun r => ?_
    cases he : e.pendingSign <;> simp [he, outerReply, Prod.map]
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inl (.key j)))).trans ?_
    refine Eq.trans ?_
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl (.key j))) keys e).symm)
    simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run, bind_assoc]
    refine bind_congr fun r => ?_
    by_cases hr : r = Sum.inr (SigBackR.keyGenPending true)
    · simp only [hr, ↓reduceIte]
      have hps : (if e.pendingSign.isNone then
          optSignLen (sigRoutedCall C 0 .keyGen e).2.pendingSign else optSignLen e.pendingSign) =
          optSignLen (sigRoutedCall C 0 .keyGen e).2.pendingSign := by
        by_cases hc : (0 : Fin 2) ∈ C <;> cases he : e.pendingSign <;>
          simp [sigRoutedCall, hc, fsigOnInput, SigSlots.onInput, SigSlots.onSigner, he]
        split_ifs <;> simp [he]
      cases sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1
      · simp only [pure_bind, hps, plainFwdR, outerReply, Prod.map_apply, id_eq]
      · simp only [bind_assoc, pure_bind, hps, plainFwdR, outerReply, Prod.map_apply, id_eq]
    · simp only [hr, ↓reduceIte, pure_bind]
      cases he : e.pendingSign <;>
        simp [he, plainFwdR, outerReply, Prod.map]
  · exact plainDummySim_handle_lift_submit m S κ C i j keys e
  · exact plainDummySim_handle_lift_subParty m S κ C i x keys e
  · exact plainDummySim_handle_lift_ticks m S κ C tk keys hpk hsk e

private theorem runFrom_plainDummySim_inr_step (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ)
    {α : Type} (nq : JucPlainRoutedQ m)
    (cont : JucPlainRoutedR → ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR)
      α) (e : SigState)
    (ih : ∀ r e',
      Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (jucSigPlainDummySim m S κ C)).runFrom (cont r) ((e', keys), optSignLen e'.pendingSign) =
        Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).runFrom (cont r) (keys, e')) :
    let M₁ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (jucSigPlainDummySim m S κ C)
    let M₂ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)
    let liftR := fun {β : Type} => Machine.liftRightProgram (α := β)
      (R := netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR))
      (partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput)
    Prod.fst <$> (liftR (((jucSigPlainDummySim m S κ C).handle nq).run
        ((e, keys), optSignLen e.pendingSign)) >>= fun y => M₁.runFrom (cont y.1) y.2) =
      Prod.fst <$> (liftR (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle nq).run
        (keys, e)) >>= fun y => M₂.runFrom (cont y.1) y.2) := by
  intro M₁ M₂ liftR
  have hstep1 := (congrArg (fun p : ProbOracleComp
        (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR))
        (JucPlainRoutedR × ((SigState × (List Bool × List Bool)) × ℕ)) =>
      Prod.fst <$> (liftR p >>= fun y => M₁.runFrom (cont y.1) y.2))
    (plainDummySim_handle_lift m S κ C nq keys hpk hsk e)).trans
    ((congrArg (fun p : ProbOracleComp _
          (JucPlainRoutedR × ((SigState × (List Bool × List Bool)) × ℕ)) =>
        Prod.fst <$> (p >>= fun y => M₁.runFrom (cont y.1) y.2))
      (OracleComp.interpret_map _ _ _)).trans
      ((congrArg (Functor.map Prod.fst) (bind_map_left _ _ _)).trans (map_bind _ _ _)))
  have hstep2 := (congrArg (fun p : ProbOracleComp
        (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR))
        (JucPlainRoutedR × ((List Bool × List Bool) × SigState)) =>
      Prod.fst <$> (liftR p >>= fun y => M₂.runFrom (cont y.1) y.2))
    (compSim_hybridSim_sigSim_keys_eq m S κ C nq keys e)).trans
    ((congrArg (fun p : ProbOracleComp _
          (JucPlainRoutedR × ((List Bool × List Bool) × SigState)) =>
        Prod.fst <$> (p >>= fun y => M₂.runFrom (cont y.1) y.2))
      (OracleComp.interpret_map _ _ _)).trans
      ((congrArg (Functor.map Prod.fst) (bind_map_left _ _ _)).trans (map_bind _ _ _)))
  have hkeys1 := (congrArg (fun p : ProbOracleComp
        (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR))
        (JucPlainRoutedR × ((List Bool × List Bool) × SigState)) =>
      liftR p >>= fun y => Prod.fst <$> M₁.runFrom (cont y.1)
        ((y.2.2, y.2.1), optSignLen y.2.2.pendingSign))
    (compSim_hybridSim_sigSim_keys_eq m S κ C nq keys e)).trans
    ((congrArg (fun p : ProbOracleComp _
          (JucPlainRoutedR × ((List Bool × List Bool) × SigState)) =>
        p >>= fun y => Prod.fst <$> M₁.runFrom (cont y.1)
          ((y.2.2, y.2.1), optSignLen y.2.2.pendingSign))
      (OracleComp.interpret_map _ _ _)).trans (bind_map_left _ _ _))
  exact hstep1.trans (hkeys1.trans ((bind_congr fun
    (y : JucPlainRoutedR × ((List Bool × List Bool) × SigState)) => ih y.1 y.2.2).trans
    hstep2.symm))

private theorem runFrom_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ)
    {α : Type} (prog : ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR)
      α) (e : SigState) :
    Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (jucSigPlainDummySim m S κ C)).runFrom prog ((e, keys), optSignLen e.pendingSign) =
      Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).runFrom prog (keys, e) := by
  induction prog generalizing e with
  | pure a => rfl
  | liftBind op cont ih =>
    let M₁ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (jucSigPlainDummySim m S κ C)
    let M₂ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)
    let s₁ : M₁.State := ((e, keys), optSignLen e.pendingSign)
    let s₂ : M₂.State := (keys, e)
    cases op with
    | inl k =>
      have hL : ∀ {ιI : Type} {I : ιI → Type}
          (M : Machine I (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
            (JucPlainRoutedQ m) JucPlainRoutedR)) (s : M.State),
          M.runFrom (PFunctor.FreeM.liftBind (Sum.inl k) cont) s =
            ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u => M.runFrom (cont u) s := by
        intro ιI I M s
        change M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s = _
        rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      change Prod.fst <$> M₁.runFrom (.liftBind (.inl k) cont) s₁ =
        Prod.fst <$> M₂.runFrom (.liftBind (.inl k) cont) s₂
      rw [hL M₁ s₁, hL M₂ s₂, map_bind, map_bind]
      exact bind_congr fun u => ih u e
    | inr q =>
      change Prod.fst <$> M₁.runFrom (ProbOracleComp.query q >>= cont) s₁ =
        Prod.fst <$> M₂.runFrom (ProbOracleComp.query q >>= cont) s₂
      rcases q with pq | nq
      · have hp1 : (M₁.handle (Sum.inl pq)).run s₁ =
            (fun r => (r, s₁)) <$> ProbOracleComp.query (Sum.inl pq) := rfl
        have hp2 : (M₂.handle (Sum.inl pq)).run s₂ =
            (fun r => (r, s₂)) <$> ProbOracleComp.query (Sum.inl pq) := rfl
        rw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.runFrom_query, hp1, hp2, bind_map_left, bind_map_left, map_bind, map_bind]
        exact bind_congr fun r => ih r e
      · have hl1 : (M₁.handle (Sum.inr nq)).run s₁ =
            Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput)
              (((jucSigPlainDummySim m S κ C).handle nq).run
                ((e, keys), optSignLen e.pendingSign)) := rfl
        have hl2 : (M₂.handle (Sum.inr nq)).run s₂ =
            Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput)
              (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle nq).run (keys, e)) := rfl
        rw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.runFrom_query, hl1, hl2]
        exact runFrom_plainDummySim_inr_step m S κ C keys hpk hsk nq cont e ih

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
          (({ signerCorrupt := decide ((0 : Fin 2) ∈ C) }, keys), 0) := by
    simp [Machine.link, liftAdversary, Machine.liftRight, jucSigPlainDummySim, jucSigSim,
      optSignLen]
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
theorem eval_exec_compSim_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme)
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
