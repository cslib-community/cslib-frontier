/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.HybridCert
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Tactic.PPT

/-!
# Strict-PPT certificates for `jucSigPlainDummySim` and admissible compositions

Proves local strict-PPT certificates (`isPPT_jucSigPlainDummySim`, `isPPT_compSim_plainDummySim`)
on lowered links using a private unary amortized signing potential `sigPot` and private codec
`plainSimCodec`, invoking `jucSigSimCertificate m` as an opaque certificate. Handles arbitrary
superlinear polynomial degree in `WordSignatureScheme.sign` with no assumptions beyond the fields
of `WordSignatureScheme`. These local certificates bound lowered steps with reply prefix and encoded
starting state; they do not establish an unconditional raw ideal-side `ReplyCap`, a whole-closed-
execution `IsPPT` theorem, or `jucSigPlainProtocol.IsPPT`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

section PlainDummySim

private theorem jucSimCodec_decode_enc (m : ℕ) [NeZero m] (κ : ℕ) (C : Finset (Fin 2))
    (e : SigState) :
    ((jucSigSimCertificate m).codec κ C).decode (((jucSigSimCertificate m).codec κ C).enc e) = e :=
  ((jucSigSimCertificate m).codec κ C).decode_enc e

private theorem mem_support_simulate_bind {ιI ιO α β : Type} {I : ιI → Type} {O : ιO → Type}
    {f : ∀ q, ProbOracleComp I (O q)} {p : ProbOracleComp O α} {g : α → ProbOracleComp O β}
    {y : β} (hy : y ∈ OracleComp.support (ProbOracleComp.simulate f (p >>= g))) :
    ∃ a ∈ OracleComp.support (ProbOracleComp.simulate f p),
      y ∈ OracleComp.support (ProbOracleComp.simulate f (g a)) :=
  OracleComp.mem_supportWith_bind_iff.mp
    ((congrArg (fun q => y ∈ OracleComp.support q) (ProbOracleComp.simulate_bind f p g)).mp hy)

private theorem mem_support_simulate_pure_bind {ιI ιO α β : Type} {I : ιI → Type} {O : ιO → Type}
    {f : ∀ q, ProbOracleComp I (O q)} {a : α} {g : α → ProbOracleComp O β} {y : β}
    (hy : y ∈ OracleComp.support (ProbOracleComp.simulate f (pure a >>= g))) :
    y ∈ OracleComp.support (ProbOracleComp.simulate f (g a)) :=
  (congrArg (fun q => y ∈ OracleComp.support q)
    (congrArg (ProbOracleComp.simulate f) (pure_bind a g))).mp hy

private theorem mem_support_simulate_sample_bind {ιI ιO α β : Type} {I : ιI → Type}
    {O : ιO → Type} {f : ∀ q, ProbOracleComp I (O q)} {p : ProbComp α}
    {g : α → ProbOracleComp O β} {y : β}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.simulate f (ProbOracleComp.sample p >>= g))) :
    ∃ a ∈ OracleComp.support (ProbOracleComp.sample p : ProbOracleComp I α),
      y ∈ OracleComp.support (ProbOracleComp.simulate f (g a)) :=
  OracleComp.mem_supportWith_bind_iff.mp
    ((congrArg (fun q => y ∈ OracleComp.support q)
      ((ProbOracleComp.simulate_bind f (ProbOracleComp.sample p) g).trans
        (congrArg (fun q => q >>= fun a => ProbOracleComp.simulate f (g a))
          (ProbOracleComp.simulate_sample f p)))).mp hy)

private theorem simulate_bind_map_congr {ιI ιO α β γ δ : Type} {I : ιI → Type} {O : ιO → Type}
    (f : ∀ q, ProbOracleComp I (O q)) (p : ProbOracleComp O α) (h : α → β)
    (g₁ : β → ProbOracleComp I δ) (g₂ : α → ProbOracleComp O γ) (k : γ → δ)
    (hstep : ∀ a, g₁ (h a) = k <$> ProbOracleComp.simulate f (g₂ a)) :
    (h <$> ProbOracleComp.simulate f p) >>= g₁ = k <$> ProbOracleComp.simulate f (p >>= g₂) :=
  (bind_map_left h _ g₁).trans
    ((bind_congr hstep).trans
      ((map_bind k _ _).symm.trans
        (congrArg (Functor.map k) (ProbOracleComp.simulate_bind f p g₂).symm)))

private theorem map_map_eq_simulate_bind_pure {ιI ιO α β γ δ : Type} {I : ιI → Type}
    {O : ιO → Type} (f : ∀ q, ProbOracleComp I (O q)) (p : ProbOracleComp O α) (h : α → β)
    (g₁ : β → δ) (g₂ : α → γ) (k : γ → δ) (heq : ∀ a, g₁ (h a) = k (g₂ a)) :
    g₁ <$> (h <$> ProbOracleComp.simulate f p) =
      k <$> ProbOracleComp.simulate f (p >>= fun a => pure (g₂ a)) :=
  (Functor.map_map h g₁ _).trans
    ((map_eq_bind_pure_comp _ _ _).trans
      ((bind_congr fun a =>
        (congrArg pure (heq a)).trans
          ((map_pure k (g₂ a)).symm.trans
            (congrArg (Functor.map k) (ProbOracleComp.simulate_pure f (g₂ a)).symm))).trans
        ((map_bind k _ _).symm.trans
          (congrArg (Functor.map k) (ProbOracleComp.simulate_bind f p _).symm))))

private theorem jucSigSim_support_net_zero (m : ℕ) [NeZero m] (κ b : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigBackQ) (e : SigState) (y : JucRoutedR × SigState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      b (((jucSigSim m κ C).handle (.inr (.inr q))).run e))) :
    y = (.inr (.inr (sigRoutedNet C q e).1), (sigRoutedNet C q e).2) ∧
    y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      0 (((jucSigSim m κ C).handle (.inr (.inr q))).run e)) := by
  dsimp only [jucSigSim, StateT.run] at hy ⊢
  cases hf : jucForward (m := m) C e q with
  | none =>
    simp only [hf, pure_bind, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] at hy ⊢
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨rfl, Set.mem_singleton _⟩
  | some d =>
    simp only [hf, bind_assoc, pure_bind, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery] at hy ⊢
    obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    refine ⟨rfl, OracleComp.mem_supportWith_bind_iff.mpr
      ⟨(WordInterface.net (jucIdealNetPort m)).decodeReply (Sum.inr d) [], ?_,
        Set.mem_singleton _⟩⟩
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨[],
      OracleComp.mem_supportWith_map_iff.mpr ⟨[], by simp [ProbOracleComp.query], rfl⟩, rfl⟩

private noncomputable def jucK (m : ℕ) [NeZero m] : PPTParam 2 → ℕ :=
  (jucSigSim_activation_le m).choose

private theorem computable_jucK (m : ℕ) [NeZero m] :
    ComputableInPolyTime (jucK m) (encPPTParam 2) encUnary :=
  (jucSigSim_activation_le m).choose_spec.1

private theorem jucK_step (m : ℕ) [NeZero m] (p : PPTParam 2) (q : JucRoutedQ m) (e : SigState)
    (y : JucRoutedR × SigState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle q).run e))) :
    ((jucRealNetPort m).reply y.1).length ≤
        (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e).length +
          jucK m p * (((jucRealNetPort m).query q).length + 1) ∧
      (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc y.2).length ≤
        (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e).length +
          jucK m p * (((jucRealNetPort m).query q).length + 1) :=
  (jucSigSim_activation_le m).choose_spec.2 p q e y hy

private noncomputable def jucK0 (m : ℕ) [NeZero m] (κ : ℕ) (C : Finset (Fin 2)) : ℕ :=
  jucK m ⟨κ, 0, C⟩

private noncomputable def sigPot (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (cs : ℕ) : ℕ :=
  if cs = 0 then 0 else 4 * jucK0 m κ C * (signBound S κ (cs - 1) + 16)

private theorem computable_sigPot (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    ComputableInPolyTime (fun x : PPTParam 2 × ℕ => sigPot m S x.1.secParam x.1.corrupted x.2)
      (encProd (encPPTParam 2) encUnary) encUnary := by
  have hp0 : ComputableInPolyTime
      (fun x : PPTParam 2 × ℕ => (⟨x.1.secParam, 0, x.1.corrupted⟩ : PPTParam 2))
      (encProd (encPPTParam 2) encUnary) (encPPTParam 2) := by fun_prop
  have hk0 := (computable_jucK m).comp hp0
  have harg : ComputableInPolyTime (fun x : PPTParam 2 × ℕ => (x.1.secParam, x.2 - 1))
      (encProd (encPPTParam 2) encUnary) (encProd encUnary encUnary) := by fun_prop
  have hsb := (computable_signBound S).comp harg
  unfold sigPot jucK0; fun_prop

private noncomputable def plainSimCodec (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) :
    WordCodec ((SigState × (List Bool × List Bool)) × ℕ) where
  enc :=
    encProd
      (encProd ((jucSigSimCertificate m).codec κ C).enc (encProd encBits encBits))
      ⟨fun cs => encProd encUnary encUnary (cs, sigPot m S κ C cs),
       fun a b h => by
         have := congrArg (fun w => (undelimit w).length) h
         simpa [encProd_apply, undelimit_delimit_append] using this⟩
  decode w :=
    let w1 := undelimit w
    let w2 := dropDelimited w
    ((((jucSigSimCertificate m).codec κ C).decode (undelimit w1),
      (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited w1)),
      (undelimit w2).length)
  decode_enc st := by
    rcases st with ⟨⟨e, keys⟩, cs⟩
    have hw1 : undelimit (encProd
        (encProd ((jucSigSimCertificate m).codec κ C).enc (encProd encBits encBits))
        (encProd encUnary encUnary) ((e, keys), (cs, sigPot m S κ C cs))) =
        encProd ((jucSigSimCertificate m).codec κ C).enc (encProd encBits encBits) (e, keys) := by
      rw [encProd_apply, undelimit_delimit_append]
    have hw2 : dropDelimited (encProd
        (encProd ((jucSigSimCertificate m).codec κ C).enc (encProd encBits encBits))
        (encProd encUnary encUnary) ((e, keys), (cs, sigPot m S κ C cs))) =
        encProd encUnary encUnary (cs, sigPot m S κ C cs) := by
      rw [encProd_apply, dropDelimited_delimit_append]
    have h1 : undelimit (encProd ((jucSigSimCertificate m).codec κ C).enc
        (encProd encBits encBits) (e, keys)) = ((jucSigSimCertificate m).codec κ C).enc e := by
      rw [encProd_apply, undelimit_delimit_append]
    have h2 : dropDelimited (encProd ((jucSigSimCertificate m).codec κ C).enc
        (encProd encBits encBits) (e, keys)) = encProd encBits encBits keys := by
      rw [encProd_apply, dropDelimited_delimit_append]
    have h3 : undelimit (encProd encUnary encUnary (cs, sigPot m S κ C cs)) = encUnary cs := by
      rw [encProd_apply, undelimit_delimit_append]
    exact Prod.ext
      (Prod.ext
        ((congrArg ((jucSigSimCertificate m).codec κ C).decode
          ((congrArg undelimit hw1).trans h1)).trans (jucSimCodec_decode_enc m κ C e))
        ((congrArg (Decoder.pair Decoder.bits Decoder.bits).decode
          ((congrArg dropDelimited hw1).trans h2)).trans
          ((Decoder.pair Decoder.bits Decoder.bits).decode_enc keys)))
      ((congrArg List.length ((congrArg undelimit hw2).trans h3)).trans
        (by simp [encUnary_apply]))

private theorem length_plainSimCodec (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (st : (SigState × (List Bool × List Bool)) × ℕ) :
    ((plainSimCodec m S κ C).enc st).length =
      4 * (((jucSigSimCertificate m).codec κ C).enc st.1.1).length +
        2 * (encProd encBits encBits st.1.2).length +
        2 * st.2 + sigPot m S κ C st.2 + 4 := by
  have h1 : ((plainSimCodec m S κ C).enc st).length =
      2 * (encProd ((jucSigSimCertificate m).codec κ C).enc (encProd encBits encBits) st.1).length +
        1 + (encProd encUnary encUnary (st.2, sigPot m S κ C st.2)).length :=
    length_encProd st
  have h2 : (encProd ((jucSigSimCertificate m).codec κ C).enc
      (encProd encBits encBits) st.1).length =
      2 * (((jucSigSimCertificate m).codec κ C).enc st.1.1).length + 1 +
        (encProd encBits encBits st.1.2).length :=
    length_encProd st.1
  have h3 : (encProd encUnary encUnary (st.2, sigPot m S κ C st.2)).length =
      2 * st.2 + 1 + sigPot m S κ C st.2 := by
    have h : (encProd encUnary encUnary (st.2, sigPot m S κ C st.2)).length =
        2 * (encUnary st.2).length + 1 + (encUnary (sigPot m S κ C st.2)).length :=
      length_encProd (st.2, sigPot m S κ C st.2)
    simp only [encUnary_apply, List.length_replicate] at h
    exact h
  omega

private abbrev PlainArg := PPTParam 2 × (Unit × List Bool) × List Bool

private noncomputable abbrev encPlainArg : PlainArg ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite Unit) encBits

private theorem isOraclePPTOn_jcStep (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    {fp : α → PPTParam 2} {fq : α → JucRoutedQ m} {fs : α → List Bool}
    (hp : ComputableInPolyTime fp encIn (encPPTParam 2))
    (hq : ComputableInPolyTime fq encIn (jucRealNetPort m).query)
    (hs : ComputableInPolyTime fs encIn encBits) :
    IsOraclePPTOn encIn (encProd (jucRealNetPort m).reply encBits) (fun a =>
      (fun y => (y.1,
        ((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) (fp a).replyBound
          (((jucSigSim m (fp a).secParam (fp a).corrupted).handle (fq a)).run
            (((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).decode
              (fs a)))) := by
  have hprep : ComputableInPolyTime
      (fun a => (fp a, ((), (jucRealNetPort m).query (fq a)), fs a)) encIn encPlainArg := by
    unfold encPlainArg encHandlerCall
    exact hp.prod (((ComputableInPolyTime.const ()).prod hq.encoding_comp).prod hs)
  have hdec : ComputableInPolyTime
      (fun r : List Bool × List Bool => ((jucRealNetPort m).replyDecoder.decode r.1, r.2))
      (encProd encBits encBits) (encProd (jucRealNetPort m).reply encBits) :=
    ((jucRealNetPort m).replyDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  exact (((jucSigSimCertificate m).handle.preprocess hprep).map hdec).congr fun a _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      have hqdec : (jucRealNetPort m).queryDecoder.decode ((jucRealNetPort m).query (fq a)) =
          fq a := (jucRealNetPort m).queryDecoder.decode_enc (fq a)
      have hrep : (fun y : JucRoutedR × SigState =>
            ((jucRealNetPort m).replyDecoder.decode ((jucRealNetPort m).reply y.1),
              ((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).enc y.2)) =
          (fun y : JucRoutedR × SigState =>
            (y.1, ((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).enc y.2)) :=
        funext fun y => Prod.ext ((jucRealNetPort m).replyDecoder.decode_enc y.1) rfl
      exact (Functor.map_map _ _ _).trans
        ((congrArg (fun f => f <$> _) hrep).trans
          (congrArg (fun q : JucRoutedQ m =>
            (fun y : JucRoutedR × SigState =>
              (y.1, ((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).enc y.2)) <$>
              ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) (fp a).replyBound
                (((jucSigSim m (fp a).secParam (fp a).corrupted).handle q).run
                  (((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).decode
                    (fs a)))) hqdec)))

private theorem computable_packPlain (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {α : Type} {encIn : α ↪ List Bool} {fp : α → PPTParam 2} {fr : α → JucPlainRoutedR}
    {fjc fk : α → List Bool} {fcs : α → ℕ}
    (hp : ComputableInPolyTime fp encIn (encPPTParam 2))
    (hr : ComputableInPolyTime fr encIn (jucSigPlainNetPort m).reply)
    (hjc : ComputableInPolyTime fjc encIn encBits)
    (hk : ComputableInPolyTime fk encIn encBits)
    (hcs : ComputableInPolyTime fcs encIn encUnary) :
    ComputableInPolyTime (fun a => ((jucSigPlainNetPort m).reply (fr a),
      encProd encBits encBits
        (encProd encBits encBits (fjc a, fk a),
          encProd encUnary encUnary
            (fcs a, sigPot m S (fp a).secParam (fp a).corrupted (fcs a)))))
      encIn (encProd encBits encBits) := by
  have hpot := (computable_sigPot m S).comp (hp.prod hcs)
  have h1 : ComputableInPolyTime (fun a => encProd encBits encBits (fjc a, fk a)) encIn encBits :=
    (hjc.prod hk).encoding_comp
  have h2 : ComputableInPolyTime (fun a => encProd encUnary encUnary
      (fcs a, sigPot m S (fp a).secParam (fp a).corrupted (fcs a))) encIn encBits :=
    (hcs.prod hpot).encoding_comp
  exact hr.encoding_comp.prod (h1.prod h2).encoding_comp

private theorem computable_extractSign (m : ℕ) [NeZero m] :
    ComputableInPolyTime extractSign (jucRealNetPort m).reply (encOption encBits) :=
  (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      computable_signRequest)).of_enc_eq fun r => by rcases r with _ | (_ | _) <;> rfl

private theorem computable_extractVerify (m : ℕ) [NeZero m] :
    ComputableInPolyTime extractVerify (jucRealNetPort m).reply (encOption encSigVerifyTriple) :=
  (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      computable_verifyRequest)).of_enc_eq fun r => by rcases r with _ | (_ | _) <;> rfl

private theorem computable_optSignLen :
    ComputableInPolyTime optSignLen (encOption encBits) encUnary :=
  (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option (List Bool)) (w : List Bool) => w.length + 1)
    (ComputableInPolyTime.id' (encIn := encOption encBits))
    (ComputableInPolyTime.const 0)
    (by
      have hl : ComputableInPolyTime
          (fun p : Option (List Bool) × List Bool => p.2.length)
          (encProd (encOption encBits) encBits) encUnary :=
        ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
      exact hl.unary_add' (ComputableInPolyTime.const 1))).of_enc_eq fun o => by cases o <;> rfl

private theorem computable_clampWord (S : WordSignatureScheme) {α : Type} {encIn : α ↪ List Bool}
    {fk : α → ℕ} {fw : α → List Bool} (hk : ComputableInPolyTime fk encIn encUnary)
    (hw : ComputableInPolyTime fw encIn encBits) :
    ComputableInPolyTime (fun a => clampWord (keyBound S (fk a)) (fw a)) encIn encBits := by
  have hb := (computable_keyBound S).comp hk
  exact (ComputableInPolyTime.ite ((ComputableInPolyTime.length_bits.comp hw).unary_le' hb)
    hw (ComputableInPolyTime.const [])).of_enc_eq fun a => by
      simp [clampWord]

private noncomputable def plainFwdOut (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (x : PlainArg) (ra rb : JucRoutedR) (c : JucRoutedR × List Bool) : List Bool × List Bool :=
  let cs' := if !(extractSign ra).isSome then optSignLen (extractSign c.1)
    else (undelimit (dropDelimited x.2.2)).length
  ((jucSigPlainNetPort m).reply (plainFwdR rb),
    encProd encBits encBits
      (encProd encBits encBits (c.2, encProd encBits encBits
        ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2)))),
        encProd encUnary encUnary (cs', sigPot m S x.1.secParam x.1.corrupted cs')))

private theorem isOraclePPTOn_plain_fwd_tail (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    IsOraclePPTOn (encProd (encProd encPlainArg R) R) (encProd encBits encBits) (fun a =>
      (fun c => plainFwdOut m S a.1.1 a.1.2.1 a.2.1 c) <$>
        ((fun y => (y.1, ((jucSigSimCertificate m).codec a.1.1.1.secParam
            a.1.1.1.corrupted).enc y.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.1.replyBound
            (((jucSigSim m a.1.1.1.secParam a.1.1.1.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run
              (((jucSigSimCertificate m).codec a.1.1.1.secParam
                a.1.1.1.corrupted).decode a.2.2)))) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hp : ComputableInPolyTime (fun x : PlainArg => x.1) encPlainArg (encPPTParam 2) := by
    unfold encPlainArg encHandlerCall; fun_prop
  have hk0 : ComputableInPolyTime
      (fun x : PlainArg => encProd encBits encBits
        ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2))))
      encPlainArg encBits :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.encoding_comp.comp
      (by unfold encPlainArg encHandlerCall; fun_prop)
  have hcs0 : ComputableInPolyTime (fun x : PlainArg => (undelimit (dropDelimited x.2.2)).length)
      encPlainArg encUnary := by unfold encPlainArg encHandlerCall; fun_prop
  have hfr : ComputableInPolyTime plainFwdR (jucRealNetPort m).reply
      (jucSigPlainNetPort m).reply :=
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.sumInl _ _))
        (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
          ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))
          (ComputableInPolyTime.const (encOut := (jucSigPlainNetPort m).reply)
            (.inr (.inr (.inl none))))))).of_enc_eq
      fun r => by rcases r with _ | _ | (_ | _) <;> rfl
  have s3 := isOraclePPTOn_jcStep m
    (hp.comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encProd encPlainArg R) R)))
    (ComputableInPolyTime.const (.inr (.inr (.inr .pollSign))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd (encProd encPlainArg R) R))
  have hpack := computable_packPlain m S
    (hp.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst (encProd (encProd encPlainArg R) R) R)))
    (hfr.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst (encProd (encProd encPlainArg R) R) R))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (hk0.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst (encProd (encProd encPlainArg R) R) R)))
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_not.comp
        ((computable_extractSign m).comp ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
            (ComputableInPolyTime.fst (encProd (encProd encPlainArg R) R) R))))).optionIsSome)
      (computable_optSignLen.comp ((computable_extractSign m).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
      (hcs0.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst (encProd (encProd encPlainArg R) R) R))))
  exact s3.map_with (f := fun a c => plainFwdOut m S a.1.1 a.1.2.1 a.2.1 c)
    (hpack.of_enc_eq fun _ => rfl)

private theorem isOraclePPTOn_plain_fwd_mid (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    IsOraclePPTOn (encProd encPlainArg R) (encProd encBits encBits) (fun a =>
      ((fun y => (y.1, ((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.replyBound
          (((jucSigSim m a.1.1.secParam a.1.1.corrupted).handle
            (plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode a.1.2.1.2))).run
            (((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).decode a.2.2))) >>=
      fun b => (fun c => plainFwdOut m S a.1 a.2.1 b.1 c) <$>
        ((fun y => (y.1,
          ((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).enc y.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.replyBound
            (((jucSigSim m a.1.1.secParam a.1.1.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run
              (((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).decode b.2)))) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hp : ComputableInPolyTime (fun x : PlainArg => x.1) encPlainArg (encPPTParam 2) := by
    unfold encPlainArg encHandlerCall; fun_prop
  have hw : ComputableInPolyTime (fun x : PlainArg => x.2.1.2) encPlainArg encBits := by
    unfold encPlainArg encHandlerCall; fun_prop
  have hfq_aux : ComputableInPolyTime (plainFwdQ (m := m))
      (jucSigPlainNetPort m).query (jucRealNetPort m).query :=
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.sumInl _ _))
        (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
          ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))
          (ComputableInPolyTime.const (encOut := (jucRealNetPort m).query)
            (.inr (.inr (.inr SigBackQ.pollSign))))))).of_enc_eq
      fun q => by rcases q with _ | _ | (_ | _) <;> rfl
  have hfq := hfq_aux.comp ((jucSigPlainNetPort m).queryDecoder.computableInPolyTime.comp hw)
  have s2 := isOraclePPTOn_jcStep m (hp.comp (ComputableInPolyTime.fst encPlainArg R))
    (hfq.comp (ComputableInPolyTime.fst encPlainArg R))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encPlainArg R))
  exact s2.bind_with (second := fun a b =>
      (fun c => plainFwdOut m S a.1 a.2.1 b.1 c) <$>
        ((fun y => (y.1,
          ((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).enc y.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.replyBound
            (((jucSigSim m a.1.1.secParam a.1.1.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run
              (((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).decode b.2))))
    (isOraclePPTOn_plain_fwd_tail m S)

private theorem isOraclePPTOn_plain_fwd (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      let w1 := undelimit x.2.2
      let jc := (jucSigSimCertificate m).codec x.1.secParam x.1.corrupted
      let keys := (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited w1)
      let cs := (undelimit (dropDelimited x.2.2)).length
      let fq := plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.2.1.2)
      (fun y => ((jucSigPlainNetPort m).reply y.1,
        (plainSimCodec m S x.1.secParam x.1.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound (do
          let (r0, e0) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run (jc.decode (undelimit w1))
          let (r, e1) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle fq).run e0
          let (r1, e2) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run e1
          let cs' := if (extractSign r0).isNone then optSignLen (extractSign r1) else cs
          return (plainFwdR r, ((e2, keys), cs')))) := by
  have hp : ComputableInPolyTime (fun x : PlainArg => x.1) encPlainArg (encPPTParam 2) := by
    unfold encPlainArg encHandlerCall; fun_prop
  have hjc0 : ComputableInPolyTime (fun x : PlainArg => undelimit (undelimit x.2.2))
      encPlainArg encBits := by unfold encPlainArg encHandlerCall; fun_prop
  have s1 := isOraclePPTOn_jcStep m hp
    (ComputableInPolyTime.const (.inr (.inr (.inr .pollSign)))) hjc0
  exact (s1.bind_with (second := fun x a =>
      ((fun y => (y.1, ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound
          (((jucSigSim m x.1.secParam x.1.corrupted).handle
            (plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.2.1.2))).run
            (((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).decode a.2))) >>=
      fun b => (fun c => plainFwdOut m S x a.1 b.1 c) <$>
        ((fun y => (y.1, ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound
            (((jucSigSim m x.1.secParam x.1.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run
              (((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).decode b.2))))
    (isOraclePPTOn_plain_fwd_mid m S)).congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_bind, map_pure, bind_map_left,
      ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).decode_enc]
    refine bind_congr fun a => bind_congr fun b => ?_
    refine (Functor.map_map _ _ _).trans
      ((map_eq_bind_pure_comp _ _ _).trans (bind_congr fun c => ?_))
    dsimp only [plainFwdOut, plainSimCodec, Function.comp_def]
    cases extractSign a.1 <;> rfl

private theorem computable_plainArg_p :
    ComputableInPolyTime (fun x : PlainArg => x.1) encPlainArg (encPPTParam 2) := by
  unfold encPlainArg encHandlerCall; fun_prop

private theorem computable_plainArg_sec :
    ComputableInPolyTime (fun x : PlainArg => x.1.secParam) encPlainArg encUnary := by
  unfold encPlainArg encHandlerCall; fun_prop

private theorem computable_plainArg_jc0 :
    ComputableInPolyTime (fun x : PlainArg => undelimit (undelimit x.2.2)) encPlainArg encBits := by
  unfold encPlainArg encHandlerCall; fun_prop

private theorem computable_plainArg_keys :
    ComputableInPolyTime
      (fun x : PlainArg =>
        (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2)))
      encPlainArg (encProd encBits encBits) :=
  (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
    (by unfold encPlainArg encHandlerCall; fun_prop)

private theorem computable_plainArg_cs0 :
    ComputableInPolyTime (fun x : PlainArg => (undelimit (dropDelimited x.2.2)).length)
      encPlainArg encUnary := by
  unfold encPlainArg encHandlerCall; fun_prop

private theorem computable_liftBack (m : ℕ) [NeZero m] {β : Type} {e : β ↪ List Bool}
    {f : β → SigBackQ} (hf : ComputableInPolyTime f e sigBackPort.query) :
    ComputableInPolyTime (fun a => (.inr (.inr (.inr (f a))) : JucRoutedQ m))
      e (jucRealNetPort m).query :=
  (ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp hf))

private theorem isOraclePPTOn_plain_tickKeyGen (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickKeyGen)))) x.2.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hpk := computable_clampWord S computable_plainArg_sec
    ((ComputableInPolyTime.fst _ _).comp computable_plainArg_keys)
  have hq := computable_liftBack m (computable_sigBackQEquiv_symm.comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp hpk)))
  have hpack := computable_packPlain m S
    (computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg R))
    (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (computable_plainArg_keys.encoding_comp.comp (ComputableInPolyTime.fst encPlainArg R))
    (computable_plainArg_cs0.comp (ComputableInPolyTime.fst encPlainArg R))
  exact ((isOraclePPTOn_jcStep m computable_plainArg_p hq computable_plainArg_jc0).map_with
      (f := fun (x : PlainArg) (a : JucRoutedR × List Bool) =>
        ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          encProd encBits encBits
            (encProd encBits encBits (a.2, encProd encBits encBits
              ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2)))),
              encProd encUnary encUnary
                ((undelimit (dropDelimited x.2.2)).length,
                 sigPot m S x.1.secParam x.1.corrupted
                  ((undelimit (dropDelimited x.2.2)).length))))) hpack).congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [wordHandle, WordInterface.net, jucSigPlainDummySim, plainSimCodec, encProd_apply,
      ProbOracleComp.lowerWith, Function.comp_def]
    rfl

private noncomputable def plainTickSignPoll (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (b : (PlainArg × JucRoutedR × List Bool) × List Bool) (d : JucRoutedR × List Bool) :
    WordOracleComp Unit (List Bool × List Bool) :=
  (fun c : JucRoutedR × List Bool =>
    let cs' := if (extractSign c.1).isNone then 0 else (undelimit (dropDelimited b.1.1.2.2)).length
    ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
      encProd encBits encBits
        (encProd encBits encBits (c.2, encProd encBits encBits
          ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit b.1.1.2.2)))),
          encProd encUnary encUnary
            (cs', sigPot m S b.1.1.1.secParam b.1.1.1.corrupted cs')))) <$>
  ((fun y => (y.1, ((jucSigSimCertificate m).codec b.1.1.1.secParam b.1.1.1.corrupted).enc y.2)) <$>
    ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) b.1.1.1.replyBound
      (((jucSigSim m b.1.1.1.secParam b.1.1.1.corrupted).handle
        (.inr (.inr (.inr .pollSign)))).run
        (((jucSigSimCertificate m).codec b.1.1.1.secParam b.1.1.1.corrupted).decode d.2)))

private noncomputable def plainTickSignDel (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (a : PlainArg × JucRoutedR × List Bool) (sig : List Bool) :
    WordOracleComp Unit (List Bool × List Bool) :=
  ((fun y => (y.1, ((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).enc y.2)) <$>
    ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.replyBound
      (((jucSigSim m a.1.1.secParam a.1.1.corrupted).handle
        (.inr (.inr (.inr (.deliverSign sig))))).run
        (((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).decode a.2.2))) >>=
  plainTickSignPoll m S (a, sig)

private theorem computable_plainTickSign_p2 (m : ℕ) [NeZero m] :
    let R := encProd (jucRealNetPort m).reply encBits
    let E2 := encProd (encProd encPlainArg R) encBits
    ComputableInPolyTime
      (fun z : (PlainArg × JucRoutedR × List Bool) × List Bool => z.1.1.1) E2 (encPPTParam 2) :=
  (computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg _)).comp
    (ComputableInPolyTime.fst _ _)

private theorem isOraclePPTOn_plain_tickSign_poll (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    let E2 := encProd (encProd encPlainArg R) encBits
    IsOraclePPTOn (encProd E2 R) (encProd encBits encBits)
      (fun x => plainTickSignPoll m S x.1 x.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  let E2 := encProd (encProd encPlainArg R) encBits
  let E3 := encProd (encProd E2 R) R
  have hp2 := computable_plainTickSign_p2 m
  have hpoll1Step := isOraclePPTOn_jcStep m (hp2.comp (ComputableInPolyTime.fst E2 R))
    (ComputableInPolyTime.const (.inr (.inr (.inr .pollSign))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd E2 R))
  have hf3 : ComputableInPolyTime
      (fun w : (((PlainArg × JucRoutedR × List Bool) × List Bool) × (JucRoutedR × List Bool)) ×
          (JucRoutedR × List Bool) => w.1.1.1.1) E3 encPlainArg :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hnone1 : ComputableInPolyTime
      (fun w : (((PlainArg × JucRoutedR × List Bool) × List Bool) × (JucRoutedR × List Bool)) ×
          (JucRoutedR × List Bool) => !(extractSign w.2.1).isSome) E3 encBool :=
    ComputableInPolyTime.bool_not.comp
      ((computable_extractSign m).comp
        ((ComputableInPolyTime.fst (jucRealNetPort m).reply encBits).comp
          (ComputableInPolyTime.snd (encProd E2 R) R))).optionIsSome
  have hcs1 : ComputableInPolyTime
      (fun w : (((PlainArg × JucRoutedR × List Bool) × List Bool) × (JucRoutedR × List Bool)) ×
          (JucRoutedR × List Bool) =>
        if (extractSign w.2.1).isNone then 0 else (undelimit (dropDelimited w.1.1.1.1.2.2)).length)
      E3 encUnary :=
    (ComputableInPolyTime.ite hnone1 (.const 0)
      (computable_plainArg_cs0.comp hf3)).of_enc_eq fun w => by
      cases extractSign w.2.1 <;> rfl
  have hdelPack := computable_packPlain m S (computable_plainArg_p.comp hf3)
    (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (computable_plainArg_keys.encoding_comp.comp hf3) hcs1
  exact hpoll1Step.map_with hdelPack

private theorem isOraclePPTOn_plain_tickSign_del (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    let E2 := encProd (encProd encPlainArg R) encBits
    IsOraclePPTOn E2 (encProd encBits encBits) (fun x => plainTickSignDel m S x.1 x.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  let E2 := encProd (encProd encPlainArg R) encBits
  have hp2 := computable_plainTickSign_p2 m
  have hdelQ := computable_liftBack m (computable_sigBackQEquiv_symm.comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp
        (ComputableInPolyTime.snd (encProd encPlainArg R) encBits))))))
  have hdelStep := isOraclePPTOn_jcStep m hp2 hdelQ
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst (encProd encPlainArg R) encBits)))
  exact hdelStep.bind_with (second := plainTickSignPoll m S)
    (isOraclePPTOn_plain_tickSign_poll m S)

private noncomputable def plainTickSignBranch (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (x : PlainArg) (a : JucRoutedR × List Bool) : WordOracleComp Unit (List Bool × List Bool) :=
  if ((extractSign a.1).isSome &&
      decide (((extractSign a.1).getD []).length + 1 ≤ (undelimit (dropDelimited x.2.2)).length)) then
    ProbOracleComp.sample (S.sign (clampWord (keyBound S x.1.secParam)
      ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2))).2)
      ((extractSign a.1).getD [])) >>= plainTickSignDel m S (x, a)
  else
    pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
      encProd encBits encBits
        (encProd encBits encBits (a.2, encProd encBits encBits
          ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2)))),
          encProd encUnary encUnary ((undelimit (dropDelimited x.2.2)).length,
            sigPot m S x.1.secParam x.1.corrupted (undelimit (dropDelimited x.2.2)).length)))

private theorem isOraclePPTOn_plain_tickSign_branch (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    IsOraclePPTOn (encProd encPlainArg R) (encProd encBits encBits)
      (fun p => plainTickSignBranch m S p.1 p.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hp1 := computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg R)
  have hsec1 := computable_plainArg_sec.comp (ComputableInPolyTime.fst encPlainArg R)
  have hmsg : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool => (extractSign a.2.1).getD [])
      (encProd encPlainArg R) encBits :=
    (ComputableInPolyTime.optionGetD encBits).comp
      (((computable_extractSign m).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _))).prod (ComputableInPolyTime.const []))
  have hmlen : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool => ((extractSign a.2.1).getD []).length + 1)
      (encProd encPlainArg R) encUnary := by
    have := ComputableInPolyTime.length_bits.comp hmsg; fun_prop
  have hcond : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool =>
        (extractSign a.2.1).isSome &&
          decide (((extractSign a.2.1).getD []).length + 1 ≤
            (undelimit (dropDelimited a.1.2.2)).length))
      (encProd encPlainArg R) encBool :=
    ((computable_extractSign m).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.snd _ _))).optionIsSome.bool_and'
      (hmlen.unary_le' (computable_plainArg_cs0.comp (ComputableInPolyTime.fst _ _)))
  have hsk := computable_clampWord S hsec1
    ((ComputableInPolyTime.snd _ _).comp
      (computable_plainArg_keys.comp (ComputableInPolyTime.fst _ _)))
  have hsign := (S.isPPTOn_sign_comp hsk hmsg).isOraclePPTOn (Operation := Unit)
  have hno := (computable_packPlain m S hp1 (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (computable_plainArg_keys.encoding_comp.comp (ComputableInPolyTime.fst _ _))
    (computable_plainArg_cs0.comp (ComputableInPolyTime.fst _ _))).isOraclePPTOn
      (Operation := Unit)
  exact IsOraclePPTOn.cond hcond
    (hsign.bind_with (second := plainTickSignDel m S) (isOraclePPTOn_plain_tickSign_del m S)) hno

private theorem isOraclePPTOn_plain_tickSign (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickSign)))) x.2.2) := by
  exact ((isOraclePPTOn_jcStep m computable_plainArg_p
      (ComputableInPolyTime.const (.inr (.inr (.inr .pollSign))))
      computable_plainArg_jc0).bind_with (second := plainTickSignBranch m S)
      (isOraclePPTOn_plain_tickSign_branch m S)).congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [wordHandle, WordInterface.net, jucSigPlainDummySim, plainSimCodec,
      plainTickSignBranch, StateT.run, ProbOracleComp.lowerWith]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    dsimp only [plainTickSignDel, plainTickSignPoll]
    cases extractSign a.1 with
    | none =>
      exact (map_pure _ _).symm.trans
        (congrArg _ (ProbOracleComp.simulate_pure
          ((WordInterface.net (jucIdealNetPort m)).lowerQuery x.1.replyBound) _).symm)
    | some msg =>
      by_cases hle : msg.length + 1 ≤ (undelimit (dropDelimited x.2.2)).length
      · simp only [hle, ↓reduceIte, Bool.and_self, Option.isSome_some, Option.getD_some,
          decide_true]
        refine (bind_congr fun sig => ?_).trans
          ((map_bind _ _ _).symm.trans
            (congrArg _
              ((congrArg (fun q => q >>= _) (ProbOracleComp.simulate_sample _ _).symm).trans
                (ProbOracleComp.simulate_bind _ _ _).symm)))
        dsimp only [plainTickSignDel, plainTickSignPoll]
        have hdec1 := jucSimCodec_decode_enc m x.1.secParam x.1.corrupted a.2
        refine (congrArg (fun st : SigState =>
          ((fun y : JucRoutedR × SigState => (y.1,
              ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
            ProbOracleComp.simulate
              ((WordInterface.net (jucIdealNetPort m)).lowerQuery x.1.replyBound)
              (((jucSigSim m x.1.secParam x.1.corrupted).handle
                (.inr (.inr (.inr (.deliverSign sig))))).run st)) >>= _) hdec1).trans ?_
        refine simulate_bind_map_congr _ _ _ _ _ _ fun b => ?_
        have hdec2 := jucSimCodec_decode_enc m x.1.secParam x.1.corrupted b.2
        refine (congrArg (fun st : SigState =>
          _ <$> ((fun y : JucRoutedR × SigState => (y.1,
              ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
            ProbOracleComp.simulate
              ((WordInterface.net (jucIdealNetPort m)).lowerQuery x.1.replyBound)
              (((jucSigSim m x.1.secParam x.1.corrupted).handle
                (.inr (.inr (.inr .pollSign)))).run st))) hdec2).trans ?_
        exact map_map_eq_simulate_bind_pure _ _ _ _ _ _ fun _ => rfl
      · simp only [hle, ↓reduceIte, Bool.and_false, Option.isSome_some, Option.getD_some,
          decide_false]
        exact (map_pure _ _).symm.trans
          (congrArg _ (ProbOracleComp.simulate_pure
            ((WordInterface.net (jucIdealNetPort m)).lowerQuery x.1.replyBound) _).symm)

private theorem computable_plainArg_verify (m : ℕ) [NeZero m] :
    let R := encProd (jucRealNetPort m).reply encBits
    ComputableInPolyTime (fun a : PlainArg × JucRoutedR × List Bool => extractVerify a.2.1)
      (encProd encPlainArg R) (encOption encSigVerifyTriple) :=
  (computable_extractVerify m).comp
    ((ComputableInPolyTime.fst (jucRealNetPort m).reply encBits).comp
      (ComputableInPolyTime.snd encPlainArg _))

private theorem isOraclePPTOn_plain_tickVerify_del (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    IsOraclePPTOn (encProd encPlainArg R) (encProd encBits encBits) (fun a =>
      let trip := (extractVerify a.2.1).getD ([], [], [])
      (fun b : JucRoutedR × List Bool =>
        ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          encProd encBits encBits
            (encProd encBits encBits (b.2, encProd encBits encBits
              ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit a.1.2.2)))),
              encProd encUnary encUnary ((undelimit (dropDelimited a.1.2.2)).length,
                sigPot m S a.1.1.secParam a.1.1.corrupted
                  (undelimit (dropDelimited a.1.2.2)).length)))) <$>
      ((fun y => (y.1,
        ((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.replyBound
          (((jucSigSim m a.1.1.secParam a.1.1.corrupted).handle
            (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run
            (((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).decode a.2.2)))) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hp1 := computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg R)
  have hv := computable_plainArg_verify m
  have htrip : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool => (extractVerify a.2.1).getD ([], [], []))
      (encProd encPlainArg R) encSigVerifyTriple :=
    (ComputableInPolyTime.optionGetD _).comp (hv.prod (ComputableInPolyTime.const ([], [], [])))
  have hrest := (ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp htrip
  have hok := S.computableInPolyTime_verify_comp
    ((ComputableInPolyTime.fst _ _).comp htrip)
    ((ComputableInPolyTime.fst _ _).comp hrest)
    ((ComputableInPolyTime.snd _ _).comp hrest)
  have hdelQ := computable_liftBack m (computable_sigBackQEquiv_symm.comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp hok))))))
  have hdelPackV := computable_packPlain m S
    (hp1.comp (ComputableInPolyTime.fst (encProd encPlainArg R) R))
    (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
    ((ComputableInPolyTime.snd (jucRealNetPort m).reply encBits).comp
      (ComputableInPolyTime.snd (encProd encPlainArg R) R))
    (computable_plainArg_keys.encoding_comp.comp ((ComputableInPolyTime.fst encPlainArg R).comp
      (ComputableInPolyTime.fst (encProd encPlainArg R) R)))
    (computable_plainArg_cs0.comp ((ComputableInPolyTime.fst encPlainArg R).comp
      (ComputableInPolyTime.fst (encProd encPlainArg R) R)))
  exact (isOraclePPTOn_jcStep m hp1 hdelQ
    ((ComputableInPolyTime.snd (jucRealNetPort m).reply encBits).comp
      (ComputableInPolyTime.snd encPlainArg R))).map_with (hdelPackV.of_enc_eq fun _ => rfl)

private theorem isOraclePPTOn_plain_tickVerify (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickVerify)))) x.2.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hp1 := computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg R)
  have hv := computable_plainArg_verify m
  have hno := (computable_packPlain m S hp1 (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (computable_plainArg_keys.encoding_comp.comp (ComputableInPolyTime.fst _ _))
    (computable_plainArg_cs0.comp (ComputableInPolyTime.fst _ _))).isOraclePPTOn
      (Operation := Unit)
  let fbrV (x : PlainArg) (a : JucRoutedR × List Bool) :
      WordOracleComp Unit (List Bool × List Bool) :=
    if (extractVerify a.1).isSome then
      let trip := (extractVerify a.1).getD ([], [], [])
      (fun b : JucRoutedR × List Bool =>
        ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          encProd encBits encBits
            (encProd encBits encBits (b.2, encProd encBits encBits
              ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2)))),
              encProd encUnary encUnary ((undelimit (dropDelimited x.2.2)).length,
                sigPot m S x.1.secParam x.1.corrupted (undelimit (dropDelimited x.2.2)).length)))) <$>
      ((fun y => (y.1, ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound
          (((jucSigSim m x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run
            (((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).decode a.2)))
    else
      pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
        encProd encBits encBits
          (encProd encBits encBits (a.2, encProd encBits encBits
            ((Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2)))),
            encProd encUnary encUnary ((undelimit (dropDelimited x.2.2)).length,
              sigPot m S x.1.secParam x.1.corrupted (undelimit (dropDelimited x.2.2)).length)))
  have hbrV : IsOraclePPTOn (encProd encPlainArg R) (encProd encBits encBits)
      (fun p => fbrV p.1 p.2) :=
    IsOraclePPTOn.cond hv.optionIsSome (isOraclePPTOn_plain_tickVerify_del m S) hno
  exact ((isOraclePPTOn_jcStep m computable_plainArg_p
      (ComputableInPolyTime.const (.inr (.inr (.inr .pollVerify))))
      computable_plainArg_jc0).bind_with (second := fbrV) hbrV).congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [wordHandle, WordInterface.net, jucSigPlainDummySim, plainSimCodec, fbrV,
      StateT.run, ProbOracleComp.lowerWith]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    cases extractVerify a.1 with
    | none =>
      exact (map_pure _ _).symm.trans
        (congrArg _ (ProbOracleComp.simulate_pure
          ((WordInterface.net (jucIdealNetPort m)).lowerQuery x.1.replyBound) _).symm)
    | some trip =>
      simp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
      have hdec := jucSimCodec_decode_enc m x.1.secParam x.1.corrupted a.2
      refine (congrArg (fun st : SigState =>
        _ <$> ((fun y : JucRoutedR × SigState => (y.1,
            ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
          ProbOracleComp.simulate
            ((WordInterface.net (jucIdealNetPort m)).lowerQuery x.1.replyBound)
            (((jucSigSim m x.1.secParam x.1.corrupted).handle
              (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run st)))
        hdec).trans ?_
      exact map_map_eq_simulate_bind_pure _ _ _ _ _ _ fun _ => rfl

private theorem isOraclePPTOn_plain_ticks (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (tk : SigNetQ) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr tk)))) x.2.2) := by
  cases tk with
  | tickKeyGen => exact isOraclePPTOn_plain_tickKeyGen m S
  | tickSign => exact isOraclePPTOn_plain_tickSign m S
  | tickVerify => exact isOraclePPTOn_plain_tickVerify m S

private theorem length_sigBack_signPending_le (w msg : List Bool)
    (h : sigBackPort.replyDecoder.decode w = .signPending (some msg)) :
    msg.length ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · cases h
  · cases a <;> cases h
  · cases a <;> cases b <;> cases h
  · cases a <;> cases b <;> cases c
    case true.false.true =>
      dsimp [sigBackPort, Decoder.sum, Decoder.option, Decoder.bits,
        Decoder.mapEquiv, sigBackREquiv] at h
      cases h; simp only [List.tail_cons, List.length_cons]; omega
    case true.false.false =>
      dsimp [sigBackPort, Decoder.sum, Decoder.option, Decoder.bits,
        Decoder.mapEquiv, sigBackREquiv] at h
      cases h; simp only [List.tail_cons, List.length_cons]; omega
    all_goals cases h

private theorem jucSigSim_fwd_submit_pendingSign_le (m : ℕ) [NeZero m] (p : PPTParam 2)
    (i : Fin 2) (j : Fin m) (e : SigState) (he : e.pendingSign = none)
    (y : JucRoutedR × SigState) (msg : List Bool)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle
        (plainFwdQ (.inr (.inl (.submit i j))))).run e)))
    (hm : y.2.pendingSign = some msg) :
    msg.length ≤ p.replyBound + m := by
  dsimp only [plainFwdQ, jucSigSim, StateT.run] at hy
  split_ifs at hy
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; simp [he] at hm
  · simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery] at hy
    obtain ⟨r, hr, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    dsimp only [WordInterface.net] at hm
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rcases hr' : (jucIdealNetPort m).replyDecoder.decode (List.take p.replyBound w) with
        _ | (_ | (_ | msg0) | (_ | ⟨_, _, _⟩) | _) <;>
        simp only [hr', jucReported, tagInput, Option.map_none, Option.map_some, Option.elim_none,
          Option.elim_some, sigRoutedCall, fsigOnInput, SigSlots.onInput, ↓reduceIte,
          SigSlots.onSigner, he] at hm
      all_goals try cases hm
      · by_cases hc : (0 : Fin 2) ∈ p.corrupted
        · simp [hc, he] at hm
        · simp only [hc, ↓reduceIte] at hm
          by_cases hvk : e.vk.isSome
          · simp only [hvk, Bool.true_and, Option.isNone_none, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            have hl : msg0.length ≤ (List.take p.replyBound w).length := by
              rcases htw : List.take p.replyBound w with _ | ⟨_ | _, u⟩
              · rw [htw] at hr'; cases hr'
              · rw [htw] at hr'; cases hr'
              · rw [htw] at hr'
                have hu : sigBackPort.replyDecoder.decode u = .signPending (some msg0) := by
                  simpa [jucIdealNetPort, WordPort.sum, Decoder.sum, jucBackPort] using hr'
                have := length_sigBack_signPending_le u msg0 hu
                simp only [List.length_cons]; omega
            have ht := List.length_take_le p.replyBound w
            have hj := j.isLt
            simp [tagSession]; omega
          · simp only [hvk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, he, reduceCtorEq] at hm
      · by_cases hc : (0 : Fin 2) ∈ p.corrupted <;> simp [hc, he] at hm
    · have honV : ∀ (x : SigInput), (sigRoutedCall p.corrupted 1 x e).2.pendingSign = none := by
        intro x; by_cases hc : (1 : Fin 2) ∈ p.corrupted
        · simp [sigRoutedCall, hc, he]
        · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
            simp [sigRoutedCall, hc, fsigOnInput, SigSlots.onInput, SigSlots.onVerifier, he]
          split_ifs <;> simp [he]
      cases hr' : jucReported ((jucIdealNetPort m).replyDecoder.decode (List.take p.replyBound w))
      · simp [hr', he] at hm
      · simp [hr', honV] at hm

private theorem jucSigSim_fwd_pendingSign_le (m : ℕ) [NeZero m] (p : PPTParam 2)
    (q : JucPlainRoutedQ m) (e : SigState) (he : e.pendingSign = none)
    (y : JucRoutedR × SigState) (msg : List Bool)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle (plainFwdQ q)).run e)))
    (hm : y.2.pendingSign = some msg) :
    msg.length ≤ ((jucSigPlainNetPort m).query q).length + p.replyBound + m := by
  rcases q with pr | (j | ⟨i, j⟩) | (⟨i, x⟩ | tk)
  · dsimp only [plainFwdQ, jucSigSim, StateT.run] at hy
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure] at hy
    obtain ⟨_, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; simp [he] at hm
  · dsimp only [plainFwdQ, jucSigSim, StateT.run] at hy
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hy
    obtain ⟨r, -, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    split_ifs at hy'
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] at hy'
      obtain ⟨_, -, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy''
      by_cases hc : (0 : Fin 2) ∈ p.corrupted <;>
        simp [sigRoutedCall, hc, fsigOnInput, SigSlots.onInput, SigSlots.onSigner, he] at hm
      split_ifs at hm; simp [he] at hm
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; simp [he] at hm
  · have := jucSigSim_fwd_submit_pendingSign_le m p i j e he y msg hy hm; omega
  · obtain ⟨rfl, _⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted
      (.inl (i, x)) e y hy
    by_cases hc : i ∈ p.corrupted
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rcases x with _ | _ | msg0 | _ | ⟨_, _, _⟩ | _ <;>
          simp only [sigRoutedNet_inl, hc, ↓reduceIte, fsigOnInput, SigSlots.onInput,
            SigSlots.onSigner, he, reduceCtorEq] at hm
        · split_ifs at hm; simp [he] at hm
        · split_ifs at hm
          · simp only [Option.some.injEq] at hm; subst hm
            have h1 : msg0.length ≤ (sigIOPort.query (.sign msg0)).length := by
              change msg0.length ≤ msg0.length + 3; omega
            have h2 : (sigIOPort.query (.sign msg0)).length ≤
                ((jucSigPlainNetPort m).query (.inr (.inr (.inl (0, .sign msg0))))).length := by
              change _ ≤ (true :: true :: false :: encProd (encFinEnum (Fin 2)) sigIOPort.query
                (0, .sign msg0)).length
              simp only [List.length_cons, length_encProd]; omega
            omega
          · simp [he] at hm
      · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
          simp [sigRoutedNet_inl, hc, fsigOnInput, SigSlots.onInput, SigSlots.onVerifier, he] at hm
        split_ifs at hm; simp [he] at hm
    · simp [sigRoutedNet_inl, hc, he] at hm
  · obtain ⟨rfl, _⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted
      (.inr .pollSign) e y hy
    simp [sigRoutedNet_inr, fsigOnBackdoor, he] at hm

private theorem length_plainFwdR_le (m : ℕ) [NeZero m] (r : JucRoutedR) :
    ((jucSigPlainNetPort m).reply (plainFwdR r)).length ≤
      ((jucRealNetPort m).reply r).length + 3 := by
  rcases r with o | u | (o | b)
  · change (false :: (jucPartyPort m).reply o).length ≤
      (false :: (jucPartyPort m).reply o).length + 3; omega
  · change (true :: false :: (jucTickPort m).reply u).length ≤
      (true :: false :: (jucTickPort m).reply u).length + 3; omega
  · change (true :: true :: false :: sigPartyPort.reply o).length ≤
      (true :: true :: false :: sigPartyPort.reply o).length + 3; omega
  · change (true :: true :: false :: encOption sigIOPort.reply none).length ≤
      (true :: true :: true :: sigBackPort.reply b).length + 3
    simp only [encOption_none, List.length_cons, List.length_nil]; omega

private theorem plainDummySim_step_fwd_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (e : SigState) (keys : List Bool × List Bool)
    (cs : ℕ) (hq : ((jucRealNetPort m).query (plainFwdQ q)).length =
      ((jucSigPlainNetPort m).query q).length)
    (y : JucPlainRoutedR × ((SigState × (List Bool × List Bool)) × ℕ))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (do
        let (r0, e0) ← ((jucSigSim m p.secParam p.corrupted).handle
          (.inr (.inr (.inr .pollSign)))).run e
        let (r, e1) ← ((jucSigSim m p.secParam p.corrupted).handle (plainFwdQ q)).run e0
        let (r1, e2) ← ((jucSigSim m p.secParam p.corrupted).handle
          (.inr (.inr (.inr .pollSign)))).run e1
        let cs' := if (extractSign r0).isNone then optSignLen (extractSign r1) else cs
        return (plainFwdR r, ((e2, keys), cs'))))) :
    let L := ((jucSigPlainNetPort m).query q).length + p.replyBound + m
    let add := 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) +
      4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + signBound S p.secParam L + 32) +
      2 * L + 16
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add := by
  intro L add
  simp only [jucSigSim_handle_pollSign, ProbOracleComp.lowerWith] at hy
  have hy1 := mem_support_simulate_pure_bind hy
  obtain ⟨z, hz, hy2⟩ := mem_support_simulate_bind hy1
  have hy3 := mem_support_simulate_pure_bind hy2
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy3
  have ⟨hr, hs⟩ := jucK_step m p (plainFwdQ q) e z hz
  rw [hq] at hr hs
  have hkm0 : 4 * (jucK m p * (((jucSigPlainNetPort m).query q).length + 1)) ≤
      4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) := by
    have := Nat.mul_le_mul_left (4 * jucK m p)
      (show ((jucSigPlainNetPort m).query q).length + 1 ≤
        ((jucSigPlainNetPort m).query q).length + 4 by omega)
    linarith
  have hr' := length_plainFwdR_le m z.1
  have hs4 : 4 * (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc z.2).length ≤
      4 * (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e).length +
        4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) := by
    have h4 := Nat.mul_le_mul_left 4 hs
    rw [Nat.mul_add] at h4; exact h4.trans (Nat.add_le_add_left hkm0 _)
  have hlen0 := length_plainSimCodec m S p.secParam p.corrupted ((e, keys), cs)
  dsimp only at hlen0; rw [hlen0]
  constructor
  · dsimp only [add]; omega
  · rw [length_plainSimCodec]; dsimp only
    let e' : SigState := z.2
    change 4 * (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e').length +
      2 * (encProd encBits encBits keys).length +
      2 * (if (extractSign (.inr (.inr (.inr (.signPending e.pendingSign))))).isNone then
        optSignLen (extractSign (.inr (.inr (.inr (.signPending e'.pendingSign))))) else cs) +
      sigPot m S p.secParam p.corrupted
        (if (extractSign (.inr (.inr (.inr (.signPending e.pendingSign))))).isNone then
          optSignLen (extractSign (.inr (.inr (.inr (.signPending e'.pendingSign))))) else cs) +
      4 ≤ _
    have hze : (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e').length =
        (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc z.2).length := rfl
    dsimp only [add]
    cases he : e.pendingSign with
    | some _ =>
      simp only [extractSign, signRequest, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      omega
    | none =>
      have hzp_eq : e'.pendingSign = z.2.pendingSign := rfl
      cases hzp : z.2.pendingSign with
      | none =>
        simp only [extractSign, signRequest, Option.isNone_none, ↓reduceIte, optSignLen, sigPot]
        omega
      | some msg =>
        have hml : msg.length ≤ L := jucSigSim_fwd_pendingSign_le m p q e he z msg hz hzp
        have hsm := signBound_mono S p.secParam hml
        have hkm : 4 * jucK0 m p.secParam p.corrupted * (signBound S p.secParam msg.length + 16) ≤
            4 * jucK0 m p.secParam p.corrupted *
              (keyBound S p.secParam + signBound S p.secParam L + 32) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [extractSign, signRequest, Option.isNone_none, ↓reduceIte, optSignLen, sigPot,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        omega

private theorem plainDummySim_step_tickKeyGen_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (e : SigState) (keys : List Bool × List Bool) (cs : ℕ)
    (y : JucPlainRoutedR × ((SigState × (List Bool × List Bool)) × ℕ))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
        (.inr (.inr (.inr .tickKeyGen)))).run ((e, keys), cs)))) :
    let q : JucPlainRoutedQ m := .inr (.inr (.inr .tickKeyGen))
    let L := ((jucSigPlainNetPort m).query q).length + p.replyBound + m
    let add := 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) +
      4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + signBound S p.secParam L + 32) +
      2 * L + 16
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add := by
  intro q L add
  have hlen0 := length_plainSimCodec m S p.secParam p.corrupted ((e, keys), cs)
  have hrep_unit : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length = 3 := rfl
  dsimp only [jucSigPlainDummySim, StateT.run] at hy
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure] at hy
  obtain ⟨z, hz, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
  have ⟨_, hz0⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted _ e z hz
  have ⟨_, hs⟩ := jucK_step m ⟨p.secParam, 0, p.corrupted⟩ _ e z hz0
  have hql : ((jucRealNetPort m).query (.inr (.inr (.inr
      (.deliverKeyGen (clampWord (keyBound S p.secParam) keys.1)))))).length + 1 ≤
      keyBound S p.secParam + 16 := by
    have hcw : (clampWord (keyBound S p.secParam) keys.1).length ≤ keyBound S p.secParam := by
      unfold clampWord; split_ifs <;> simp [*]
    change (clampWord (keyBound S p.secParam) keys.1).length + 5 + 1 ≤ _; omega
  have hkm := Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted) hql
  have hlen1 := length_plainSimCodec m S p.secParam p.corrupted ((z.2, keys), cs)
  have hkm' : 4 * (jucK m ⟨p.secParam, 0, p.corrupted⟩ *
      (((jucRealNetPort m).query (.inr (.inr (.inr
        (.deliverKeyGen (clampWord (keyBound S p.secParam) keys.1)))))).length + 1)) ≤
      4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + 16) := by
    dsimp only [jucK0] at hkm ⊢; linarith
  have hkm'' : 4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + 16) ≤
      4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam + signBound S p.secParam L + 32) :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [add] at *; rw [hrep_unit]; omega

private theorem plainDummySim_step_tickSign_accept_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (e : SigState) (keys : List Bool × List Bool) (cs : ℕ)
    (msg sig : List Bool) (hle : msg.length + 1 ≤ cs)
    (hsig : sig ∈ (S.sign (clampWord (keyBound S p.secParam) keys.2) msg).eval.support)
    (z : JucRoutedR × SigState)
    (hz0 : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      0 (((jucSigSim m p.secParam p.corrupted).handle (.inr (.inr (.inr (.deliverSign sig))))).run
        e))) :
    ((plainSimCodec m S p.secParam p.corrupted).enc ((z.2, keys), 0)).length ≤
      ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length := by
  have hcw : (clampWord (keyBound S p.secParam) keys.2).length ≤ keyBound S p.secParam := by
    unfold clampWord; split_ifs <;> simp [*]
  have hsl := (sign_le_signBound S hcw hsig).trans
    (signBound_mono S p.secParam (show msg.length ≤ cs - 1 by omega))
  have ⟨_, hs⟩ := jucK_step m ⟨p.secParam, 0, p.corrupted⟩ _ e z hz0
  have hql : ((jucRealNetPort m).query (.inr (.inr (.inr (.deliverSign sig))))).length + 1 ≤
      signBound S p.secParam (cs - 1) + 16 := by
    change sig.length + 7 + 1 ≤ _; omega
  have hkm := Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted) hql
  have hpot0 : sigPot m S p.secParam p.corrupted cs =
      4 * jucK0 m p.secParam p.corrupted * (signBound S p.secParam (cs - 1) + 16) := by
    unfold sigPot; split_ifs <;> omega
  have hpot1 : sigPot m S p.secParam p.corrupted 0 = 0 := rfl
  have hlen0 := length_plainSimCodec m S p.secParam p.corrupted ((e, keys), cs)
  have hlen1 := length_plainSimCodec m S p.secParam p.corrupted ((z.2, keys), 0)
  dsimp only at hlen0 hlen1 ⊢; dsimp only [jucK0] at hkm hpot0 ⊢
  have : 4 * (jucK m ⟨p.secParam, 0, p.corrupted⟩ *
      (((jucRealNetPort m).query (.inr (.inr (.inr (.deliverSign sig))))).length + 1)) ≤
      sigPot m S p.secParam p.corrupted cs := by linarith
  linarith

private theorem plainDummySim_step_tickSign_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (e : SigState) (keys : List Bool × List Bool) (cs : ℕ)
    (y : JucPlainRoutedR × ((SigState × (List Bool × List Bool)) × ℕ))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
        (.inr (.inr (.inr .tickSign)))).run ((e, keys), cs)))) :
    let q : JucPlainRoutedQ m := .inr (.inr (.inr .tickSign))
    let L := ((jucSigPlainNetPort m).query q).length + p.replyBound + m
    let add := 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) +
      4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + signBound S p.secParam L + 32) +
      2 * L + 16
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add := by
  intro q L add
  have hrep_unit : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length = 3 := rfl
  dsimp only [jucSigPlainDummySim, StateT.run] at hy
  simp only [jucSigSim_handle_pollSign', ProbOracleComp.lowerWith] at hy
  replace hy := mem_support_simulate_pure_bind hy
  dsimp only [extractSign, signRequest] at hy
  cases he : e.pendingSign with
  | none =>
    simp only [he] at hy; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    dsimp only; rw [hrep_unit]; omega
  | some msg =>
    simp only [he] at hy; split_ifs at hy with hle
    · obtain ⟨sig, hsig, hy'⟩ := mem_support_simulate_sample_bind hy
      obtain ⟨z, hz, hy''⟩ := mem_support_simulate_bind hy'
      have hy3 := mem_support_simulate_pure_bind hy''
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy3
      have ⟨hz_eq, hz0⟩ :=
        jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted _ e z hz
      let e' : SigState := z.2
      have hpoll1 : (sigRoutedNet p.corrupted (Sum.inr SigBackQ.pollSign) e').1 =
          Sum.inr (SigBackR.signPending e'.pendingSign) := by
        simp [sigRoutedNet_inr, fsigOnBackdoor]
      have hpoll2 : (sigRoutedNet p.corrupted (Sum.inr SigBackQ.pollSign) e').2 = e' := by
        simp [sigRoutedNet_inr, fsigOnBackdoor]
      dsimp only; rw [hrep_unit]
      change 3 ≤ _ ∧ ((plainSimCodec m S p.secParam p.corrupted).enc
        (((sigRoutedNet p.corrupted (.inr .pollSign) e').2, keys),
          if (extractSign (.inr (.inr (sigRoutedNet p.corrupted (.inr .pollSign) e').1))).isNone
          then 0 else cs)).length ≤ _
      rw [hpoll1, hpoll2]; dsimp only [extractSign, signRequest]
      have he' : e' = (sigRoutedNet p.corrupted (.inr (.deliverSign sig)) e).2 :=
        congrArg Prod.snd hz_eq
      by_cases hacc : e.acceptsSig msg sig
      · have hpnone : e'.pendingSign = none := by
          rw [he']; simp [sigRoutedNet_inr, fsigOnBackdoor, he, hacc]
        simp only [hpnone, Option.isNone_none, ↓reduceIte]
        have := plainDummySim_step_tickSign_accept_le m S p e keys cs msg sig hle
          ((ProbOracleComp.support_sample _).subset hsig) z hz0
        exact ⟨by omega, this.trans (Nat.le_add_right _ _)⟩
      · have hstay : e' = e := by rw [he']; simp [sigRoutedNet_inr, fsigOnBackdoor, he, hacc]
        have hpsome : e'.pendingSign = some msg := by rw [hstay, he]
        simp only [hpsome, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        have hst' : ((plainSimCodec m S p.secParam p.corrupted).enc ((e', keys), cs)).length =
            ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length := by
          rw [hstay]
        exact ⟨by omega, by omega⟩
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      dsimp only; rw [hrep_unit]; omega

private theorem plainDummySim_step_tickVerify_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (e : SigState) (keys : List Bool × List Bool) (cs : ℕ)
    (y : JucPlainRoutedR × ((SigState × (List Bool × List Bool)) × ℕ))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
        (.inr (.inr (.inr .tickVerify)))).run ((e, keys), cs)))) :
    let q : JucPlainRoutedQ m := .inr (.inr (.inr .tickVerify))
    let L := ((jucSigPlainNetPort m).query q).length + p.replyBound + m
    let add := 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) +
      4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + signBound S p.secParam L + 32) +
      2 * L + 16
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc ((e, keys), cs)).length + add := by
  intro q L add
  have hlen0 := length_plainSimCodec m S p.secParam p.corrupted ((e, keys), cs)
  have hrep_unit : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length = 3 := rfl
  dsimp only [jucSigPlainDummySim, StateT.run] at hy
  simp only [jucSigSim_handle_pollVerify', ProbOracleComp.lowerWith] at hy
  replace hy := mem_support_simulate_pure_bind hy
  dsimp only [extractVerify, verifyRequest] at hy
  cases he : e.pendingVerify with
  | none =>
    simp only [he] at hy; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    dsimp only; rw [hrep_unit]; omega
  | some trip =>
    simp only [he] at hy
    obtain ⟨z, hz, hy'⟩ := mem_support_simulate_bind hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
    have ⟨_, hz0⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted _ e z hz
    have ⟨_, hs⟩ := jucK_step m ⟨p.secParam, 0, p.corrupted⟩ _ e z hz0
    have hql : ((jucRealNetPort m).query (.inr (.inr (.inr
        (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).length + 1 ≤ 16 := by
      cases S.verify trip.1 trip.2.1 trip.2.2 <;>
        simp [jucRealNetPort, WordPort.sum, sigBackPort, encSum_inr, encBool_apply, sigBackQEquiv]
    have hkm := Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted) hql
    have hlen1 := length_plainSimCodec m S p.secParam p.corrupted ((z.2, keys), cs)
    dsimp only at hlen0 hlen1 ⊢; rw [hrep_unit]
    have hkm' : 4 * (jucK m ⟨p.secParam, 0, p.corrupted⟩ *
        (((jucRealNetPort m).query (.inr (.inr (.inr
          (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).length + 1)) ≤
        4 * jucK0 m p.secParam p.corrupted *
          (keyBound S p.secParam + signBound S p.secParam L + 32) := by
      have := Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted)
        (show 16 ≤ keyBound S p.secParam + signBound S p.secParam L + 32 by omega)
      dsimp only [jucK0] at hkm this ⊢; linarith
    have hs4 : 4 * (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc z.2).length ≤
        4 * (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e).length +
          4 * jucK0 m p.secParam p.corrupted *
            (keyBound S p.secParam + signBound S p.secParam L + 32) := by
      have h4 := Nat.mul_le_mul_left 4 hs
      rw [Nat.mul_add] at h4; exact h4.trans (Nat.add_le_add_left hkm' _)
    dsimp only [add] at *; rw [hlen0]
    have hlen1' : ((plainSimCodec m S p.secParam p.corrupted).enc ((z.2, keys), cs)).length =
        4 * (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc z.2).length +
          2 * (encProd encBits encBits keys).length + 2 * cs +
          sigPot m S p.secParam p.corrupted cs + 4 := hlen1
    rw [hlen1']
    exact ⟨by omega, by omega⟩

private theorem plainDummySim_step_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (st : (SigState × (List Bool × List Bool)) × ℕ)
    (y : JucPlainRoutedR × ((SigState × (List Bool × List Bool)) × ℕ))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle q).run st))) :
    let L := ((jucSigPlainNetPort m).query q).length + p.replyBound + m
    let add := 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) +
      4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + signBound S p.secParam L + 32) +
      2 * L + 16
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + add ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + add := by
  rcases st with ⟨⟨e, keys⟩, cs⟩
  rcases q with pr | jn | (pr | tk)
  · exact plainDummySim_step_fwd_le m S p (.inl pr) e keys cs rfl y hy
  · exact plainDummySim_step_fwd_le m S p (.inr (.inl jn)) e keys cs rfl y hy
  · exact plainDummySim_step_fwd_le m S p (.inr (.inr (.inl pr))) e keys cs rfl y hy
  · cases tk with
    | tickKeyGen => exact plainDummySim_step_tickKeyGen_le m S p e keys cs y hy
    | tickSign => exact plainDummySim_step_tickSign_le m S p e keys cs y hy
    | tickVerify => exact plainDummySim_step_tickVerify_le m S p e keys cs y hy

private noncomputable def jucSigPlainDummySimCert (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    PPTCertificate (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
      (WordInterface.net (jucSigPlainNetPort m)) where
  codec := plainSimCodec m S
  init := by
    have hjc : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
        ((jucSigSimCertificate m).codec p.secParam p.corrupted).enc <$>
          (jucSigSim m p.secParam p.corrupted).init) := (jucSigSimCertificate m).init
    have hk : IsPPTOn (encProd (encPPTParam 2) encBits) (encProd encBits encBits)
        (fun x : PPTParam 2 × List Bool => S.keyGen x.1.secParam) :=
      S.isPPTOn_keyGen_comp (by fun_prop)
    have hpack : ComputableInPolyTime
        (fun y : (PPTParam 2 × List Bool) × (List Bool × List Bool) =>
          encProd encBits encBits
            (encProd encBits encBits (y.1.2, encProd encBits encBits y.2),
              encProd encUnary encUnary (0, 0)))
        (encProd (encProd (encPPTParam 2) encBits) (encProd encBits encBits)) encBits :=
      ((((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _).encoding_comp).encoding_comp.prod
        (ComputableInPolyTime.const (encOut := encBits)
          (encProd encUnary encUnary (0, 0)))).encoding_comp
    let sec : PPTParam 2 → List Bool → ProbComp (List Bool) := fun p jcW =>
      (fun k => encProd encBits encBits
        (encProd encBits encBits (jcW, encProd encBits encBits k),
          encProd encUnary encUnary (0, 0))) <$> S.keyGen p.secParam
    exact (hjc.bind_with (second := sec) (hk.map_with (f := fun (a : PPTParam 2 × List Bool)
        (k : List Bool × List Bool) =>
        encProd encBits encBits
          (encProd encBits encBits (a.2, encProd encBits encBits k),
            encProd encUnary encUnary (0, 0))) hpack)).congr fun p => by
      simp only [sec, jucSigPlainDummySim, jucSigSim, plainSimCodec, sigPot,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_bind, PMF.pure_map, encProd_apply]
      exact (PMF.bind_pure_comp _ _).symm
  handle := by
    let tag : JucPlainRoutedQ m → Unit ⊕ SigNetQ :=
      Sum.elim (fun _ => .inl ()) (Sum.elim (fun _ => .inl ())
        (Sum.elim (fun _ => .inl ()) Sum.inr))
    have : Finite SigNetQ :=
      Finite.of_equiv (Unit ⊕ Unit ⊕ Unit) sigNetQEquiv.symm
    have hw : ComputableInPolyTime (fun x : PlainArg => x.2.1.2) encPlainArg encBits := by
      unfold encPlainArg encHandlerCall; fun_prop
    have htag_aux : ComputableInPolyTime tag
        (jucSigPlainNetPort m).query (encSum encUnit sigTickPort.query) :=
      (ComputableInPolyTime.sumElim (ComputableInPolyTime.const (.inl ()))
        (ComputableInPolyTime.sumElim (ComputableInPolyTime.const (.inl ()))
          (ComputableInPolyTime.sumElim (ComputableInPolyTime.const (.inl ()))
            (ComputableInPolyTime.sumInr _ _)))).of_enc_eq
        fun q => by rcases q with _ | _ | (_ | _) <;> rfl
    have htag : ComputableInPolyTime
        (fun x : PlainArg => tag ((jucSigPlainNetPort m).queryDecoder.decode x.2.1.2))
        encPlainArg (encSum encUnit sigTickPort.query) :=
      htag_aux.comp ((jucSigPlainNetPort m).queryDecoder.computableInPolyTime.comp hw)
    refine (IsOraclePPTOn.finite_cases (branch := fun (t : Unit ⊕ SigNetQ) (x : PlainArg) =>
      match t with
      | .inl _ =>
        let w1 := undelimit x.2.2
        let jc := (jucSigSimCertificate m).codec x.1.secParam x.1.corrupted
        let keys := (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited w1)
        let cs := (undelimit (dropDelimited x.2.2)).length
        let fq := plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.2.1.2)
        (fun y => ((jucSigPlainNetPort m).reply y.1,
          (plainSimCodec m S x.1.secParam x.1.corrupted).enc y.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound (do
            let (r0, e0) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run (jc.decode (undelimit w1))
            let (r, e1) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle fq).run e0
            let (r1, e2) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run e1
            let cs' := if (extractSign r0).isNone then optSignLen (extractSign r1) else cs
            return (plainFwdR r, ((e2, keys), cs')))
      | .inr tk =>
        wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
          (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
          x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr tk)))) x.2.2)
      htag fun | .inl _ => isOraclePPTOn_plain_fwd m S | .inr tk => isOraclePPTOn_plain_ticks m S tk
      ).congr fun x _ o t' => by
        apply congrArg (fun prog => ProbOracleComp.runWith o prog t')
        rcases hq : (jucSigPlainNetPort m).queryDecoder.decode x.2.1.2 with p | jn | (p | tk)
        · dsimp only [wordHandle, WordInterface.net]
          rw [hq]; rfl
        · dsimp only [wordHandle, WordInterface.net]
          rw [hq]; rfl
        · dsimp only [wordHandle, WordInterface.net]
          rw [hq]; rfl
        · dsimp only [wordHandle, WordInterface.net]
          rw [hq]
          dsimp only [tag, Sum.elim_inr]
          rw [(jucSigPlainNetPort m).queryDecoder.decode_enc]
  normalize := by
    have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1)
        (encProd (encPPTParam 2) encBits) (encPPTParam 2) := ComputableInPolyTime.fst _ _
    have huu : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool => undelimit (undelimit x.2))
        (encProd (encPPTParam 2) encBits) encBits := by fun_prop
    have hdu : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool => dropDelimited (undelimit x.2))
        (encProd (encPPTParam 2) encBits) encBits := by fun_prop
    have hjc := (jucSigSimCertificate m).normalize.comp (hp.prod huu)
    have hk := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.encoding_comp.comp hdu
    have hcs : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool => (undelimit (dropDelimited x.2)).length)
        (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
    have hpot := (computable_sigPot m S).comp (hp.prod hcs)
    exact (((hjc.prod hk).encoding_comp).prod ((hcs.prod hpot).encoding_comp)).encoding_comp
  growth p w :=
    let ql := ((jucSigPlainNetPort m).query ((jucSigPlainNetPort m).queryDecoder.decode w)).length
    let L := ql + p.replyBound + m
    4 * jucK m p * (ql + 4) +
      4 * jucK0 m p.secParam p.corrupted * (keyBound S p.secParam + signBound S p.secParam L + 32) +
      2 * L + 16
  growth_poly := by
    have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1)
        (encProd (encPPTParam 2) encBits) (encPPTParam 2) := ComputableInPolyTime.fst _ _
    have hsec : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam)
        (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
    have hrb : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.replyBound)
        (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
    have hql : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
        ((jucSigPlainNetPort m).query ((jucSigPlainNetPort m).queryDecoder.decode x.2)).length)
        (encProd (encPPTParam 2) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp
        ((jucSigPlainNetPort m).queryDecoder.computableInPolyTime.encoding_comp.comp
          (ComputableInPolyTime.snd _ _))
    have hk := (computable_jucK m).comp hp
    have hk0 : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool => jucK0 m x.1.secParam x.1.corrupted)
        (encProd (encPPTParam 2) encBits) encUnary :=
      (computable_jucK m).comp (show ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool => (⟨x.1.secParam, 0, x.1.corrupted⟩ : PPTParam 2)) _ _
        by fun_prop)
    have hkb := (computable_keyBound S).comp hsec
    have hL : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
        ((jucSigPlainNetPort m).query ((jucSigPlainNetPort m).queryDecoder.decode x.2)).length +
          x.1.replyBound + m)
        (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
    have hsb := (computable_signBound S).comp (hsec.prod hL)
    have h1 := ((ComputableInPolyTime.const 4).unary_mul' hk).unary_mul'
      (hql.unary_add' (ComputableInPolyTime.const 4))
    have h2 := ((ComputableInPolyTime.const 4).unary_mul' hk0).unary_mul'
      ((hkb.unary_add' hsb).unary_add' (ComputableInPolyTime.const 32))
    have h := ((h1.unary_add' h2).unary_add'
      ((ComputableInPolyTime.const 2).unary_mul' hL)).unary_add' (ComputableInPolyTime.const 16)
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using h.polyBounded_length
  preserve p req s res hres := by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    replace hy := (congrArg (fun st : (SigState × (List Bool × List Bool)) × ℕ =>
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
        p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
          ((WordInterface.net (jucSigPlainNetPort m)).decodeQuery req.1 req.2)).run st)))
      ((plainSimCodec m S p.secParam p.corrupted).decode_enc s)).mp hy
    exact (plainDummySim_step_le m S p _ s y hy).2

end PlainDummySim

/-!
### Budget-local steady composition (kept local so `PPT.Composition` stays untouched)

Extends `CslibFrontier.Crypto.Protocols.UC.PPT.Composition`'s fixed-coefficient cost propagation to
a coefficient `Keff p w` depending on the outer request budget `budget p w`, with the step
hypothesis restricted to inner requests affordable under `budget p w`. Kept private here so this
change remains 100% additive (and `PPTCertificate.isPPT_comp_of_stepRel` is not present on this
seed).
-/

private theorem repliesFitOn_of_cost_le {ιI ιJ α State : Type} {I : ιI → Type} {J : ιJ → Type}
    (M : Machine I J) (iI : WordInterface I) (iJ : WordInterface J) (b K B₀ M_cap : ℕ)
    (size : M.State → ℕ)
    (step : ∀ q s (y : J q × M.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) →
      (iJ.reply q y.1).length ≤ size s + K * ((iJ.request q).length + 1) ∧
        size y.2 ≤ size s + K * ((iJ.request q).length + 1))
    (o : iI.Channel × List Bool → StateT State PMF (List Bool)) (prog : ProbOracleComp J α)
    (B : ℕ) (hB : B ≤ B₀) (hc : OracleComp.IsCostBounded iJ.requestCost prog B)
    (sd : M.State) (hs : size sd + K * B ≤ M_cap) (st : State) :
    RepliesFitOn M iI iJ b M_cap o prog sd st := by
  induction prog generalizing B sd st with
  | pure x => exact .pure x sd st
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
    cases op with
    | inl _ => exact .coin fun u => ih u B hB (by simpa using hcont u) sd hs st
    | inr q =>
      have hcq : (iJ.request q).length + 1 ≤ B := hle
      have hsp : K * ((iJ.request q).length + 1) + K * (B - ((iJ.request q).length + 1)) =
          K * B := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hcq]
      refine .query
        (fun x hx => (step q sd x.1 (hcq.trans hB) (ProbOracleComp.mem_support_of_mem o hx)).1.trans
          ((Nat.add_le_add_left (Nat.mul_le_mul_left K hcq) _).trans hs))
        (fun x hx => by
          have h2 := (step q sd x.1 (hcq.trans hB) (ProbOracleComp.mem_support_of_mem o hx)).2
          exact ih x.1.1 (B - ((iJ.request q).length + 1)) (by omega) (hcont x.1.1) x.1.2
            (by omega) x.2)

private theorem runFrom_cost_bounds_le {ιI ιJ α : Type} {I : ιI → Type} {J : ιJ → Type}
    (M : Machine I J) (iI : WordInterface I) (iJ : WordInterface J) (b K B₀ M_cap : ℕ)
    (size : M.State → ℕ)
    (step : ∀ q s (y : J q × M.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) →
      (iJ.reply q y.1).length ≤ size s + K * ((iJ.request q).length + 1) ∧
        size y.2 ≤ size s + K * ((iJ.request q).length + 1))
    (prog : ProbOracleComp J α) (B : ℕ) (hB : B ≤ B₀)
    (hc : OracleComp.IsCostBounded iJ.requestCost prog B)
    (sd : M.State) (hs : size sd + K * B ≤ M_cap) (v : α × M.State)
    (hv : v ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (M.runFrom prog sd))) :
    v.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ M_cap prog) ∧
      size v.2 ≤ size sd + K * B := by
  induction prog generalizing B sd v with
  | pure x =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hv
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], Nat.le_add_right _ _⟩
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
    cases op with
    | inl k =>
      change v ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) sd)) at hv
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left] at hv
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hv
      obtain ⟨u, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hv
      obtain ⟨hu', hbd⟩ := ih u B hB (by simpa using hcont u) sd hs v hu
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr ⟨u, by simp [PMF.uniformOfFintype_apply], hu'⟩,
        hbd⟩
    | inr q =>
      change v ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (M.runFrom (ProbOracleComp.query q >>= cont) sd)) at hv
      rw [Machine.runFrom_bind, Machine.runFrom_query] at hv
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hv
      obtain ⟨y, hy, hv'⟩ := OracleComp.mem_supportWith_bind_iff.mp hv
      have hcq : (iJ.request q).length + 1 ≤ B := hle
      have ⟨h1, h2⟩ := step q sd y (hcq.trans hB) hy
      have hsp : K * ((iJ.request q).length + 1) + K * (B - ((iJ.request q).length + 1)) =
          K * B := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hcq]
      obtain ⟨hout, hend⟩ := ih y.1 (B - ((iJ.request q).length + 1)) (by omega) (hcont y.1)
        y.2 (by omega) v hv'
      exact ⟨OracleComp.mem_supportWith_bind_iff.mpr ⟨y.1,
          WordInterface.mem_support_lowerWith_query iJ q y.1 M_cap
            (h1.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left K hcq) _).trans hs)), hout⟩,
        by omega⟩

private theorem mem_support_comp_wordHandle {ιI ιJ ιE : Type}
    {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
    (A : Machine J E) (D : Machine I J) (iI : WordInterface I) (b : ℕ)
    (c : WordCodec (A.State × D.State)) (q : ιE) (st : A.State × D.State)
    (y : E q × (A.comp D).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
      (((A.comp D).handle q).run (c.decode (c.enc st))))) :
    ∃ v ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
      (D.runFrom ((A.handle q).run st.1) st.2)),
      Equiv.prodAssoc (E q) A.State D.State v = y := by
  have hy1 := (congrArg (fun prog => y ∈ OracleComp.support prog)
    (ProbOracleComp.simulate_map (iI.lowerQuery b)
      (Equiv.prodAssoc (E q) A.State D.State) _)).mp hy
  obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy1
  exact ⟨v, (congrArg (fun s' : A.State × D.State =>
    v ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
      (D.runFrom ((A.handle q).run s'.1) s'.2))) (c.decode_enc st)).mp hv, rfl⟩

private theorem isPPT_comp_of_steady_bounded {n : ℕ} {ιI ιJ ιE : Type}
    {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    (a : PPTCertificate A iJ iE) (d : PPTCertificate D iI iJ)
    (hsteady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    (budget Keff : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (hKeff : ComputableInPolyTime (fun x : PPTParam n × List Bool => Keff x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    (hstep : ∀ (p : PPTParam n) (w : List Bool) q s
      (y : J q × (D p.secParam p.corrupted).State),
      (iJ.request q).length + 1 ≤ budget p w →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ ((d.codec p.secParam p.corrupted).enc s).length +
          Keff p w * ((iJ.request q).length + 1) ∧
        ((d.codec p.secParam p.corrupted).enc y.2).length ≤
          ((d.codec p.secParam p.corrupted).enc s).length +
            Keff p w * ((iJ.request q).length + 1)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  let W := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hpr : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (x.1, x.2.1.2))
      W (encProd (encPPTParam n) encBits) := by unfold W encHandlerCall; fun_prop
  have hpw : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (x.1, dropDelimited x.2.2))
      W (encProd (encPPTParam n) encBits) := by unfold W encHandlerCall; fun_prop
  let cap : PPTParam n × (iE.Channel × List Bool) × List Bool → ℕ := fun x =>
    ((d.codec x.1.secParam x.1.corrupted).enc
      ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2))).length +
      Keff x.1 x.2.1.2 * budget x.1 x.2.1.2
  have hKeffPoly : PolyBounded
      (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => Keff x.1 x.2) := by
    simpa only [encUnary_apply, List.length_replicate] using hKeff.polyBounded_length
  have hBudPoly : PolyBounded
      (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2) := by
    simpa only [encUnary_apply, List.length_replicate] using hbudget.polyBounded_length
  refine ⟨PPTCertificate.compOfReachable a d cap
    ((ComputableInPolyTime.length_bits.comp (d.normalize.comp hpw)).unary_add'
      ((hKeff.comp hpr).unary_mul' (hbudget.comp hpr)))
    (fun ⟨p, ⟨ch, w⟩, sw⟩ _ o t => repliesFitOn_of_cost_le _ _ _ p.replyBound (Keff p w)
      (budget p w) (cap (p, (ch, w), sw))
      (fun s => ((d.codec p.secParam p.corrupted).enc s).length)
      (hstep p w) o _ (budget p w) le_rfl (sends p (ch, w) _) _ le_rfl t)
    (fun p w => 2 * a.growth p w + Keff p w * budget p w)
    (((PolyBounded.const 2).mul a.growth_poly).add (hKeffPoly.mul hBudPoly))
    fun p req st r hr => ?_⟩
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  obtain ⟨v, hv, rfl⟩ := mem_support_comp_wordHandle (A p.secParam p.corrupted)
    (D p.secParam p.corrupted) iI p.replyBound (a.codec.comp d.codec p.secParam p.corrupted)
    (iE.decodeQuery req.1 req.2) st y hy
  let M := ((d.codec p.secParam p.corrupted).enc st.2).length + Keff p req.2 * budget p req.2
  have ⟨hl1, hl2⟩ := runFrom_cost_bounds_le _ _ _ p.replyBound (Keff p req.2) (budget p req.2) M
    (fun s => ((d.codec p.secParam p.corrupted).enc s).length) (hstep p req.2) _
    (budget p req.2) le_rfl (sends p req st.1) st.2 le_rfl v hv
  have hcal := a.preserve ⟨p.secParam, M, p.corrupted⟩ req st.1
    (iE.reply _ v.1.1, (a.codec p.secParam p.corrupted).enc v.1.2)
    (by unfold wordHandle; rw [WordCodec.decode_enc]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨v.1, hl1, rfl⟩)
  change ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤
    ((a.codec p.secParam p.corrupted).enc st.1).length +
      a.growth ⟨p.secParam, M, p.corrupted⟩ req.2 at hcal
  have := hsteady p M req.2
  change (encProd (a.codec p.secParam p.corrupted).enc
      (d.codec p.secParam p.corrupted).enc (v.1.2, v.2)).length ≤
    (encProd (a.codec p.secParam p.corrupted).enc
      (d.codec p.secParam p.corrupted).enc (st.1, st.2)).length +
    (2 * a.growth p req.2 + Keff p req.2 * budget p req.2)
  simp only [length_encProd]
  generalize Keff p req.2 * budget p req.2 = kb at hl2 ⊢
  omega

private theorem computable_plainKeff (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (budget : PPTParam 2 → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary) :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      16 * jucK m x.1 +
        4 * jucK0 m x.1.secParam x.1.corrupted *
          (keyBound S x.1.secParam +
            signBound S x.1.secParam (budget x.1 x.2 + x.1.replyBound + m) + 32) +
        2 * (budget x.1 x.2 + x.1.replyBound + m) + 16)
      (encProd (encPPTParam 2) encBits) encUnary := by
  have hsec : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
  have hk := (computable_jucK m).comp (ComputableInPolyTime.fst (encPPTParam 2) encBits)
  have hk0 : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => jucK0 m x.1.secParam x.1.corrupted)
      (encProd (encPPTParam 2) encBits) encUnary :=
    (computable_jucK m).comp (show ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => (⟨x.1.secParam, 0, x.1.corrupted⟩ : PPTParam 2)) _ _
      by fun_prop)
  have hkb := (computable_keyBound S).comp hsec
  have hL : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => budget x.1 x.2 + x.1.replyBound + m)
      (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
  have hsb := (computable_signBound S).comp (hsec.prod hL)
  exact ((((ComputableInPolyTime.const 16).unary_mul' hk).unary_add'
    (((ComputableInPolyTime.const 4).unary_mul' hk0).unary_mul'
      ((hkb.unary_add' hsb).unary_add' (ComputableInPolyTime.const 32)))).unary_add'
    ((ComputableInPolyTime.const 2).unary_mul' hL)).unary_add' (ComputableInPolyTime.const 16)

/-- Internal strict-PPT certificate (consumed by `Realize`): `jucSigPlainDummySim m S` is
locally strict-PPT on lowered links (bounding encoded state and reply prefix per activation; not
an unconditional raw ideal-side `ReplyCap` or whole-closed-execution `IsPPT` theorem). -/
theorem isPPT_jucSigPlainDummySim (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    (jucSigPlainDummySim m S).IsPPT (jucIdealNetPort m) (jucSigPlainNetPort m) :=
  ⟨jucSigPlainDummySimCert m S⟩

/-- Internal strict-PPT certificate (consumed by `Realize`): composing `jucSigPlainDummySim m S`
with any `JucSigPlainAdversaryAdmissible` adversary `A` yields a locally strict-PPT simulator on
lowered links (not an unconditional raw ideal-side `ReplyCap` or whole-closed-execution `IsPPT`
theorem). -/
theorem isPPT_compSim_plainDummySim (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : JucSigPlainAdversaryAdmissible m control A) :
    (compSim (jucSigPlainDummySim m S) A).IsPPT (jucIdealNetPort m) control := by
  obtain ⟨⟨a, hsteady⟩, c, k, hsends⟩ := hA
  let budget : PPTParam 2 → List Bool → ℕ := fun p w =>
    c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ k
  let Keff : PPTParam 2 → List Bool → ℕ := fun p w =>
    16 * jucK m p +
      4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam + signBound S p.secParam (budget p w + p.replyBound + m) + 32) +
      2 * (budget p w + p.replyBound + m) + 16
  have hstep : ∀ p w q s y, ((jucSigPlainNetPort m).query q).length + 1 ≤ budget p w →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
        p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle q).run s)) →
      ((jucSigPlainNetPort m).reply y.1).length ≤
          ((plainSimCodec m S p.secParam p.corrupted).enc s).length +
            Keff p w * (((jucSigPlainNetPort m).query q).length + 1) ∧
        ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
          ((plainSimCodec m S p.secParam p.corrupted).enc s).length +
            Keff p w * (((jucSigPlainNetPort m).query q).length + 1) := fun p w q s y hql hy => by
    have ⟨h1, h2⟩ := plainDummySim_step_le m S p q s y hy
    have hsm := signBound_mono S p.secParam (show
      ((jucSigPlainNetPort m).query q).length + p.replyBound + m ≤ budget p w + p.replyBound + m
      by omega)
    have hk1 : 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) ≤
        16 * jucK m p * (((jucSigPlainNetPort m).query q).length + 1) := by
      have : 4 * (((jucSigPlainNetPort m).query q).length + 4) ≤
          16 * (((jucSigPlainNetPort m).query q).length + 1) := by omega
      have := Nat.mul_le_mul_left (jucK m p) this; linarith
    have hk2 : 4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam +
          signBound S p.secParam (((jucSigPlainNetPort m).query q).length + p.replyBound + m) +
            32) ≤
        4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam + signBound S p.secParam (budget p w + p.replyBound + m) + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul := Nat.mul_add_one (Keff p w) ((jucSigPlainNetPort m).query q).length
    have h16a := Nat.mul_add_one (16 * jucK m p) ((jucSigPlainNetPort m).query q).length
    have h16 : 16 * jucK m p * ((jucSigPlainNetPort m).query q).length ≤
        Keff p w * ((jucSigPlainNetPort m).query q).length :=
      Nat.mul_le_mul_right _ (by dsimp only [Keff]; omega)
    dsimp only [Keff] at *; exact ⟨by omega, by omega⟩
  have hsec : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
  have hbudget : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary :=
    (show ComputableInPolyTime (fun l : ℕ => c * (l + 1) ^ k) encUnary encUnary by fun_prop).comp
      (hsec.unary_add' (ComputableInPolyTime.length_bits.comp
        (control.queryDecoder.computableInPolyTime.encoding_comp.comp
          (ComputableInPolyTime.snd _ _))))
  exact isPPT_comp_of_steady_bounded a (jucSigPlainDummySimCert m S) hsteady budget Keff hbudget
    (computable_plainKeff m S budget hbudget)
    (fun p req s => hsends p.secParam p.corrupted (control.queryDecoder.decode req.2) s) hstep


end Cslib.Crypto.Protocols.UC
