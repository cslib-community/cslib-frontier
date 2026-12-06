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

Proves local strict-PPT certificates (`JucPlainInternal.isPPT_jucSigPlainDummySim`,
`JucPlainInternal.isPPT_compSim_plainDummySim`) on lowered links using a private unary amortized
signing potential `sigPot` and private codec `plainSimCodec` over `JucPlainSimState`, invoking
`jucSigSimCertificate m` as an opaque certificate and composing via
`PPTCertificate.isPPT_comp_of_steady_budget` under `SteadyAdversaryAdmissible`. Handles arbitrary
superlinear polynomial degree in `WordSignatureScheme.sign` with no assumptions beyond the fields
of `WordSignatureScheme`. These local certificates bound lowered steps with reply prefix and encoded
starting state; they do not establish an unconditional raw ideal-side `ReplyCap`, a whole-closed-
execution `IsPPT` theorem, or `jucSigPlainProtocol.IsPPT`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open JucPlainInternal (keyBound computable_keyBound plainFwdR optSignLen)

section PlainDummySim

private theorem exists_sign_bound (S : WordSignatureScheme) :
    ∃ cs ds : ℕ, ∀ (sk msg sig : List Bool), sig ∈ (S.sign sk msg).eval.support →
      sig.length ≤ cs * (2 * sk.length + msg.length + 2) ^ ds := by
  obtain ⟨cs, ds, hcs⟩ := S.sign_ppt.length_le
  refine ⟨cs, ds, fun sk msg sig hsig => ?_⟩
  have h := hcs (sk, msg) sig hsig
  simp only [length_encProd, encBits_apply] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private noncomputable def signBound (S : WordSignatureScheme) (κ l : ℕ) : ℕ :=
  let b := exists_sign_bound S
  b.choose * (2 * keyBound S κ + l + 2) ^ b.choose_spec.choose

@[local fun_prop]
private theorem computable_signBound (S : WordSignatureScheme) :
    ComputableInPolyTime (fun p : ℕ × ℕ => signBound S p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  have hk := (computable_keyBound S).comp (ComputableInPolyTime.fst encUnary encUnary)
  unfold signBound; fun_prop

private theorem sign_le_signBound (S : WordSignatureScheme) {κ : ℕ} {sk msg sig : List Bool}
    (hsk : sk.length ≤ keyBound S κ) (hsig : sig ∈ (S.sign sk msg).eval.support) :
    sig.length ≤ signBound S κ msg.length :=
  ((exists_sign_bound S).choose_spec.choose_spec sk msg sig hsig).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem signBound_mono (S : WordSignatureScheme) (κ : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    signBound S κ l₁ ≤ signBound S κ l₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private def plainFwdQ {m : ℕ} : JucPlainRoutedQ m → JucRoutedQ m
  | .inl p => .inl p
  | .inr (.inl jn) => .inr (.inl jn)
  | .inr (.inr (.inl p)) => .inr (.inr (.inl p))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr .pollSign))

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

private theorem pure_eq_map_simulate_pure {ιI ιO α β : Type} {I : ιI → Type} {O : ιO → Type}
    (f : ∀ q, ProbOracleComp I (O q)) (g : α → β) (x : α) {y : β} (h : y = g x) :
    pure y = g <$> ProbOracleComp.simulate f (pure x) :=
  (congrArg pure h).trans
    ((map_pure g x).symm.trans (congrArg (Functor.map g) (ProbOracleComp.simulate_pure f x).symm))

private theorem mem_support_pollSign_bind {α : Type} (m : ℕ) [NeZero m] (p : PPTParam 2)
    (e : SigState) (g : JucRoutedR × SigState → ProbOracleComp (netSpec (JucIdealQ m)
      (RoutedNetR SigOutput SigBackR)) α) {y : α}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound ((((jucSigSim m p.secParam p.corrupted).handle
        (.inr (.inr (.inr .pollSign)))).run e) >>= g))) :
    y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (g (.inr (.inr (.inr (.signPending e.pendingSign))), e))) := by
  have hp0 : ((jucSigSim m p.secParam p.corrupted).handle
      (.inr (.inr (.inr .pollSign)))).run e =
      pure (.inr (.inr (.inr (.signPending e.pendingSign))), e) := rfl
  rw [hp0, ProbOracleComp.lowerWith] at hy
  exact mem_support_simulate_pure_bind hy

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

@[local fun_prop]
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

@[local fun_prop]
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

private noncomputable def plainPackWord (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (jcW keysW : List Bool) (cs : ℕ) : List Bool :=
  encProd encBits encBits
    (encProd encBits encBits (jcW, keysW), encProd encUnary encUnary (cs, sigPot m S κ C cs))

private noncomputable def plainSimEnc (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (st : JucPlainSimState) : List Bool :=
  plainPackWord m S κ C (((jucSigSimCertificate m).codec κ C).enc st.sigState)
    (encProd encBits encBits (st.pk, st.sk)) st.pendingSignLen

private noncomputable def plainSimDec (m : ℕ) [NeZero m]
    (κ : ℕ) (C : Finset (Fin 2)) (w : List Bool) : JucPlainSimState :=
  let w1 := undelimit w
  let keys := (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited w1)
  ⟨((jucSigSimCertificate m).codec κ C).decode (undelimit w1),
    keys.1, keys.2, (undelimit (dropDelimited w)).length⟩

private theorem plainSimDec_enc (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (st : JucPlainSimState) :
    plainSimDec m κ C (plainSimEnc m S κ C st) = st := by
  rcases st with ⟨e, pk, sk, cs⟩
  have hw1 : undelimit (plainPackWord m S κ C (((jucSigSimCertificate m).codec κ C).enc e)
      (encProd encBits encBits (pk, sk)) cs) =
      encProd encBits encBits (((jucSigSimCertificate m).codec κ C).enc e,
        encProd encBits encBits (pk, sk)) := by
    simp only [plainPackWord, encProd_apply, encBits_apply, undelimit_delimit_append]
  have hw2 : dropDelimited (plainPackWord m S κ C (((jucSigSimCertificate m).codec κ C).enc e)
      (encProd encBits encBits (pk, sk)) cs) =
      encProd encUnary encUnary (cs, sigPot m S κ C cs) := by
    simp only [plainPackWord, encProd_apply, encBits_apply, dropDelimited_delimit_append]
  have hkeys : (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit
      (plainPackWord m S κ C (((jucSigSimCertificate m).codec κ C).enc e)
        (encProd encBits encBits (pk, sk)) cs))) = (pk, sk) := by
    rw [hw1, encProd_apply, encBits_apply, dropDelimited_delimit_append]
    exact (Decoder.pair Decoder.bits Decoder.bits).decode_enc (pk, sk)
  have he : ((jucSigSimCertificate m).codec κ C).decode (undelimit (undelimit
      (plainPackWord m S κ C (((jucSigSimCertificate m).codec κ C).enc e)
        (encProd encBits encBits (pk, sk)) cs))) = e := by
    rw [hw1, encProd_apply, encBits_apply, undelimit_delimit_append]
    exact jucSimCodec_decode_enc m κ C e
  have hcs : (undelimit (dropDelimited (plainPackWord m S κ C
      (((jucSigSimCertificate m).codec κ C).enc e)
      (encProd encBits encBits (pk, sk)) cs))).length = cs := by
    rw [hw2, encProd_apply, undelimit_delimit_append, encUnary_apply, List.length_replicate]
  dsimp only [plainSimDec, plainSimEnc]; rw [he, hkeys, hcs]

private noncomputable def plainSimCodec (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) : WordCodec JucPlainSimState where
  enc := ⟨plainSimEnc m S κ C, Function.LeftInverse.injective (plainSimDec_enc m S κ C)⟩
  decode := plainSimDec m κ C
  decode_enc := plainSimDec_enc m S κ C

private theorem length_plainSimCodec (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (st : JucPlainSimState) :
    ((plainSimCodec m S κ C).enc st).length =
      4 * (((jucSigSimCertificate m).codec κ C).enc st.sigState).length +
        2 * (encProd encBits encBits (st.pk, st.sk)).length +
        2 * st.pendingSignLen + sigPot m S κ C st.pendingSignLen + 4 := by
  simp only [plainSimCodec, plainSimEnc, plainPackWord, Function.Embedding.coeFn_mk,
    length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  omega

private abbrev PlainArg := PPTParam 2 × (Unit × List Bool) × List Bool

private noncomputable abbrev encPlainArg : PlainArg ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite Unit) encBits

private def plainArgKeys (x : PlainArg) : List Bool × List Bool :=
  (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.2.2))

private def plainArgLen (x : PlainArg) : ℕ :=
  (undelimit (dropDelimited x.2.2)).length

private noncomputable def plainStepAdd (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (ql : ℕ) : ℕ :=
  let L := ql + p.replyBound + m
  4 * jucK m p * (ql + 4) +
    4 * jucK0 m p.secParam p.corrupted *
      (keyBound S p.secParam + signBound S p.secParam L + 32) +
    2 * L + 16

private theorem computable_plainStepAdd (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {α : Type} {encIn : α ↪ List Bool} {fp : α → PPTParam 2} {fql : α → ℕ}
    (hp : ComputableInPolyTime fp encIn (encPPTParam 2))
    (hql : ComputableInPolyTime fql encIn encUnary) :
    ComputableInPolyTime (fun a => plainStepAdd m S (fp a) (fql a)) encIn encUnary := by
  have hk := (computable_jucK m).comp hp
  have hp0 : ComputableInPolyTime
      (fun a => (⟨(fp a).secParam, 0, (fp a).corrupted⟩ : PPTParam 2)) encIn (encPPTParam 2) := by
    fun_prop
  have hk0 := (computable_jucK m).comp hp0
  have hsec : ComputableInPolyTime (fun a => (fp a).secParam) encIn encUnary := by fun_prop
  have hrb : ComputableInPolyTime (fun a => (fp a).replyBound) encIn encUnary := by fun_prop
  have hkb := (computable_keyBound S).comp hsec
  have hL : ComputableInPolyTime (fun a => fql a + (fp a).replyBound + m) encIn encUnary := by
    fun_prop
  have hsb := (computable_signBound S).comp (hsec.prod hL)
  have ht1 : ComputableInPolyTime (fun a => 4 * jucK m (fp a) * (fql a + 4)) encIn encUnary := by
    fun_prop
  have ht2 : ComputableInPolyTime (fun a =>
      4 * jucK0 m (fp a).secParam (fp a).corrupted *
        (keyBound S (fp a).secParam + signBound S (fp a).secParam (fql a + (fp a).replyBound + m) +
          32)) encIn encUnary := by
    unfold jucK0; fun_prop
  have ht3 : ComputableInPolyTime (fun a => 2 * (fql a + (fp a).replyBound + m) + 16)
      encIn encUnary := by fun_prop
  have hsum : ComputableInPolyTime (fun a =>
      4 * jucK m (fp a) * (fql a + 4) +
        4 * jucK0 m (fp a).secParam (fp a).corrupted *
          (keyBound S (fp a).secParam +
            signBound S (fp a).secParam (fql a + (fp a).replyBound + m) + 32) +
        (2 * (fql a + (fp a).replyBound + m) + 16)) encIn encUnary := by fun_prop
  exact hsum.of_enc_eq fun a => congrArg encUnary (by dsimp only [plainStepAdd]; omega)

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
      plainPackWord m S (fp a).secParam (fp a).corrupted (fjc a) (fk a) (fcs a)))
      encIn (encProd encBits encBits) := by
  have hpot := (computable_sigPot m S).comp (hp.prod hcs)
  exact hr.encoding_comp.prod
    (((hjc.prod hk).encoding_comp.prod (hcs.prod hpot).encoding_comp).encoding_comp)

private theorem computable_signReqSub (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun r : JucRoutedR => signRequest (subReply r))
      (jucRealNetPort m).reply (encOption encBits) :=
  (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      computable_signRequest)).of_enc_eq fun r => by rcases r with _ | (_ | _) <;> rfl

private theorem computable_verifyReqSub (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun r : JucRoutedR => verifyRequest (subReply r))
      (jucRealNetPort m).reply (encOption encSigVerifyTriple) :=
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
    ComputableInPolyTime plainArgKeys encPlainArg (encProd encBits encBits) :=
  (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
    (by unfold encPlainArg encHandlerCall; fun_prop)

private theorem computable_plainArg_cs0 :
    ComputableInPolyTime plainArgLen encPlainArg encUnary := by
  unfold plainArgLen encPlainArg encHandlerCall; fun_prop

private theorem computable_liftBack (m : ℕ) [NeZero m] {β : Type} {e : β ↪ List Bool}
    {f : β → SigBackQ} (hf : ComputableInPolyTime f e sigBackPort.query) :
    ComputableInPolyTime (fun a => (.inr (.inr (.inr (f a))) : JucRoutedQ m))
      e (jucRealNetPort m).query :=
  (ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp hf))

private theorem isOraclePPTOn_plain_keep (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    IsOraclePPTOn (Operation := Unit) (encProd encPlainArg R) (encProd encBits encBits) (fun a =>
      pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
        plainPackWord m S a.1.1.secParam a.1.1.corrupted a.2.2
          (encProd encBits encBits (plainArgKeys a.1)) (plainArgLen a.1))) :=
  (computable_packPlain m S (computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg _))
    (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (computable_plainArg_keys.encoding_comp.comp (ComputableInPolyTime.fst _ _))
    (computable_plainArg_cs0.comp (ComputableInPolyTime.fst _ _))).isOraclePPTOn

private noncomputable def plainFwdOut (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (x : PlainArg) (ra rb : JucRoutedR) (c : JucRoutedR × List Bool) : List Bool × List Bool :=
  let cs' := if !(signRequest (subReply ra)).isSome then optSignLen (signRequest (subReply c.1))
    else plainArgLen x
  ((jucSigPlainNetPort m).reply (plainFwdR rb),
    plainPackWord m S x.1.secParam x.1.corrupted c.2 (encProd encBits encBits (plainArgKeys x)) cs')

private theorem computable_plainFwdR (m : ℕ) [NeZero m] :
    ComputableInPolyTime plainFwdR (jucRealNetPort m).reply (jucSigPlainNetPort m).reply :=
  (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
    (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
      (ComputableInPolyTime.sumInl _ _))
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))
        (ComputableInPolyTime.const (encOut := (jucSigPlainNetPort m).reply)
          (.inr (.inr (.inl none))))))).of_enc_eq fun r => by rcases r with _ | _ | (_ | _) <;> rfl

private theorem computable_plainFwdQ (m : ℕ) [NeZero m] :
    ComputableInPolyTime (plainFwdQ (m := m))
      (jucSigPlainNetPort m).query (jucRealNetPort m).query :=
  (ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl _ _)
    (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
      (ComputableInPolyTime.sumInl _ _))
      (ComputableInPolyTime.sumElim ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))
        (ComputableInPolyTime.const (encOut := (jucRealNetPort m).query)
          (.inr (.inr (.inr SigBackQ.pollSign))))))).of_enc_eq
    fun q => by rcases q with _ | _ | (_ | _) <;> rfl

private noncomputable def plainFwdPoll (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (a : PlainArg × JucRoutedR × List Bool) (b : JucRoutedR × List Bool) :
    WordOracleComp Unit (List Bool × List Bool) :=
  (fun c => plainFwdOut m S a.1 a.2.1 b.1 c) <$>
    ((fun y => (y.1, ((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).enc y.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.replyBound
        (((jucSigSim m a.1.1.secParam a.1.1.corrupted).handle
          (.inr (.inr (.inr .pollSign)))).run
          (((jucSigSimCertificate m).codec a.1.1.secParam a.1.1.corrupted).decode b.2)))

private noncomputable def plainFwdMid (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (x : PlainArg) (a : JucRoutedR × List Bool) :
    WordOracleComp Unit (List Bool × List Bool) :=
  ((fun y => (y.1, ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
    ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound
      (((jucSigSim m x.1.secParam x.1.corrupted).handle
        (plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.2.1.2))).run
        (((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).decode a.2))) >>=
    plainFwdPoll m S (x, a)

private theorem isOraclePPTOn_plain_fwd (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      let jc := (jucSigSimCertificate m).codec x.1.secParam x.1.corrupted
      let fq := plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.2.1.2)
      (fun y => ((jucSigPlainNetPort m).reply y.1,
        (plainSimCodec m S x.1.secParam x.1.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound (do
          let (r0, e0) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run (jc.decode (undelimit (undelimit x.2.2)))
          let (r, e1) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle fq).run e0
          let (r1, e2) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run e1
          let cs' := if (signRequest (subReply r0)).isNone then
              optSignLen (signRequest (subReply r1))
            else plainArgLen x
          return (plainFwdR r, ⟨e2, (plainArgKeys x).1, (plainArgKeys x).2, cs'⟩))) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hw : ComputableInPolyTime (fun x : PlainArg => x.2.1.2) encPlainArg encBits := by
    unfold encPlainArg encHandlerCall; fun_prop
  let E3 := encProd (encProd (encProd encPlainArg R) R) R
  have hx3 : ComputableInPolyTime
      (fun w : ((PlainArg × JucRoutedR × List Bool) × JucRoutedR × List Bool) ×
          JucRoutedR × List Bool => w.1.1.1) E3 encPlainArg :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have s3 := isOraclePPTOn_jcStep m
    (computable_plainArg_p.comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst (encProd encPlainArg R) R)))
    (ComputableInPolyTime.const (.inr (.inr (.inr .pollSign))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd (encProd encPlainArg R) R))
  have hpack := computable_packPlain m S (computable_plainArg_p.comp hx3)
    ((computable_plainFwdR m).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (computable_plainArg_keys.encoding_comp.comp hx3)
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_not.comp ((computable_signReqSub m).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))).optionIsSome)
      (computable_optSignLen.comp ((computable_signReqSub m).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
      (computable_plainArg_cs0.comp hx3))
  have htail : IsOraclePPTOn (encProd (encProd encPlainArg R) R) (encProd encBits encBits)
      (fun p => plainFwdPoll m S p.1 p.2) :=
    s3.map_with (f := fun a c => plainFwdOut m S a.1.1 a.1.2.1 a.2.1 c)
      (hpack.of_enc_eq fun _ => rfl)
  have hmid : IsOraclePPTOn (encProd encPlainArg R) (encProd encBits encBits)
      (fun p => plainFwdMid m S p.1 p.2) :=
    (isOraclePPTOn_jcStep m (computable_plainArg_p.comp (ComputableInPolyTime.fst _ _))
      (((computable_plainFwdQ m).comp
          ((jucSigPlainNetPort m).queryDecoder.computableInPolyTime.comp hw)).comp
        (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encPlainArg R))).bind_with
      (second := plainFwdPoll m S) htail
  have s1 := isOraclePPTOn_jcStep m computable_plainArg_p
    (ComputableInPolyTime.const (.inr (.inr (.inr .pollSign)))) computable_plainArg_jc0
  exact (s1.bind_with (second := plainFwdMid m S) hmid).congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [plainFwdMid, ProbOracleComp.lowerWith]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    rw [jucSimCodec_decode_enc m x.1.secParam x.1.corrupted a.2]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun b => ?_
    dsimp only [plainFwdPoll]
    rw [jucSimCodec_decode_enc m x.1.secParam x.1.corrupted b.2]
    exact map_map_eq_simulate_bind_pure _ _ _ _ _ _ fun c => by
      dsimp only [plainFwdOut, plainSimCodec, plainSimEnc]
      cases signRequest (subReply a.1) <;> rfl

private theorem isOraclePPTOn_plain_tickKeyGen (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickKeyGen)))) x.2.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hpk := computableInPolyTime_clampWord ((computable_keyBound S).comp computable_plainArg_sec)
    ((ComputableInPolyTime.fst _ _).comp computable_plainArg_keys)
  have hq := computable_liftBack m (encSigBackQ_deliverKeyGen_polyTime hpk)
  have hpack := computable_packPlain m S
    (computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg R))
    (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    (computable_plainArg_keys.encoding_comp.comp (ComputableInPolyTime.fst encPlainArg R))
    (computable_plainArg_cs0.comp (ComputableInPolyTime.fst encPlainArg R))
  exact ((isOraclePPTOn_jcStep m computable_plainArg_p hq computable_plainArg_jc0).map_with
      (f := fun (x : PlainArg) (a : JucRoutedR × List Bool) =>
        ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          plainPackWord m S x.1.secParam x.1.corrupted a.2
            (encProd encBits encBits (plainArgKeys x)) (plainArgLen x))) hpack).congr
      fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [wordHandle, WordInterface.net, jucSigPlainDummySim, plainSimCodec, plainArgKeys,
      plainArgLen, ProbOracleComp.lowerWith, Function.comp_def]
    rfl

private noncomputable def plainTickSignPoll (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (a : (PlainArg × JucRoutedR × List Bool) × List Bool) (d : JucRoutedR × List Bool) :
    WordOracleComp Unit (List Bool × List Bool) :=
  (fun c : JucRoutedR × List Bool =>
    let cs' := if (signRequest (subReply c.1)).isNone then 0 else plainArgLen a.1.1
    ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
      plainPackWord m S a.1.1.1.secParam a.1.1.1.corrupted c.2
        (encProd encBits encBits (plainArgKeys a.1.1)) cs')) <$>
  ((fun y => (y.1, ((jucSigSimCertificate m).codec a.1.1.1.secParam a.1.1.1.corrupted).enc y.2)) <$>
    ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) a.1.1.1.replyBound
      (((jucSigSim m a.1.1.1.secParam a.1.1.1.corrupted).handle
        (.inr (.inr (.inr .pollSign)))).run
        (((jucSigSimCertificate m).codec a.1.1.1.secParam a.1.1.1.corrupted).decode d.2)))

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
      (fun p => plainTickSignPoll m S p.1 p.2) := by
  intro R E2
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
          (JucRoutedR × List Bool) => !(signRequest (subReply w.2.1)).isSome) E3 encBool :=
    ComputableInPolyTime.bool_not.comp ((computable_signReqSub m).comp
      ((ComputableInPolyTime.fst (jucRealNetPort m).reply encBits).comp
        (ComputableInPolyTime.snd (encProd E2 R) R))).optionIsSome
  have hcs1 : ComputableInPolyTime
      (fun w : (((PlainArg × JucRoutedR × List Bool) × List Bool) × (JucRoutedR × List Bool)) ×
          (JucRoutedR × List Bool) =>
        if (signRequest (subReply w.2.1)).isNone then 0 else plainArgLen w.1.1.1.1)
      E3 encUnary :=
    (ComputableInPolyTime.ite hnone1 (.const 0) (computable_plainArg_cs0.comp hf3)).of_enc_eq
      fun w => by cases signRequest (subReply w.2.1) <;> rfl
  let f (a : ((PlainArg × JucRoutedR × List Bool) × List Bool) × JucRoutedR × List Bool)
      (c : JucRoutedR × List Bool) : List Bool × List Bool :=
    let cs' := if (signRequest (subReply c.1)).isNone then 0 else plainArgLen a.1.1.1
    ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
      plainPackWord m S a.1.1.1.1.secParam a.1.1.1.1.corrupted c.2
        (encProd encBits encBits (plainArgKeys a.1.1.1)) cs')
  have hdelPack : ComputableInPolyTime (fun p => f p.1 p.2) E3 (encProd encBits encBits) :=
    (computable_packPlain m S (computable_plainArg_p.comp hf3)
      (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      (computable_plainArg_keys.encoding_comp.comp hf3) hcs1).of_enc_eq fun _ => rfl
  exact hpoll1Step.map_with (f := f) hdelPack

private theorem isOraclePPTOn_plain_tickSign_del (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    let R := encProd (jucRealNetPort m).reply encBits
    let E2 := encProd (encProd encPlainArg R) encBits
    IsOraclePPTOn E2 (encProd encBits encBits) (fun x => plainTickSignDel m S x.1 x.2) := by
  intro R E2
  have hp2 := computable_plainTickSign_p2 m
  have hdelQ := computable_liftBack m
    (encSigBackQ_deliverSign_polyTime (ComputableInPolyTime.snd (encProd encPlainArg R) encBits))
  have hdelStep := isOraclePPTOn_jcStep m hp2 hdelQ
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst (encProd encPlainArg R) encBits)))
  exact hdelStep.bind_with (second := plainTickSignPoll m S)
    (isOraclePPTOn_plain_tickSign_poll m S)

private noncomputable def plainTickSignBranch (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (x : PlainArg) (a : JucRoutedR × List Bool) : WordOracleComp Unit (List Bool × List Bool) :=
  if ((signRequest (subReply a.1)).isSome &&
      decide (((signRequest (subReply a.1)).getD []).length + 1 ≤ plainArgLen x)) then
    ProbOracleComp.sample (S.sign (clampWord (keyBound S x.1.secParam) (plainArgKeys x).2)
      ((signRequest (subReply a.1)).getD [])) >>= plainTickSignDel m S (x, a)
  else
    pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
      plainPackWord m S x.1.secParam x.1.corrupted a.2
        (encProd encBits encBits (plainArgKeys x)) (plainArgLen x))

private theorem isOraclePPTOn_plain_tickSign (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickSign)))) x.2.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hmsg : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool => (signRequest (subReply a.2.1)).getD [])
      (encProd encPlainArg R) encBits :=
    (ComputableInPolyTime.optionGetD encBits).comp
      (((computable_signReqSub m).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _))).prod (ComputableInPolyTime.const []))
  have hmlen : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool =>
        ((signRequest (subReply a.2.1)).getD []).length + 1)
      (encProd encPlainArg R) encUnary := by
    have := ComputableInPolyTime.length_bits.comp hmsg; fun_prop
  have hcond := ((computable_signReqSub m).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))).optionIsSome.bool_and'
    (hmlen.unary_le' (computable_plainArg_cs0.comp (ComputableInPolyTime.fst _ _)))
  have hsk := computableInPolyTime_clampWord
    ((computable_keyBound S).comp (computable_plainArg_sec.comp
      (ComputableInPolyTime.fst encPlainArg R)))
    ((ComputableInPolyTime.snd _ _).comp
      (computable_plainArg_keys.comp (ComputableInPolyTime.fst encPlainArg R)))
  have hfbr : IsOraclePPTOn (encProd encPlainArg R) (encProd encBits encBits)
      (fun p => plainTickSignBranch m S p.1 p.2) :=
    IsOraclePPTOn.cond hcond
      (((S.isPPTOn_sign_comp hsk hmsg).isOraclePPTOn (Operation := Unit)).bind_with
        (second := plainTickSignDel m S) (isOraclePPTOn_plain_tickSign_del m S))
      (isOraclePPTOn_plain_keep m S)
  exact ((isOraclePPTOn_jcStep m computable_plainArg_p
      (ComputableInPolyTime.const (.inr (.inr (.inr .pollSign))))
      computable_plainArg_jc0).bind_with (second := plainTickSignBranch m S) hfbr).congr
      fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [wordHandle, jucSigPlainDummySim, plainSimCodec, plainSimDec,
      plainTickSignBranch, plainArgKeys, plainArgLen, StateT.run, ProbOracleComp.lowerWith]
    have hqdec : (WordInterface.net (jucSigPlainNetPort m)).decodeQuery ()
        ((jucSigPlainNetPort m).query (.inr (.inr (.inr .tickSign)))) =
        .inr (.inr (.inr .tickSign)) :=
      (jucSigPlainNetPort m).queryDecoder.decode_enc (.inr (.inr (.inr .tickSign)))
    rw [hqdec]
    dsimp only [jucSigPlainDummySim, StateT.run]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    cases signRequest (subReply a.1) with
    | none =>
      dsimp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact pure_eq_map_simulate_pure _ _ _ rfl
    | some msg =>
      dsimp only
      by_cases hle : msg.length + 1 ≤ (undelimit (dropDelimited x.2.2)).length
      · simp only [hle, ↓reduceIte, Bool.and_self, Option.isSome_some, Option.getD_some,
          decide_true]
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, map_bind]
        refine bind_congr fun sig => ?_
        dsimp only [plainTickSignDel]
        rw [jucSimCodec_decode_enc m x.1.secParam x.1.corrupted a.2]
        refine simulate_bind_map_congr _ _ _ _ _ _ fun b => ?_
        dsimp only [plainTickSignPoll]
        rw [jucSimCodec_decode_enc m x.1.secParam x.1.corrupted b.2]
        exact map_map_eq_simulate_bind_pure _ _ _ _ _ _ fun _ => rfl
      · simp only [hle, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
          Option.getD_some, decide_false]
        exact pure_eq_map_simulate_pure _ _ _ rfl

private noncomputable def plainTickVerifyBranch (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (x : PlainArg) (a : JucRoutedR × List Bool) : WordOracleComp Unit (List Bool × List Bool) :=
  if (verifyRequest (subReply a.1)).isSome then
    let trip := (verifyRequest (subReply a.1)).getD ([], [], [])
    (fun c : JucRoutedR × List Bool =>
      ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
        plainPackWord m S x.1.secParam x.1.corrupted c.2
          (encProd encBits encBits (plainArgKeys x)) (plainArgLen x))) <$>
    ((fun y => (y.1, ((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).enc y.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound
        (((jucSigSim m x.1.secParam x.1.corrupted).handle
          (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run
          (((jucSigSimCertificate m).codec x.1.secParam x.1.corrupted).decode a.2)))
  else
    pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
      plainPackWord m S x.1.secParam x.1.corrupted a.2
        (encProd encBits encBits (plainArgKeys x)) (plainArgLen x))

private theorem isOraclePPTOn_plain_tickVerify (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickVerify)))) x.2.2) := by
  let R := encProd (jucRealNetPort m).reply encBits
  have hp1 := computable_plainArg_p.comp (ComputableInPolyTime.fst encPlainArg R)
  have hv : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool => verifyRequest (subReply a.2.1))
      (encProd encPlainArg R) (encOption encSigVerifyTriple) :=
    (computable_verifyReqSub m).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encPlainArg _))
  have htrip : ComputableInPolyTime
      (fun a : PlainArg × JucRoutedR × List Bool =>
        (verifyRequest (subReply a.2.1)).getD ([], [], []))
      (encProd encPlainArg R) encSigVerifyTriple :=
    (ComputableInPolyTime.optionGetD _).comp (hv.prod (ComputableInPolyTime.const ([], [], [])))
  have hrest := (ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp htrip
  have hok := S.computableInPolyTime_verify_comp
    ((ComputableInPolyTime.fst _ _).comp htrip)
    ((ComputableInPolyTime.fst _ _).comp hrest)
    ((ComputableInPolyTime.snd _ _).comp hrest)
  have hdelQ := computable_liftBack m (encSigBackQ_deliverVerify_polyTime hok)
  have hdel := (isOraclePPTOn_jcStep m hp1 hdelQ
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encPlainArg R))).map_with
    (f := fun (a : PlainArg × JucRoutedR × List Bool) (c : JucRoutedR × List Bool) =>
      ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
        plainPackWord m S a.1.1.secParam a.1.1.corrupted c.2
          (encProd encBits encBits (plainArgKeys a.1)) (plainArgLen a.1)))
    ((computable_packPlain m S (hp1.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.const (.inr (.inr (.inr ()))))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      (computable_plainArg_keys.encoding_comp.comp ((ComputableInPolyTime.fst encPlainArg R).comp
        (ComputableInPolyTime.fst _ _)))
      (computable_plainArg_cs0.comp ((ComputableInPolyTime.fst encPlainArg R).comp
        (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => rfl)
  have hbrV : IsOraclePPTOn (encProd encPlainArg R) (encProd encBits encBits)
      (fun p => plainTickVerifyBranch m S p.1 p.2) :=
    IsOraclePPTOn.cond hv.optionIsSome hdel (isOraclePPTOn_plain_keep m S)
  exact ((isOraclePPTOn_jcStep m computable_plainArg_p
      (ComputableInPolyTime.const (.inr (.inr (.inr .pollVerify))))
      computable_plainArg_jc0).bind_with (second := plainTickVerifyBranch m S) hbrV).congr
      fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [wordHandle, WordInterface.net, jucSigPlainDummySim, plainSimCodec,
      plainTickVerifyBranch, plainArgKeys, plainArgLen, StateT.run, ProbOracleComp.lowerWith]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    cases verifyRequest (subReply a.1) with
    | none =>
      dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact pure_eq_map_simulate_pure _ _ _ rfl
    | some trip =>
      dsimp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
      rw [jucSimCodec_decode_enc m x.1.secParam x.1.corrupted a.2]
      exact map_map_eq_simulate_bind_pure _ _ _ _ _ _ fun _ => rfl

private theorem length_sigBack_signPending_le (w msg : List Bool)
    (h : sigBackPort.replyDecoder.decode w = .signPending (some msg)) :
    msg.length ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · cases h
  · cases a <;> cases h
  · cases a <;> cases b <;> cases h
  · cases a <;> cases b <;> cases c
    case true.false.true | true.false.false =>
      dsimp [sigBackPort, decSigBackR, Decoder.sum, Decoder.option, Decoder.bits,
        Decoder.mapEquiv, sigBackREquiv] at h
      cases h; simp only [List.tail_cons, List.length_cons]; omega
    all_goals cases h

private theorem sigRoutedCall_verifier_pendingSign_none (C : Finset (Fin 2)) (x : SigInput)
    {e : SigState} (he : e.pendingSign = none) :
    (sigRoutedCall C 1 x e).2.pendingSign = none := by
  by_cases hc : (1 : Fin 2) ∈ C
  · simp only [sigRoutedCall, hc, ↓reduceIte, he]
  · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
      simp only [sigRoutedCall, hc, ↓reduceIte, fsigOnInput, SigSlots.onInput,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, SigSlots.onVerifier, he]
    split_ifs <;> first | rfl | exact he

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
            simp only [tagSession, List.length_append, List.length_replicate,
              List.length_cons]
            omega
          · simp only [hvk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, he, reduceCtorEq] at hm
      · by_cases hc : (0 : Fin 2) ∈ p.corrupted <;> simp [hc, he] at hm
    · cases hr' : jucReported ((jucIdealNetPort m).replyDecoder.decode (List.take p.replyBound w))
      · simp [hr', he] at hm
      · simp [hr', sigRoutedCall_verifier_pendingSign_none p.corrupted _ he] at hm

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
      by_cases hc : (0 : Fin 2) ∈ p.corrupted
      · simp [sigRoutedCall, hc, he] at hm
      · simp only [sigRoutedCall, hc, ↓reduceIte, fsigOnInput, SigSlots.onInput,
          SigSlots.onSigner, he] at hm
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
      · have h0 := sigRoutedCall_verifier_pendingSign_none (∅ : Finset (Fin 2)) x he
        simp only [sigRoutedCall, Finset.notMem_empty, ↓reduceIte] at h0
        simp [sigRoutedNet_inl, hc, h0] at hm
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

private theorem plainDummySim_zeroNet_step_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (ql : ℕ) (sq : RoutedNetQ 2 SigInput SigBackQ)
    (st : JucPlainSimState) (z : JucRoutedR × SigState)
    (hz : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle (.inr (.inr sq))).run
        st.sigState)))
    (hql : ((jucRealNetPort m).query (.inr (.inr sq))).length + 1 ≤
      keyBound S p.secParam + signBound S p.secParam (ql + p.replyBound + m) + 32) :
    ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc { st with sigState := z.2 }).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql := by
  have ⟨_, hz0⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted sq _ z hz
  have ⟨_, hs⟩ := jucK_step m ⟨p.secParam, 0, p.corrupted⟩ _ st.sigState z hz0
  dsimp only at hs
  have hkm : 4 * (jucK m ⟨p.secParam, 0, p.corrupted⟩ *
      (((jucRealNetPort m).query (.inr (.inr sq))).length + 1)) ≤
      4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam + signBound S p.secParam (ql + p.replyBound + m) + 32) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted) hql
  have hrep : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length = 3 := rfl
  simp only [hrep, length_plainSimCodec, plainStepAdd] at hkm ⊢; omega

private theorem plainDummySim_step_fwd_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (st : JucPlainSimState)
    (hq : ((jucRealNetPort m).query (plainFwdQ q)).length = ((jucSigPlainNetPort m).query q).length)
    (y : JucPlainRoutedR × JucPlainSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (do
        let (r0, e0) ← ((jucSigSim m p.secParam p.corrupted).handle
          (.inr (.inr (.inr .pollSign)))).run st.sigState
        let (r, e1) ← ((jucSigSim m p.secParam p.corrupted).handle (plainFwdQ q)).run e0
        let (r1, e2) ← ((jucSigSim m p.secParam p.corrupted).handle
          (.inr (.inr (.inr .pollSign)))).run e1
        let cs' := if (signRequest (subReply r0)).isNone then
            optSignLen (signRequest (subReply r1))
          else st.pendingSignLen
        return (plainFwdR r, { st with sigState := e2, pendingSignLen := cs' })))) :
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length := by
  obtain ⟨z, hz, hy2⟩ := mem_support_simulate_bind (mem_support_pollSign_bind m p st.sigState _ hy)
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure (mem_support_pollSign_bind m p z.2 _ hy2)
  have ⟨hr, hs⟩ := jucK_step m p (plainFwdQ q) st.sigState z hz
  rw [hq] at hr hs
  have hkm0 : 4 * (jucK m p * (((jucSigPlainNetPort m).query q).length + 1)) ≤
      4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left (4 * jucK m p) (by omega)
  have hr' := length_plainFwdR_le m z.1
  rw [length_plainSimCodec, length_plainSimCodec]
  dsimp only [plainStepAdd, subReply, signRequest]
  refine ⟨by omega, ?_⟩
  cases he : st.sigState.pendingSign with
  | some _ => simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]; omega
  | none =>
    cases hzp : z.2.pendingSign with
    | none => simp only [Option.isNone_none, ↓reduceIte, optSignLen, sigPot]; omega
    | some msg =>
      have hml := jucSigSim_fwd_pendingSign_le m p q st.sigState he z msg hz hzp
      have hsm := signBound_mono S p.secParam hml
      have hkm : 4 * jucK0 m p.secParam p.corrupted * (signBound S p.secParam msg.length + 16) ≤
          4 * jucK0 m p.secParam p.corrupted *
            (keyBound S p.secParam +
              signBound S p.secParam (((jucSigPlainNetPort m).query q).length + p.replyBound + m) +
                32) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [Option.isNone_none, ↓reduceIte, optSignLen, sigPot,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      omega

private theorem plainDummySim_step_tickSign_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (st : JucPlainSimState) (y : JucPlainRoutedR × JucPlainSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
        (.inr (.inr (.inr .tickSign)))).run st))) :
    let ql := ((jucSigPlainNetPort m).query (.inr (.inr (.inr .tickSign)))).length
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql := by
  intro ql
  have hrep : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length = 3 := rfl
  have hnoop : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())) : JucPlainRoutedR)).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc st).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql := by
    simp only [hrep, length_plainSimCodec, plainStepAdd]
    omega
  dsimp only [jucSigPlainDummySim, StateT.run] at hy
  replace hy := mem_support_pollSign_bind m p st.sigState _ hy
  dsimp only [subReply, signRequest] at hy
  cases he : st.sigState.pendingSign with
  | none =>
    simp only [he] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact hnoop
  | some msg =>
    simp only [he] at hy
    split_ifs at hy with hle
    · obtain ⟨sig, hsig, hy'⟩ := mem_support_simulate_sample_bind hy
      obtain ⟨z, hz, hy''⟩ := mem_support_simulate_bind hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure (mem_support_pollSign_bind m p z.2 _ hy'')
      have ⟨hz_eq, hz0⟩ :=
        jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted _ st.sigState z hz
      have he' : z.2 = (sigRoutedNet p.corrupted (.inr (.deliverSign sig)) st.sigState).2 :=
        congrArg Prod.snd hz_eq
      dsimp only [subReply, signRequest]
      rw [hrep]
      by_cases hacc : st.sigState.acceptsSig msg sig
      · have hpnone : z.2.pendingSign = none := by
          simp only [he', sigRoutedNet_inr, fsigOnBackdoor, he, hacc, ↓reduceIte]
        simp only [hpnone, Option.isNone_none, ↓reduceIte]
        have hsl := (sign_le_signBound S (length_clampWord_le _ _)
          ((ProbOracleComp.support_sample _).subset hsig)).trans
          (signBound_mono S p.secParam (show msg.length ≤ st.pendingSignLen - 1 by omega))
        have ⟨_, hs⟩ := jucK_step m ⟨p.secParam, 0, p.corrupted⟩ _ st.sigState z hz0
        dsimp only at hs
        have hql : ((jucRealNetPort m).query (.inr (.inr (.inr (.deliverSign sig))))).length + 1 ≤
            signBound S p.secParam (st.pendingSignLen - 1) + 16 := by
          change sig.length + 7 + 1 ≤ _
          omega
        have hkm : 4 * (jucK m ⟨p.secParam, 0, p.corrupted⟩ *
            (((jucRealNetPort m).query (.inr (.inr (.inr (.deliverSign sig))))).length + 1)) ≤
            sigPot m S p.secParam p.corrupted st.pendingSignLen := by
          rw [← mul_assoc]
          dsimp only [sigPot]
          simp only [show st.pendingSignLen ≠ 0 by omega, ↓reduceIte]
          exact Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted) hql
        simp only [length_plainSimCodec, plainStepAdd, sigPot] at hkm ⊢
        split_ifs at hkm ⊢ <;> omega
      · have hstay : z.2 = st.sigState := by
          simp only [he', sigRoutedNet_inr, fsigOnBackdoor, he, hacc, Bool.false_eq_true,
            ↓reduceIte]
          rfl
        simp only [hstay, he, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          length_plainSimCodec, plainStepAdd]
        omega
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact hnoop

private theorem plainDummySim_step_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (st : JucPlainSimState)
    (y : JucPlainRoutedR × JucPlainSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle q).run st))) :
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length := by
  rcases q with pr | jn | (pr | tk)
  · exact plainDummySim_step_fwd_le m S p (.inl pr) st rfl y hy
  · exact plainDummySim_step_fwd_le m S p (.inr (.inl jn)) st rfl y hy
  · exact plainDummySim_step_fwd_le m S p (.inr (.inr (.inl pr))) st rfl y hy
  · cases tk with
    | tickKeyGen =>
      dsimp only [jucSigPlainDummySim, StateT.run, ProbOracleComp.lowerWith] at hy
      obtain ⟨z, hz, hy'⟩ := mem_support_simulate_bind hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      refine plainDummySim_zeroNet_step_le m S p _ _ st z hz ?_
      have := length_clampWord_le (keyBound S p.secParam) st.pk
      change (clampWord (keyBound S p.secParam) st.pk).length + 5 + 1 ≤ _; omega
    | tickSign => exact plainDummySim_step_tickSign_le m S p st y hy
    | tickVerify =>
      dsimp only [jucSigPlainDummySim, StateT.run] at hy
      have hpv : (jucSigSim m p.secParam p.corrupted).handle
          (.inr (.inr (.inr .pollVerify))) st.sigState =
          pure (.inr (.inr (.inr (.verifyPending st.sigState.pendingVerify))), st.sigState) := rfl
      rw [hpv, ProbOracleComp.lowerWith] at hy
      replace hy := mem_support_simulate_pure_bind hy
      dsimp only [subReply, verifyRequest] at hy
      cases he : st.sigState.pendingVerify with
      | none =>
        simp only [he] at hy; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        have hrep : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length = 3 := rfl
        dsimp only; rw [hrep]; simp only [length_plainSimCodec, plainStepAdd]; omega
      | some trip =>
        rcases trip with ⟨pk, msg, sig⟩
        simp only [he] at hy
        obtain ⟨z, hz, hy'⟩ := mem_support_simulate_bind hy
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
        refine plainDummySim_zeroNet_step_le m S p _ _ st z hz ?_
        have hql : ((jucRealNetPort m).query (.inr (.inr (.inr
            (.deliverVerify (S.verify pk msg sig)))))).length + 1 ≤ 16 := by
          cases S.verify pk msg sig <;>
            (simp only [jucRealNetPort, WordPort.sum, sigBackPort, encSum_inr, List.length_cons];
              decide)
        omega

private theorem isPPTOn_plainSim_init (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (plainSimCodec m S p.secParam p.corrupted).enc <$>
        (jucSigPlainDummySim m S p.secParam p.corrupted).init) := by
  have hjc : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
      ((jucSigSimCertificate m).codec p.secParam p.corrupted).enc <$>
        (jucSigSim m p.secParam p.corrupted).init) := (jucSigSimCertificate m).init
  have hk : IsPPTOn (encProd (encPPTParam 2) encBits) (encProd encBits encBits)
      (fun x : PPTParam 2 × List Bool => S.keyGen x.1.secParam) :=
    S.isPPTOn_keyGen_comp (by fun_prop)
  have hpack : ComputableInPolyTime
      (fun y : (PPTParam 2 × List Bool) × (List Bool × List Bool) =>
        plainPackWord m S y.1.1.secParam y.1.1.corrupted y.1.2 (encProd encBits encBits y.2) 0)
      (encProd (encProd (encPPTParam 2) encBits) (encProd encBits encBits)) encBits :=
    ((((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _).encoding_comp).encoding_comp.prod
      (ComputableInPolyTime.const (encOut := encBits)
        (encProd encUnary encUnary (0, 0)))).encoding_comp
  exact (hjc.bind_with (second := fun p jcW =>
      (fun k => plainPackWord m S p.secParam p.corrupted jcW (encProd encBits encBits k) 0) <$>
        S.keyGen p.secParam) (hk.map_with hpack)).congr fun p => by
    simp only [jucSigPlainDummySim, jucSigSim, plainSimCodec, plainPackWord, sigPot,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_bind, PMF.pure_map, encProd_apply]
    exact (PMF.bind_pure_comp _ _).symm

private theorem isOraclePPTOn_plainSim_handle (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S) x.1 x.2.1 x.2.2) := by
  let tag : JucPlainRoutedQ m → Unit ⊕ SigNetQ :=
    Sum.elim (fun _ => .inl ()) (Sum.elim (fun _ => .inl ())
      (Sum.elim (fun _ => .inl ()) Sum.inr))
  have : Finite SigNetQ := Finite.of_equiv (Unit ⊕ Unit ⊕ Unit) sigNetQEquiv.symm
  have hw : ComputableInPolyTime (fun x : PlainArg => x.2.1.2) encPlainArg encBits := by
    unfold encPlainArg encHandlerCall; fun_prop
  have htag_aux : ComputableInPolyTime tag
      (jucSigPlainNetPort m).query (encSum encUnit sigTickPort.query) :=
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const (.inl ()))
      (ComputableInPolyTime.sumElim (ComputableInPolyTime.const (.inl ()))
        (ComputableInPolyTime.sumElim (ComputableInPolyTime.const (.inl ()))
          (ComputableInPolyTime.sumInr _ _)))).of_enc_eq
      fun q => by rcases q with _ | _ | (_ | _) <;> rfl
  have htag := htag_aux.comp ((jucSigPlainNetPort m).queryDecoder.computableInPolyTime.comp hw)
  have hticks (tk : SigNetQ) :
      IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
        wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
          (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
          x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr tk)))) x.2.2) := by
    cases tk with
    | tickKeyGen => exact isOraclePPTOn_plain_tickKeyGen m S
    | tickSign => exact isOraclePPTOn_plain_tickSign m S
    | tickVerify => exact isOraclePPTOn_plain_tickVerify m S
  refine (IsOraclePPTOn.finite_cases (branch := fun (t : Unit ⊕ SigNetQ) (x : PlainArg) =>
    match t with
    | .inl _ =>
      let jc := (jucSigSimCertificate m).codec x.1.secParam x.1.corrupted
      let fq := plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.2.1.2)
      (fun y => ((jucSigPlainNetPort m).reply y.1,
        (plainSimCodec m S x.1.secParam x.1.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.1.replyBound (do
          let (r0, e0) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run (jc.decode (undelimit (undelimit x.2.2)))
          let (r, e1) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle fq).run e0
          let (r1, e2) ← ((jucSigSim m x.1.secParam x.1.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run e1
          let cs' := if (signRequest (subReply r0)).isNone then
              optSignLen (signRequest (subReply r1))
            else plainArgLen x
          return (plainFwdR r, ⟨e2, (plainArgKeys x).1, (plainArgKeys x).2, cs'⟩))
    | .inr tk =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.1 ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr tk)))) x.2.2)
    htag fun | .inl _ => isOraclePPTOn_plain_fwd m S | .inr tk => hticks tk
    ).congr fun x _ o t' => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t')
      dsimp only [Function.comp_def, wordHandle, WordInterface.net]
      rcases hq : (jucSigPlainNetPort m).queryDecoder.decode x.2.1.2 with p | jn | (p | tk)
      · rfl
      · rfl
      · rfl
      · dsimp only [tag, Sum.elim_inr]
        rw [(jucSigPlainNetPort m).queryDecoder.decode_enc]
        rfl

private theorem computable_plainSim_normalize (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      (plainSimCodec m S x.1.secParam x.1.corrupted).enc
        ((plainSimCodec m S x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 2) encBits) encBits := by
  have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1)
      (encProd (encPPTParam 2) encBits) (encPPTParam 2) := ComputableInPolyTime.fst _ _
  have huu : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => undelimit (undelimit x.2))
      (encProd (encPPTParam 2) encBits) encBits := by fun_prop
  have hdu : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => dropDelimited (undelimit x.2))
      (encProd (encPPTParam 2) encBits) encBits := by fun_prop
  have hjc := (jucSigSimCertificate m).normalize.comp (hp.prod huu)
  have hk :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.encoding_comp.comp hdu
  have hcs : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => (undelimit (dropDelimited x.2)).length)
      (encProd (encPPTParam 2) encBits) encUnary := by fun_prop
  have hpot := (computable_sigPot m S).comp (hp.prod hcs)
  exact (((hjc.prod hk).encoding_comp).prod ((hcs.prod hpot).encoding_comp)).encoding_comp

private theorem polyBounded_plainSim_growth (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    PolyBounded (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => plainStepAdd m S x.1
        ((jucSigPlainNetPort m).query
          ((jucSigPlainNetPort m).queryDecoder.decode x.2)).length) := by
  have hql : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      ((jucSigPlainNetPort m).query ((jucSigPlainNetPort m).queryDecoder.decode x.2)).length)
      (encProd (encPPTParam 2) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((jucSigPlainNetPort m).queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd _ _))
  have h := computable_plainStepAdd m S (ComputableInPolyTime.fst (encPPTParam 2) encBits) hql
  simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
    h.polyBounded_length

private theorem plainSim_preserve (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (req : Unit × List Bool) (s : JucPlainSimState) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S) p req
        ((plainSimCodec m S p.secParam p.corrupted).enc s))) :
    res.2.length ≤ ((plainSimCodec m S p.secParam p.corrupted).enc s).length +
      plainStepAdd m S p
        ((jucSigPlainNetPort m).query
          ((jucSigPlainNetPort m).queryDecoder.decode req.2)).length := by
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  replace hy := (congrArg (fun st : JucPlainSimState =>
    y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
        ((WordInterface.net (jucSigPlainNetPort m)).decodeQuery req.1 req.2)).run st)))
    ((plainSimCodec m S p.secParam p.corrupted).decode_enc s)).mp hy
  exact (plainDummySim_step_le m S p _ s y hy).2

private noncomputable def jucSigPlainDummySimCert (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    PPTCertificate (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
      (WordInterface.net (jucSigPlainNetPort m)) where
  codec := plainSimCodec m S
  init := isPPTOn_plainSim_init m S
  handle := isOraclePPTOn_plainSim_handle m S
  normalize := computable_plainSim_normalize m S
  growth p w := plainStepAdd m S p
    ((jucSigPlainNetPort m).query ((jucSigPlainNetPort m).queryDecoder.decode w)).length
  growth_poly := polyBounded_plainSim_growth m S
  preserve := plainSim_preserve m S

/-- Internal strict-PPT certificate (consumed by `Realize`): `jucSigPlainDummySim m S` is
locally strict-PPT on lowered links (bounding encoded state and reply prefix per activation; not
an unconditional raw ideal-side `ReplyCap` or whole-closed-execution `IsPPT` theorem). -/
theorem JucPlainInternal.isPPT_jucSigPlainDummySim (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    (jucSigPlainDummySim m S).IsPPT (jucIdealNetPort m) (jucSigPlainNetPort m) :=
  ⟨jucSigPlainDummySimCert m S⟩

/-- Internal strict-PPT certificate (consumed by `Realize`): composing `jucSigPlainDummySim m S`
with any `SteadyAdversaryAdmissible` adversary `A` yields a locally strict-PPT simulator on lowered
links via `PPTCertificate.isPPT_comp_of_steady_budget` (not an unconditional raw ideal-side
`ReplyCap` or whole-closed-execution `IsPPT` theorem). -/
theorem JucPlainInternal.isPPT_compSim_plainDummySim (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A) :
    (compSim (jucSigPlainDummySim m S) A).IsPPT (jucIdealNetPort m) control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  let Keff (p : PPTParam 2) (w : List Bool) : ℕ :=
    plainStepAdd m S p (budget p w) + 12 * jucK m p
  have hKeff : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => Keff x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have hadd := computable_plainStepAdd m S (ComputableInPolyTime.fst (encPPTParam 2) encBits)
      hbudget
    have hk := (computable_jucK m).comp (ComputableInPolyTime.fst (encPPTParam 2) encBits)
    unfold Keff; fun_prop
  refine a.isPPT_comp_of_steady_budget (jucSigPlainDummySimCert m S) hsteady budget Keff hbudget
    hKeff (fun p req s => hsends p req.2 s) fun p w q s y hql hy => ?_
  have ⟨h1, h2⟩ := plainDummySim_step_le m S p q s y hy
  have hle : ((jucSigPlainNetPort m).query q).length ≤ budget p w := Nat.le_of_succ_le hql
  have hsm := signBound_mono S p.secParam (show
    ((jucSigPlainNetPort m).query q).length + p.replyBound + m ≤ budget p w + p.replyBound + m
    by omega)
  have hadd_le : plainStepAdd m S p ((jucSigPlainNetPort m).query q).length ≤
      Keff p w * (((jucSigPlainNetPort m).query q).length + 1) := by
    have h4 : 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) ≤
        (4 * jucK m p + 12 * jucK m p) * (((jucSigPlainNetPort m).query q).length + 1) := by
      have : 4 * (((jucSigPlainNetPort m).query q).length + 4) ≤
          16 * (((jucSigPlainNetPort m).query q).length + 1) := by omega
      have := Nat.mul_le_mul_left (jucK m p) this; linarith
    have hk0 : 4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam +
          signBound S p.secParam (((jucSigPlainNetPort m).query q).length + p.replyBound + m) +
            32) ≤
        4 * jucK0 m p.secParam p.corrupted *
          (keyBound S p.secParam + signBound S p.secParam (budget p w + p.replyBound + m) + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4j : 4 * jucK m p ≤ 4 * jucK m p * (budget p w + 4) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hK_ge : 4 * jucK m p + 12 * jucK m p ≤ Keff p w := by
      dsimp only [Keff, plainStepAdd]; omega
    have hmul : (4 * jucK m p + 12 * jucK m p) * ((jucSigPlainNetPort m).query q).length ≤
        Keff p w * ((jucSigPlainNetPort m).query q).length :=
      Nat.mul_le_mul_right _ hK_ge
    have hK_split := Nat.mul_add_one (Keff p w) ((jucSigPlainNetPort m).query q).length
    have h4_split := Nat.mul_add_one (4 * jucK m p + 12 * jucK m p)
      ((jucSigPlainNetPort m).query q).length
    dsimp only [Keff, plainStepAdd] at hK_ge hmul hK_split ⊢
    omega
  exact ⟨h1.trans (Nat.add_le_add_left hadd_le _), h2.trans (Nat.add_le_add_left hadd_le _)⟩

end PlainDummySim

end Cslib.Crypto.Protocols.UC
