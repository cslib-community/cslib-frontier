/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BlindSchnorr
public import CslibFrontier.Crypto.Protocols.FROST
public import CslibFrontier.Crypto.Protocols.MuSig
public import CslibFrontier.Crypto.Protocols.Signatures.Unified.Core
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Unified Blind, Multi-, and Threshold Signature Protocols

Canonical library wiring, checked negative attack witnesses, and concrete finite-field non-vacuity
witnesses for the unified blind, multi-, and threshold signature interfaces defined in
`CslibFrontier.Crypto.Protocols.Signatures.Unified.Core` (downstream computational reductions
tracked in `#18079`).

## Main definitions

* **Canonical library wiring:** `blindSchnorrBlindSignature`
  (`CslibFrontier.Crypto.Protocols.BlindSchnorr`), `musig2MultiSignature`
  (`CslibFrontier.Crypto.Protocols.MuSig`), and `frostThresholdSignature` / `frostBadShares`
  (`CslibFrontier.Crypto.Protocols.FROST`, `Shamir.Params`).
* **Negative attack targets & adversaries:** `naiveMultiSig`, `naiveRogueKeyAdversary`,
  `frostNonceReuseExtractor`, `frostNonceReuseKeyRecoveryExperiment`,
  `frostEffectiveNonceCollisionExperiment`, and `frostThresholdViolationAdversary`.

## Main results

* **Blind Schnorr:** `blindSchnorrBlindSignature_correct`,
  `blindSchnorrBlindSignature_prob_correct`, `blindSchnorrBlindSignature_toSignatureScheme_correct`,
  `blindSchnorrBlindSignature_blindness_eval_eq`,
  `blindSchnorrBlindSignature_blindness_advantage_zero`, and `blindSchnorrBlindSignature_blindness`.
* **MuSig2:** `musig2MultiSignature_verifyPartial_honest`,
  `musig2MultiSignature_aggregate_correct`, `musig2MultiSignature_honest_prob_one`, and single-fault
  `musig2MultiSignature_identifiable_abort`.
* **FROST:** `frostThresholdSignature_correct`, `frostThresholdSignature_honest_prob_one`,
  `frostThresholdSignature_identifiableAbort`, and `frostThresholdSignature_singleFault_blame`.
* **Checked negative attack & boundary witnesses:** rogue-key cancellation
  (`naiveMultiSig_rogueKey_attack_advantage_one`,
  `naiveMultiSig_twoParty_rogueKey_attack_advantage_one`, exact `= 1`), FROST nonce-reuse and
  effective-nonce-collision key recovery (`frost_nonceReuse_keyRecovery_advantage_one`,
  `frost_effectiveNonceCollision_advantage_one`, exact `= 1`), FROST threshold-violation boundary
  (`frost_thresholdViolation_forgery_advantage_one` `= 1` vs.
  `frost_thresholdViolation_rejected_under_strict_guard` `= 0`), and concrete `ZMod 7` / `ZMod 11`
  non-vacuity checks.

## Scope

`frostThresholdSignature` wires `CslibFrontier.Crypto.Protocols.FROST` directly; word-level
`CslibFrontier.Crypto.Computational.FROST.Scheme` shares that same `FROST` algebraic core without
importing Turing-machine dependencies into this protocol-interface module. Computational ROM / AGM
forking reductions (OMDL, ROS, interactive EUF-CMA) are out of scope for this module and tracked in
`#18079`.

## References

* RFC 9591, *The Flexible Round-Optimized Schnorr Threshold (FROST) Protocol for Two-Round Schnorr
  Signatures*, Sections 4–6 (<https://www.rfc-editor.org/rfc/rfc9591.html>).
* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020.
* J. Nick, T. Ruffing, Y. Seurin, *MuSig2: Simple Two-Round Schnorr Multi-Signatures*, CRYPTO 2021.
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapters 13 and 22.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Signatures

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### 6. Canonical Wiring: Blind Schnorr as `BlindSignature` -/

section BlindSchnorrWiring

variable {q : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Canonical `BlindSignature` instance wiring `Cslib.Crypto.Protocols.BlindSchnorr` directly. -/
noncomputable def blindSchnorrBlindSignature [NeZero q] (g : G) (H : G → M → ZMod q) :
    BlindSignature G (ZMod q) M G (ZMod q) (ZMod q) (ZMod q) (BlindSchnorr.BlindFactor q)
      (BlindSchnorr.Sig G q) where
  keyGen := do let sk ← $ᵗ ZMod q; return ⟨sk • g, sk⟩
  signerCommit _sk := do let k ← $ᵗ ZMod q; return ⟨k, k • g⟩
  userBlind pk m R := do
    let bf ← $ᵗ BlindSchnorr.BlindFactor q
    return ⟨bf, BlindSchnorr.blindChallenge H g pk R m bf⟩
  signerRespond sk k c' := pure (BlindSchnorr.honestResp k sk c')
  userUnblind pk _m R bf c' s' :=
    if BlindSchnorr.verifyBlind g pk R c' s' then some (BlindSchnorr.unblindSig g pk R s' bf)
    else none
  verify pk m sig := decide (BlindSchnorr.verify g H pk m sig)

/-- Verification in `blindSchnorrBlindSignature` reduces to deciding `BlindSchnorr.verify`. -/
@[simp, scoped grind =]
theorem blindSchnorrBlindSignature_verify [NeZero q] (g : G) (H : G → M → ZMod q)
    (pk : G) (m : M) (sig : BlindSchnorr.Sig G q) :
    (blindSchnorrBlindSignature g H).verify pk m sig =
      decide (BlindSchnorr.verify g H pk m sig) := rfl

/-- Correctness of the wired Blind Schnorr `BlindSignature` instance. -/
theorem blindSchnorrBlindSignature_correct [NeZero q] (g : G) (H : G → M → ZMod q) :
    (blindSchnorrBlindSignature g H).Correct := by
  intro kp hkp m res hres
  dsimp only [blindSchnorrBlindSignature] at hkp
  supp_cases hkp with ⟨sk, rfl⟩
  dsimp only [BlindSignature.honestSign, blindSchnorrBlindSignature] at hres
  supp_cases hres with ⟨cm, ⟨k, rfl⟩, bl, ⟨bf, rfl⟩, rfl⟩
  have hvb := BlindSchnorr.verifyBlind_honest g sk k
    (BlindSchnorr.blindChallenge H g (sk • g) (k • g) m bf)
  have hv := BlindSchnorr.verify_honest g H sk k m bf
  refine ⟨BlindSchnorr.unblindSig g (sk • g) (k • g)
      (BlindSchnorr.honestResp k sk (BlindSchnorr.blindChallenge H g (sk • g) (k • g) m bf)) bf,
    by simp only [hvb, ↓reduceIte], ?_⟩
  simp only [blindSchnorrBlindSignature_verify, decide_eq_true_eq]
  exact hv

/-- Honest Blind Schnorr execution accepts with exact real probability `1`. -/
theorem blindSchnorrBlindSignature_prob_correct [NeZero q] (g : G) (H : G → M → ZMod q) (m : M) :
    Pr[(blindSchnorrBlindSignature g H).correctnessExperiment m] = 1 :=
  BlindSignature.prob_correctnessExperiment_of_correct (blindSchnorrBlindSignature_correct g H) m

/-- Correctness of the induced `Cslib.Crypto.Signature.Scheme` view of Blind Schnorr. -/
theorem blindSchnorrBlindSignature_toSignatureScheme_correct [NeZero q] (g : G)
    (H : G → M → ZMod q) :
    ((blindSchnorrBlindSignature g H).toSignatureScheme (· • g)).Correct :=
  BlindSignature.toSignatureScheme_correct (blindSchnorrBlindSignature_correct g H) fun kp hkp => by
    dsimp only [blindSchnorrBlindSignature] at hkp
    supp_cases hkp with ⟨sk, rfl⟩
    rfl

private def blindSchnorrViewToTranscript {St₂ : Type} (pk : G)
    (v : BlindSchnorr.BlindnessView St₂ G q) :
    BlindSignature.BlindnessTranscript G G (ZMod q) (ZMod q) (BlindSchnorr.Sig G q) St₂ :=
  ⟨pk, v.R₀, v.R₁, v.c'₀, v.c'₁, v.st, v.s'₀, v.s'₁, v.out.map fun sp => ⟨sp.sig₀, sp.sig₁⟩⟩

private theorem releaseBlindPair_blindSchnorr (g pk R₀ R₁ : G) (c'₀ c'₁ s'₀ s'₁ : ZMod q)
    (bf₀ bf₁ : BlindSchnorr.BlindFactor q) (b : Bool) :
    BlindSignature.releaseBlindPair
        (if BlindSchnorr.verifyBlind g pk R₀ c'₀ s'₀ then
          some (BlindSchnorr.unblindSig g pk R₀ s'₀ bf₀) else none)
        (if BlindSchnorr.verifyBlind g pk R₁ c'₁ s'₁ then
          some (BlindSchnorr.unblindSig g pk R₁ s'₁ bf₁) else none) b =
      (BlindSchnorr.assembleOutput g pk R₀ R₁ c'₀ c'₁ s'₀ s'₁ bf₀ bf₁ b).map
        (fun sp => ⟨sp.sig₀, sp.sig₁⟩) := by
  simp only [BlindSchnorr.assembleOutput]
  by_cases h0 : BlindSchnorr.verifyBlind g pk R₀ c'₀ s'₀ <;>
    by_cases h1 : BlindSchnorr.verifyBlind g pk R₁ c'₁ s'₁ <;>
    cases b <;>
    simp only [h0, h1, and_self, and_false, false_and, ↓reduceIte,
      BlindSignature.releaseBlindPair, Option.map_some, Option.map_none, Bool.false_eq_true]

/-- **Unconditional Blind Schnorr blindness (exact `PMF` identity)**: delegates directly to
`BlindSchnorr.blindnessView_eq`. -/
theorem blindSchnorrBlindSignature_blindness_eval_eq [Fact q.Prime] [Fintype G]
    {St₁ St₂ : Type} (g : G) (hg : g ≠ 0) (hcard : Fintype.card G = q) (H : G → M → ZMod q)
    (A : BlindSignature.BlindnessAdversary G M G (ZMod q) (ZMod q) (BlindSchnorr.Sig G q) St₁ St₂) :
    ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A false) =
      ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A true) := by
  simp only [BlindSignature.blindnessExperiment, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ch _ => ?_
  let signer : BlindSchnorr.BlindSigner St₁ St₂ G q :=
    { commit := PMF.pure ⟨ch.state, ch.commit₀, ch.commit₁⟩
      respond := fun st c₀ c₁ =>
        (ProbComp.eval (A.respond st c₀ c₁)).map fun rp => ⟨rp.state, rp.resp₀, rp.resp₁⟩ }
  have hview (b : Bool) :
      ((ProbComp.eval ((blindSchnorrBlindSignature g H).userBlind ch.pk
          (if b then ch.msg₁ else ch.msg₀) ch.commit₀)).bind fun bl₀ =>
        (ProbComp.eval ((blindSchnorrBlindSignature g H).userBlind ch.pk
          (if b then ch.msg₀ else ch.msg₁) ch.commit₁)).bind fun bl₁ =>
          (ProbComp.eval (A.respond ch.state bl₀.challenge bl₁.challenge)).bind fun rp =>
            ProbComp.eval (A.distinguish ⟨ch.pk, ch.commit₀, ch.commit₁, bl₀.challenge,
              bl₁.challenge, rp.state, rp.resp₀, rp.resp₁,
              BlindSignature.releaseBlindPair
                ((blindSchnorrBlindSignature g H).userUnblind ch.pk
                  (if b then ch.msg₁ else ch.msg₀) ch.commit₀ bl₀.state bl₀.challenge rp.resp₀)
                ((blindSchnorrBlindSignature g H).userUnblind ch.pk
                  (if b then ch.msg₀ else ch.msg₁) ch.commit₁ bl₁.state bl₁.challenge rp.resp₁)
                b⟩)) =
      (BlindSchnorr.blindnessView g H ch.pk ch.msg₀ ch.msg₁ signer b).bind fun v =>
        ProbComp.eval (A.distinguish (blindSchnorrViewToTranscript ch.pk v)) := by
    simp only [blindSchnorrBlindSignature, BlindSchnorr.blindnessView, signer, pmf_norm,
      ProbComp.eval_uniform, releaseBlindPair_blindSchnorr, blindSchnorrViewToTranscript]
  exact (hview false).trans
    ((congrArg (fun μ => μ.bind fun v =>
        ProbComp.eval (A.distinguish (blindSchnorrViewToTranscript ch.pk v)))
      (BlindSchnorr.blindnessView_eq g hg hcard H ch.pk ch.msg₀ ch.msg₁ signer)).trans
      (hview true).symm)

/-- **Unconditional Blind Schnorr blindness (exact advantage `= 0`)**. -/
theorem blindSchnorrBlindSignature_blindness_advantage_zero [Fact q.Prime] [Fintype G]
    {St₁ St₂ : Type} (g : G) (hg : g ≠ 0) (hcard : Fintype.card G = q) (H : G → M → ZMod q)
    (A : BlindSignature.BlindnessAdversary G M G (ZMod q) (ZMod q) (BlindSchnorr.Sig G q) St₁ St₂) :
    Game.advantage
      (ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A false))
      (ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A true)) = 0 := by
  rw [blindSchnorrBlindSignature_blindness_eval_eq g hg hcard H A]
  exact Game.advantage_self _

/-- **Asymptotic Blind Schnorr blindness** against every adversary class `Admissible`. -/
theorem blindSchnorrBlindSignature_blindness
    {q : ℕ → ℕ} {G M : ℕ → Type}
    [∀ κ, Fact (q κ).Prime] [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (g : ∀ κ, G κ) (hg : ∀ κ, g κ ≠ 0) (hcard : ∀ κ, Fintype.card (G κ) = q κ)
    (H : ∀ κ, G κ → M κ → ZMod (q κ))
    (Admissible : ∀ {St₁ St₂ : ℕ → Type},
      ((κ : ℕ) → BlindSignature.BlindnessAdversary (G κ) (M κ) (G κ) (ZMod (q κ)) (ZMod (q κ))
        (BlindSchnorr.Sig (G κ) (q κ)) (St₁ κ) (St₂ κ)) → Prop) :
    BlindSignature.Blindness (fun κ => blindSchnorrBlindSignature (g κ) (H κ)) Admissible := by
  intro St₁ St₂
  have heq :
      (fun (A : (κ : ℕ) → BlindSignature.BlindnessAdversary (G κ) (M κ) (G κ) (ZMod (q κ))
          (ZMod (q κ)) (BlindSchnorr.Sig (G κ) (q κ)) (St₁ κ) (St₂ κ)) κ =>
        ProbComp.eval ((blindSchnorrBlindSignature (g κ) (H κ)).blindnessExperiment (A κ) false)) =
      (fun (A : (κ : ℕ) → BlindSignature.BlindnessAdversary (G κ) (M κ) (G κ) (ZMod (q κ))
          (ZMod (q κ)) (BlindSchnorr.Sig (G κ) (q κ)) (St₁ κ) (St₂ κ)) κ =>
        ProbComp.eval ((blindSchnorrBlindSignature (g κ) (H κ)).blindnessExperiment (A κ) true)) :=
    funext fun A => funext fun κ =>
      blindSchnorrBlindSignature_blindness_eval_eq (g κ) (hg κ) (hcard κ) (H κ) (A κ)
  rw [heq]
  exact Game.Indistinguishable.refl _ _

end BlindSchnorrWiring

/-! ### 7. Canonical Wiring: MuSig2 as `MultiSignature` & Rogue-Key Cancellation Attack -/

section MuSigWiring

variable {q n ν : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Canonical `MultiSignature` instance wiring `Cslib.Crypto.Protocols.MuSig` (MuSig2) directly. -/
noncomputable def musig2MultiSignature [NeZero q] (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q) :
    MultiSignature n G (ZMod q) M (Fin ν → ZMod q) (Fin ν → G) (ZMod q)
      (AdaptorSig.SchnorrSig G q) where
  keyGen := do let sk ← $ᵗ ZMod q; return ⟨sk • g, sk⟩
  keyAgg := MuSig.aggPk H_agg
  nonceGen := do let r ← $ᵗ (Fin ν → ZMod q); return ⟨r, fun j => r j • g⟩
  partialSign := MuSig.musig2PartialSig H_agg H_non H_sig
  verifyPartial pks R_pub m i s_i :=
    decide (MuSig.musig2VerifyPartial g H_agg H_non H_sig pks R_pub m i s_i)
  aggregate := MuSig.musig2Aggregate H_agg H_non
  verify pk_agg m sig := decide (AdaptorSig.verify g H_sig pk_agg m sig)

/-- Key aggregation in `musig2MultiSignature` reduces to `MuSig.aggPk`. -/
@[simp, scoped grind =]
theorem musig2MultiSignature_keyAgg [NeZero q] (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q) (pks : Fin n → G) :
    (musig2MultiSignature g H_agg H_non H_sig).keyAgg pks = MuSig.aggPk H_agg pks := rfl

/-- Verification in `musig2MultiSignature` reduces to deciding `AdaptorSig.verify`. -/
@[simp, scoped grind =]
theorem musig2MultiSignature_verify [NeZero q] (g : G) (H_agg : (Fin n → G) → G → ZMod q)
    (H_non : G → (Fin ν → G) → M → ZMod q) (H_sig : G → G → M → ZMod q) (pk_agg : G) (m : M)
    (sig : AdaptorSig.SchnorrSig G q) :
    (musig2MultiSignature g H_agg H_non H_sig).verify pk_agg m sig =
      decide (AdaptorSig.verify g H_sig pk_agg m sig) := rfl

/-- Honest partial signatures in `musig2MultiSignature` pass `verifyPartial`. -/
theorem musig2MultiSignature_verifyPartial_honest [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M)
    (i : Fin n) (r_i : Fin ν → ZMod q) (sk_i : ZMod q)
    (hsk : pks i = sk_i • g) (hR : ∀ j : Fin ν, R_pub i j = r_i j • g) :
    (musig2MultiSignature g H_agg H_non H_sig).verifyPartial pks R_pub m i
      ((musig2MultiSignature g H_agg H_non H_sig).partialSign pks R_pub m i r_i sk_i) = true := by
  simp only [musig2MultiSignature, decide_eq_true_eq]
  exact MuSig.musig2VerifyPartial_partialSig g H_agg H_non H_sig pks R_pub m i r_i sk_i hsk hR

/-- Aggregating verified partial signatures in `musig2MultiSignature` always passes `verify`. -/
theorem musig2MultiSignature_aggregate_correct [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M)
    (s : Fin n → ZMod q)
    (hs : ∀ i, (musig2MultiSignature g H_agg H_non H_sig).verifyPartial pks R_pub m i (s i) =
      true) :
    (musig2MultiSignature g H_agg H_non H_sig).verify (MuSig.aggPk H_agg pks) m
      ((musig2MultiSignature g H_agg H_non H_sig).aggregate pks R_pub m s) = true := by
  simp only [musig2MultiSignature, decide_eq_true_eq] at hs ⊢
  exact MuSig.verify_musig2Aggregate g H_agg H_non H_sig pks R_pub m s hs

/-- Honest `n`-party MuSig2 execution verifies with exact real probability `1`. -/
theorem musig2MultiSignature_honest_prob_one [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (m : M) :
    Pr[(musig2MultiSignature g H_agg H_non H_sig).honestExperiment m] = 1 := by
  refine prob_eq_one_of_eval_pure_true ?_
  refine eval_bind_eq_pure_of_support (sampleFinTuple n _) _ true fun kps hkps => ?_
  refine eval_bind_eq_pure_of_support (sampleFinTuple n _) _ true fun nonces hnonces => ?_
  have hsk : ∀ i : Fin n, (kps i).pk = (kps i).sk • g := fun i => by
    have hi := mem_support_sampleFinTuple hkps i
    dsimp only [musig2MultiSignature] at hi
    supp_cases hi with ⟨sk, hEq⟩
    rw [hEq]
  have hR : ∀ i j, (nonces i).pub j = (nonces i).sec j • g := fun i j => by
    have hi := mem_support_sampleFinTuple hnonces i
    dsimp only [musig2MultiSignature] at hi
    supp_cases hi with ⟨r, hEq⟩
    rw [hEq]
  have hver := MuSig.verify_musig2Aggregate_honest g H_agg H_non H_sig
    (fun i => (kps i).pk) (fun i => (kps i).sk) (fun i => (nonces i).pub)
    (fun i => (nonces i).sec) m hsk hR
  simp only [musig2MultiSignature, hver, decide_true, ProbComp.eval_pure]

/-- **MuSig2 single-fault identifiable abort**: when every cosigner `i ≠ j` passes `verifyPartial`,
the aggregated signature passes `verify` iff cosigner `j` passes `verifyPartial`. -/
theorem musig2MultiSignature_identifiable_abort [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M)
    (s : Fin n → ZMod q) (j : Fin n)
    (hothers : ∀ i : Fin n, i ≠ j →
      (musig2MultiSignature g H_agg H_non H_sig).verifyPartial pks R_pub m i (s i) = true) :
    (musig2MultiSignature g H_agg H_non H_sig).verify (MuSig.aggPk H_agg pks) m
        ((musig2MultiSignature g H_agg H_non H_sig).aggregate pks R_pub m s) = true ↔
      (musig2MultiSignature g H_agg H_non H_sig).verifyPartial pks R_pub m j (s j) = true := by
  simp only [musig2MultiSignature, decide_eq_true_eq] at hothers ⊢
  set R_agg := MuSig.musig2AggNonce R_pub
  set b := MuSig.musig2Binding H_agg H_non pks R_agg m
  set c := MuSig.musig2Challenge H_agg H_non H_sig pks R_agg m
  set restR := ∑ i ∈ Finset.univ.erase j, MuSig.musig2EffAggNonce (R_pub i) b
  set restK := ∑ i ∈ Finset.univ.erase j, c • (MuSig.keyAggCoeff H_agg pks i • pks i)
  have hRsum : MuSig.musig2RoundNonce H_agg H_non pks R_agg m =
      MuSig.musig2EffAggNonce (R_pub j) b + restR := by
    have hsplit : MuSig.musig2RoundNonce H_agg H_non pks R_agg m =
        ∑ i : Fin n, MuSig.musig2EffAggNonce (R_pub i) b := by
      simp only [MuSig.musig2RoundNonce, MuSig.musig2EffAggNonce, R_agg, MuSig.musig2AggNonce]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.smul_sum
    rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : ∑ i ∈ Finset.univ.erase j, s i • g = restR + restK := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hothers i (Finset.mem_erase.mp hi).1
  rw [AdaptorSig.verify, MuSig.musig2Aggregate]
  dsimp only
  rw [Finset.sum_smul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), herase,
    show H_sig (MuSig.aggPk H_agg pks)
        (MuSig.musig2RoundNonce H_agg H_non pks R_agg m) m = c from rfl,
    hRsum, MuSig.aggPk, Finset.smul_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  change s j • g + (restR + restK) =
      (MuSig.musig2EffAggNonce (R_pub j) b + restR) +
        (c • (MuSig.keyAggCoeff H_agg pks j • pks j) + restK) ↔
    s j • g = MuSig.musig2EffAggNonce (R_pub j) b + c • (MuSig.keyAggCoeff H_agg pks j • pks j)
  rw [show (MuSig.musig2EffAggNonce (R_pub j) b + restR) +
        (c • (MuSig.keyAggCoeff H_agg pks j • pks j) + restK) =
      (MuSig.musig2EffAggNonce (R_pub j) b + c • (MuSig.keyAggCoeff H_agg pks j • pks j)) +
        (restR + restK) by abel]
  exact add_right_cancel_iff

/-! #### Naive Additive Multi-Signature & Rogue-Key Cancellation Attack (Advantage = 1) -/

/-- Vulnerable naive additive multi-signature scheme aggregating public keys as `∑ i, pks i`
(`MuSig.naiveAggPk`) without key-aggregation coefficients. -/
noncomputable def naiveMultiSig [NeZero q] (g : G) (H_sig : G → G → M → ZMod q) :
    MultiSignature n G (ZMod q) M (ZMod q) G (ZMod q) (AdaptorSig.SchnorrSig G q) where
  keyGen := do let sk ← $ᵗ ZMod q; return ⟨sk • g, sk⟩
  keyAgg := MuSig.naiveAggPk
  nonceGen := do let r ← $ᵗ ZMod q; return ⟨r, r • g⟩
  partialSign pks R_pub m _i r_i sk_i :=
    r_i + H_sig (MuSig.naiveAggPk pks) (∑ j : Fin n, R_pub j) m * sk_i
  verifyPartial pks R_pub m i s_i :=
    decide (s_i • g = R_pub i + H_sig (MuSig.naiveAggPk pks) (∑ j : Fin n, R_pub j) m • pks i)
  aggregate _pks R_pub _m s := MuSig.musig1Aggregate (∑ j : Fin n, R_pub j) s
  verify pk_agg m sig := decide (AdaptorSig.verify g H_sig pk_agg m sig)

/-- Key aggregation in `naiveMultiSig` reduces to plain additive `MuSig.naiveAggPk`. -/
@[simp, scoped grind =]
theorem naiveMultiSig_keyAgg [NeZero q] (g : G) (H_sig : G → G → M → ZMod q) (pks : Fin n → G) :
    (naiveMultiSig g H_sig).keyAgg pks = MuSig.naiveAggPk pks := rfl

/-- Explicit zero-query rogue-key cancellation adversary against `naiveMultiSig`. -/
def naiveRogueKeyAdversary (g : G) (H_sig : G → G → M → ZMod q)
    (honestIdx rogIdx : Fin n) (x_rogue r_rogue : ZMod q) (targetMsg : M) :
    MultiSignature.RogueKeyAdversary n G M G (ZMod q) (AdaptorSig.SchnorrSig G q) :=
  fun pkStar =>
    pure ⟨MuSig.naiveRoguePks g (fun _ => pkStar) rogIdx x_rogue, honestIdx, targetMsg,
      AdaptorSig.schnorrSign g H_sig x_rogue targetMsg r_rogue⟩

/-- Evaluation law for the rogue-key attack against `naiveMultiSig`. -/
theorem eval_naiveMultiSig_rogueKey_attack [NeZero q] [DecidableEq M]
    (g : G) (H_sig : G → G → M → ZMod q) {honestIdx rogIdx : Fin n} (hne : honestIdx ≠ rogIdx)
    (x_rogue r_rogue : ZMod q) (targetMsg : M) :
    ProbComp.eval ((naiveMultiSig g H_sig).rogueKeyEufCmaExperiment
      (naiveRogueKeyAdversary g H_sig honestIdx rogIdx x_rogue r_rogue targetMsg)) =
      PMF.pure true := by
  refine eval_bind_eq_pure_of_support _ _ true fun kp _ => ?_
  have hkey : MuSig.naiveRoguePks g (fun _ => kp.pk) rogIdx x_rogue honestIdx = kp.pk :=
    Function.update_of_ne hne _ _
  have hforge := (MuSig.naiveRogueKey_forge g H_sig (fun _ => kp.pk) rogIdx x_rogue r_rogue
    targetMsg).2
  simp only [naiveRogueKeyAdversary, ProbOracleComp.runState_pure, StateT.run_pure, pure_bind,
    MultiSignature.RogueKeyOracleState.empty, List.not_mem_nil, not_false_eq_true, decide_true,
    Bool.and_true, naiveMultiSig, hkey, hforge, ProbComp.eval_pure]

/-- **Checked negative witness (real probability = 1)**: `naiveRogueKeyAdversary` breaks
`naiveMultiSig` in `rogueKeyEufCmaExperiment` with exact probability `1`. -/
theorem naiveMultiSig_rogueKey_attack_prob_one [NeZero q] [DecidableEq M]
    (g : G) (H_sig : G → G → M → ZMod q) {honestIdx rogIdx : Fin n} (hne : honestIdx ≠ rogIdx)
    (x_rogue r_rogue : ZMod q) (targetMsg : M) :
    Pr[(naiveMultiSig g H_sig).rogueKeyEufCmaExperiment
      (naiveRogueKeyAdversary g H_sig honestIdx rogIdx x_rogue r_rogue targetMsg)] = 1 :=
  prob_eq_one_of_eval_pure_true
    (eval_naiveMultiSig_rogueKey_attack g H_sig hne x_rogue r_rogue targetMsg)

/-- **Checked negative witness (exact advantage = 1)**: against plain additive key aggregation
`naiveMultiSig`, `naiveRogueKeyAdversary` achieves rogue-key `EUF-CMA` advantage `= 1`. -/
theorem naiveMultiSig_rogueKey_attack_advantage_one [NeZero q] [DecidableEq M]
    (g : G) (H_sig : G → G → M → ZMod q) {honestIdx rogIdx : Fin n} (hne : honestIdx ≠ rogIdx)
    (x_rogue r_rogue : ZMod q) (targetMsg : M) :
    Game.advantage
      (ProbComp.eval ((naiveMultiSig g H_sig).rogueKeyEufCmaExperiment
        (naiveRogueKeyAdversary g H_sig honestIdx rogIdx x_rogue r_rogue targetMsg)))
      (PMF.pure false) = 1 :=
  advantage_pure_false_eq_one_of_eval_pure_true
    (eval_naiveMultiSig_rogueKey_attack g H_sig hne x_rogue r_rogue targetMsg)

/-- Two-party specialization (`pk_agg = pk₁ + pk₂`, rogue key `pk₂ = x • g - pk₁`): exact
rogue-key forgery advantage `= 1`. -/
theorem naiveMultiSig_twoParty_rogueKey_attack_advantage_one [NeZero q] [DecidableEq M]
    (g : G) (H_sig : G → G → M → ZMod q) (x_rogue r_rogue : ZMod q) (targetMsg : M) :
    (∀ pk₁ : G,
      MuSig.naiveRoguePks g (fun _ : Fin 2 => pk₁) 1 x_rogue 0 = pk₁ ∧
      MuSig.naiveRoguePks g (fun _ : Fin 2 => pk₁) 1 x_rogue 1 = x_rogue • g - pk₁ ∧
      (naiveMultiSig g H_sig).keyAgg (MuSig.naiveRoguePks g (fun _ : Fin 2 => pk₁) 1 x_rogue) =
        x_rogue • g) ∧
    Game.advantage
      (ProbComp.eval ((naiveMultiSig (n := 2) g H_sig).rogueKeyEufCmaExperiment
        (naiveRogueKeyAdversary g H_sig (0 : Fin 2) (1 : Fin 2) x_rogue r_rogue targetMsg)))
      (PMF.pure false) = 1 := by
  refine ⟨fun pk₁ => ?_,
    naiveMultiSig_rogueKey_attack_advantage_one g H_sig (by decide) x_rogue r_rogue targetMsg⟩
  have hsum : ∑ j ∈ Finset.univ.erase (1 : Fin 2), pk₁ = pk₁ := by
    have her : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [her, Finset.sum_singleton]
  refine ⟨by update_simp [MuSig.naiveRoguePks],
    by
      update_simp [MuSig.naiveRoguePks]
      rw [hsum],
    (MuSig.naiveRogueKey_forge g H_sig (fun _ : Fin 2 => pk₁) 1 x_rogue r_rogue targetMsg).1⟩

end MuSigWiring

/-! ### 8. Canonical Wiring: FROST as `ThresholdSignature` & Attack Witnesses -/

section FROSTWiring

variable {q : ℕ} [Fact q.Prime] {G M Party : Type}
  [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
  [Fintype Party] [DecidableEq Party]

/-- Subset of `quorum` whose partial signatures fail `FROST.verifyShare`. -/
noncomputable def frostBadShares (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pk : G) (quorum : Finset Party)
    (commits : Party → FROST.CommitPair G) (vks : Party → G) (m : M)
    (shares : Party → ZMod q) : Finset Party :=
  let ρ := fun j => H_bind pk j quorum commits m
  let c := H_sig (FROST.groupCommit quorum commits ρ) pk m
  quorum.filter fun i =>
    !decide (FROST.verifyShare g (commits i) (ρ i) (FROST.shamirWeight params quorum i) c
      (vks i) (shares i))

/-- Canonical `ThresholdSignature` instance wiring `Cslib.Crypto.Protocols.FROST` and
`Shamir.Params` directly with identifiable-abort aggregation via `FROST.verifyShare`. -/
noncomputable def frostThresholdSignature (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    ThresholdSignature Party G (ZMod q) M (FROST.NoncePair q) (FROST.CommitPair G) (ZMod q)
      (FROST.Sig G q) where
  threshold := params.threshold + 1
  keyGen := do
    let sk ← $ᵗ ZMod q
    let r ← $ᵗ Shamir.Randomness params
    return ⟨sk • g,
      fun i => Shamir.share params r sk i • g,
      fun i => Shamir.share params r sk i⟩
  commitGen := do let np ← $ᵗ FROST.NoncePair q; return ⟨np, FROST.commitNonces g np⟩
  partialSign pk quorum commits m i np sk_i :=
    let ρ := fun j => H_bind pk j quorum commits m
    let c := H_sig (FROST.groupCommit quorum commits ρ) pk m
    FROST.partialSign np (ρ i) (FROST.shamirWeight params quorum i) sk_i c
  verifyShare pk quorum commits m i vk_i z_i :=
    let ρ := fun j => H_bind pk j quorum commits m
    let c := H_sig (FROST.groupCommit quorum commits ρ) pk m
    decide (FROST.verifyShare g (commits i) (ρ i) (FROST.shamirWeight params quorum i) c vk_i z_i)
  aggregate pk quorum commits vks m shares :=
    let ρ := fun j => H_bind pk j quorum commits m
    let R := FROST.groupCommit quorum commits ρ
    let bad := frostBadShares g params H_bind H_sig pk quorum commits vks m shares
    if bad.Nonempty then .blame bad else .signature (FROST.aggregate quorum R shares)
  verify pk m sig := decide (FROST.verify g H_sig pk m sig)

/-- Minimum quorum size of `frostThresholdSignature` is `params.threshold + 1`. -/
@[simp, scoped grind =]
theorem frostThresholdSignature_threshold (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).threshold = params.threshold + 1 := rfl

/-- The threshold of `frostThresholdSignature` is always at least `1`. -/
theorem frostThresholdSignature_threshold_pos (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    0 < (frostThresholdSignature g params H_bind H_sig).threshold :=
  Nat.succ_pos params.threshold

scoped grind_pattern frostThresholdSignature_threshold_pos =>
  (frostThresholdSignature g params H_bind H_sig).threshold

/-- Verification in `frostThresholdSignature` reduces to deciding `FROST.verify`. -/
@[simp, scoped grind =]
theorem frostThresholdSignature_verify (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pk : G) (m : M) (sig : FROST.Sig G q) :
    (frostThresholdSignature g params H_bind H_sig).verify pk m sig =
      decide (FROST.verify g H_sig pk m sig) := rfl

private theorem mem_support_frostKeyGen (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) {keys : ThresholdKeys Party G (ZMod q)}
    (hkeys :
      keys ∈ (ProbComp.eval (frostThresholdSignature g params H_bind H_sig).keyGen).support) :
    ∃ (sk : ZMod q) (r : Shamir.Randomness params),
      keys = ⟨sk • g,
        fun i => Shamir.share params r sk i • g,
        fun i => Shamir.share params r sk i⟩ := by
  dsimp only [frostThresholdSignature] at hkeys
  supp_cases hkeys with ⟨sk, r, rfl⟩
  exact ⟨sk, r, rfl⟩

/-- **FROST threshold correctness**: honest partial signatures pass `verifyShare` and aggregate to
a valid single-key Schnorr signature (`FROST.verify_aggregate_of_verifyShare`). -/
theorem frostThresholdSignature_correct (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).Correct := by
  intro keys hkeys quorum hq m nonces hnonces
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  have hcomm : ∀ i ∈ quorum, (nonces i).pub = FROST.commitNonces g (nonces i).sec := fun i hi => by
    have hni := hnonces i hi
    dsimp only [frostThresholdSignature] at hni
    supp_cases hni with ⟨np, hEq⟩
    rw [hEq]
  set commits : Party → FROST.CommitPair G := fun k => (nonces k).pub
  set ρ : Party → ZMod q := fun j => H_bind (sk • g) j quorum commits m
  set R : G := FROST.groupCommit quorum commits ρ
  set c : ZMod q := H_sig R (sk • g) m
  set shares : Party → ZMod q := fun i =>
    FROST.partialSign (nonces i).sec (ρ i) (FROST.shamirWeight params quorum i)
      (Shamir.share params r sk i) c
  have hverShares : ∀ i ∈ quorum,
      FROST.verifyShare g (commits i) (ρ i) (FROST.shamirWeight params quorum i) c
        (Shamir.share params r sk i • g) (shares i) := fun i hi => by
    dsimp only [commits, shares]
    rw [hcomm i hi]
    exact FROST.verifyShare_partialSign g (nonces i).sec _ _ _ _
  have hnotBad : ¬ (frostBadShares g params H_bind H_sig (sk • g) quorum commits
      (fun i => Shamir.share params r sk i • g) m shares).Nonempty := by
    intro ⟨j, hj⟩
    simp only [frostBadShares, Finset.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hj
    exact hj.2 (hverShares j hj.1)
  refine ⟨fun i hi => by
      simp only [frostThresholdSignature, decide_eq_true_eq]
      exact hverShares i hi,
    FROST.aggregate quorum R shares, ?_, ?_⟩
  · exact ite_eq_right_iff.mpr fun h => absurd h hnotBad
  · simp only [frostThresholdSignature_verify, decide_eq_true_eq]
    exact FROST.verify_aggregate_of_verifyShare g H_sig (sk • g) m quorum commits ρ _ _
      (fun i => Shamir.share params r sk i • g)
      (FROST.sum_shamirWeight_smul_vk params r sk hq g) hverShares

/-- Honest FROST threshold signing verifies with exact real probability `1`. -/
theorem frostThresholdSignature_honest_prob_one (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) {quorum : Finset Party} (hq : Shamir.authorized params quorum)
    (m : M) :
    Pr[(frostThresholdSignature g params H_bind H_sig).honestExperiment quorum m] = 1 :=
  ThresholdSignature.prob_honestExperiment_of_correct
    (frostThresholdSignature_correct g params H_bind H_sig) hq m

/-- **FROST identifiable abort and robust aggregation**: `.blame culprits` identifies only
misbehaving signers failing `verifyShare`, every invalid share is blamed, and every `.signature`
passes `FROST.verify`. -/
theorem frostThresholdSignature_identifiableAbort (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).IdentifiableAbort := by
  intro keys hkeys quorum hq commits m shares
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  set vks : Party → G := fun i => Shamir.share params r sk i • g
  set bad := frostBadShares g params H_bind H_sig (sk • g) quorum commits vks m shares
  refine ⟨?_, ?_, ?_⟩
  · intro culprits hagg
    simp only [frostThresholdSignature] at hagg
    split_ifs at hagg with hbad
    cases hagg
    refine ⟨hbad, Finset.filter_subset _ _, fun j hj => ?_⟩
    simp only [frostBadShares, Finset.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hj
    exact hj.2
  · intro j hj hfail
    have hjbad : j ∈ bad := by
      simp only [bad, frostBadShares, Finset.mem_filter, hj, true_and]
      simp only [frostThresholdSignature] at hfail
      simp only [vks, hfail, Bool.not_false]
    refine ⟨bad, ?_, hjbad⟩
    exact ite_eq_left_iff.mpr fun h => absurd ⟨j, hjbad⟩ h
  · intro sig hagg
    simp only [frostThresholdSignature] at hagg
    split_ifs at hagg with hbad
    cases hagg
    have hall : ∀ i ∈ quorum,
        FROST.verifyShare g (commits i) (H_bind (sk • g) i quorum commits m)
          (FROST.shamirWeight params quorum i)
          (H_sig (FROST.groupCommit quorum commits (fun j => H_bind (sk • g) j quorum commits m))
            (sk • g) m) (vks i) (shares i) := by
      intro i hi
      by_contra hnot
      exact hbad ⟨i, Finset.mem_filter.mpr
        ⟨hi, by simp only [hnot, decide_false, Bool.not_false]⟩⟩
    simp only [frostThresholdSignature_verify, decide_eq_true_eq]
    exact FROST.verify_aggregate_of_verifyShare g H_sig (sk • g) m quorum commits _ _ _ vks
      (FROST.sum_shamirWeight_smul_vk params r sk hq g) hall

/-- **FROST unique single-fault blame**: if signer `j ∈ quorum` submits an invalid partial
signature while all other `i ∈ quorum \ {j}` submit valid shares, `aggregate` returns `.blame {j}`
and the raw unguarded aggregate fails `FROST.verify`. -/
theorem frostThresholdSignature_singleFault_blame (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) {keys : ThresholdKeys Party G (ZMod q)}
    (hkeys : keys ∈ (ProbComp.eval (frostThresholdSignature g params H_bind H_sig).keyGen).support)
    {quorum : Finset Party} (hq : Shamir.authorized params quorum)
    {j : Party} (hj : j ∈ quorum) (commits : Party → FROST.CommitPair G) (m : M)
    (shares : Party → ZMod q)
    (hothers : ∀ i ∈ quorum, i ≠ j →
      (frostThresholdSignature g params H_bind H_sig).verifyShare keys.groupPk quorum commits m i
        (keys.verShares i) (shares i) = true)
    (hbad : (frostThresholdSignature g params H_bind H_sig).verifyShare keys.groupPk quorum
      commits m j (keys.verShares j) (shares j) = false) :
    (frostThresholdSignature g params H_bind H_sig).aggregate keys.groupPk quorum commits
        keys.verShares m shares = .blame {j} ∧
      (frostThresholdSignature g params H_bind H_sig).verify keys.groupPk m
        (FROST.aggregate quorum
          (FROST.groupCommit quorum commits (fun i => H_bind keys.groupPk i quorum commits m))
          shares) = false := by
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  set vks : Party → G := fun i => Shamir.share params r sk i • g
  have hfilter :
      frostBadShares g params H_bind H_sig (sk • g) quorum commits vks m shares = {j} := by
    ext i
    simp only [frostBadShares, Finset.mem_filter, Finset.mem_singleton, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    constructor
    · rintro ⟨hi, hfail⟩
      by_contra hne
      have hok := hothers i hi hne
      simp only [frostThresholdSignature] at hok
      rw [hok] at hfail
      exact Bool.noConfusion hfail
    · rintro rfl
      exact ⟨hj, hbad⟩
  refine ⟨?_, ?_⟩
  · simp only [frostThresholdSignature, hfilter, Finset.singleton_nonempty, ↓reduceIte]
  · simp only [frostThresholdSignature_verify, decide_eq_false_iff_not]
    have hiff := FROST.verify_aggregate_iff_verifyShare_of_others g H_sig (sk • g) m quorum hj
      commits (fun i => H_bind (sk • g) i quorum commits m)
      (FROST.shamirWeight params quorum) shares vks
      (FROST.sum_shamirWeight_smul_vk params r sk hq g)
      (fun i hi hne => by
        have hok := hothers i hi hne
        simp only [frostThresholdSignature, decide_eq_true_eq] at hok
        exact hok)
    rw [hiff]
    simp only [frostThresholdSignature, decide_eq_false_iff_not] at hbad
    exact hbad

/-! #### Checked Negative Witness: FROST Nonce-Reuse Key Recovery (Advantage = 1) -/

/-- Explicit key-share extractor from two FROST partial signatures `(z₁, z₂)` produced with equal
effective nonce, nonzero Lagrange weight `lam`, and distinct challenges `c₁ ≠ c₂`. -/
def frostNonceReuseExtractor (lam c₁ c₂ z₁ z₂ : ZMod q) : ZMod q :=
  (z₁ - z₂) * (lam * (c₁ - c₂))⁻¹

/-- FROST nonce-reuse key-recovery experiment: sample secret share `s_i` and nonce pair `np`,
reuse `np` with binding factor `ρ` across distinct challenges `(c₁, c₂)`, and test exact recovery
by `frostNonceReuseExtractor`. -/
noncomputable def frostNonceReuseKeyRecoveryExperiment (ρ lam c₁ c₂ : ZMod q) : Experiment := do
  let share ← $ᵗ ZMod q
  let np ← $ᵗ FROST.NoncePair q
  let z₁ := FROST.partialSign np ρ lam share c₁
  let z₂ := FROST.partialSign np ρ lam share c₂
  return decide (frostNonceReuseExtractor lam c₁ c₂ z₁ z₂ = share)

/-- General effective-nonce collision key-recovery experiment (covering nonce reuse as well as
disabled binding `e = 0` or `ρ = 0`). -/
noncomputable def frostEffectiveNonceCollisionExperiment
    (np₁ np₂ : FROST.NoncePair q) (ρ₁ ρ₂ lam c₁ c₂ : ZMod q) : Experiment := do
  let share ← $ᵗ ZMod q
  let z₁ := FROST.partialSign np₁ ρ₁ lam share c₁
  let z₂ := FROST.partialSign np₂ ρ₂ lam share c₂
  return decide (frostNonceReuseExtractor lam c₁ c₂ z₁ z₂ = share)

/-- Evaluation law for `frostNonceReuseKeyRecoveryExperiment`. -/
theorem eval_frostNonceReuseKeyRecoveryExperiment {ρ lam c₁ c₂ : ZMod q}
    (hlam : lam ≠ 0) (hc : c₁ ≠ c₂) :
    ProbComp.eval (frostNonceReuseKeyRecoveryExperiment ρ lam c₁ c₂) = PMF.pure true := by
  refine eval_bind_eq_pure_of_support _ _ true fun share _ => ?_
  refine eval_bind_eq_pure_of_support _ _ true fun np _ => ?_
  have hrec := FROST.recoverShare_of_effectiveNonce_eq (np₁ := np) (np₂ := np)
    (ρ₁ := ρ) (ρ₂ := ρ) (share := share) rfl hlam hc
  simp only [frostNonceReuseExtractor, hrec, decide_true, ProbComp.eval_pure]

/-- **Checked negative witness (real probability = 1)**: FROST nonce reuse lets
`frostNonceReuseExtractor` recover the signer's exact secret share with probability `1`. -/
theorem frost_nonceReuse_keyRecovery_prob_one {ρ lam c₁ c₂ : ZMod q}
    (hlam : lam ≠ 0) (hc : c₁ ≠ c₂) :
    Pr[frostNonceReuseKeyRecoveryExperiment ρ lam c₁ c₂] = 1 :=
  prob_eq_one_of_eval_pure_true (eval_frostNonceReuseKeyRecoveryExperiment hlam hc)

/-- **Checked negative witness (exact advantage = 1)**: FROST nonce reuse enables exact secret
share recovery with `Game.advantage = 1`. -/
theorem frost_nonceReuse_keyRecovery_advantage_one {ρ lam c₁ c₂ : ZMod q}
    (hlam : lam ≠ 0) (hc : c₁ ≠ c₂) :
    Game.advantage
      (ProbComp.eval (frostNonceReuseKeyRecoveryExperiment ρ lam c₁ c₂))
      (PMF.pure false) = 1 :=
  advantage_pure_false_eq_one_of_eval_pure_true
    (eval_frostNonceReuseKeyRecoveryExperiment hlam hc)

/-- Effective-nonce collision corollary: exact secret share recovery with advantage `= 1`. -/
theorem frost_effectiveNonceCollision_advantage_one {np₁ np₂ : FROST.NoncePair q}
    {ρ₁ ρ₂ lam c₁ c₂ : ZMod q}
    (heff : FROST.effectiveNonce np₁ ρ₁ = FROST.effectiveNonce np₂ ρ₂)
    (hlam : lam ≠ 0) (hc : c₁ ≠ c₂) :
    Game.advantage
      (ProbComp.eval (frostEffectiveNonceCollisionExperiment np₁ np₂ ρ₁ ρ₂ lam c₁ c₂))
      (PMF.pure false) = 1 := by
  refine advantage_pure_false_eq_one_of_eval_pure_true ?_
  refine eval_bind_eq_pure_of_support _ _ true fun share _ => ?_
  have hrec := FROST.recoverShare_of_effectiveNonce_eq (share := share) heff hlam hc
  simp only [frostNonceReuseExtractor, hrec, decide_true, ProbComp.eval_pure]

/-! #### Checked Boundary Witness: FROST Threshold Violation (`t` vs `< t` Corruptions) -/

/-- Explicit zero-query adversary corrupting an authorized coalition `C`, reconstructing `sk` via
Shamir interpolation, and forging a valid Schnorr signature on `targetMsg`. -/
noncomputable def frostThresholdViolationAdversary (g : G)
    (params : Shamir.Params (ZMod q) Party) (H_sig : G → G → M → ZMod q)
    (C : Finset Party) (r_forge : ZMod q) (targetMsg : M) :
    ThresholdSignature.StaticForger Party G (ZMod q) M (FROST.CommitPair G) (ZMod q)
      (FROST.Sig G q) Unit where
  corruptChoose := pure ⟨C, ()⟩
  forge _ groupPk _ corruptShares :=
    let skRecon : ZMod q :=
      Shamir.reconstruct params C (fun i : C => (corruptShares i.val).getD 0)
    let R : G := r_forge • g
    pure ⟨targetMsg, ⟨R, r_forge + H_sig R groupPk targetMsg * skRecon⟩⟩

/-- **Checked threshold-violation witness (exact advantage = 1)**: admitting a `t`-party corrupt
coalition (`corruptCap = params.threshold + 2`) lets `frostThresholdViolationAdversary` forge any
message with zero signing-oracle queries and exact advantage `= 1`. -/
theorem frost_thresholdViolation_forgery_advantage_one [DecidableEq M] (g : G)
    (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q)
    {C : Finset Party} (hC : C.card = params.threshold + 1)
    (r_forge : ZMod q) (targetMsg : M) :
    Game.advantage
      (ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsUfCmaExperimentWithCap
        (params.threshold + 2)
        (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)))
      (PMF.pure false) = 1 := by
  refine advantage_pure_false_eq_one_of_eval_pure_true ?_
  simp only [ThresholdSignature.tsUfCmaExperimentWithCap, frostThresholdViolationAdversary,
    pure_bind]
  refine eval_bind_eq_pure_of_support _ _ true fun keys hkeys => ?_
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  have hrecon :
      Shamir.reconstruct params C
          (fun i : C =>
            (ThresholdSignature.corruptSecShares C (fun j => Shamir.share params r sk j)
              i.val).getD 0) = sk := by
    have hfun : (fun i : C =>
        (ThresholdSignature.corruptSecShares C (fun j => Shamir.share params r sk j)
          i.val).getD 0) = fun i : C => Shamir.share params r sk i.val := by
      funext i
      simp only [ThresholdSignature.corruptSecShares_mem i.property, Option.getD_some]
    rw [hfun]
    exact Shamir.reconstruct_share_eq_secret params r sk (by rw [Shamir.authorized, hC])
  have hver : FROST.verify g H_sig (sk • g) targetMsg
      ⟨r_forge • g, r_forge + H_sig (r_forge • g) (sk • g) targetMsg * sk⟩ := by
    simp only [FROST.verify, add_smul, mul_smul]
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pure_bind,
    ThresholdSignature.TSOracleState.empty, List.not_mem_nil, not_false_eq_true, hC,
    Nat.lt_succ_self, decide_true, Bool.and_true, hrecon, frostThresholdSignature_verify,
    hver, ProbComp.eval_pure]

/-- **Threshold boundary guard check (exact advantage = 0)**: under the strict `< t` guard of
`tsUfCmaExperiment`, the same `t`-party coalition `C` is rejected with exact advantage `= 0`. -/
theorem frost_thresholdViolation_rejected_under_strict_guard [DecidableEq M] (g : G)
    (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q)
    {C : Finset Party} (hC : C.card = params.threshold + 1)
    (r_forge : ZMod q) (targetMsg : M) :
    Game.advantage
      (ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsUfCmaExperiment
        (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)))
      (PMF.pure false) = 0 := by
  refine advantage_pure_false_eq_zero_of_eval_pure_false ?_
  simp only [ThresholdSignature.tsUfCmaExperiment, ThresholdSignature.tsUfCmaExperimentWithCap,
    frostThresholdViolationAdversary, frostThresholdSignature_threshold, pure_bind]
  refine eval_bind_eq_pure_of_support _ _ false fun keys _ => ?_
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pure_bind,
    hC, lt_irrefl, decide_false, Bool.false_and, ProbComp.eval_pure]

end FROSTWiring

/-! ### 9. Concrete Non-Vacuity Witnesses over `ZMod 7` and `ZMod 11` -/

section NonVacuityWitnesses

private instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete non-vacuity witness for RFC 9591 `H1`–`H5` framing and bit-level separation. -/
private example :
    let ctx : List Byte := [⟨70, by decide⟩, ⟨82, by decide⟩, ⟨79, by decide⟩]
    let p : List Byte := [⟨1, by decide⟩, ⟨2, by decide⟩]
    let suite : RFC9591HashSuite 11 :=
      ⟨ctx, id, fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11)⟩
    rfc9591H1Input ctx p ≠ rfc9591H2Input ctx p ∧
    rfc9591H2Input ctx p ≠ rfc9591H3Input ctx p ∧
    rfc9591H3Input ctx p ≠ rfc9591H4Input ctx p ∧
    rfc9591H4Input ctx p ≠ rfc9591H5Input ctx p ∧
    bytesToBitsBE (rfc9591H1Input ctx p) ≠ bytesToBitsBE (rfc9591H2Input ctx p) ∧
    suite.H3 p ≠ suite.H1 p ∧
    suite.H3 p ≠ suite.H2 p := by
  refine ⟨rfc9591Frame_ne_of_domain_ne (by decide) _ _,
    rfc9591Frame_ne_of_domain_ne (by decide) _ _,
    rfc9591Frame_ne_of_domain_ne (by decide) _ _,
    rfc9591Frame_ne_of_domain_ne (by decide) _ _,
    fun h => by
      obtain ⟨_, hdom, _⟩ := bytesToBitsBE_rfc9591Frame_injective h
      exact (by decide : RFC9591HashDomain.H1 ≠ .H2) hdom,
    by decide, by decide⟩

/-- Concrete non-vacuity witness for `BlindSignature` (`BlindSchnorr` over `ZMod 7`), including
distinctness (`Nodup`) rejection in `omufAccept`. -/
private example (A : BlindSignature.BlindnessAdversary (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)
    (ZMod 7) (BlindSchnorr.Sig (ZMod 7) 7) Unit Unit) :
    let H : ZMod 7 → ZMod 7 → ZMod 7 := fun R m => R + m
    let B := blindSchnorrBlindSignature (q := 7) (G := ZMod 7) (1 : ZMod 7) H
    Pr[B.correctnessExperiment (3 : ZMod 7)] = 1 ∧
    (B.toSignatureScheme (· • (1 : ZMod 7))).Correct ∧
    Game.advantage (ProbComp.eval (B.blindnessExperiment A false))
      (ProbComp.eval (B.blindnessExperiment A true)) = 0 ∧
    Game.advantage (ProbComp.eval (B.omufExperiment fun _ => pure [])) (PMF.pure false) = 0 ∧
    B.omufAccept (2 : ZMod 7) 0 [⟨3, ⟨1, 2⟩⟩] = true ∧
    B.omufAccept (2 : ZMod 7) 1 [⟨3, ⟨1, 2⟩⟩] = false ∧
    B.omufAccept (2 : ZMod 7) 0 [⟨3, ⟨1, 2⟩⟩, ⟨3, ⟨1, 2⟩⟩] = false := by
  refine ⟨blindSchnorrBlindSignature_prob_correct (1 : ZMod 7) _ (3 : ZMod 7),
    blindSchnorrBlindSignature_toSignatureScheme_correct (1 : ZMod 7) _,
    blindSchnorrBlindSignature_blindness_advantage_zero (1 : ZMod 7) (by decide)
      (by simp only [ZMod.card]) _ A,
    BlindSignature.omufExperiment_empty_advantage_zero _, ?_, ?_, ?_⟩
  · simp only [BlindSignature.omufAccept, blindSchnorrBlindSignature_verify, BlindSchnorr.verify,
      List.length_singleton, List.nodup_singleton, List.all_cons, List.all_nil, Bool.and_true]
    decide
  · simp only [BlindSignature.omufAccept, List.length_singleton]
    decide
  · simp only [BlindSignature.omufAccept]
    decide

/-- Concrete non-vacuity witness for `MultiSignature` (`MuSig2` vs `naiveMultiSig` over
`ZMod 7`), including single-use session consumption and `(keyAgg pks, msg)` freshness. -/
private example :
    let H_agg : (Fin 2 → ZMod 7) → ZMod 7 → ZMod 7 := fun pks pk => pks 0 + 2 * pks 1 + pk
    let H_non : ZMod 7 → (Fin 2 → ZMod 7) → ZMod 7 → ZMod 7 := fun pk R m => pk + R 0 + R 1 + m
    let H_sig : ZMod 7 → ZMod 7 → ZMod 7 → ZMod 7 := fun pk R m => pk + R + m
    Pr[(musig2MultiSignature (q := 7) (n := 2) (ν := 2) (1 : ZMod 7) H_agg H_non
      H_sig).honestExperiment (4 : ZMod 7)] = 1 ∧
    Game.advantage
      (ProbComp.eval ((naiveMultiSig (q := 7) (n := 2) (1 : ZMod 7)
        H_sig).rogueKeyEufCmaExperiment
          (naiveRogueKeyAdversary (1 : ZMod 7) H_sig (0 : Fin 2) (1 : Fin 2) 5 3 4)))
      (PMF.pure false) = 1 ∧
    takeOpenSession (St := ZMod 7) 0 [⟨0, 5⟩] = some (5, []) ∧
    (⟨(2 : ZMod 7), (4 : ZMod 7)⟩ : MultiSignature.KeyMsgPair (ZMod 7) (ZMod 7)) ∉
      [⟨(3 : ZMod 7), (4 : ZMod 7)⟩] :=
  ⟨musig2MultiSignature_honest_prob_one (1 : ZMod 7) _ _ _ (4 : ZMod 7),
    naiveMultiSig_rogueKey_attack_advantage_one (1 : ZMod 7) _ (by decide) 5 3 4,
    takeOpenSession_cons_self 0 (5 : ZMod 7) [],
    by decide⟩

/-- Concrete non-vacuity witness for 2-of-3 `ThresholdSignature` (`FROST` over `ZMod 11`) wired
with an explicit `RFC9591HashSuite`. -/
private example :
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 11) (by decide) (by decide)
    let suite : RFC9591HashSuite 11 :=
      ⟨[⟨70, by decide⟩, ⟨82, by decide⟩], id,
        fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11)⟩
    let toByte (x : ZMod 11) : List Byte := [⟨x.val, Nat.lt_trans x.val_lt (by decide)⟩]
    let H_bind : ZMod 11 → Fin 3 → Finset (Fin 3) → (Fin 3 → FROST.CommitPair (ZMod 11)) →
        ZMod 11 → ZMod 11 := fun pk i _ commits m =>
      suite.frostBindingFactor (toByte pk) (toByte (commits i).D ++ toByte (commits i).E)
        (toByte m) [⟨i.val + 1, by omega⟩]
    let H_sig : ZMod 11 → ZMod 11 → ZMod 11 → ZMod 11 := fun R pk m =>
      suite.frostChallenge (toByte R) (toByte pk) (toByte m)
    let quorum : Finset (Fin 3) := {0, 1}
    let TS := frostThresholdSignature (q := 11) (G := ZMod 11) (1 : ZMod 11) params H_bind H_sig
    Pr[TS.honestExperiment quorum (5 : ZMod 11)] = 1 ∧
    TS.IdentifiableAbort ∧
    Game.advantage (ProbComp.eval (frostNonceReuseKeyRecoveryExperiment (q := 11) 3 2 1 4))
      (PMF.pure false) = 1 ∧
    Game.advantage (ProbComp.eval (TS.tsUfCmaExperimentWithCap 3
      (frostThresholdViolationAdversary (1 : ZMod 11) params H_sig quorum 6 5)))
      (PMF.pure false) = 1 ∧
    Game.advantage (ProbComp.eval (TS.tsUfCmaExperiment
      (frostThresholdViolationAdversary (1 : ZMod 11) params H_sig quorum 6 5)))
      (PMF.pure false) = 0 :=
  ⟨frostThresholdSignature_honest_prob_one (1 : ZMod 11) _ _ _
      (by
        simp only [Shamir.authorized, Shamir.threshold_zmodShamirParams]
        decide) (5 : ZMod 11),
    frostThresholdSignature_identifiableAbort (1 : ZMod 11) _ _ _,
    frost_nonceReuse_keyRecovery_advantage_one (by decide) (by decide),
    frost_thresholdViolation_forgery_advantage_one (1 : ZMod 11) _ _ _ (by decide) 6 5,
    frost_thresholdViolation_rejected_under_strict_guard (1 : ZMod 11) _ _ _ (by decide) 6 5⟩

end NonVacuityWitnesses

end Cslib.Crypto.Protocols.Signatures
