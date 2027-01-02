/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.FieldSimp

/-!
# Salted Random-Oracle Deterministic-Nonce EdDSA: Definitions and Core Properties

Core domain types, signing, verification, completeness, response uniqueness, nonce-reuse
secret-key recovery, and perfect HVZK / commitment unpredictability over an arbitrary finite field
`F` and additive `F`-module `(G, g)` (without curve-specific cofactor-8 clearing or byte
clamping).

The oracle is a single domain-separated salted random oracle `H : EddsaDomain Salt Seed G M -> F`,
where `H (Sum.inl (a, skSeed, m))` is `H_nonce(a, (skSeed, m))` and `H (Sum.inr (a, R, pk, m))` is
`H_chal(a, (R, pk, m))`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaDomain`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaSig`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaChallenge`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaQuery`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaDistQuery`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaOnline`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaAdversary`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaDistOnline`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.EddsaDistAdversary`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaNonce`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaChallenge`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaSignWithNonce`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaSign`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaVerify`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaSimTranscript`.

## Main results

* `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaVerify_signWithNonce`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaVerify_sign`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsaResponse_unique`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_smul_eq_pk`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_eq_sk`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_of_signWithNonce_reuse`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.recoverSecretKey_of_nonce_reuse`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.eval_eddsaSimTranscript_eq_honest`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.eddsa_commit_prob_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Domain Types and Adversary Interfaces -/

/-- Domain-separated salted random-oracle input type: `Sum.inl (a, skSeed, m)` queries the
nonce-derivation oracle `H_nonce`, and `Sum.inr (a, R, pk, m)` queries the challenge oracle
`H_chal`. -/
public abbrev EddsaDomain (Salt Seed G M : Type) : Type :=
  (Salt × Seed × M) ⊕ (Salt × G × G × M)

/-- Salted EdDSA signature `(R, s)`. -/
@[ext]
public structure EddsaSig (G F : Type) where
  /-- Commitment group element `R = r * g`. -/
  R : G
  /-- Scalar response `s = r + c * sk`. -/
  s : F
  deriving DecidableEq

/-- Challenge input supplied to each round of an adaptive `q`-signing-query adversary. -/
public structure EddsaChallenge (Salt G F State : Type) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public verification key `pk = sk * g`. -/
  pk : G
  /-- Saved adversary state and signature returned by the previous signing query, if any. -/
  reply : Option (State × EddsaSig G F)

/-- Adaptive forgery adversary action: request a signature on `msg` or submit a forgery. -/
public inductive EddsaQuery (G M F State : Type) where
  /-- Request a signature on `msg`, passing `nextState` to the next round. -/
  | sign (msg : M) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : M) (sig : EddsaSig G F)

/-- Adaptive distinguisher action: request a signature on `msg` or output a decision bit. -/
public inductive EddsaDistQuery (M State : Type) where
  /-- Request a signature on `msg`, passing `nextState` to the next round. -/
  | sign (msg : M) (nextState : State)
  /-- Halt and output decision bit `bit`. -/
  | halt (bit : Bool)

/-- Online adversary callback for adaptive `EUF-CMA` and `SUF-CMA` salted EdDSA. -/
public abbrev EddsaOnline (Salt Seed G M F State : Type) : Type :=
  EddsaChallenge Salt G F State →
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) (EddsaQuery G M F State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive `EUF-CMA` and `SUF-CMA` salted EdDSA. -/
public abbrev EddsaAdversary (Salt Seed G M F State : Type) (S : ℕ) : Type :=
  AIROMAdversary (EddsaDomain Salt Seed G M) F S
    (EddsaChallenge Salt G F State) (EddsaQuery G M F State)

/-- Online adversary callback for deterministic-vs-randomized nonce distinguishing. -/
public abbrev EddsaDistOnline (Salt Seed G M F State : Type) : Type :=
  EddsaChallenge Salt G F State →
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) (EddsaDistQuery M State)

/-- `(S, T)`-`AI-ROM` adversary type for deterministic-vs-randomized nonce distinguishing. -/
public abbrev EddsaDistAdversary (Salt Seed G M F State : Type) (S : ℕ) : Type :=
  AIROMAdversary (EddsaDomain Salt Seed G M) F S
    (EddsaChallenge Salt G F State) (EddsaDistQuery M State)

/-! ### Signing, Verification, Correctness, and Uniqueness -/

/-- Nonce-derivation oracle projection `H_nonce(a, (skSeed, m))`. -/
@[expose] public def eddsaNonce {Salt Seed G M F : Type}
    (H : EddsaDomain Salt Seed G M → F) (a : Salt) (skSeed : Seed) (m : M) : F :=
  H (Sum.inl (a, skSeed, m))

/-- Challenge oracle projection `H_chal(a, (R, pk, m))`. -/
@[expose] public def eddsaChallenge {Salt Seed G M F : Type}
    (H : EddsaDomain Salt Seed G M → F) (a : Salt) (R pk : G) (m : M) : F :=
  H (Sum.inr (a, R, pk, m))

/-- Salted EdDSA signing with an explicit nonce `r : F`: sets `pk := sk * g`, `R := r * g`,
`c := H_chal(a, (R, pk, m))`, and returns `(R, r + c * sk)`. -/
@[expose] public def eddsaSignWithNonce {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (sk r : F) (m : M) : EddsaSig G F :=
  let pk := sk • g
  let R := r • g
  let c := eddsaChallenge H a R pk m
  ⟨R, r + c * sk⟩

/-- Deterministic-nonce salted EdDSA signing: derives `r := H_nonce(a, (skSeed, m))` and signs
with `eddsaSignWithNonce`. -/
@[expose] public def eddsaSign {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (sk : F) (skSeed : Seed) (m : M) :
    EddsaSig G F :=
  eddsaSignWithNonce g H a sk (eddsaNonce H a skSeed m) m

/-- Unfolding equality linking `eddsaSign` to `eddsaSignWithNonce`. -/
@[simp] public theorem eddsaSign_eq_signWithNonce {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (sk : F) (skSeed : Seed) (m : M) :
    eddsaSign g H a sk skSeed m = eddsaSignWithNonce g H a sk (eddsaNonce H a skSeed m) m :=
  rfl

/-- Salted EdDSA verification: rejects `pk = 0` and checks `sig.s * g = sig.R + c * pk` for
`c = H_chal(a, (sig.R, pk, m))`. -/
@[expose] public def eddsaVerify {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    (g : G) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (pk : G) (m : M)
    (sig : EddsaSig G F) : Bool :=
  decide (pk ≠ 0 ∧ sig.s • g = sig.R + eddsaChallenge H a sig.R pk m • pk)

/-- Exact verification correctness for explicit-nonce signing when `g != 0` and `sk != 0`. -/
@[simp] public theorem eddsaVerify_signWithNonce {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (H : EddsaDomain Salt Seed G M → F) (a : Salt)
    {sk : F} (hsk : sk ≠ 0) (r : F) (m : M) :
    eddsaVerify g H a (sk • g) m (eddsaSignWithNonce g H a sk r m) = true := by
  simp only [eddsaVerify, eddsaSignWithNonce, decide_eq_true_eq, add_smul, mul_smul]
  exact ⟨smul_ne_zero hsk hg, trivial⟩

/-- Exact verification correctness for deterministic-nonce salted EdDSA when `g != 0` and
`sk != 0`. -/
public theorem eddsaVerify_sign {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (H : EddsaDomain Salt Seed G M → F) (a : Salt)
    {sk : F} (hsk : sk ≠ 0) (skSeed : Seed) (m : M) :
    eddsaVerify g H a (sk • g) m (eddsaSign g H a sk skSeed m) = true :=
  eddsaVerify_signWithNonce hg H a hsk (eddsaNonce H a skSeed m) m

/-- For a nonzero generator `g`, the response `s` of a verifying signature is uniquely determined
by `(a, pk, m, R)`. -/
public theorem eddsaResponse_unique {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (pk : G) (m : M)
    {R : G} {s₁ s₂ : F}
    (h₁ : eddsaVerify g H a pk m ⟨R, s₁⟩ = true)
    (h₂ : eddsaVerify g H a pk m ⟨R, s₂⟩ = true) : s₁ = s₂ := by
  simp only [eddsaVerify, decide_eq_true_eq] at h₁ h₂
  have heq : (s₁ - s₂) • g = 0 := by
    rw [sub_smul, h₁.2, h₂.2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hg)

/-! ### Nonce-Reuse Key Recovery -/

/-- Explicit key-recovery formula from two responses `s1, s2` sharing commitment `R` under
distinct challenges `c1 != c2`: `(s1 - s2) / (c1 - c2)`. -/
@[expose] public def recoverSecretKey {F : Type} [Field F] (s₁ s₂ c₁ c₂ : F) : F :=
  (s₁ - s₂) / (c₁ - c₂)

/-- Two verifying signatures sharing the same commitment `R` with distinct challenges
`c1 != c2` yield a scalar whose `g`-multiple equals `pk`. -/
public theorem recoverSecretKey_smul_eq_pk {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    (g : G) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (pk : G) (m₁ m₂ : M)
    {R : G} {s₁ s₂ : F}
    (h₁ : eddsaVerify g H a pk m₁ ⟨R, s₁⟩ = true)
    (h₂ : eddsaVerify g H a pk m₂ ⟨R, s₂⟩ = true)
    (hc : eddsaChallenge H a R pk m₁ ≠ eddsaChallenge H a R pk m₂) :
    recoverSecretKey s₁ s₂ (eddsaChallenge H a R pk m₁) (eddsaChallenge H a R pk m₂) • g = pk := by
  simp only [eddsaVerify, decide_eq_true_eq] at h₁ h₂
  have hdiff : (s₁ - s₂) • g =
      (eddsaChallenge H a R pk m₁ - eddsaChallenge H a R pk m₂) • pk := by
    rw [sub_smul, h₁.2, h₂.2, add_sub_add_left_eq_sub, sub_smul]
  have hne : eddsaChallenge H a R pk m₁ - eddsaChallenge H a R pk m₂ ≠ 0 := sub_ne_zero.mpr hc
  rw [recoverSecretKey, div_eq_inv_mul, mul_smul, hdiff, inv_smul_smul₀ hne]

/-- Exact secret-key recovery from two verifying signatures sharing `R` under `pk = sk * g` with
`g != 0` and distinct challenges `c1 != c2`. -/
public theorem recoverSecretKey_eq_sk {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (sk : F) (m₁ m₂ : M)
    {R : G} {s₁ s₂ : F}
    (h₁ : eddsaVerify g H a (sk • g) m₁ ⟨R, s₁⟩ = true)
    (h₂ : eddsaVerify g H a (sk • g) m₂ ⟨R, s₂⟩ = true)
    (hc : eddsaChallenge H a R (sk • g) m₁ ≠ eddsaChallenge H a R (sk • g) m₂) :
    recoverSecretKey s₁ s₂ (eddsaChallenge H a R (sk • g) m₁) (eddsaChallenge H a R (sk • g) m₂) =
      sk := by
  have hpk := recoverSecretKey_smul_eq_pk g H a (sk • g) m₁ m₂ h₁ h₂ hc
  have hzero : (recoverSecretKey s₁ s₂ (eddsaChallenge H a R (sk • g) m₁)
      (eddsaChallenge H a R (sk • g) m₂) - sk) • g = 0 := by
    rw [sub_smul, hpk, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hg)

/-- Explicit secret-key recovery from two `eddsaSignWithNonce` signatures that reuse the same
nonce `r` under distinct challenges `c1 != c2`. -/
public theorem recoverSecretKey_of_signWithNonce_reuse {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (sk r : F) (m₁ m₂ : M)
    (hc : eddsaChallenge H a (r • g) (sk • g) m₁ ≠ eddsaChallenge H a (r • g) (sk • g) m₂) :
    recoverSecretKey
      (eddsaSignWithNonce g H a sk r m₁).s
      (eddsaSignWithNonce g H a sk r m₂).s
      (eddsaChallenge H a (r • g) (sk • g) m₁)
      (eddsaChallenge H a (r • g) (sk • g) m₂) = sk := by
  simp only [eddsaSignWithNonce, recoverSecretKey]
  have hne : eddsaChallenge H a (r • g) (sk • g) m₁ - eddsaChallenge H a (r • g) (sk • g) m₂ ≠ 0 :=
    sub_ne_zero.mpr hc
  field_simp [hne]
  ring

/-- Explicit secret-key recovery from two deterministic `eddsaSign` signatures whose derived
nonces collide (`H_nonce(a, skSeed1, m1) = H_nonce(a, skSeed2, m2)`) under distinct challenges
`c1 != c2`. -/
public theorem recoverSecretKey_of_nonce_reuse {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (H : EddsaDomain Salt Seed G M → F) (a : Salt) (sk : F)
    (skSeed₁ skSeed₂ : Seed) (m₁ m₂ : M)
    (hr : eddsaNonce H a skSeed₁ m₁ = eddsaNonce H a skSeed₂ m₂)
    (hc : eddsaChallenge H a (eddsaNonce H a skSeed₁ m₁ • g) (sk • g) m₁ ≠
      eddsaChallenge H a (eddsaNonce H a skSeed₁ m₁ • g) (sk • g) m₂) :
    recoverSecretKey
      (eddsaSign g H a sk skSeed₁ m₁).s
      (eddsaSign g H a sk skSeed₂ m₂).s
      (eddsaChallenge H a (eddsaSign g H a sk skSeed₁ m₁).R (sk • g) m₁)
      (eddsaChallenge H a (eddsaSign g H a sk skSeed₁ m₁).R (sk • g) m₂) = sk := by
  have hsign₂ : eddsaSign g H a sk skSeed₂ m₂ =
      eddsaSignWithNonce g H a sk (eddsaNonce H a skSeed₁ m₁) m₂ := by
    simp only [eddsaSign, hr]
  rw [hsign₂, eddsaSign]
  exact recoverSecretKey_of_signWithNonce_reuse g H a sk (eddsaNonce H a skSeed₁ m₁) m₁ m₂ hc

/-! ### Honest-Verifier Zero Knowledge and Commitment Unpredictability over `F` -/

/-- Secret-key-free HVZK transcript simulator over any finite field `F`. -/
@[expose] public noncomputable def eddsaSimTranscript {G F : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] (g pk : G) :
    ProbComp (G × F × F) := do
  let c ← $ᵗ F
  let s ← $ᵗ F
  return (s • g - c • pk, c, s)

/-- Honest transcript sampler outputting `(r * g, c, r + c * sk)` for independent uniform
`r, c in F`. -/
@[expose] public noncomputable def eddsaHonestTranscript {G F : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] (g : G) (sk : F) :
    ProbComp (G × F × F) := do
  let r ← $ᵗ F
  let c ← $ᵗ F
  return (r • g, c, r + c * sk)

/-- Perfect HVZK: `eddsaSimTranscript g (sk * g)` matches the exact distribution of an honest
transcript `eddsaHonestTranscript g sk`. -/
public theorem eval_eddsaSimTranscript_eq_honest {G F : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    (g : G) (sk : F) :
    ProbComp.eval (eddsaSimTranscript g (sk • g)) =
      ProbComp.eval (eddsaHonestTranscript g sk) := by
  classical
  ext ⟨R, c₀, s₀⟩
  have hL : ProbComp.eval (eddsaSimTranscript g (sk • g)) (R, c₀, s₀) =
      (Fintype.card F : ℝ≥0∞)⁻¹ * (Fintype.card F : ℝ≥0∞)⁻¹ *
        if R = s₀ • g - c₀ • (sk • g) then 1 else 0 := by
    simp only [eddsaSimTranscript, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, Prod.mk.injEq]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs
        simp [hs.symm]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun s _ => by simp [hc.symm]
    · simp
  have hR_eq : ProbComp.eval (eddsaHonestTranscript g sk) (R, c₀, s₀) =
      (Fintype.card F : ℝ≥0∞)⁻¹ * (Fintype.card F : ℝ≥0∞)⁻¹ *
        if R = (s₀ - c₀ * sk) • g then 1 else 0 := by
    simp only [eddsaHonestTranscript, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
      PMF.pure_apply, Prod.mk.injEq]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single (s₀ - c₀ * sk)]
    · rw [Finset.sum_eq_single c₀]
      · simp
      · intro c _ hc
        simp [hc.symm]
      · simp
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c₀ = c
      · subst hc
        have hs : s₀ ≠ r + c₀ * sk := fun h => hr (by
          rw [h]
          ring)
        simp [hs]
      · simp [hc]
    · simp
  have hsub : s₀ • g - c₀ • (sk • g) = (s₀ - c₀ * sk) • g := by
    rw [sub_smul, mul_smul]
  rw [hL, hR_eq, hsub]

/-- Unpredictable commitments: for `g != 0`, a uniform nonce `r in F` produces any fixed
commitment `t : G` with probability at most `1 / |F|`. -/
public theorem eddsa_commit_prob_le {G F : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (t : G) :
    Pr[do let r ← $ᵗ F; pure (decide (r • g = t))] ≤ (1 : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hinj : Function.Injective fun r : F => r • g := fun r₁ r₂ h => by
    dsimp only at h
    have h0 : (r₁ - r₂) • g = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hg)
  have heval : ProbComp.eval (do let r ← $ᵗ F; pure (decide (r • g = t))) true =
      ((Finset.univ.filter fun r : F => r • g = t).card : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
      tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
      eq_comm (a := true), decide_eq_true_eq]
  have hcard : (Finset.univ.filter fun r : F => r • g = t).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hinj (ha.trans hb.symm)
  rw [show Pr[do let r ← $ᵗ F; pure (decide (r • g = t))] =
      (ProbComp.eval (do let r ← $ᵗ F; pure (decide (r • g = t))) true).toReal from rfl, heval,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end Cslib.Crypto.AIROM.SaltedEdDSA
