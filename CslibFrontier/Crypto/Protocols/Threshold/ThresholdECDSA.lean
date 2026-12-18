/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
public import CslibFrontier.Crypto.Protocols.Threshold.ThresholdECDSA.MtA
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Threshold ECDSA: GG20 / CGGMP21 Presigning, Non-Malleability, Proactive Refresh, and Reuse Attack

This module formalizes the threshold ECDSA signing pipeline of GG20 ([GennaroGoldfeder2020]) and
CGGMP21 ([CanettiGennaroGoldfederMakriyannisPeled2021]), presignature rerandomization and
non-malleability ([GrothShoup2022]; [CanettiGennaroGoldfederMakriyannisPeled2021]), proactive share
refreshing against mobile adversaries ([HerzbergJareckiKrawczykYung1995];
[CanettiGennaroGoldfederMakriyannisPeled2021]), and the presignature-reuse key-recovery attack,
building on `ecdsaPublicKey`, `ecdsaSign`, `ecdsaVerify` from
`CslibFrontier/Crypto/Protocols/Threshold/LindellECDSA.lean` ([JohnsonMenezesVanstone2001]) and
the pairwise `MtA` / committee multiplication layer in
`CslibFrontier/Crypto/Protocols/Threshold/ThresholdECDSA/MtA.lean`.

## Protocol components and results

1. **GG20 / CGGMP21 Presigning and Online Signing (`PresignSecrets`, `PresignMtATranscript`,
   `PresignPublicData`, `Presignature`, `presignBuild`, `onlinePartialSign`, `onlineAggregate`,
   `thresholdECDSASign`):**
   - Committee `S` holds additive key shares `x_i` (`∑ x_i = x`), additive inverse-nonce shares
     `k_i` (`∑ k_i = k ≠ 0`), and additive masking shares `γ_i` (`∑ γ_i = γ ≠ 0`).
   - Pairwise `MtA` computes additive shares `δ_i` of `k * γ` and `σ_i` of `k * x`, revealing
     `δ = ∑ δ_i = k * γ` and `Γ = ∑ (γ_i • g) = γ • g`, giving `R = δ⁻¹ • Γ = k⁻¹ • g` and
     `r = rx R`.
   - Online signing outputs `s_i = k_i * m' + r * σ_i`, aggregating to `s = k * (m' + r * x)`.
   - `thresholdECDSASign_eq_ecdsaSign` and `thresholdECDSASign_correct` prove exact equality with
     single-party `ecdsaSign` and verification under `ecdsaVerify`, with
     `thresholdECDSASign_shamir_correct` initializing directly from Shamir shares via
     `shamirToAdditive`.
2. **Presigning Non-Malleability & Naive-Presignature Malleability Witness:**
   - *Additive rerandomization* (`RerandPresignature`, `rerandPresignSign`,
     `rerandPresignSign_correct`; [GrothShoup2022]): shifting `R' = R + τ • g` with
     `δ'_i = δ_i + τ * γ_i` and `s_i = δ'⁻¹ * (γ_i * m' + r' * w_i)` verifies under `ecdsaVerify`
     with no extra `MtA` rounds. *Multiplicative rerandomization* (`rerandGG20Presign`,
     `rerandGG20Sign_correct`) shifts `R' = τ⁻¹ • R` directly on GG20 presignatures.
   - *Committed presignature non-malleability* (`committedPresigMalleabilityGame`,
     `advantage_committedPresigMalleability_eq_zero`): when each party commits to
     `(Γ_i, δ_i • g)` in round 1 over a prime-order group (`g ≠ 0`), every rushing adversary fails
     to alter the verified nonce point `R`, achieving `Game.advantage = 0`.
   - *Ideal-hash rerandomization target unpredictability* (`rerandTargetGame`, `rerandRxTargetGame`,
     `advantage_rerandTargetGame_le`, `advantage_rerandPointTargetGame_le`,
     `advantage_rerandRxTargetGame_le`): under uniform ideal shift `τ ← U(ZMod q)` with `g ≠ 0`,
     hitting any target set `T : Finset G` has `Game.advantage ≤ T.card / q` (`≤ 1 / q` for a
     single point, and `≤ 2 / q` for any target `x`-coordinate under 2-to-1 EC symmetry).
   - *Naive-presignature malleability witness* (`naivePresigMalleabilityGame`,
     `naiveGammaShiftOpening`, `naiveDeltaShiftOpening`,
     `advantage_naiveGammaShiftMalleability_eq_one`,
     `advantage_naiveDeltaShiftMalleability_eq_one`): omitting round-1 consistency commitments lets
     a rushing adversary controlling a single party `a ∈ S` shift `Γ_a` or `δ_a` to force an
     arbitrary target nonce point `R_target` (or arbitrary nonzero scalar multiple `c • R_hon`)
     with `Game.advantage = 1`.
3. **Proactive Share Refresh Security Game (`proactiveRefresh`, `MobileAdvView`,
   `proactiveRefreshGame`, `staleRefreshGame`, `staleRefreshKeyRecoveryGame`):**
   - Each party `i ∈ S` deals zero-shares `z_{i,j}` summing to `0`, updating
     `x'_j = x_j + ∑ i ∈ S, z_{i,j}` while preserving the secret key (`sum_proactiveRefresh`) and
     ECDSA public key (`ecdsaPublicKey_proactiveRefresh`).
   - For ANY mobile adversary corrupting strict subsets `C₁ ⊊ S` in epoch 1 and `C₂ ⊊ S` in
     epoch 2—even when `C₁ ∪ C₂ = S` covers every party—a single honest party sampling a uniform
     zero-sharing makes `MobileAdvView` exact uniform (`proactiveRefreshView_eq_uniform`) and
     yields `Game.advantage (proactiveRefreshGame ... x₀ D) (proactiveRefreshGame ... x₁ D) = 0`
     (`advantage_proactiveRefreshGame_eq_zero`).
   - When refresh is omitted (`z = 0`) and `S ⊆ C₁ ∪ C₂`, `staleRefreshRecoverSk` recovers `x`
     exactly and achieves `Game.advantage = 1` in both distinguishing and key-recovery games
     (`advantage_staleRefreshDistinguish_eq_one`, `advantage_staleRefreshKeyRecovery_eq_one`).
4. **Checked Presignature-Reuse Key-Recovery Attack Witness (`presigReuseRecoverInvNonce`,
   `presigReuseRecoverEffNonce`, `presigReuseRecoverSk`, `presigReuseKeyRecoveryGame`):**
   - Reusing the same presignature across any two distinct messages `m₁ ≠ m₂` forces `s₁ ≠ s₂`
     (`presigReuse_s_ne`), recovers `k = (s₁ - s₂) * (m₁ - m₂)⁻¹` and
     `k⁻¹ = (m₁ - m₂) * (s₁ - s₂)⁻¹`, recovers the exact aggregate secret key
     `x = r⁻¹ * (s₁ * k⁻¹ - m₁)` (`presigReuseRecoverSk_eq_secretKey`), and wins
     `presigReuseKeyRecoveryGame` with exact `Game.advantage = 1`
     (`advantage_presigReuseKeyRecoveryGame_eq_one`).

## Scope

All theorems are fixed-instance algebraic and exact-`PMF` results over prime-order groups
(`[Fact q.Prime]`, `[AddCommGroup G]`, `[Module (ZMod q) G]`) using canonical `Game.advantage`
(`ℝ≥0`). Interactive zero-knowledge proofs of `MtA` consistency, UC composability, full ECDSA
EUF-CMA unforgeability in the generic group model, and word-level PPT realizations are outside the
scope of this module.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresignSecrets`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresignMtATranscript`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresignPublicData`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.Presignature`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presignBuild`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.onlinePartialSign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.onlineAggregate`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign`: GG20 / CGGMP21 presigning
  and online signing.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.RerandPresignature`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandPresignSign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandGG20Presign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresigCommit`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresigOpening`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.committedPresigMalleabilityGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandTargetGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandRxTargetGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.naivePresigMalleabilityGame`: presignature
  rerandomization and non-malleability / malleability games.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.proactiveRefresh`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.MobileAdvView`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.proactiveRefreshGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.staleRefreshRecoverSk`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.staleRefreshGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.staleRefreshKeyRecoveryGame`: proactive
  zero-sharing refresh and mobile-adversary games.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverInvNonce`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverEffNonce`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverSk`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseKeyRecoveryGame`: presignature-reuse
  nonce and key recovery.

## Main results

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_eq_ecdsaSign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_shamir_correct`: threshold
  ECDSA signing correctness.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandPresignSign_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandGG20Sign_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_committedPresigMalleability_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_rerandTargetGame_le`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_rerandRxTargetGame_le`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_naiveGammaShiftMalleability_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_naiveDeltaShiftMalleability_eq_one`:
  presignature rerandomization, non-malleability, and naive malleability witnesses.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_proactiveRefresh`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.ecdsaPublicKey_proactiveRefresh`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.proactiveRefreshView_eq_uniform`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_proactiveRefreshGame_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_staleRefreshDistinguish_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_staleRefreshKeyRecovery_eq_one`:
  proactive refresh key preservation, mobile-adversary zero-advantage privacy, and stale-refresh
  attacks.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuse_s_ne`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverInvNonce_eq`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverEffNonce_eq`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverSk_eq_secretKey`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_presigReuseKeyRecoveryGame_eq_one`:
  presignature-reuse key-recovery exactness and `Game.advantage = 1` witness.

## References

* [R. Gennaro, S. Goldfeder, *One Round Threshold ECDSA with Identifiable
  Abort*][GennaroGoldfeder2020].
* [R. Canetti, R. Gennaro, S. Goldfeder, N. Makriyannis, U. Peled, *UC Non-Interactive, Proactive,
  Threshold ECDSA with Identifiable Aborts*][CanettiGennaroGoldfederMakriyannisPeled2021].
* [J. Groth, V. Shoup, *On the Security of ECDSA with Additive Key Derivation and
  Presignatures*][GrothShoup2022].
* [A. Herzberg, S. Jarecki, H. Krawczyk, M. Yung, *Proactive Secret Sharing Or: How to Cope With
  Perpetual Leakage*][HerzbergJareckiKrawczykYung1995].
* [D. Johnson, A. Menezes, S. Vanstone, *The Elliptic Curve Digital Signature Algorithm
  (ECDSA)*][JohnsonMenezesVanstone2001].
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.ThresholdECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. GG20 / CGGMP21 Presigning, Online Signing, and Full Correctness -/

section Signing

/-- Secret per-party presigning inputs held by committee members: additive inverse-nonce shares
`k_i` (`∑ k_i = k ≠ 0`) and additive masking shares `γ_i` (`∑ γ_i = γ ≠ 0`). -/
@[ext] structure PresignSecrets (Party : Type*) (q : ℕ) where
  /-- Additive share `k_i` of the inverse ephemeral nonce `k = ∑ k_i`. -/
  kShare : Party → ZMod q
  /-- Additive share `γ_i` of the masking scalar `γ = ∑ γ_i`. -/
  gammaShare : Party → ZMod q

/-- Pairwise `MtA` transcript matrices produced during GG20 / CGGMP21 presigning: `deltaMtA`
computes `k * γ` and `sigmaMtA` computes `k * x`. -/
@[ext] structure PresignMtATranscript (Party : Type*) (q : ℕ) where
  /-- Pairwise `MtA` outputs for the product `(∑ k_i) * (∑ γ_j)`. -/
  deltaMtA : MtAMatrix Party q
  /-- Pairwise `MtA` outputs for the product `(∑ k_i) * (∑ x_j)`. -/
  sigmaMtA : MtAMatrix Party q

/-- Public data revealed by the presigning phase: per-party `Γ_i = γ_i • g` and `δ_i`, aggregate
`Γ = ∑ Γ_i` and `δ = ∑ δ_i`, nonce point `R = δ⁻¹ • Γ`, and `x`-coordinate `r = rx R`. -/
@[ext] structure PresignPublicData (Party : Type*) (q : ℕ) (G : Type) where
  /-- Per-party masking group commitment `Γ_i = γ_i • g`. -/
  gammaPoint : Party → G
  /-- Per-party additive share `δ_i` of `k * γ`. -/
  deltaShare : Party → ZMod q
  /-- Aggregate masking point `Γ = ∑ i ∈ S, Γ_i`. -/
  gammaAgg : G
  /-- Aggregate revealed scalar `δ = ∑ i ∈ S, δ_i`. -/
  delta : ZMod q
  /-- Derived ECDSA nonce point `R = δ⁻¹ • Γ`. -/
  noncePoint : G
  /-- Projected `x`-coordinate `r = rx R`. -/
  r : ZMod q

/-- Completed GG20 / CGGMP21 presignature combining public nonce data with each party's retained
secret shares `k_i` and `σ_i` (where `∑ σ_i = k * x`). -/
@[ext] structure Presignature (Party : Type*) (q : ℕ) (G : Type) where
  /-- Public presignature data `(Γ_i, δ_i, Γ, δ, R, r)`. -/
  pub : PresignPublicData Party q G
  /-- Retained per-party additive inverse-nonce share `k_i`. -/
  kShare : Party → ZMod q
  /-- Retained per-party additive share `σ_i` of `k * x`. -/
  sigmaShare : Party → ZMod q

variable {q : ℕ} {Party : Type*} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Execute the offline presigning phase over committee `S` from additive key shares `xShare`,
presigning secrets `sec`, and pairwise `MtA` transcript `mta`. -/
@[expose] def presignBuild [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) : Presignature Party q G :=
  let gammaPoint : Party → G := fun i => sec.gammaShare i • g
  let deltaShare : Party → ZMod q :=
    committeeMulShare S sec.kShare sec.gammaShare mta.deltaMtA
  let sigmaShare : Party → ZMod q :=
    committeeMulShare S sec.kShare xShare mta.sigmaMtA
  let gammaAgg : G := ∑ i ∈ S, gammaPoint i
  let delta : ZMod q := ∑ i ∈ S, deltaShare i
  let noncePoint : G := delta⁻¹ • gammaAgg
  { pub := ⟨gammaPoint, deltaShare, gammaAgg, delta, noncePoint, rx noncePoint⟩
    kShare := sec.kShare
    sigmaShare := sigmaShare }

/-- Online signing partial signature `s_i = k_i * m' + r * σ_i` produced by party `i` from a
completed `Presignature` and message hash `m'`. -/
@[expose] def onlinePartialSign (presig : Presignature Party q G) (m' : ZMod q) (i : Party) :
    ZMod q :=
  presig.kShare i * m' + presig.pub.r * presig.sigmaShare i

/-- Aggregate partial signatures `partialSigs` over committee `S` into the ECDSA pair `(r, ∑ s_i)`.
-/
@[expose] def onlineAggregate (S : Finset Party) (presig : Presignature Party q G)
    (partialSigs : Party → ZMod q) : ZMod q × ZMod q :=
  (presig.pub.r, ∑ i ∈ S, partialSigs i)

/-- Complete GG20 / CGGMP21 threshold ECDSA signing pipeline: build the presignature via pairwise
`MtA` and aggregate honest online partial signatures on message hash `m'`. -/
@[expose] def thresholdECDSASign [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) (m' : ZMod q) : ZMod q × ZMod q :=
  let presig := presignBuild S g rx xShare sec mta
  onlineAggregate S presig (onlinePartialSign presig m')

/-- When `mta.deltaMtA` is valid on `S`, the revealed aggregate scalar `δ` equals
`(∑ k_i) * (∑ γ_i)`. -/
theorem presignBuild_delta [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare) :
    (presignBuild S g rx xShare sec mta).pub.delta =
      (∑ i ∈ S, sec.kShare i) * (∑ i ∈ S, sec.gammaShare i) :=
  sum_committeeMulShare S sec.kShare sec.gammaShare mta.deltaMtA hδ

/-- When `mta.deltaMtA` is valid on `S` and `γ = ∑ γ_i ≠ 0`, the presignature nonce point
`R = δ⁻¹ • Γ` equals `k⁻¹ • g` (canceling the masking scalar `γ`). -/
theorem presignBuild_noncePoint [Fact q.Prime] [DecidableEq Party] (S : Finset Party) (g : G)
    (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q)
    (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare) :
    (presignBuild S g rx xShare sec mta).pub.noncePoint =
      (∑ i ∈ S, sec.kShare i)⁻¹ • g := by
  change (presignBuild S g rx xShare sec mta).pub.delta⁻¹ •
      (∑ i ∈ S, sec.gammaShare i • g) = _
  rw [presignBuild_delta S g rx xShare sec mta hδ, ← Finset.sum_smul, smul_smul, mul_inv,
    mul_assoc, inv_mul_cancel₀ hγ, mul_one]

/-- Aggregate online signature scalar `s = ∑ s_i` equals `k * (m' + r * x)` whenever `sigmaMtA` is
valid on `S`. -/
theorem thresholdECDSASign_snd [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) (m' : ZMod q)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    (thresholdECDSASign S g rx xShare sec mta m').2 =
      (∑ i ∈ S, sec.kShare i) *
        (m' + (presignBuild S g rx xShare sec mta).pub.r * (∑ i ∈ S, xShare i)) := by
  simp only [thresholdECDSASign, onlineAggregate, onlinePartialSign, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hsumσ : ∑ i ∈ S, (presignBuild S g rx xShare sec mta).sigmaShare i =
      (∑ i ∈ S, sec.kShare i) * (∑ i ∈ S, xShare i) :=
    sum_committeeMulShare S sec.kShare xShare mta.sigmaMtA hσ
  change (∑ i ∈ S, sec.kShare i) * m' +
      (presignBuild S g rx xShare sec mta).pub.r *
        (∑ i ∈ S, (presignBuild S g rx xShare sec mta).sigmaShare i) = _
  rw [hsumσ]
  ring

/-- **Exact equivalence with single-party ECDSA signing** ([GennaroGoldfeder2020];
[CanettiGennaroGoldfederMakriyannisPeled2021]): when `∑ x_i = xUnit`, `k = ∑ k_i ≠ 0`,
`γ = ∑ γ_i ≠ 0`, and both `MtA` matrices are valid on `S`, `thresholdECDSASign` produces the exact
same `(r, s)` pair as `ecdsaSign g rx xUnit (Units.mk0 k hk)⁻¹ m'`. -/
theorem thresholdECDSASign_eq_ecdsaSign [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ} (xShare : Party → ZMod q)
    (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : PresignSecrets Party q) (mta : PresignMtATranscript Party q) (m' : ZMod q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    thresholdECDSASign S g rx xShare sec mta m' =
      ecdsaSign g rx xUnit (Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ m' := by
  have hR : (presignBuild S g rx xShare sec mta).pub.noncePoint =
      (((Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ : (ZMod q)ˣ) : ZMod q) • g := by
    rw [presignBuild_noncePoint S g rx xShare sec mta hγ hδ, Units.val_inv_eq_inv_val,
      Units.val_mk0]
  have hr : (presignBuild S g rx xShare sec mta).pub.r =
      rx ((((Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ : (ZMod q)ˣ) : ZMod q) • g) :=
    congrArg rx hR
  refine Prod.ext hr ?_
  rw [thresholdECDSASign_snd S g rx xShare sec mta m' hσ, hx, hr]
  simp only [ecdsaSign, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]

/-- **Full Threshold ECDSA Signing Correctness**: every non-degenerate signature `(r, s)`
(`r ≠ 0`, `s ≠ 0`) produced by `thresholdECDSASign` verifies under `ecdsaVerify` for the joint
public key `ecdsaPublicKey g xUnit`. -/
theorem thresholdECDSASign_correct [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ} (xShare : Party → ZMod q)
    (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : PresignSecrets Party q) (mta : PresignMtATranscript Party q) (m' : ZMod q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare)
    (hr : (thresholdECDSASign S g rx xShare sec mta m').1 ≠ 0)
    (hs : (thresholdECDSASign S g rx xShare sec mta m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (thresholdECDSASign S g rx xShare sec mta m') = true := by
  have heq := thresholdECDSASign_eq_ecdsaSign S g rx xShare hx sec mta m' hk hγ hδ hσ
  rw [heq] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g rx xUnit (Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ m' hr hs

/-- **End-to-end Shamir-initialized threshold ECDSA correctness**: converting Shamir shares of
`xUnit` on any authorized committee `S` via `shamirToAdditive` and running `thresholdECDSASign`
produces a signature accepted by `ecdsaVerify`. -/
theorem thresholdECDSASign_shamir_correct [Fact q.Prime] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (rand : Shamir.Randomness params)
    {xUnit : (ZMod q)ˣ} {S : Finset Party} (hS : Shamir.authorized params S)
    (g : G) (rx : G → ZMod q) (sec : PresignSecrets Party q) (mta : PresignMtATranscript Party q)
    (m' : ZMod q) (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare
      (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))))
    (hr : (thresholdECDSASign S g rx
      (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))) sec mta m').1 ≠ 0)
    (hs : (thresholdECDSASign S g rx
      (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))) sec mta m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (thresholdECDSASign S g rx
        (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))) sec mta m') =
      true :=
  thresholdECDSASign_correct S g rx _
    (sum_shamirToAdditive params rand (xUnit : ZMod q) hS) sec mta m' hk hγ hδ hσ hr hs

end Signing

/-! ### 2. Presigning Non-Malleability, Rerandomization, and Naive Malleability Witness -/

section NonMalleability

variable {q : ℕ} {Party : Type*} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Secret shares for an additively rerandomizable threshold ECDSA presignature
([GrothShoup2022]): additive effective-nonce shares `u_i` (`R = (∑ u_i) • g`) and masking shares
`γ_i` (`∑ γ_i = γ ≠ 0`). -/
@[ext] structure RerandPresignSecrets (Party : Type*) (q : ℕ) where
  /-- Additive share `u_i` of the effective nonce `u = ∑ u_i` (`R = u • g`). -/
  uShare : Party → ZMod q
  /-- Additive share `γ_i` of the masking scalar `γ = ∑ γ_i`. -/
  gammaShare : Party → ZMod q

/-- Pairwise `MtA` matrices for an additively rerandomizable presignature: `ugMtA` computes
`(∑ u_i) * (∑ γ_j)` and `gxMtA` computes `(∑ γ_i) * (∑ x_j)`. -/
@[ext] structure RerandPresignMtA (Party : Type*) (q : ℕ) where
  /-- Pairwise `MtA` outputs for `u * γ`. -/
  ugMtA : MtAMatrix Party q
  /-- Pairwise `MtA` outputs for `γ * x`. -/
  gxMtA : MtAMatrix Party q

/-- Additively rerandomizable threshold ECDSA presignature supporting online additive nonce shifts
`R' = R + τ • g` with zero additional `MtA` rounds. -/
@[ext] structure RerandPresignature (Party : Type*) (q : ℕ) (G : Type) where
  /-- Unshifted aggregate nonce point `R = ∑ i ∈ S, u_i • g`. -/
  noncePoint : G
  /-- Retained masking shares `γ_i`. -/
  gammaShare : Party → ZMod q
  /-- Additive shares `δ_i` of `u * γ`. -/
  deltaShare : Party → ZMod q
  /-- Additive shares `w_i` of `γ * x`. -/
  wShare : Party → ZMod q

/-- Build an additively rerandomizable presignature over committee `S`. -/
@[expose] def rerandPresignBuild [DecidableEq Party] (S : Finset Party) (g : G)
    (xShare : Party → ZMod q) (sec : RerandPresignSecrets Party q)
    (mta : RerandPresignMtA Party q) : RerandPresignature Party q G where
  noncePoint := ∑ i ∈ S, sec.uShare i • g
  gammaShare := sec.gammaShare
  deltaShare := committeeMulShare S sec.uShare sec.gammaShare mta.ugMtA
  wShare := committeeMulShare S sec.gammaShare xShare mta.gxMtA

/-- Online signing with additive presignature rerandomization `R' = R + τ • g` ([GrothShoup2022]):
each party shifts `δ'_i = δ_i + τ * γ_i`, reveals `δ' = ∑ δ'_i = (u + τ) * γ`, and outputs partial
signature `s_i = δ'⁻¹ * (γ_i * m' + r' * w_i)` where `r' = rx (R + τ • g)`. -/
@[expose] def rerandPresignSign (S : Finset Party) (g : G) (rx : G → ZMod q)
    (presig : RerandPresignature Party q G) (τ m' : ZMod q) : ZMod q × ZMod q :=
  let r' := rx (presig.noncePoint + τ • g)
  let delta' := ∑ i ∈ S, (presig.deltaShare i + τ * presig.gammaShare i)
  let s' := ∑ i ∈ S, delta'⁻¹ * (presig.gammaShare i * m' + r' * presig.wShare i)
  (r', s')

/-- **Additive rerandomized presignature equivalence with `ecdsaSign`**: shifting `R` to
`R' = R + τ • g` produces `ecdsaSign g rx xUnit (Units.mk0 (u + τ) huτ) m'`. -/
theorem rerandPresignSign_eq_ecdsaSign [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ} (xShare : Party → ZMod q)
    (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : RerandPresignSecrets Party q) (mta : RerandPresignMtA Party q) (τ m' : ZMod q)
    (huτ : (∑ i ∈ S, sec.uShare i) + τ ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hug : mta.ugMtA.ValidOn S sec.uShare sec.gammaShare)
    (hgx : mta.gxMtA.ValidOn S sec.gammaShare xShare) :
    rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m' =
      ecdsaSign g rx xUnit (Units.mk0 ((∑ i ∈ S, sec.uShare i) + τ) huτ) m' := by
  have hR' : (rerandPresignBuild S g xShare sec mta).noncePoint + τ • g =
      (((Units.mk0 ((∑ i ∈ S, sec.uShare i) + τ) huτ : (ZMod q)ˣ) : ZMod q)) • g := by
    change (∑ i ∈ S, sec.uShare i • g) + τ • g = _
    rw [← Finset.sum_smul, ← add_smul, Units.val_mk0]
  have hδ' :
      ∑ i ∈ S,
          ((rerandPresignBuild S g xShare sec mta).deltaShare i +
            τ * (rerandPresignBuild S g xShare sec mta).gammaShare i) =
        ((∑ i ∈ S, sec.uShare i) + τ) * (∑ i ∈ S, sec.gammaShare i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ i ∈ S, committeeMulShare S sec.uShare sec.gammaShare mta.ugMtA i) +
        τ * (∑ i ∈ S, sec.gammaShare i) = _
    rw [sum_committeeMulShare S sec.uShare sec.gammaShare mta.ugMtA hug]
    ring
  have hw : ∑ i ∈ S, (rerandPresignBuild S g xShare sec mta).wShare i =
      (∑ i ∈ S, sec.gammaShare i) * (xUnit : ZMod q) := by
    change ∑ i ∈ S, committeeMulShare S sec.gammaShare xShare mta.gxMtA i = _
    rw [sum_committeeMulShare S sec.gammaShare xShare mta.gxMtA hgx, hx]
  refine Prod.ext (congrArg rx hR') ?_
  simp only [rerandPresignSign, ecdsaSign, hR', ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, hδ', hw, Units.val_mk0]
  change (((∑ i ∈ S, sec.uShare i) + τ) * (∑ i ∈ S, sec.gammaShare i))⁻¹ *
      ((∑ i ∈ S, sec.gammaShare i) * m' +
        rx (((∑ i ∈ S, sec.uShare i) + τ) • g) *
          ((∑ i ∈ S, sec.gammaShare i) * (xUnit : ZMod q))) = _
  field_simp [huτ, hγ]

/-- **Additive rerandomized presignature verification** ([GrothShoup2022]): any non-degenerate
signature produced by `rerandPresignSign` with shift `R' = R + τ • g` verifies under `ecdsaVerify`.
-/
theorem rerandPresignSign_correct [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ} (xShare : Party → ZMod q)
    (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : RerandPresignSecrets Party q) (mta : RerandPresignMtA Party q) (τ m' : ZMod q)
    (huτ : (∑ i ∈ S, sec.uShare i) + τ ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hug : mta.ugMtA.ValidOn S sec.uShare sec.gammaShare)
    (hgx : mta.gxMtA.ValidOn S sec.gammaShare xShare)
    (hr : (rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m').1 ≠ 0)
    (hs : (rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m') = true := by
  have heq := rerandPresignSign_eq_ecdsaSign S g rx xShare hx sec mta τ m' huτ hγ hug hgx
  rw [heq] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g rx xUnit
    (Units.mk0 ((∑ i ∈ S, sec.uShare i) + τ) huτ) m' hr hs

/-- Multiplicative rerandomization of a GG20 / CGGMP21 `Presignature` by a nonzero scalar
`τ : (ZMod q)ˣ`: maps `R ↦ τ⁻¹ • R`, `k_i ↦ τ * k_i`, and `σ_i ↦ τ * σ_i`. -/
@[expose] def rerandGG20Presign (rx : G → ZMod q) (presig : Presignature Party q G)
    (τ : (ZMod q)ˣ) : Presignature Party q G :=
  let R' := (τ : ZMod q)⁻¹ • presig.pub.noncePoint
  { pub := { presig.pub with noncePoint := R', r := rx R' }
    kShare := fun i => (τ : ZMod q) * presig.kShare i
    sigmaShare := fun i => (τ : ZMod q) * presig.sigmaShare i }

/-- **Multiplicative GG20 rerandomized presignature verification**: scaling a valid GG20
presignature by `τ : (ZMod q)ˣ` produces a signature verified by `ecdsaVerify`. -/
theorem rerandGG20Sign_correct [Fact q.Prime] [DecidableEq Party] (S : Finset Party) (g : G)
    (rx : G → ZMod q) {xUnit : (ZMod q)ˣ} (xShare : Party → ZMod q)
    (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : PresignSecrets Party q) (mta : PresignMtATranscript Party q)
    (τ : (ZMod q)ˣ) (m' : ZMod q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare)
    (hr : (onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
      (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m')).1 ≠ 0)
    (hs : (onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
      (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m')).2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
        (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m')) =
      true := by
  let kUnit : (ZMod q)ˣ := τ * Units.mk0 (∑ i ∈ S, sec.kShare i) hk
  have hR' : (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ).pub.noncePoint =
      ((kUnit⁻¹ : (ZMod q)ˣ) : ZMod q) • g := by
    simp only [rerandGG20Presign, presignBuild_noncePoint S g rx xShare sec mta hγ hδ, smul_smul,
      kUnit, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0, mul_inv]
  have heq :
      onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
        (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m') =
      ecdsaSign g rx xUnit kUnit⁻¹ m' := by
    refine Prod.ext (congrArg rx hR') ?_
    simp only [onlineAggregate, onlinePartialSign, rerandGG20Presign, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ecdsaSign]
    have hsumσ : ∑ i ∈ S, (presignBuild S g rx xShare sec mta).sigmaShare i =
        (∑ i ∈ S, sec.kShare i) * (xUnit : ZMod q) := by
      change ∑ i ∈ S, committeeMulShare S sec.kShare xShare mta.sigmaMtA i = _
      rw [sum_committeeMulShare S sec.kShare xShare mta.sigmaMtA hσ, hx]
    have hR'' : (τ : ZMod q)⁻¹ • (presignBuild S g rx xShare sec mta).pub.noncePoint =
        ((kUnit⁻¹ : (ZMod q)ˣ) : ZMod q) • g := hR'
    rw [hR'', hsumσ]
    change (τ : ZMod q) * ((∑ i ∈ S, sec.kShare i) * m') +
        rx (((kUnit⁻¹ : (ZMod q)ˣ) : ZMod q) • g) *
          ((τ : ZMod q) * ((∑ i ∈ S, sec.kShare i) * (xUnit : ZMod q))) = _
    simp only [kUnit, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0, inv_inv]
    ring
  rw [heq] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g rx xUnit kUnit⁻¹ m' hr hs

/-- Round-1 binding commitment `(Γ_i, Δ_i)` to a party's presignature contribution `(Γ_i, δ_i)`
where `Δ_i = δ_i • g` binds `δ_i` in a prime-order group (`g ≠ 0`). -/
@[ext] structure PresigCommit (G : Type) where
  /-- Committed masking point `Γ_i`. -/
  gammaPoint : G
  /-- Committed scalar image `Δ_i = δ_i • g`. -/
  deltaCommit : G

/-- Revealed opening `(Γ_i, δ_i)` of a party's presignature contribution. -/
@[ext] structure PresigOpening (q : ℕ) (G : Type) where
  /-- Revealed masking point `Γ_i`. -/
  gammaPoint : G
  /-- Revealed additive `δ_i` share. -/
  deltaShare : ZMod q

/-- Construct party `i`'s round-1 presignature commitment `(Γ_i, δ_i • g)`. -/
@[expose] def commitPresigShare (g : G) (op : PresigOpening q G) : PresigCommit G where
  gammaPoint := op.gammaPoint
  deltaCommit := op.deltaShare • g

/-- Verify that a revealed opening `(Γ'_i, δ'_i)` matches the round-1 commitment `(Γ_i, Δ_i)`. -/
@[expose] def verifyPresigOpening (g : G) (com : PresigCommit G) (op : PresigOpening q G) : Prop :=
  op.gammaPoint = com.gammaPoint ∧ op.deltaShare • g = com.deltaCommit

instance instDecidableVerifyPresigOpening [DecidableEq G] (g : G) (com : PresigCommit G)
    (op : PresigOpening q G) : Decidable (verifyPresigOpening g com op) :=
  inferInstanceAs (Decidable (op.gammaPoint = com.gammaPoint ∧ op.deltaShare • g = com.deltaCommit))

/-- Assemble the presignature nonce point `R = (∑ δ_i)⁻¹ • (∑ Γ_i)` from committee openings. -/
@[expose] def assembleNoncePoint (S : Finset Party) (ops : Party → PresigOpening q G) : G :=
  (∑ i ∈ S, (ops i).deltaShare)⁻¹ • (∑ i ∈ S, (ops i).gammaPoint)

/-- **Algebraic binding of round-1 presignature commitments**: over a prime-order group with
`g ≠ 0`, any opening passing `verifyPresigOpening` against `commitPresigShare g op₀` must equal
`op₀`. -/
theorem verifyPresigOpening_unique [Fact q.Prime] {g : G} (hg : g ≠ 0)
    {op₀ op : PresigOpening q G}
    (hv : verifyPresigOpening g (commitPresigShare g op₀) op) :
    op = op₀ := by
  rcases hv with ⟨hΓ, hδ⟩
  refine PresigOpening.ext hΓ ?_
  exact smul_left_injective (ZMod q) hg hδ

/-- Committed / transcript-bound presignature non-malleability game
([CanettiGennaroGoldfederMakriyannisPeled2021]): corrupt coalition `C ⊆ S` commits in round 1 to
`advCommitted` (before seeing honest openings `hon`), then rushes with `advOut ← A hon`. The
adversary wins iff all merged openings verify against their round-1 commitments AND the resulting
nonce point differs from the committed nonce point `assembleNoncePoint S committed`. -/
@[expose] noncomputable def committedPresigMalleabilityGame [DecidableEq Party] [DecidableEq G]
    (S C : Finset Party) (g : G) (hon advCommitted : Party → PresigOpening q G)
    (A : (Party → PresigOpening q G) → PMF (Party → PresigOpening q G)) : Game :=
  let committed : Party → PresigOpening q G :=
    fun i => if i ∈ C then advCommitted i else hon i
  let com : Party → PresigCommit G := fun i => commitPresigShare g (committed i)
  (A hon).map fun advOut =>
    let merged : Party → PresigOpening q G := fun i => if i ∈ C then advOut i else hon i
    decide ((∀ i ∈ S, verifyPresigOpening g (com i) (merged i)) ∧
      assembleNoncePoint S merged ≠ assembleNoncePoint S committed)

/-- **Committed presignature non-malleability (`Game.advantage = 0`)**: in a prime-order group with
`g ≠ 0`, no rushing adversary (even unbounded) can maul the verified presignature nonce point away
from the round-1 committed value. -/
theorem advantage_committedPresigMalleability_eq_zero [Fact q.Prime] [DecidableEq Party]
    [DecidableEq G] (S C : Finset Party) {g : G} (hg : g ≠ 0)
    (hon advCommitted : Party → PresigOpening q G)
    (A : (Party → PresigOpening q G) → PMF (Party → PresigOpening q G)) :
    Game.advantage (committedPresigMalleabilityGame S C g hon advCommitted A)
      (PMF.pure false) = 0 := by
  have hfalse : committedPresigMalleabilityGame S C g hon advCommitted A = PMF.pure false := by
    rw [committedPresigMalleabilityGame, ← PMF.bind_pure_comp]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure false) fun advOut _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_apply]
    refine congrArg PMF.pure (decide_eq_false fun h => h.2 ?_)
    have heq : ∀ i ∈ S,
        (if i ∈ C then advOut i else hon i) = (if i ∈ C then advCommitted i else hon i) :=
      fun i hi => verifyPresigOpening_unique hg (h.1 i hi)
    simp only [assembleNoncePoint]
    have h1 : (∑ i ∈ S, (if i ∈ C then advOut i else hon i).deltaShare) =
        ∑ i ∈ S, (if i ∈ C then advCommitted i else hon i).deltaShare :=
      Finset.sum_congr rfl fun i hi => congrArg PresigOpening.deltaShare (heq i hi)
    have h2 : (∑ i ∈ S, (if i ∈ C then advOut i else hon i).gammaPoint) =
        ∑ i ∈ S, (if i ∈ C then advCommitted i else hon i).gammaPoint :=
      Finset.sum_congr rfl fun i hi => congrArg PresigOpening.gammaPoint (heq i hi)
    rw [h1, h2]
  rw [hfalse, Game.advantage_self]

/-- Ideal-hash (random-oracle) additive presignature rerandomization target-hitting game
([GrothShoup2022]): given an adversary-chosen nonce point `R : G` and target set `T : Finset G`,
draws a uniform shift `τ ← U(ZMod q)` and outputs `true` iff `R + τ • g ∈ T`. -/
@[expose] noncomputable def rerandTargetGame (q : ℕ) [NeZero q] [Module (ZMod q) G] [DecidableEq G]
    (g R : G) (T : Finset G) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun τ => decide (R + τ • g ∈ T)

/-- **ROM rerandomization target unpredictability (`Game.advantage ≤ T.card / q`)**: over a
prime-order group with `g ≠ 0`, for any (even mauled) nonce point `R` and target set `T`, a fresh
uniform additive shift `R + τ • g` lands in `T` with `Game.advantage ≤ T.card / q`. -/
theorem advantage_rerandTargetGame_le [Fact q.Prime] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (R : G) (T : Finset G) :
    Game.advantage (rerandTargetGame q g R T) (PMF.pure false) ≤ (T.card : ℝ≥0) / (q : ℝ≥0) := by
  let bad : Finset (ZMod q) := Finset.univ.filter fun τ => R + τ • g ∈ T
  have hagree : ∀ τ : ZMod q, τ ∉ bad → PMF.pure (decide (R + τ • g ∈ T)) = PMF.pure false := by
    intro τ hτ
    have hnot : R + τ • g ∉ T := by simpa only [bad, Finset.mem_filter, Finset.mem_univ,
      true_and] using hτ
    simp only [hnot, decide_false]
  have hbind : rerandTargetGame q g R T =
      (PMF.uniformOfFintype (ZMod q)).bind fun τ => PMF.pure (decide (R + τ • g ∈ T)) := by
    rw [rerandTargetGame, ← PMF.bind_pure_comp]
    rfl
  have hconst : (PMF.pure false : Game) =
      (PMF.uniformOfFintype (ZMod q)).bind fun _ => PMF.pure false := (PMF.bind_const _ _).symm
  have hadv := Game.advantage_bind_uniformOfFintype_of_notMem_le bad
    (fun τ => PMF.pure (decide (R + τ • g ∈ T))) (fun _ => PMF.pure false) hagree
  rw [← hbind, ← hconst, ZMod.card] at hadv
  refine hadv.trans (div_le_div_of_nonneg_right ?_ zero_le)
  have hinj : Function.Injective (fun τ : ZMod q => R + τ • g) :=
    (add_right_injective R).comp (smul_left_injective (ZMod q) hg)
  have hcard : bad.card ≤ T.card := by
    rw [← Finset.card_image_of_injective bad hinj]
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
    exact (Finset.mem_filter.mp hτ).2
  exact_mod_cast hcard

/-- Single-point specialization of `advantage_rerandTargetGame_le`: hitting any chosen point
`R_target` has `Game.advantage ≤ q⁻¹`. -/
theorem advantage_rerandPointTargetGame_le [Fact q.Prime] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (R R_target : G) :
    Game.advantage (rerandTargetGame q g R {R_target}) (PMF.pure false) ≤ (q : ℝ≥0)⁻¹ := by
  simpa only [Finset.card_singleton, Nat.cast_one, one_div] using
    advantage_rerandTargetGame_le hg R {R_target}

/-- Ideal-hash additive rerandomization `x`-coordinate target game: outputs `true` iff
`rx (R + τ • g) = rTarget` for uniform `τ ← U(ZMod q)`. -/
@[expose] noncomputable def rerandRxTargetGame [NeZero q] (g : G) (rx : G → ZMod q)
    (R : G) (rTarget : ZMod q) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun τ => decide (rx (R + τ • g) = rTarget)

/-- **ROM rerandomization `x`-coordinate unpredictability (`Game.advantage ≤ 2 / q`)**: under the
elliptic-curve 2-to-1 `x`-coordinate symmetry `rx (a • g) = rx (b • g) → a = b ∨ a = -b`, for any
group element `R = u • g` and target `rTarget`, a uniform shift hits `rTarget` with
`Game.advantage ≤ 2 / q`. -/
theorem advantage_rerandRxTargetGame_le [Fact q.Prime] (g : G) (rx : G → ZMod q)
    (hrx_sym : ∀ a b : ZMod q, rx (a • g) = rx (b • g) → a = b ∨ a = -b)
    (u rTarget : ZMod q) :
    Game.advantage (rerandRxTargetGame g rx (u • g) rTarget) (PMF.pure false) ≤
      2 / (q : ℝ≥0) := by
  let bad : Finset (ZMod q) := Finset.univ.filter fun τ => rx (u • g + τ • g) = rTarget
  have hagree : ∀ τ : ZMod q, τ ∉ bad →
      PMF.pure (decide (rx (u • g + τ • g) = rTarget)) = PMF.pure false := by
    intro τ hτ
    have hnot : rx (u • g + τ • g) ≠ rTarget := by
      simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and] using hτ
    simp only [hnot, decide_false]
  have hbind : rerandRxTargetGame g rx (u • g) rTarget =
      (PMF.uniformOfFintype (ZMod q)).bind fun τ =>
        PMF.pure (decide (rx (u • g + τ • g) = rTarget)) := by
    rw [rerandRxTargetGame, ← PMF.bind_pure_comp]
    rfl
  have hconst : (PMF.pure false : Game) =
      (PMF.uniformOfFintype (ZMod q)).bind fun _ => PMF.pure false := (PMF.bind_const _ _).symm
  have hadv := Game.advantage_bind_uniformOfFintype_of_notMem_le bad
    (fun τ => PMF.pure (decide (rx (u • g + τ • g) = rTarget))) (fun _ => PMF.pure false) hagree
  rw [← hbind, ← hconst, ZMod.card] at hadv
  refine hadv.trans (div_le_div_of_nonneg_right ?_ zero_le)
  have hcard : bad.card ≤ 2 := by
    rcases bad.eq_empty_or_nonempty with hempty | ⟨τ₀, hτ₀⟩
    · simp only [hempty, Finset.card_empty, Nat.zero_le]
    · have hτ₀_eq : rx ((u + τ₀) • g) = rTarget := by
        rw [add_smul]
        exact (Finset.mem_filter.mp hτ₀).2
      have hsub : bad ⊆ {τ₀, -(2 * u + τ₀)} := by
        intro τ hτ
        have hτ_eq : rx ((u + τ) • g) = rx ((u + τ₀) • g) := by
          rw [add_smul, (Finset.mem_filter.mp hτ).2, hτ₀_eq]
        rcases hrx_sym (u + τ) (u + τ₀) hτ_eq with h1 | h2
        · have hτ0 : τ = τ₀ := add_left_cancel h1
          rw [hτ0]
          exact Finset.mem_insert_self τ₀ _
        · have hτ_neg : τ = -(2 * u + τ₀) := by linear_combination h2
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hτ_neg)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  exact_mod_cast hcard

/-- Naive presignature malleability game (omitting round-1 commitment/consistency checks): a rushing
adversary controlling a single party `a ∈ S` sees all honest openings `hon`, outputs a replacement
opening `advOp`, and wins iff the resulting nonce point equals the adversary's chosen `R_target`.
-/
@[expose] noncomputable def naivePresigMalleabilityGame [DecidableEq Party] [DecidableEq G]
    (S : Finset Party) (a : Party) (hon : Party → PresigOpening q G) (R_target : G)
    (A : (Party → PresigOpening q G) → PMF (PresigOpening q G)) : Game :=
  (A hon).map fun advOp =>
    decide (assembleNoncePoint S (Function.update hon a advOp) = R_target)

/-- Rushing adversary opening shifting `Γ_a` by `δ_hon • (R_target - R_hon)` while keeping `δ_a`
unchanged, forcing `assembleNoncePoint` to equal any arbitrary target point `R_target`. -/
@[expose] def naiveGammaShiftOpening (S : Finset Party) (a : Party)
    (hon : Party → PresigOpening q G) (R_target : G) : PresigOpening q G where
  gammaPoint := (hon a).gammaPoint +
    (∑ i ∈ S, (hon i).deltaShare) • (R_target - assembleNoncePoint S hon)
  deltaShare := (hon a).deltaShare

/-- Rushing adversary opening shifting `δ_a` by scalar offset `Δ` while keeping `Γ_a` unchanged. -/
@[expose] def naiveDeltaShiftOpening (a : Party) (hon : Party → PresigOpening q G)
    (Δ : ZMod q) : PresigOpening q G where
  gammaPoint := (hon a).gammaPoint
  deltaShare := (hon a).deltaShare + Δ

private theorem sum_update_add_of_mem [DecidableEq Party] {M : Type*} [AddCommGroup M]
    (S : Finset Party) {a : Party} (ha : a ∈ S) (f : Party → M) (d : M) :
    ∑ i ∈ S, Function.update f a (f a + d) i = (∑ i ∈ S, f i) + d := by
  rw [← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase S f ha, Function.update_self]
  have her : ∑ i ∈ S.erase a, Function.update f a (f a + d) i = ∑ i ∈ S.erase a, f i :=
    Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  rw [her]
  abel

/-- Algebraic shift identity for `naiveGammaShiftOpening`: whenever `δ_hon ≠ 0`, shifting `Γ_a` by
`δ_hon • (R_target - R_hon)` forces the assembled nonce point to equal `R_target`. -/
theorem assembleNoncePoint_naiveGammaShift [Fact q.Prime] [DecidableEq Party]
    (S : Finset Party) {a : Party} (ha : a ∈ S) (hon : Party → PresigOpening q G)
    (hδ : ∑ i ∈ S, (hon i).deltaShare ≠ 0) (R_target : G) :
    assembleNoncePoint S (Function.update hon a (naiveGammaShiftOpening S a hon R_target)) =
      R_target := by
  have hδsum :
      ∑ i ∈ S, (Function.update hon a (naiveGammaShiftOpening S a hon R_target) i).deltaShare =
        ∑ i ∈ S, (hon i).deltaShare := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · subst hi; simp only [Function.update_self, naiveGammaShiftOpening]
    · simp only [Function.update_of_ne hi]
  have hΓsum :
      ∑ i ∈ S, (Function.update hon a (naiveGammaShiftOpening S a hon R_target) i).gammaPoint =
        (∑ i ∈ S, (hon i).gammaPoint) +
          (∑ i ∈ S, (hon i).deltaShare) • (R_target - assembleNoncePoint S hon) := by
    have hfun :
        (fun i => (Function.update hon a (naiveGammaShiftOpening S a hon R_target) i).gammaPoint) =
          Function.update (fun i => (hon i).gammaPoint) a
            ((hon a).gammaPoint +
              (∑ i ∈ S, (hon i).deltaShare) • (R_target - assembleNoncePoint S hon)) := by
      funext i; by_cases hi : i = a <;> simp [hi, naiveGammaShiftOpening]
    rw [hfun]
    exact sum_update_add_of_mem S ha _ _
  rw [assembleNoncePoint, hδsum, hΓsum, smul_add, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  exact add_sub_cancel _ R_target

/-- Algebraic scaling identity for `naiveDeltaShiftOpening`: shifting `δ_a` by
`Δ = (c⁻¹ - 1) * δ_hon` (for any unit `c : (ZMod q)ˣ`) scales the nonce point to `c • R_hon`. -/
theorem assembleNoncePoint_naiveDeltaShift [Fact q.Prime] [DecidableEq Party]
    (S : Finset Party) {a : Party} (ha : a ∈ S) (hon : Party → PresigOpening q G)
    (c : (ZMod q)ˣ) :
    let Δ := ((c : ZMod q)⁻¹ - 1) * ∑ i ∈ S, (hon i).deltaShare
    assembleNoncePoint S (Function.update hon a (naiveDeltaShiftOpening a hon Δ)) =
      (c : ZMod q) • assembleNoncePoint S hon := by
  intro Δ
  have hΓsum :
      ∑ i ∈ S, (Function.update hon a (naiveDeltaShiftOpening a hon Δ) i).gammaPoint =
        ∑ i ∈ S, (hon i).gammaPoint := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · subst hi; simp only [Function.update_self, naiveDeltaShiftOpening]
    · simp only [Function.update_of_ne hi]
  have hδsum :
      ∑ i ∈ S, (Function.update hon a (naiveDeltaShiftOpening a hon Δ) i).deltaShare =
        (c : ZMod q)⁻¹ * ∑ i ∈ S, (hon i).deltaShare := by
    have hfun :
        (fun i => (Function.update hon a (naiveDeltaShiftOpening a hon Δ) i).deltaShare) =
          Function.update (fun i => (hon i).deltaShare) a ((hon a).deltaShare + Δ) := by
      funext i; by_cases hi : i = a <;> simp [hi, naiveDeltaShiftOpening]
    rw [hfun, sum_update_add_of_mem S ha _ Δ]
    dsimp only [Δ]
    ring
  rw [assembleNoncePoint, hΓsum, hδsum, mul_inv, inv_inv, mul_smul, assembleNoncePoint]

/-- **Checked naive-presignature malleability witness (`Γ`-shift, `Game.advantage = 1`)**:
without round-1 commitments, a rushing adversary controlling `a ∈ S` shifts `Γ_a` to force any
chosen target nonce point `R_target` with exact `Game.advantage = 1`. -/
theorem advantage_naiveGammaShiftMalleability_eq_one [Fact q.Prime] [DecidableEq Party]
    [DecidableEq G] (S : Finset Party) {a : Party} (ha : a ∈ S)
    (hon : Party → PresigOpening q G) (hδ : ∑ i ∈ S, (hon i).deltaShare ≠ 0) (R_target : G) :
    Game.advantage
      (naivePresigMalleabilityGame S a hon R_target
        (fun h => PMF.pure (naiveGammaShiftOpening S a h R_target)))
      (PMF.pure false) = 1 := by
  have hgame :
      naivePresigMalleabilityGame S a hon R_target
          (fun h => PMF.pure (naiveGammaShiftOpening S a h R_target)) =
        PMF.pure true := by
    simp only [naivePresigMalleabilityGame, PMF.pure_map,
      assembleNoncePoint_naiveGammaShift S ha hon hδ R_target, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- **Checked naive-presignature malleability witness (`δ`-shift, `Game.advantage = 1`)**:
without round-1 commitments, shifting `δ_a` by `Δ = (c⁻¹ - 1) * δ_hon` forces the nonce point to
`c • R_hon` with exact `Game.advantage = 1`. -/
theorem advantage_naiveDeltaShiftMalleability_eq_one [Fact q.Prime] [DecidableEq Party]
    [DecidableEq G] (S : Finset Party) {a : Party} (ha : a ∈ S)
    (hon : Party → PresigOpening q G) (c : (ZMod q)ˣ) :
    Game.advantage
      (naivePresigMalleabilityGame S a hon ((c : ZMod q) • assembleNoncePoint S hon)
        (fun h => PMF.pure (naiveDeltaShiftOpening a h
          (((c : ZMod q)⁻¹ - 1) * ∑ i ∈ S, (h i).deltaShare))))
      (PMF.pure false) = 1 := by
  have hgame :
      naivePresigMalleabilityGame S a hon ((c : ZMod q) • assembleNoncePoint S hon)
          (fun h => PMF.pure (naiveDeltaShiftOpening a h
            (((c : ZMod q)⁻¹ - 1) * ∑ i ∈ S, (h i).deltaShare))) =
        PMF.pure true := by
    simp only [naivePresigMalleabilityGame, PMF.pure_map,
      assembleNoncePoint_naiveDeltaShift S ha hon c, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end NonMalleability

/-! ### 3. Proactive Share Refresh Security Game (HJKY95 / CGGMP21) and Stale-Refresh Attack -/

section ProactiveRefresh

variable {q : ℕ} {Party : Type*}

/-- Additive secret sharing of `x` over committee `S` parameterized by free shares
`r : S.erase p₀ → ZMod q` with pivot party `p₀`: party `p₀` receives `x - ∑ k, r k`, other parties
in `S` receive `r j`, and parties outside `S` receive `0`. -/
@[expose] def additiveShareFromFree [DecidableEq Party] (S : Finset Party) (p₀ : Party)
    (r : S.erase p₀ → ZMod q) (x : ZMod q) (j : Party) : ZMod q :=
  if hj : j ∈ S then
    if hne : j = p₀ then x - ∑ k : S.erase p₀, r k
    else r ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩
  else 0

/-- Additive zero-sharing over committee `S` parameterized by free shares `r : S.erase p₀ → ZMod q`,
equal to `additiveShareFromFree S p₀ r 0`. -/
@[expose] def zeroShareFromFree [DecidableEq Party] (S : Finset Party) (p₀ : Party)
    (r : S.erase p₀ → ZMod q) (j : Party) : ZMod q :=
  additiveShareFromFree S p₀ r 0 j

/-- The sum of `additiveShareFromFree S p₀ r x` over committee `S` equals `x` whenever `p₀ ∈ S`.
-/
@[simp, scoped grind =]
theorem sum_additiveShareFromFree [DecidableEq Party] {S : Finset Party} {p₀ : Party}
    (hp₀ : p₀ ∈ S) (r : S.erase p₀ → ZMod q) (x : ZMod q) :
    ∑ j ∈ S, additiveShareFromFree S p₀ r x j = x := by
  rw [← Finset.add_sum_erase S _ hp₀]
  have hat : additiveShareFromFree S p₀ r x p₀ = x - ∑ k : S.erase p₀, r k := by
    simp only [additiveShareFromFree, hp₀, ↓reduceDIte]
  have her :
      ∑ j ∈ S.erase p₀, additiveShareFromFree S p₀ r x j = ∑ k : S.erase p₀, r k := by
    rw [← Finset.sum_attach (S.erase p₀)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkS : k.val ∈ S := Finset.mem_of_mem_erase k.property
    have hkne : k.val ≠ p₀ := (Finset.mem_erase.mp k.property).1
    simp only [additiveShareFromFree, hkS, hkne, ↓reduceDIte]
  rw [hat, her, sub_add_cancel]

/-- The sum of `zeroShareFromFree S p₀ r` over committee `S` equals `0` whenever `p₀ ∈ S`. -/
@[simp, scoped grind =]
theorem sum_zeroShareFromFree [DecidableEq Party] {S : Finset Party} {p₀ : Party}
    (hp₀ : p₀ ∈ S) (r : S.erase p₀ → ZMod q) :
    ∑ j ∈ S, zeroShareFromFree S p₀ r j = 0 :=
  sum_additiveShareFromFree hp₀ r 0

/-- Multiparty proactive share refresh ([HerzbergJareckiKrawczykYung1995];
[CanettiGennaroGoldfederMakriyannisPeled2021]): each party `i ∈ S` deals zero-shares `z i j`, and
party `j` updates its additive share to `x'_j = x_j + ∑ i ∈ S, z i j`. -/
@[expose] def proactiveRefresh (S : Finset Party) (xShare : Party → ZMod q)
    (z : Party → Party → ZMod q) (j : Party) : ZMod q :=
  xShare j + ∑ i ∈ S, z i j

/-- **Proactive refresh key preservation**: whenever every party `i ∈ S` deals a valid zero-sharing
(`∑ j ∈ S, z i j = 0`), the refreshed shares sum to the exact same secret key `∑ j ∈ S, x_j`. -/
theorem sum_proactiveRefresh (S : Finset Party) (xShare : Party → ZMod q)
    (z : Party → Party → ZMod q) (hz : ∀ i ∈ S, ∑ j ∈ S, z i j = 0) :
    ∑ j ∈ S, proactiveRefresh S xShare z j = ∑ j ∈ S, xShare j := by
  simp only [proactiveRefresh, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_eq_zero hz, add_zero]

/-- **Proactive refresh public-key preservation**: the ECDSA public key `(∑ x_j) • g` is invariant
under zero-sharing proactive refresh. -/
theorem ecdsaPublicKey_proactiveRefresh {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (S : Finset Party) (g : G) (xShare : Party → ZMod q) (z : Party → Party → ZMod q)
    (hz : ∀ i ∈ S, ∑ j ∈ S, z i j = 0) :
    (∑ j ∈ S, proactiveRefresh S xShare z j) • g = (∑ j ∈ S, xShare j) • g := by
  rw [sum_proactiveRefresh S xShare z hz]

/-- Joint two-epoch view observed by a mobile adversary corrupting coalition `C₁` in epoch 1 and
coalition `C₂` in epoch 2 (possibly with `C₁ ∪ C₂ = S`). -/
@[ext] structure MobileAdvView (Party : Type*) (C₁ C₂ : Finset Party) (q : ℕ) where
  /-- Shares observed from corrupted coalition `C₁` before refresh (epoch 1). -/
  epoch1Shares : C₁ → ZMod q
  /-- Shares observed from corrupted coalition `C₂` after refresh (epoch 2). -/
  epoch2Shares : C₂ → ZMod q

instance instFintypeMobileAdvView {Party : Type*} [DecidableEq Party] {C₁ C₂ : Finset Party}
    {q : ℕ} [NeZero q] :
    Fintype (MobileAdvView Party C₁ C₂ q) :=
  Fintype.ofEquiv ((C₁ → ZMod q) × (C₂ → ZMod q))
    { toFun := fun (e1, e2) => ⟨e1, e2⟩
      invFun := fun v => (v.epoch1Shares, v.epoch2Shares)
      left_inv := fun (_, _) => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance instNonemptyMobileAdvView {Party : Type*} {C₁ C₂ : Finset Party} {q : ℕ} :
    Nonempty (MobileAdvView Party C₁ C₂ q) :=
  ⟨⟨fun _ => 0, fun _ => 0⟩⟩

private theorem additiveShareFromFree_pivot [DecidableEq Party] {S : Finset Party}
    {p₀ p₁ : Party} (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (r : S.erase p₀ → ZMod q) (x : ZMod q)
    (j : Party) :
    additiveShareFromFree S p₁
        (fun k : S.erase p₁ => additiveShareFromFree S p₀ r x k.val) x j =
      additiveShareFromFree S p₀ r x j := by
  have hdef :
      additiveShareFromFree S p₁
          (fun k : S.erase p₁ => additiveShareFromFree S p₀ r x k.val) x j =
        if j ∈ S then
          if j = p₁ then x - ∑ k : S.erase p₁, additiveShareFromFree S p₀ r x k.val
          else additiveShareFromFree S p₀ r x j
        else 0 := by
    by_cases hjS : j ∈ S <;> by_cases hjp1 : j = p₁ <;>
      simp [additiveShareFromFree, hjS, hjp1]
  rw [hdef]
  by_cases hjS : j ∈ S
  · by_cases hjp1 : j = p₁
    · subst hjp1
      simp only [hjS, ↓reduceIte]
      have hsum := sum_additiveShareFromFree hp₀ r x
      rw [← Finset.add_sum_erase S _ hp₁] at hsum
      have her :
          ∑ k : S.erase j, additiveShareFromFree S p₀ r x k.val =
            ∑ k ∈ S.erase j, additiveShareFromFree S p₀ r x k :=
        Finset.sum_attach (S.erase j) (additiveShareFromFree S p₀ r x)
      rw [her]
      linear_combination -hsum
    · simp only [hjS, hjp1, ↓reduceIte]
  · simp only [hjS, ↓reduceIte, additiveShareFromFree, ↓reduceDIte]

private def additiveSharePivotEquiv [DecidableEq Party] {S : Finset Party}
    {p₀ p₁ : Party} (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (x : ZMod q) :
    (S.erase p₀ → ZMod q) ≃ (S.erase p₁ → ZMod q) where
  toFun r k := additiveShareFromFree S p₀ r x k.val
  invFun r' k := additiveShareFromFree S p₁ r' x k.val
  left_inv r := funext fun k => by
    have hkS : k.val ∈ S := Finset.mem_of_mem_erase k.property
    have hkne : k.val ≠ p₀ := (Finset.mem_erase.mp k.property).1
    dsimp only
    rw [additiveShareFromFree_pivot hp₀ hp₁ r x k.val]
    simp only [additiveShareFromFree, hkS, hkne, ↓reduceDIte]
  right_inv r' := funext fun k => by
    have hkS : k.val ∈ S := Finset.mem_of_mem_erase k.property
    have hkne : k.val ≠ p₁ := (Finset.mem_erase.mp k.property).1
    dsimp only
    rw [additiveShareFromFree_pivot hp₁ hp₀ r' x k.val]
    simp only [additiveShareFromFree, hkS, hkne, ↓reduceDIte]

private theorem map_additiveShareFromFree_restrict [DecidableEq Party] [NeZero q]
    {S C : Finset Party} {p₀ h : Party} (hp₀ : p₀ ∈ S) (hhS : h ∈ S) (hhC : h ∉ C)
    (hCS : C ⊆ S) (x : ZMod q) :
    (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map
        (fun r => fun c : C => additiveShareFromFree S p₀ r x c.val) =
      PMF.uniformOfFintype (C → ZMod q) := by
  let incl : C → S.erase h :=
    fun c => ⟨c.val, Finset.mem_erase.mpr ⟨fun heq => hhC (heq ▸ c.property), hCS c.property⟩⟩
  have hinj : Function.Injective incl :=
    fun a b hab => Subtype.ext (congrArg (fun k : S.erase h => k.val) hab)
  rw [← PMF.uniformOfFintype_map_comp hinj]
  relabel_uniform (additiveSharePivotEquiv hp₀ hhS x) with r

private theorem proactiveRefresh_additiveShare_eq [DecidableEq Party] {S : Finset Party}
    {p₀ hRef : Party} (hp₀ : p₀ ∈ S) (hhRef : hRef ∈ S)
    (zOther : Party → Party → ZMod q) (hzOther : ∀ i ∈ S.erase hRef, ∑ j ∈ S, zOther i j = 0)
    (r₀ rRef : S.erase p₀ → ZMod q) (x : ZMod q) {j : Party} (hj : j ∈ S) :
    proactiveRefresh S (additiveShareFromFree S p₀ r₀ x)
        (Function.update zOther hRef (zeroShareFromFree S p₀ rRef)) j =
      additiveShareFromFree S p₀
        (r₀ + rRef + fun k : S.erase p₀ => ∑ i ∈ S.erase hRef, zOther i k.val) x j := by
  set rAdv : S.erase p₀ → ZMod q := fun k => ∑ i ∈ S.erase hRef, zOther i k.val
  have hsum_upd :
      ∑ i ∈ S, Function.update zOther hRef (zeroShareFromFree S p₀ rRef) i j =
        zeroShareFromFree S p₀ rRef j + ∑ i ∈ S.erase hRef, zOther i j := by
    rw [← Finset.add_sum_erase S _ hhRef, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi =>
      congrFun (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _) j
  rw [proactiveRefresh, hsum_upd]
  by_cases hjp0 : j = p₀
  · subst hjp0
    have hadv_p0 :
        ∑ i ∈ S.erase hRef, zOther i j = -(∑ k : S.erase j, rAdv k) := by
      have htot : ∑ k ∈ S, ∑ i ∈ S.erase hRef, zOther i k = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero hzOther
      rw [← Finset.add_sum_erase S _ hp₀] at htot
      have her : ∑ k : S.erase j, rAdv k = ∑ k ∈ S.erase j, ∑ i ∈ S.erase hRef, zOther i k :=
        Finset.sum_attach (S.erase j) fun k => ∑ i ∈ S.erase hRef, zOther i k
      rw [her]
      linear_combination htot
    simp only [additiveShareFromFree, zeroShareFromFree, hp₀, ↓reduceDIte, Pi.add_apply,
      Finset.sum_add_distrib, hadv_p0]
    ring
  · simp only [additiveShareFromFree, zeroShareFromFree, hj, hjp0, ↓reduceDIte, Pi.add_apply, rAdv]
    ring

/-- Real mobile-adversary view distribution across epoch 1 (corrupting `C₁`) and epoch 2
(corrupting `C₂`) after multiparty proactive zero-sharing refresh where honest party `hRef ∈ S`
draws a fresh uniform zero-sharing and all other parties contribute arbitrary fixed zero-sharings
`zOther`. -/
@[expose] noncomputable def proactiveRefreshView [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ hRef : Party) (zOther : Party → Party → ZMod q) (x : ZMod q) :
    PMF (MobileAdvView Party C₁ C₂ q) :=
  (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).bind fun r₀ =>
    (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map fun rRef =>
      let oldShares := additiveShareFromFree S p₀ r₀ x
      let zAll := Function.update zOther hRef (zeroShareFromFree S p₀ rRef)
      let newShares := proactiveRefresh S oldShares zAll
      ⟨fun c => oldShares c.val, fun c => newShares c.val⟩

/-- Proactive share-refresh mobile-adversary distinguishing game in canonical `Game` form. -/
@[expose] noncomputable def proactiveRefreshGame [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ hRef : Party) (zOther : Party → Party → ZMod q) (x : ZMod q)
    (D : MobileAdvView Party C₁ C₂ q → Game) : Game :=
  (proactiveRefreshView S C₁ C₂ p₀ hRef zOther x).bind D

/-- **Exact uniformity of the mobile-adversary view across refresh epochs**: for ANY strict
subsets `C₁ ⊊ S` and `C₂ ⊊ S`—even when `C₁ ∪ C₂ = S` covers every committee member—as long as
one honest party `hRef ∈ S` contributes a uniform zero-sharing, `proactiveRefreshView` is exact
uniform on `MobileAdvView Party C₁ C₂ q`, independent of `x`. -/
theorem proactiveRefreshView_eq_uniform [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ hRef h₁ h₂ : Party} (hp₀ : p₀ ∈ S) (hhRef : hRef ∈ S)
    (hC₁ : C₁ ⊆ S) (hh₁S : h₁ ∈ S) (hh₁C : h₁ ∉ C₁)
    (hC₂ : C₂ ⊆ S) (hh₂S : h₂ ∈ S) (hh₂C : h₂ ∉ C₂)
    (zOther : Party → Party → ZMod q) (hzOther : ∀ i ∈ S.erase hRef, ∑ j ∈ S, zOther i j = 0)
    (x : ZMod q) :
    proactiveRefreshView S C₁ C₂ p₀ hRef zOther x =
      PMF.uniformOfFintype (MobileAdvView Party C₁ C₂ q) := by
  let rAdv : S.erase p₀ → ZMod q := fun k => ∑ i ∈ S.erase hRef, zOther i k.val
  have hstep :
      proactiveRefreshView S C₁ C₂ p₀ hRef zOther x =
        (PMF.uniformOfFintype (C₁ → ZMod q)).bind fun v₁ =>
          (PMF.uniformOfFintype (C₂ → ZMod q)).map fun v₂ => ⟨v₁, v₂⟩ := by
    have hinner (r₀ : S.erase p₀ → ZMod q) :
        (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map (fun rRef =>
          (⟨fun c : C₁ => additiveShareFromFree S p₀ r₀ x c.val,
            fun c : C₂ => proactiveRefresh S (additiveShareFromFree S p₀ r₀ x)
              (Function.update zOther hRef (zeroShareFromFree S p₀ rRef)) c.val⟩ :
            MobileAdvView Party C₁ C₂ q)) =
          (PMF.uniformOfFintype (C₂ → ZMod q)).map
            (MobileAdvView.mk (fun c : C₁ => additiveShareFromFree S p₀ r₀ x c.val)) := by
      have hcongr :
          (fun rRef : S.erase p₀ → ZMod q =>
            (⟨fun c : C₁ => additiveShareFromFree S p₀ r₀ x c.val,
              fun c : C₂ => proactiveRefresh S (additiveShareFromFree S p₀ r₀ x)
                (Function.update zOther hRef (zeroShareFromFree S p₀ rRef)) c.val⟩ :
              MobileAdvView Party C₁ C₂ q)) =
            (MobileAdvView.mk (fun c : C₁ => additiveShareFromFree S p₀ r₀ x c.val)) ∘
              (fun r₁ : S.erase p₀ → ZMod q => fun c : C₂ =>
                additiveShareFromFree S p₀ r₁ x c.val) ∘
              (fun rRef : S.erase p₀ → ZMod q => r₀ + rRef + rAdv) := by
        funext rRef
        refine MobileAdvView.ext rfl (funext fun c => ?_)
        exact proactiveRefresh_additiveShare_eq hp₀ hhRef zOther hzOther r₀ rRef x
          (hC₂ c.property)
      have hshift :
          (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map (fun rRef => r₀ + rRef + rAdv) =
            PMF.uniformOfFintype (S.erase p₀ → ZMod q) := by
        have hfun : (fun rRef : S.erase p₀ → ZMod q => r₀ + rRef + rAdv) =
            fun rRef => (r₀ + rAdv) + rRef := funext fun rRef => by abel
        rw [hfun]
        exact PMF.uniformOfFintype_map_add_left (r₀ + rAdv)
      rw [hcongr, ← PMF.map_comp, ← PMF.map_comp, hshift,
        map_additiveShareFromFree_restrict hp₀ hh₂S hh₂C hC₂ x]
    rw [proactiveRefreshView]
    simp_rw [hinner]
    rw [← map_additiveShareFromFree_restrict hp₀ hh₁S hh₁C hC₁ x, PMF.bind_map]
    rfl
  rw [hstep]
  ext ⟨v₁, v₂⟩
  classical
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    MobileAdvView.mk.injEq]
  rw [Finset.sum_eq_single v₁]
  · simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hcard : Fintype.card (MobileAdvView Party C₁ C₂ q) =
        Fintype.card (C₁ → ZMod q) * Fintype.card (C₂ → ZMod q) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr
        { toFun := fun v => (v.epoch1Shares, v.epoch2Shares)
          invFun := fun (e1, e2) => ⟨e1, e2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun (_, _) => rfl }
    rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  · intro w _ hw
    have hfalse : ∀ x, ¬ (v₁ = w ∧ v₂ = x) := fun _ h => hw h.1.symm
    simp only [hfalse, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ v₁) h

/-- **Proactive Share Refresh Mobile-Adversary Security (`Game.advantage = 0`)**
([HerzbergJareckiKrawczykYung1995]; [CanettiGennaroGoldfederMakriyannisPeled2021]): for ANY strict
corrupt coalitions `C₁ ⊊ S` and `C₂ ⊊ S` (even when `C₁ ∪ C₂ = S`), any two secrets `x₀, x₁`, and
any distinguisher `D`, `Game.advantage` between the `x₀` and `x₁` games is `0`. -/
theorem advantage_proactiveRefreshGame_eq_zero [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ hRef h₁ h₂ : Party} (hp₀ : p₀ ∈ S) (hhRef : hRef ∈ S)
    (hC₁ : C₁ ⊆ S) (hh₁S : h₁ ∈ S) (hh₁C : h₁ ∉ C₁)
    (hC₂ : C₂ ⊆ S) (hh₂S : h₂ ∈ S) (hh₂C : h₂ ∉ C₂)
    (zOther : Party → Party → ZMod q) (hzOther : ∀ i ∈ S.erase hRef, ∑ j ∈ S, zOther i j = 0)
    (x₀ x₁ : ZMod q) (D : MobileAdvView Party C₁ C₂ q → Game) :
    Game.advantage
      (proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₀ D)
      (proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₁ D) = 0 := by
  rw [proactiveRefreshGame, proactiveRefreshGame,
    proactiveRefreshView_eq_uniform S C₁ C₂ hp₀ hhRef hC₁ hh₁S hh₁C hC₂ hh₂S hh₂C zOther hzOther x₀,
    proactiveRefreshView_eq_uniform S C₁ C₂ hp₀ hhRef hC₁ hh₁S hh₁C hC₂ hh₂S hh₂C zOther hzOther x₁]
  exact Game.advantage_self _

/-- Stale-refresh mobile-adversary view when refresh is omitted (`z = 0`, so
`newShares = oldShares`). -/
@[expose] noncomputable def staleRefreshView [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ : Party) (x : ZMod q) :
    PMF (MobileAdvView Party C₁ C₂ q) :=
  (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map fun r₀ =>
    let shares := additiveShareFromFree S p₀ r₀ x
    ⟨fun c => shares c.val, fun c => shares c.val⟩

/-- Stale-refresh mobile-adversary distinguishing game. -/
@[expose] noncomputable def staleRefreshGame [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ : Party) (x : ZMod q)
    (D : MobileAdvView Party C₁ C₂ q → Game) : Game :=
  (staleRefreshView S C₁ C₂ p₀ x).bind D

/-- Stale-refresh mobile-adversary key-recovery game over uniform secret key `x ← U(ZMod q)`. -/
@[expose] noncomputable def staleRefreshKeyRecoveryGame [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ : Party)
    (A : MobileAdvView Party C₁ C₂ q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (staleRefreshView S C₁ C₂ p₀ x).bind fun v =>
      (A v).map fun x' => decide (x' = x)

/-- Deterministic mobile-adversary secret recovery when refresh is omitted and `S ⊆ C₁ ∪ C₂`: sums
each party's share from `epoch1Shares` (if in `C₁`) or `epoch2Shares` (otherwise, in `C₂`). -/
@[expose] def staleRefreshRecoverSk [DecidableEq Party] (S C₁ C₂ : Finset Party)
    (hcov : S ⊆ C₁ ∪ C₂) (v : MobileAdvView Party C₁ C₂ q) : ZMod q :=
  ∑ j : S,
    if hj1 : j.val ∈ C₁ then v.epoch1Shares ⟨j.val, hj1⟩
    else v.epoch2Shares ⟨j.val, (Finset.mem_union.mp (hcov j.property)).resolve_left hj1⟩

/-- Exact algebraic secret recovery by `staleRefreshRecoverSk` whenever epoch 1 and epoch 2 carry
identical shares summing to `x`. -/
theorem staleRefreshRecoverSk_eq_secret [DecidableEq Party] (S C₁ C₂ : Finset Party)
    (hcov : S ⊆ C₁ ∪ C₂) (shares : Party → ZMod q) :
    staleRefreshRecoverSk S C₁ C₂ hcov ⟨fun c => shares c.val, fun c => shares c.val⟩ =
      ∑ j ∈ S, shares j := by
  rw [staleRefreshRecoverSk, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj1 : j.val ∈ C₁ <;> simp [hj1]

/-- **Checked stale-refresh mobile-adversary distinguishing witness (`Game.advantage = 1`)**: when
refresh is omitted (`z = 0`) and `S ⊆ C₁ ∪ C₂`, comparing `staleRefreshRecoverSk` to `x₀`
distinguishes any `x₀ ≠ x₁` with exact `Game.advantage = 1`. -/
theorem advantage_staleRefreshDistinguish_eq_one [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ : Party} (hp₀ : p₀ ∈ S) (hcov : S ⊆ C₁ ∪ C₂)
    {x₀ x₁ : ZMod q} (hne : x₀ ≠ x₁) :
    let D : MobileAdvView Party C₁ C₂ q → Game :=
      fun v => PMF.pure (decide (staleRefreshRecoverSk S C₁ C₂ hcov v = x₀))
    Game.advantage (staleRefreshGame S C₁ C₂ p₀ x₀ D) (staleRefreshGame S C₁ C₂ p₀ x₁ D) = 1 := by
  intro D
  have h0 : staleRefreshGame S C₁ C₂ p₀ x₀ D = PMF.pure true := by
    rw [staleRefreshGame, staleRefreshView, PMF.bind_map]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r₀ _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [D, Function.comp_apply, staleRefreshRecoverSk_eq_secret,
      sum_additiveShareFromFree hp₀, decide_true]
  have h1 : staleRefreshGame S C₁ C₂ p₀ x₁ D = PMF.pure false := by
    rw [staleRefreshGame, staleRefreshView, PMF.bind_map]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r₀ _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [D, Function.comp_apply, staleRefreshRecoverSk_eq_secret,
      sum_additiveShareFromFree hp₀, decide_eq_false hne.symm]
  simp only [h0, h1, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- **Checked stale-refresh mobile-adversary key-recovery witness (`Game.advantage = 1`)**: when
refresh is omitted (`z = 0`) and `S ⊆ C₁ ∪ C₂`, `staleRefreshRecoverSk` recovers a uniform secret
key `x ← U(ZMod q)` with exact `Game.advantage = 1`. -/
theorem advantage_staleRefreshKeyRecovery_eq_one [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ : Party} (hp₀ : p₀ ∈ S) (hcov : S ⊆ C₁ ∪ C₂) :
    Game.advantage
      (staleRefreshKeyRecoveryGame (q := q) S C₁ C₂ p₀ (fun v =>
        PMF.pure (staleRefreshRecoverSk S C₁ C₂ hcov v)))
      (PMF.pure false) = 1 := by
  have hgame :
      staleRefreshKeyRecoveryGame (q := q) S C₁ C₂ p₀
          (fun v => PMF.pure (staleRefreshRecoverSk S C₁ C₂ hcov v)) =
        PMF.pure true := by
    rw [staleRefreshKeyRecoveryGame]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    rw [staleRefreshView, PMF.bind_map]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r₀ _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [Function.comp_apply, PMF.pure_map, staleRefreshRecoverSk_eq_secret,
      sum_additiveShareFromFree hp₀, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end ProactiveRefresh

/-! ### 4. Checked Presignature-Reuse Key-Recovery Attack Witness (`Game.advantage = 1`) -/

section PresigReuseAttack

variable {q : ℕ} {Party : Type*} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Deterministic attacker recovering the aggregate inverse nonce `k = (s₁ - s₂) * (m₁ - m₂)⁻¹`
from two signatures `(r, s₁)` and `(r, s₂)` produced under a reused presignature on `m₁ ≠ m₂`. -/
@[expose] def presigReuseRecoverInvNonce (m₁ m₂ s₁ s₂ : ZMod q) : ZMod q :=
  (s₁ - s₂) * (m₁ - m₂)⁻¹

/-- Deterministic attacker recovering the effective ECDSA nonce
`k_eff = k⁻¹ = (m₁ - m₂) * (s₁ - s₂)⁻¹` from two signatures `(r, s₁)` and `(r, s₂)` under a reused
presignature on `m₁ ≠ m₂`. -/
@[expose] def presigReuseRecoverEffNonce (m₁ m₂ s₁ s₂ : ZMod q) : ZMod q :=
  (m₁ - m₂) * (s₁ - s₂)⁻¹

/-- Deterministic attacker recovering the aggregate secret key `x = r⁻¹ * (s₁ * k⁻¹ - m₁)` from two
threshold ECDSA signatures `(r, s₁)` and `(r, s₂)` produced under the SAME presignature on two
distinct messages `m₁ ≠ m₂`. -/
@[expose] def presigReuseRecoverSk (m₁ m₂ r s₁ s₂ : ZMod q) : ZMod q :=
  r⁻¹ * (s₁ * (presigReuseRecoverInvNonce m₁ m₂ s₁ s₂)⁻¹ - m₁)

/-- Reusing the same threshold presignature across distinct messages `m₁ ≠ m₂` with `∑ k_i ≠ 0`
automatically forces distinct signature scalars `s₁ ≠ s₂`. -/
theorem presigReuse_s_ne [Fact q.Prime] [DecidableEq Party] (S : Finset Party) (g : G)
    (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    (thresholdECDSASign S g rx xShare sec mta m₁).2 ≠
      (thresholdECDSASign S g rx xShare sec mta m₂).2 := by
  rw [thresholdECDSASign_snd S g rx xShare sec mta m₁ hσ,
    thresholdECDSASign_snd S g rx xShare sec mta m₂ hσ]
  intro heq
  have hsub : (∑ i ∈ S, sec.kShare i) * (m₁ - m₂) = 0 := by linear_combination heq
  exact (mul_ne_zero hk (sub_ne_zero.mpr hm)) hsub

/-- Exact recovery of the aggregate inverse nonce `k = ∑ k_i` from presignature reuse across
`m₁ ≠ m₂`. -/
theorem presigReuseRecoverInvNonce_eq [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    presigReuseRecoverInvNonce m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 =
      ∑ i ∈ S, sec.kShare i := by
  rw [presigReuseRecoverInvNonce, thresholdECDSASign_snd S g rx xShare sec mta m₁ hσ,
    thresholdECDSASign_snd S g rx xShare sec mta m₂ hσ]
  have hdiff :
      (∑ i ∈ S, sec.kShare i) *
          (m₁ + (presignBuild S g rx xShare sec mta).pub.r * (∑ i ∈ S, xShare i)) -
        (∑ i ∈ S, sec.kShare i) *
          (m₂ + (presignBuild S g rx xShare sec mta).pub.r * (∑ i ∈ S, xShare i)) =
        (∑ i ∈ S, sec.kShare i) * (m₁ - m₂) := by
    ring
  rw [hdiff, mul_inv_cancel_right₀ (sub_ne_zero.mpr hm)]

/-- Exact recovery of the effective ECDSA nonce `k_eff = (∑ k_i)⁻¹` from presignature reuse across
`m₁ ≠ m₂`. -/
theorem presigReuseRecoverEffNonce_eq [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    presigReuseRecoverEffNonce m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 =
      (∑ i ∈ S, sec.kShare i)⁻¹ := by
  have hinv := presigReuseRecoverInvNonce_eq S g rx xShare sec mta hm hσ
  have heq :
      presigReuseRecoverEffNonce m₁ m₂
          (thresholdECDSASign S g rx xShare sec mta m₁).2
          (thresholdECDSASign S g rx xShare sec mta m₂).2 =
        (presigReuseRecoverInvNonce m₁ m₂
          (thresholdECDSASign S g rx xShare sec mta m₁).2
          (thresholdECDSASign S g rx xShare sec mta m₂).2)⁻¹ := by
    rw [presigReuseRecoverEffNonce, presigReuseRecoverInvNonce, mul_inv, inv_inv, mul_comm]
  rw [heq, hinv]

/-- **Exact secret-key recovery from presignature reuse**: given two threshold ECDSA signatures
`(r, s₁)` and `(r, s₂)` under the same presignature on `m₁ ≠ m₂` with `r ≠ 0` and `∑ k_i ≠ 0`,
`presigReuseRecoverSk` recovers the exact aggregate secret key `∑ i ∈ S, xShare i`. -/
theorem presigReuseRecoverSk_eq_secretKey [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0)
    (hr : (thresholdECDSASign S g rx xShare sec mta m₁).1 ≠ 0)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    presigReuseRecoverSk m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).1
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 =
      ∑ i ∈ S, xShare i := by
  rw [presigReuseRecoverSk, presigReuseRecoverInvNonce_eq S g rx xShare sec mta hm hσ,
    thresholdECDSASign_snd S g rx xShare sec mta m₁ hσ]
  change (presignBuild S g rx xShare sec mta).pub.r⁻¹ * _ = _
  have hr' : (presignBuild S g rx xShare sec mta).pub.r ≠ 0 := hr
  field_simp [hk, hr']
  ring

/-- Presignature-reuse key-recovery game: samples a uniform secret key `x ← U(ZMod q)` and uniform
additive shares `xShare` over `S`, signs two messages `m₁, m₂` using the SAME presignature secrets
`sec` and `MtA` masks, gives `(m₁, m₂, sig₁, sig₂)` to adversary `A`, and outputs `true` iff `A`
recovers `x`. -/
@[expose] noncomputable def presigReuseKeyRecoveryGame [Fact q.Prime] [DecidableEq Party]
    (S : Finset Party) (p₀ : Party) (g : G) (rx : G → ZMod q) (sec : PresignSecrets Party q)
    (deltaMasks sigmaMasks : Party → Party → ZMod q) (m₁ m₂ : ZMod q)
    (A : ZMod q → ZMod q → ZMod q × ZMod q → ZMod q × ZMod q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).bind fun r_x =>
      let xShare := additiveShareFromFree S p₀ r_x x
      let mta : PresignMtATranscript Party q :=
        ⟨idealMtAMatrix sec.kShare sec.gammaShare deltaMasks,
          idealMtAMatrix sec.kShare xShare sigmaMasks⟩
      let sig₁ := thresholdECDSASign S g rx xShare sec mta m₁
      let sig₂ := thresholdECDSASign S g rx xShare sec mta m₂
      (A m₁ m₂ sig₁ sig₂).map fun x' => decide (x' = x)

/-- **Checked Presignature-Reuse Key-Recovery Witness (`Game.advantage = 1`)**: when a threshold
presignature is reused across any two distinct messages `m₁ ≠ m₂` (with `∑ k_i ≠ 0`, `∑ γ_i ≠ 0`,
and `rx (k⁻¹ • g) ≠ 0`), `presigReuseRecoverSk` recovers the uniform secret key `x` with exact
`Game.advantage = 1`. -/
theorem advantage_presigReuseKeyRecoveryGame_eq_one [Fact q.Prime] [DecidableEq Party]
    (S : Finset Party) {p₀ : Party} (hp₀ : p₀ ∈ S) (g : G) (rx : G → ZMod q)
    (sec : PresignSecrets Party q) (deltaMasks sigmaMasks : Party → Party → ZMod q)
    {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hr : rx ((∑ i ∈ S, sec.kShare i)⁻¹ • g) ≠ 0) :
    Game.advantage
      (presigReuseKeyRecoveryGame S p₀ g rx sec deltaMasks sigmaMasks m₁ m₂
        (fun m₁ m₂ sig₁ sig₂ => PMF.pure (presigReuseRecoverSk m₁ m₂ sig₁.1 sig₁.2 sig₂.2)))
      (PMF.pure false) = 1 := by
  have hgame :
      presigReuseKeyRecoveryGame S p₀ g rx sec deltaMasks sigmaMasks m₁ m₂
          (fun m₁ m₂ sig₁ sig₂ => PMF.pure (presigReuseRecoverSk m₁ m₂ sig₁.1 sig₁.2 sig₂.2)) =
        PMF.pure true := by
    unfold presigReuseKeyRecoveryGame
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r_x _ => ?_).trans
      (PMF.bind_const _ _)
    let xShare := additiveShareFromFree S p₀ r_x x
    let mta : PresignMtATranscript Party q :=
      ⟨idealMtAMatrix sec.kShare sec.gammaShare deltaMasks,
        idealMtAMatrix sec.kShare xShare sigmaMasks⟩
    have hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare :=
      idealMtAMatrix_validOn S sec.kShare sec.gammaShare deltaMasks
    have hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare :=
      idealMtAMatrix_validOn S sec.kShare xShare sigmaMasks
    have hr1 : (thresholdECDSASign S g rx xShare sec mta m₁).1 ≠ 0 := by
      change rx (presignBuild S g rx xShare sec mta).pub.noncePoint ≠ 0
      rwa [presignBuild_noncePoint S g rx xShare sec mta hγ hδ]
    have hrec := presigReuseRecoverSk_eq_secretKey S g rx xShare sec mta hm hk hr1 hσ
    rw [sum_additiveShareFromFree hp₀] at hrec
    dsimp only
    rw [PMF.pure_map]
    change PMF.pure (decide (presigReuseRecoverSk m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).1
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 = x)) = PMF.pure true
    rw [hrec]
    simp only [decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end PresigReuseAttack

end Cslib.Crypto.Protocols.Threshold.ThresholdECDSA
