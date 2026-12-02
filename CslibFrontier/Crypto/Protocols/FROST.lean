/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Probability.PMF.Uniform

/-!
# FROST two-round threshold Schnorr signatures

This module formalizes the algebraic core, Shamir threshold aggregation, identifiable abort,
reused-nonce key-share recovery, and fixed-challenge `PMF` uniformity / SHVZK properties of
**FROST** (Flexible Round-Optimized Schnorr Threshold signatures; Komlo and Goldberg, SAC 2020)
over an additive `ZMod q`-module `G` with generator `g : G`.

## Protocol overview

Following the additive Schnorr convention `z • g = R + c • pk` of
`Cslib.Crypto.Protocols.SigmaProtocol.SchnorrIdentification` and reusing the Shamir secret-sharing
API (`Shamir.Params`, `Shamir.share`, `Shamir.authorized`,
`Shamir.Polynomial.lagrangeWeightAtZero`, `Shamir.sum_lagrangeWeightAtZero_smul_share_smul`) from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation`:

1. **Round 1 (commitments):** each signer `i` holds a nonce pair `np_i = ⟨d_i, e_i⟩ : NoncePair q`
   and publishes `commitNonces g np_i = ⟨d_i • g, e_i • g⟩ : CommitPair G`.
2. **Binding and challenge:** given message `m`, commitment list `B`, and binding factors
   `ρ_i = H_bind i m B`, each signer's bound commitment is `D_i + ρ_i • E_i` (`boundCommit`), the
   group commitment for quorum `S` is `R = ∑ i ∈ S, (D_i + ρ_i • E_i)` (`groupCommit`), and the
   challenge is `c = H_sig R pk m`.
3. **Round 2 (partial signing and aggregation):** using Lagrange weight `λ_i`, secret share `s_i`,
   and verification share `vk_i = s_i • g`, signer `i` computes
   `z_i = d_i + e_i * ρ_i + λ_i * s_i * c` (`partialSign`), verifiable via
   `z_i • g = D_i + ρ_i • E_i + (c * λ_i) • vk_i` (`verifyShare`). The coordinator aggregates
   `⟨R, ∑ i ∈ S, z_i⟩` (`aggregate`), which verifies as a standard single-key Schnorr signature
   `sig.z • g = sig.R + H_sig sig.R pk m • pk` (`verify`).

## Scope

* Komlo and Goldberg (SAC 2020) is cited in plain prose without proceedings page or theorem
  locators.
* The core operations (`commitNonces`, `effectiveNonce`, `boundCommit`, `groupCommit`,
  `partialSign`, `aggregate`, `verifyShare`, `verify`) take explicit weight vectors
  `lam : Party → ZMod q` and binding factors `ρ : Party → ZMod q` so they remain computable for
  executable `decide` checks and hold for every `q : ℕ` without primality assumptions.
* Threshold aggregation (`verify_aggregate_shamir`) specializes `lam` to `shamirWeight`, which
  delegates directly to `Shamir.Polynomial.lagrangeWeightAtZero` over `[Fact q.Prime]` and works
  for every authorized quorum `S` (`params.threshold + 1 ≤ S.card`).
* The `PMF` theorems cover exact uniformity of the aggregate effective nonce with at least one
  honest participant `h ∈ S` (`map_aggEffectiveNonce_uniform`), single-signer partial-signature
  uniformity (`map_partialSign_uniform`), and fixed-challenge single-signer SHVZK
  (`map_realShareTranscript_eq_simShareTranscript`) for fixed binding factors `ρ`.
* Computational EUF-CMA unforgeability, random-oracle forking and extraction, interactive DKG
  setup, Wagner / ROS parallel-session attacks, and PPT word-level encodings are outside the scope
  of this module.

## Main definitions

* `Cslib.Crypto.Protocols.FROST.NoncePair`, `Cslib.Crypto.Protocols.FROST.noncePairEquiv`:
  per-signer hiding and binding nonce pair `(d, e) : ZMod q` with equivalence to `ZMod q × ZMod q`.
* `Cslib.Crypto.Protocols.FROST.CommitPair`: per-signer commitment pair `(D, E) : G`.
* `Cslib.Crypto.Protocols.FROST.Sig`: standard Schnorr signature `(R, z)`.
* `Cslib.Crypto.Protocols.FROST.ShareTranscript`: single-signer round-1/round-2 transcript
  `(commit, z)`.
* `Cslib.Crypto.Protocols.FROST.commitNonces`, `Cslib.Crypto.Protocols.FROST.effectiveNonce`,
  `Cslib.Crypto.Protocols.FROST.boundCommit`, `Cslib.Crypto.Protocols.FROST.groupCommit`,
  `Cslib.Crypto.Protocols.FROST.aggEffectiveNonce`, `Cslib.Crypto.Protocols.FROST.partialSign`,
  `Cslib.Crypto.Protocols.FROST.aggregate`: FROST round-1 commitment, binding, partial signing,
  and aggregation operations.
* `Cslib.Crypto.Protocols.FROST.verifyShare`, `Cslib.Crypto.Protocols.FROST.verify`: individual
  signature-share verification and standard single-key Schnorr signature verification (with
  decidable instances).
* `Cslib.Crypto.Protocols.FROST.shamirWeight`: Lagrange weight at `0` for a quorum `S`, delegating
  directly to `Shamir.Polynomial.lagrangeWeightAtZero`.
* `Cslib.Crypto.Protocols.FROST.simShareTranscript`: zero-knowledge simulator producing a
  single-signer transcript `(D, E, z)` for fixed `(ρ, lam, c)` without the secret share.

## Main results

* `Cslib.Crypto.Protocols.FROST.verifyShare_partialSign`,
  `Cslib.Crypto.Protocols.FROST.verifyShare_iff_eq_partialSign`: honest share verification and
  uniqueness when `g ≠ 0` over prime `q`.
* `Cslib.Crypto.Protocols.FROST.verify_aggregate_of_verifyShare`,
  `Cslib.Crypto.Protocols.FROST.exists_not_verifyShare_of_not_verify_aggregate`,
  `Cslib.Crypto.Protocols.FROST.verify_aggregate_iff_verifyShare_of_others`: sound aggregation of
  verified shares and identifiable abort / blame attribution.
* `Cslib.Crypto.Protocols.FROST.recoverShare_of_effectiveNonce_eq`: algebraic recovery of a
  signer's secret share from two partial signatures with equal effective nonce `d + e * ρ` and
  distinct challenges `c₁ ≠ c₂` (covering nonce reuse and disabled binding `e = 0` or `ρ = 0`).
* `Cslib.Crypto.Protocols.FROST.sum_shamirWeight_smul_vk`,
  `Cslib.Crypto.Protocols.FROST.shamirWeight_ne_zero`,
  `Cslib.Crypto.Protocols.FROST.verify_aggregate_shamir`: Shamir threshold aggregation
  completeness for any authorized quorum `S` against the single group public key `sk • g`.
* `Cslib.Crypto.Protocols.FROST.map_aggEffectiveNonce_uniform`,
  `Cslib.Crypto.Protocols.FROST.map_partialSign_uniform`,
  `Cslib.Crypto.Protocols.FROST.map_realShareTranscript_eq_simShareTranscript`: exact `PMF`
  uniformity of the aggregate effective nonce with at least one honest signer, single-signer
  response uniformity, and fixed-challenge single-signer SHVZK.
-/

public section

namespace Cslib.Crypto.Protocols.FROST

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

/-! ### 1. Core data structures and operations -/

/-- Per-signer pair of secret nonces `(d, e)` (hiding and binding) in `ZMod q`. -/
@[ext] structure NoncePair (q : ℕ) where
  /-- Hiding nonce `d_i`. -/
  d : ZMod q
  /-- Binding nonce `e_i`. -/
  e : ZMod q

/-- Handwritten `DecidableEq` on `NoncePair` so client `decide` proofs unfold across `module`
boundaries. -/
instance instDecidableEqNoncePair {q : ℕ} : DecidableEq (NoncePair q)
  | ⟨d₁, e₁⟩, ⟨d₂, e₂⟩ =>
    if hd : d₁ = d₂ then
      if he : e₁ = e₂ then
        isTrue (by rw [hd, he])
      else
        isFalse (fun h => he (congrArg NoncePair.e h))
    else
      isFalse (fun h => hd (congrArg NoncePair.d h))

/-- Explicit equivalence between `NoncePair q` and `ZMod q × ZMod q`. -/
@[expose] def noncePairEquiv (q : ℕ) : NoncePair q ≃ ZMod q × ZMod q where
  toFun np := (np.d, np.e)
  invFun
    | (d, e) => ⟨d, e⟩
  left_inv
    | ⟨_, _⟩ => rfl
  right_inv
    | (_, _) => rfl

instance instFintypeNoncePair {q : ℕ} [NeZero q] : Fintype (NoncePair q) :=
  Fintype.ofEquiv (ZMod q × ZMod q) (noncePairEquiv q).symm

instance instNonemptyNoncePair {q : ℕ} : Nonempty (NoncePair q) :=
  ⟨⟨0, 0⟩⟩

/-- Per-signer round-1 commitment pair `(D, E) = (d • g, e • g)` in `G`. -/
@[ext] structure CommitPair (G : Type*) where
  /-- Hiding commitment `D_i = d_i • g`. -/
  D : G
  /-- Binding commitment `E_i = e_i • g`. -/
  E : G

/-- Handwritten `DecidableEq` on `CommitPair` so client `decide` proofs unfold across `module`
boundaries. -/
instance instDecidableEqCommitPair {G : Type*} [DecidableEq G] : DecidableEq (CommitPair G)
  | ⟨d₁, e₁⟩, ⟨d₂, e₂⟩ =>
    if hd : d₁ = d₂ then
      if he : e₁ = e₂ then
        isTrue (by rw [hd, he])
      else
        isFalse (fun h => he (congrArg CommitPair.E h))
    else
      isFalse (fun h => hd (congrArg CommitPair.D h))

/-- Standard single-key Schnorr signature `(R, z)` produced by aggregating FROST shares. -/
@[ext] structure Sig (G : Type*) (q : ℕ) where
  /-- Aggregate group nonce commitment `R`. -/
  R : G
  /-- Aggregate scalar response `z`. -/
  z : ZMod q

/-- Handwritten `DecidableEq` on `Sig` so client `decide` proofs unfold across `module`
boundaries. -/
instance instDecidableEqSig {G : Type*} {q : ℕ} [DecidableEq G] : DecidableEq (Sig G q)
  | ⟨r₁, z₁⟩, ⟨r₂, z₂⟩ =>
    if hr : r₁ = r₂ then
      if hz : z₁ = z₂ then
        isTrue (by rw [hr, hz])
      else
        isFalse (fun h => hz (congrArg Sig.z h))
    else
      isFalse (fun h => hr (congrArg Sig.R h))

/-- Single-signer FROST transcript consisting of round-1 commitment pair `(D_i, E_i)` and round-2
partial signature `z_i`. -/
@[ext] structure ShareTranscript (G : Type*) (q : ℕ) where
  /-- Round-1 commitment pair `(D_i, E_i)`. -/
  commit : CommitPair G
  /-- Round-2 partial signature scalar `z_i`. -/
  z : ZMod q

section Algebraic

variable {q : ℕ} {G M Party : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Commit to a secret nonce pair `np = ⟨d, e⟩`: `⟨d • g, e • g⟩`. -/
@[expose] def commitNonces (g : G) (np : NoncePair q) : CommitPair G :=
  ⟨np.d • g, np.e • g⟩

/-- Effective single-signer scalar nonce `d_i + e_i * ρ_i` under binding factor `ρ_i`. -/
@[expose] def effectiveNonce (np : NoncePair q) (ρ : ZMod q) : ZMod q :=
  np.d + np.e * ρ

/-- Bound single-signer commitment `D_i + ρ_i • E_i` under binding factor `ρ_i`. -/
@[expose] def boundCommit (cp : CommitPair G) (ρ : ZMod q) : G :=
  cp.D + ρ • cp.E

/-- Group commitment `R = ∑ i ∈ S, (D_i + ρ_i • E_i)` over participating quorum `S`. -/
@[expose] def groupCommit (S : Finset Party) (commits : Party → CommitPair G)
    (ρ : Party → ZMod q) : G :=
  ∑ i ∈ S, boundCommit (commits i) (ρ i)

/-- Aggregate effective scalar nonce `∑ i ∈ S, (d_i + e_i * ρ_i)` over quorum `S`. -/
@[expose] def aggEffectiveNonce (S : Finset Party) (nonces : Party → NoncePair q)
    (ρ : Party → ZMod q) : ZMod q :=
  ∑ i ∈ S, effectiveNonce (nonces i) (ρ i)

/-- FROST round-2 partial signature `z_i = d_i + e_i * ρ_i + lam * share * c`. -/
@[expose] def partialSign (np : NoncePair q) (ρ lam share c : ZMod q) : ZMod q :=
  effectiveNonce np ρ + lam * share * c

/-- Aggregate partial signatures `shares` over quorum `S` with group commitment `R`. -/
@[expose] def aggregate (S : Finset Party) (R : G) (shares : Party → ZMod q) : Sig G q :=
  ⟨R, ∑ i ∈ S, shares i⟩

/-- Individual signature-share verification equation:
`z • g = D + ρ • E + (c * lam) • vk`. -/
@[expose] def verifyShare (g : G) (cp : CommitPair G) (ρ lam c : ZMod q) (vk : G)
    (z : ZMod q) : Prop :=
  z • g = boundCommit cp ρ + (c * lam) • vk

instance instDecidableVerifyShare [DecidableEq G] (g : G) (cp : CommitPair G)
    (ρ lam c : ZMod q) (vk : G) (z : ZMod q) : Decidable (verifyShare g cp ρ lam c vk z) :=
  inferInstanceAs (Decidable (z • g = boundCommit cp ρ + (c * lam) • vk))

/-- Standard single-key Schnorr signature verification equation:
`sig.z • g = sig.R + H_sig sig.R pk m • pk`. -/
@[expose] def verify (g : G) (H_sig : G → G → M → ZMod q) (pk : G) (m : M)
    (sig : Sig G q) : Prop :=
  sig.z • g = sig.R + H_sig sig.R pk m • pk

instance instDecidableVerify [DecidableEq G] (g : G) (H_sig : G → G → M → ZMod q)
    (pk : G) (m : M) (sig : Sig G q) : Decidable (verify g H_sig pk m sig) :=
  inferInstanceAs (Decidable (sig.z • g = sig.R + H_sig sig.R pk m • pk))

/-! ### 2. Share verification, aggregation, and identifiable abort -/

/-- An honest partial signature `partialSign np ρ lam share c` passes `verifyShare` against
`commitNonces g np` and `vk = share • g`. -/
theorem verifyShare_partialSign (g : G) (np : NoncePair q) (ρ lam share c : ZMod q) :
    verifyShare g (commitNonces g np) ρ lam c (share • g) (partialSign np ρ lam share c) := by
  simp only [verifyShare, commitNonces, boundCommit, partialSign, effectiveNonce, add_smul]
  rw [mul_comm np.e ρ, mul_smul, show lam * share * c = c * lam * share by ring, mul_smul]

/-- **Sound aggregation from verified shares**: if the verification shares interpolate to `pk`
(`∑ i ∈ S, lam i • vk i = pk`) and every participant `i ∈ S` satisfies `verifyShare`, then the
aggregated signature passes standard single-key Schnorr verification `verify`. -/
theorem verify_aggregate_of_verifyShare (g : G) (H_sig : G → G → M → ZMod q) (pk : G) (m : M)
    (S : Finset Party) (commits : Party → CommitPair G) (ρ lam z : Party → ZMod q)
    (vk : Party → G) (hvk : ∑ i ∈ S, lam i • vk i = pk)
    (hshares : ∀ i ∈ S,
      verifyShare g (commits i) (ρ i) (lam i) (H_sig (groupCommit S commits ρ) pk m)
        (vk i) (z i)) :
    verify g H_sig pk m (aggregate S (groupCommit S commits ρ) z) := by
  rw [verify, aggregate, Finset.sum_smul]
  have hsum : ∑ i ∈ S, z i • g =
      ∑ i ∈ S, (boundCommit (commits i) (ρ i) +
        (H_sig (groupCommit S commits ρ) pk m * lam i) • vk i) :=
    Finset.sum_congr rfl fun i hi => hshares i hi
  rw [hsum, Finset.sum_add_distrib, ← groupCommit, ← hvk, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

/-- **Identifiable abort / blame attribution**: if the verification shares interpolate to `pk` and
the aggregated signature fails `verify`, then at least one participant `i ∈ S` fails
`verifyShare`. -/
theorem exists_not_verifyShare_of_not_verify_aggregate (g : G) (H_sig : G → G → M → ZMod q)
    (pk : G) (m : M) (S : Finset Party) (commits : Party → CommitPair G)
    (ρ lam z : Party → ZMod q) (vk : Party → G) (hvk : ∑ i ∈ S, lam i • vk i = pk)
    (hfail : ¬ verify g H_sig pk m (aggregate S (groupCommit S commits ρ) z)) :
    ∃ i ∈ S,
      ¬ verifyShare g (commits i) (ρ i) (lam i) (H_sig (groupCommit S commits ρ) pk m)
        (vk i) (z i) := by
  by_contra hall
  exact hfail <| verify_aggregate_of_verifyShare g H_sig pk m S commits ρ lam z vk hvk
    fun i hi => by_contra fun hbad => hall ⟨i, hi, hbad⟩

/-- **Single-fault equivalence**: when `j ∈ S` and every other participant `i ∈ S \ {j}` passes
`verifyShare`, the aggregated signature passes `verify` if and only if signer `j` passes
`verifyShare` (so a single invalid share always causes aggregate verification to fail). -/
theorem verify_aggregate_iff_verifyShare_of_others
    (g : G) (H_sig : G → G → M → ZMod q) (pk : G) (m : M)
    (S : Finset Party) {j : Party} (hj : j ∈ S) (commits : Party → CommitPair G)
    (ρ lam z : Party → ZMod q) (vk : Party → G) (hvk : ∑ i ∈ S, lam i • vk i = pk)
    (hothers : ∀ i ∈ S, i ≠ j →
      verifyShare g (commits i) (ρ i) (lam i) (H_sig (groupCommit S commits ρ) pk m)
        (vk i) (z i)) :
    verify g H_sig pk m (aggregate S (groupCommit S commits ρ) z) ↔
      verifyShare g (commits j) (ρ j) (lam j) (H_sig (groupCommit S commits ρ) pk m)
        (vk j) (z j) := by
  classical
  constructor
  · intro hagg
    set R := groupCommit S commits ρ with hR
    set c := H_sig R pk m
    have hRsplit : R = boundCommit (commits j) (ρ j) +
        ∑ i ∈ S.erase j, boundCommit (commits i) (ρ i) := by
      rw [hR, groupCommit, ← Finset.add_sum_erase _ _ hj]
    have hpkSplit : c • pk = c • lam j • vk j + ∑ i ∈ S.erase j, c • lam i • vk i := by
      rw [← hvk, Finset.smul_sum, ← Finset.add_sum_erase _ _ hj]
    have herase : ∑ i ∈ S.erase j, z i • g =
        ∑ i ∈ S.erase j, boundCommit (commits i) (ρ i) +
          ∑ i ∈ S.erase j, c • lam i • vk i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
      rw [hothers i hiS hne, mul_smul]
    have hagg' : z j • g + ∑ i ∈ S.erase j, z i • g = R + c • pk := by
      simpa only [verify, aggregate, ← Finset.add_sum_erase _ _ hj, add_smul,
        Finset.sum_smul] using hagg
    rw [hRsplit, hpkSplit] at hagg'
    rw [verifyShare, mul_smul]
    apply add_right_cancel (b := ∑ i ∈ S.erase j, z i • g)
    rw [hagg', herase]
    abel
  · intro hjok
    exact verify_aggregate_of_verifyShare g H_sig pk m S commits ρ lam z vk hvk fun i hi => by
      by_cases hij : i = j
      · subst hij; exact hjok
      · exact hothers i hi hij

end Algebraic

/-! ### 3. Prime-order uniqueness, nonce-reuse recovery, and Shamir aggregation -/

section Prime

variable {q : ℕ} [Fact q.Prime] {G M Party : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Share uniqueness**: over a prime modulus `q` with `g ≠ 0`, a partial signature `z` passes
`verifyShare` against honest commitment `commitNonces g np` and `vk = share • g` if and only if
`z = partialSign np ρ lam share c`. -/
theorem verifyShare_iff_eq_partialSign {g : G} (hg : g ≠ 0) (np : NoncePair q)
    (ρ lam share c z : ZMod q) :
    verifyShare g (commitNonces g np) ρ lam c (share • g) z ↔
      z = partialSign np ρ lam share c := by
  constructor
  · intro hv
    have heq : z • g = partialSign np ρ lam share c • g :=
      hv.trans (verifyShare_partialSign g np ρ lam share c).symm
    have hsub : (z - partialSign np ρ lam share c) • g = 0 := by
      rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)
  · rintro rfl
    exact verifyShare_partialSign g np ρ lam share c

/-- **Key-share recovery from effective-nonce reuse**: if a signer produces two partial signatures
with the same effective nonce `effectiveNonce np₁ ρ₁ = effectiveNonce np₂ ρ₂` (covering exact
`(np, ρ)` reuse as well as disabled binding `np.e = 0` or `ρ₁ = ρ₂ = 0`), a nonzero Lagrange
weight `lam ≠ 0`, and distinct challenges `c₁ ≠ c₂`, then the secret share `share` is recovered
directly as `(z₁ - z₂) * (lam * (c₁ - c₂))⁻¹`. -/
theorem recoverShare_of_effectiveNonce_eq {np₁ np₂ : NoncePair q}
    {ρ₁ ρ₂ lam share c₁ c₂ : ZMod q}
    (heff : effectiveNonce np₁ ρ₁ = effectiveNonce np₂ ρ₂)
    (hlam : lam ≠ 0) (hc : c₁ ≠ c₂) :
    (partialSign np₁ ρ₁ lam share c₁ - partialSign np₂ ρ₂ lam share c₂) *
        (lam * (c₁ - c₂))⁻¹ = share := by
  have hdiff : partialSign np₁ ρ₁ lam share c₁ - partialSign np₂ ρ₂ lam share c₂ =
      share * (lam * (c₁ - c₂)) := by
    rw [partialSign, partialSign, heff]
    ring
  have hne : lam * (c₁ - c₂) ≠ 0 := mul_ne_zero hlam (sub_ne_zero.mpr hc)
  rw [hdiff, mul_inv_cancel_right₀ hne]

/-- Lagrange interpolation weight at `0` for party `i` in quorum `S` (`0` outside `S`), delegating
directly to `Shamir.Polynomial.lagrangeWeightAtZero`. -/
noncomputable def shamirWeight [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (S : Finset Party) (i : Party) : ZMod q :=
  if hi : i ∈ S then
    Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) ⟨i, hi⟩
  else
    0

/-- For every party `i ∈ S`, `shamirWeight params S i` is nonzero. -/
theorem shamirWeight_ne_zero [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) {S : Finset Party} {i : Party} (hi : i ∈ S) :
    shamirWeight params S i ≠ 0 := by
  simp only [shamirWeight, hi, ↓reduceDIte]
  exact Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
    (fun a b hab => Subtype.ext (params.point_injective hab))
    (fun j => params.point_nonzero j.val) ⟨i, hi⟩

/-- For any authorized Shamir quorum `S`, the Lagrange-weighted sum of honest verification shares
`Shamir.share params r sk i • g` equals the group public key `sk • g`. -/
theorem sum_shamirWeight_smul_vk [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (sk : ZMod q)
    {S : Finset Party} (hs : Shamir.authorized params S) (g : G) :
    ∑ i ∈ S, shamirWeight params S i • (Shamir.share params r sk i • g) = sk • g := by
  rw [← Finset.sum_attach S]
  have hcongr : ∑ x ∈ S.attach,
        shamirWeight params S x.val • (Shamir.share params r sk x.val • g) =
      ∑ x : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) x •
        Shamir.share params r sk x.val • g :=
    Finset.sum_congr rfl fun x _ => by simp only [shamirWeight, x.property, ↓reduceDIte]
  rw [hcongr]
  exact Shamir.sum_lagrangeWeightAtZero_smul_share_smul params r sk hs g

/-- **FROST threshold aggregation completeness**: for any authorized Shamir quorum `S`
(`params.threshold + 1 ≤ S.card`), any commitment list `bList`, any binding hash `H_bind`, and any
signature hash `H_sig`, aggregating honest round-2 partial signatures yields a signature passing
standard single-key Schnorr verification against the single group public key `sk • g`. -/
theorem verify_aggregate_shamir [Fintype Party] [DecidableEq Party] {B : Type*}
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (sk : ZMod q)
    {S : Finset Party} (hs : Shamir.authorized params S) (g : G)
    (nonces : Party → NoncePair q) (H_bind : Party → M → B → ZMod q) (bList : B)
    (H_sig : G → G → M → ZMod q) (m : M) :
    verify g H_sig (sk • g) m
      (aggregate S
        (groupCommit S (fun i => commitNonces g (nonces i)) (fun i => H_bind i m bList))
        (fun i => partialSign (nonces i) (H_bind i m bList) (shamirWeight params S i)
          (Shamir.share params r sk i)
          (H_sig
            (groupCommit S (fun i => commitNonces g (nonces i)) (fun i => H_bind i m bList))
            (sk • g) m))) :=
  verify_aggregate_of_verifyShare g H_sig (sk • g) m S
    (fun i => commitNonces g (nonces i)) (fun i => H_bind i m bList) _ _
    (fun i => Shamir.share params r sk i • g)
    (sum_shamirWeight_smul_vk params r sk hs g)
    fun i _ => verifyShare_partialSign g (nonces i) _ _ _ _

end Prime

/-! ### 4. Exact `PMF` nonce uniformity and fixed-challenge single-signer SHVZK -/

section Probabilistic

variable {q : ℕ} [NeZero q]

private def shiftHidingEquiv (a : ZMod q) : NoncePair q ≃ NoncePair q where
  toFun np := ⟨np.d + a, np.e⟩
  invFun np := ⟨np.d - a, np.e⟩
  left_inv np := by
    ext
    · exact add_sub_cancel_right np.d a
    · rfl
  right_inv np := by
    ext
    · exact sub_add_cancel np.d a
    · rfl

private def shvzkEquiv (ρ lam share c : ZMod q) : NoncePair q ≃ ZMod q × ZMod q where
  toFun np := (partialSign np ρ lam share c, np.e)
  invFun
    | (z, e) => ⟨z - e * ρ - lam * share * c, e⟩
  left_inv np := by
    ext
    · change np.d + np.e * ρ + lam * share * c - np.e * ρ - lam * share * c = np.d
      ring
    · rfl
  right_inv
    | (z, e) => by
      ext
      · change z - e * ρ - lam * share * c + e * ρ + lam * share * c = z
        ring
      · rfl

/-- **Aggregate effective nonce uniformity**: for any quorum `S` containing at least one honest
participant `h ∈ S`, any fixed binding factors `ρ`, and arbitrary (possibly adversarial) nonces
`other` for all other signers `i ≠ h`, sampling signer `h`'s `NoncePair q` uniformly makes the
aggregate effective nonce `∑ i ∈ S, (d_i + e_i * ρ_i)` uniformly distributed over `ZMod q`. -/
theorem map_aggEffectiveNonce_uniform {Party : Type*} [DecidableEq Party]
    (S : Finset Party) {h : Party} (hh : h ∈ S)
    (other : Party → NoncePair q) (ρ : Party → ZMod q) :
    (PMF.uniformOfFintype (NoncePair q)).map
        (fun np => aggEffectiveNonce S (Function.update other h np) ρ) =
      PMF.uniformOfFintype (ZMod q) := by
  refine Probability.PMF.uniformOfFintype_map_of_shift fun a => ⟨shiftHidingEquiv a, fun np => ?_⟩
  rw [aggEffectiveNonce, aggEffectiveNonce, ← Finset.add_sum_erase _ _ hh,
    ← Finset.add_sum_erase _ _ hh, Function.update_self, Function.update_self]
  have hrest :
      ∑ i ∈ S.erase h, effectiveNonce (Function.update other h (shiftHidingEquiv a np) i) (ρ i) =
      ∑ i ∈ S.erase h, effectiveNonce (Function.update other h np i) (ρ i) :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ h := (Finset.mem_erase.mp hi).left
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
  rw [hrest, effectiveNonce, effectiveNonce, shiftHidingEquiv, Equiv.coe_fn_mk]
  ring

/-- **Single-signer partial-signature uniformity**: for fixed `(ρ, lam, share, c)`, sampling a
signer's `NoncePair q` uniformly makes `partialSign np ρ lam share c` uniform over `ZMod q`. -/
theorem map_partialSign_uniform (ρ lam share c : ZMod q) :
    (PMF.uniformOfFintype (NoncePair q)).map (fun np => partialSign np ρ lam share c) =
      PMF.uniformOfFintype (ZMod q) := by
  refine Probability.PMF.uniformOfFintype_map_of_shift fun a => ⟨shiftHidingEquiv a, fun np => ?_⟩
  simp only [partialSign, effectiveNonce, shiftHidingEquiv, Equiv.coe_fn_mk]
  ring

/-- Zero-knowledge simulator for a single signer's fixed-challenge transcript `(D, E, z)` given
only public `(g, vk, ρ, lam, c)` and random scalars `(z, e)`. -/
@[expose] def simShareTranscript {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g vk : G) (ρ lam c z e : ZMod q) : ShareTranscript G q :=
  ⟨⟨z • g - ρ • (e • g) - (c * lam) • vk, e • g⟩, z⟩

/-- **Fixed-challenge single-signer SHVZK**: for every fixed `(ρ, lam, share, c)`, the real
single-signer transcript `(commitNonces g np, partialSign np ρ lam share c)` under uniform
`np : NoncePair q` has the exact same `PMF` as `simShareTranscript g (share • g) ρ lam c z e`
under uniform `(z, e) : ZMod q × ZMod q`. -/
theorem map_realShareTranscript_eq_simShareTranscript {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (g : G) (ρ lam share c : ZMod q) :
    (PMF.uniformOfFintype (NoncePair q)).map
        (fun np => ShareTranscript.mk (commitNonces g np) (partialSign np ρ lam share c)) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).map
        (fun | (z, e) => simShareTranscript g (share • g) ρ lam c z e) := by
  rw [← Probability.PMF.uniformOfFintype_map_equiv (shvzkEquiv ρ lam share c), PMF.map_comp]
  congr 1
  funext np
  ext
  · change np.d • g =
      partialSign np ρ lam share c • g - ρ • (np.e • g) - (c * lam) • (share • g)
    have hv := verifyShare_partialSign g np ρ lam share c
    rw [verifyShare, commitNonces, boundCommit] at hv
    rw [hv]
    abel
  · rfl
  · rfl

end Probabilistic

end Cslib.Crypto.Protocols.FROST
