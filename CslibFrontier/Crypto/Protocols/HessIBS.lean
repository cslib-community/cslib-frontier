/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import Mathlib.Algebra.Field.ZMod

/-!
# Hess Pairing-Based Identity-Based Signature Core

Fixed-group algebraic and exact finite-`PMF` core of Florian Hess's pairing-based
identity-based signature scheme (Hess, SAC 2002 / 2003), formulated over an additive
`ZMod q`-bilinear pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` (the standard asymmetric
`(G₁, G₂, GT)` generalization recovering the original symmetric `G₁ = G₂` setting).

## Main definitions

- `Cslib.Crypto.Protocols.HessIBS.Params`: public parameters `(p₁, g₂, pair)` over `ZMod q`.
- `Cslib.Crypto.Protocols.HessIBS.Signature`: signature pair `(u, v) ∈ G₁ × ZMod q`.
- `Cslib.Crypto.Protocols.HessIBS.Params.mpk`: master public key `s • g₂`.
- `Cslib.Crypto.Protocols.HessIBS.Params.commit`: nonce commitment `k • pair p₁ g₂`.
- `Cslib.Crypto.Protocols.HessIBS.Params.sign`: signing algorithm using extracted secret `sk`.
- `Cslib.Crypto.Protocols.HessIBS.Params.Verify`: verification predicate recomputing the
  commitment `pair sig.u g₂ - sig.v • pair qid pk`.
- `Cslib.Crypto.Protocols.HessIBS.extractKey`: two-signature key-extraction formula
  `(sig₁.v - sig₂.v)⁻¹ • (sig₁.u - sig₂.u)`.

## Main results

- `Cslib.Crypto.Protocols.HessIBS.Params.verify_sign`: completeness of verification for any
  modulus `q` and extracted key `sk = s • qid`.
- `Cslib.Crypto.Protocols.HessIBS.Params.pair_extractKey_of_fork`: pairing relation
  `pair (extractKey sig₁ sig₂) g₂ = pair qid pk` from two equal-commitment forks over prime
  `q`, without nondegeneracy or master-key knowledge.
- `Cslib.Crypto.Protocols.HessIBS.Params.extractKey_of_fork`: exact key recovery
  `extractKey sig₁ sig₂ = s • qid` from a two-signature fork under left-nondegeneracy.
- `Cslib.Crypto.Protocols.HessIBS.Params.extractKey_of_nonce_reuse`: exact key recovery from
  nonce reuse across two signatures without requiring pairing nondegeneracy.
- `Cslib.Crypto.Protocols.HessIBS.Params.map_commit_uniform`: exact `PMF` uniformity of the
  commitment `P.commit` over `GT` under uniform `k ← ZMod q`.
- `Cslib.Crypto.Protocols.HessIBS.Params.map_sign_ideal_uniform`: exact joint `PMF`
  uniformity of `(sig.u, v)` over `G₁ × ZMod q` under independent uniform `(k, v)`.

## Scope

This module formalizes only the fixed-group algebraic correctness, fork/nonce-reuse key
extraction, and exact finite-`PMF` marginal commitment and idealized challenge-response
uniformity above. Note that in the actual hash-based `P.sign H sk m k`, the challenge
`v = H m (P.commit k)` depends deterministically on `P.commit k`, so joint uniformity of
`(u, v)` over `(G₁ × ZMod q)` holds in the idealized independent-`(k, v)` model
(`map_sign_ideal_uniform`) rather than without random-oracle programming of `H`. Asymmetric
`(G₁, G₂, GT)` parameters with a fixed base generator `p₁ : G₁` specialize Hess's arbitrary
`P₁ ∈ G₁*` and recover the symmetric `G₁ = G₂` formulation. Random-oracle EUF-ID-CMA
security reductions, Diffie–Hellman hardness assumptions, and key-generation ceremonies are
out of scope. This scheme differs from plain pairing signatures without identity extraction
or Fiat–Shamir commitments (`Pairing/BLS`), discrete-log Fiat–Shamir signatures without
pairings or PKG-extracted `sk = s • qid` (`SchnorrSignature`), general pairing abstractions
(`Pairing`), and identity-based encryption (`Encryption.IdentityBased`).

## References

* Florian Hess, *Efficient Identity Based Signature Schemes Based on Pairings*, Selected
  Areas in Cryptography (SAC 2002), 2003.
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Probability.PMF

/-- Public parameters for Hess's pairing-based IBS over `ZMod q`-modules `G₁`, `G₂`, `GT`. -/
structure Params (q : ℕ) (G₁ G₂ GT : Type*)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Base generator in `G₁` used for commitment blinding. -/
  p₁ : G₁
  /-- Base generator in `G₂` used for the master public key. -/
  g₂ : G₂
  /-- Bilinear pairing `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- A Hess IBS signature consisting of blinded point `u : G₁` and challenge `v : ZMod q`. -/
structure Signature (G₁ : Type*) (q : ℕ) where
  /-- Blinded group element `v • sk + k • p₁`. -/
  u : G₁
  /-- Challenge scalar `H m (k • pair p₁ g₂)`. -/
  v : ZMod q

/-- Componentwise decidable equality on `Signature`, reducing under `decide`. -/
instance {G₁ : Type*} {q : ℕ} [DecidableEq G₁] : DecidableEq (Signature G₁ q) :=
  fun a b => decidable_of_iff (a.u = b.u ∧ a.v = b.v) <| by
    cases a; cases b; simp only [Signature.mk.injEq]

/-- Two-signature key-extraction formula `(sig₁.v - sig₂.v)⁻¹ • (sig₁.u - sig₂.u)`. -/
@[expose] def extractKey {G₁ : Type*} {q : ℕ} [AddCommGroup G₁] [Module (ZMod q) G₁]
    (sig₁ sig₂ : Signature G₁ q) : G₁ :=
  (sig₁.v - sig₂.v)⁻¹ • (sig₁.u - sig₂.u)

namespace Params

variable {q : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Master public key `s • g₂` associated with master secret `s : ZMod q`. -/
@[expose] def mpk (P : Params q G₁ G₂ GT) (s : ZMod q) : G₂ :=
  s • P.g₂

/-- Pairing commitment `k • pair p₁ g₂` for ephemeral nonce `k : ZMod q`. -/
@[expose] def commit (P : Params q G₁ G₂ GT) (k : ZMod q) : GT :=
  k • P.pair P.p₁ P.g₂

/-- Sign message `m` with extracted identity key `sk` and nonce `k`. -/
@[expose] def sign {M : Type*} (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (sk : G₁) (m : M) (k : ZMod q) : Signature G₁ q :=
  { u := H m (P.commit k) • sk + k • P.p₁
    v := H m (P.commit k) }

/-- Verification predicate checking `sig.v = H m (pair sig.u g₂ - sig.v • pair qid pk)`. -/
@[expose] def Verify {M : Type*} (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (pk : G₂) (qid : G₁) (m : M) (sig : Signature G₁ q) : Prop :=
  sig.v = H m (P.pair sig.u P.g₂ - sig.v • P.pair qid pk)

/-- Computable `Decidable` instance for `Params.Verify`. -/
instance {M : Type*} (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (pk : G₂) (qid : G₁) (m : M) (sig : Signature G₁ q) :
    Decidable (P.Verify H pk qid m sig) :=
  inferInstanceAs (Decidable (sig.v = H m (P.pair sig.u P.g₂ - sig.v • P.pair qid pk)))

/-- Honest signatures verify for arbitrary modulus `q` when `sk = s • qid`. -/
theorem verify_sign {M : Type*} (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (s : ZMod q) (qid : G₁) (m : M) (k : ZMod q) :
    P.Verify H (P.mpk s) qid m (P.sign H (s • qid) m k) := by
  dsimp only [Verify, sign, mpk, commit]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_smul,
    add_sub_cancel_left]

/-- From two signatures recovering the same commitment with distinct challenges over prime
`q`, `extractKey sig₁ sig₂` satisfies `pair (extractKey sig₁ sig₂) g₂ = pair qid pk`. -/
theorem pair_extractKey_of_fork [Fact q.Prime] (P : Params q G₁ G₂ GT)
    (pk : G₂) (qid : G₁) (sig₁ sig₂ : Signature G₁ q)
    (hcomm : P.pair sig₁.u P.g₂ - sig₁.v • P.pair qid pk =
      P.pair sig₂.u P.g₂ - sig₂.v • P.pair qid pk)
    (hv : sig₁.v ≠ sig₂.v) :
    P.pair (extractKey sig₁ sig₂) P.g₂ = P.pair qid pk := by
  have hdiff : P.pair (sig₁.u - sig₂.u) P.g₂ = (sig₁.v - sig₂.v) • P.pair qid pk := by
    rw [map_sub, LinearMap.sub_apply, sub_smul, sub_eq_sub_iff_sub_eq_sub.mp hcomm]
  rw [extractKey, map_smul, LinearMap.smul_apply, hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hv)]

/-- If `pair` is left-nondegenerate at `g₂` and `pk = P.mpk s`, two equal-commitment forks
recover the exact identity signing key `s • qid`. -/
theorem extractKey_of_fork [Fact q.Prime] (P : Params q G₁ G₂ GT)
    (hnd : ∀ x : G₁, P.pair x P.g₂ = 0 → x = 0)
    (s : ZMod q) (qid : G₁) (sig₁ sig₂ : Signature G₁ q)
    (hcomm : P.pair sig₁.u P.g₂ - sig₁.v • P.pair qid (P.mpk s) =
      P.pair sig₂.u P.g₂ - sig₂.v • P.pair qid (P.mpk s))
    (hv : sig₁.v ≠ sig₂.v) :
    extractKey sig₁ sig₂ = s • qid := by
  refine sub_eq_zero.mp (hnd _ ?_)
  rw [map_sub, LinearMap.sub_apply, P.pair_extractKey_of_fork (P.mpk s) qid sig₁ sig₂ hcomm hv,
    mpk, LinearMap.map_smul₂, map_smul, sub_self]

/-- Reusing nonce `k` across two signatures under `sk` with distinct challenges recovers `sk`
without requiring pairing nondegeneracy. -/
theorem extractKey_of_nonce_reuse [Fact q.Prime] {M : Type*} (P : Params q G₁ G₂ GT)
    (H : M → GT → ZMod q) (sk : G₁) (m₁ m₂ : M) (k : ZMod q)
    (hv : (P.sign H sk m₁ k).v ≠ (P.sign H sk m₂ k).v) :
    extractKey (P.sign H sk m₁ k) (P.sign H sk m₂ k) = sk := by
  dsimp only [extractKey, sign] at hv ⊢
  rw [add_sub_add_right_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hv)]

private theorem map_uniform_of_inj_card {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] {f : α → β} (hinj : Function.Injective f)
    (hcard : Fintype.card α = Fintype.card β) :
    (uniformOfFintype α).map f = uniformOfFintype β :=
  uniformOfFintype_map_equiv
    (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩))

/-- Over prime `q` with `|GT| = q` and `pair p₁ g₂ ≠ 0`, sampling `k` uniformly makes the
commitment `P.commit k` uniformly distributed on `GT`. -/
theorem map_commit_uniform [Fact q.Prime] [Fintype GT] (P : Params q G₁ G₂ GT)
    (hcard : Fintype.card GT = q) (hgen : P.pair P.p₁ P.g₂ ≠ 0) :
    (uniformOfFintype (ZMod q)).map P.commit = uniformOfFintype GT :=
  map_uniform_of_inj_card (smul_left_injective (ZMod q) hgen) (by rw [ZMod.card, hcard])

/-- Over prime `q` with `|G₁| = q` and `p₁ ≠ 0`, independent uniform `(k, v)` make the
idealized challenge-response pair `((P.sign (fun _ _ => v) sk m k).u, v)` uniformly
distributed on `G₁ × ZMod q` regardless of `sk` and `m`. -/
theorem map_sign_ideal_uniform [Fact q.Prime] [Fintype G₁] {M : Type*}
    (P : Params q G₁ G₂ GT) (hcard : Fintype.card G₁ = q) (hp₁ : P.p₁ ≠ 0)
    (sk : G₁) (m : M) :
    (uniformOfFintype (ZMod q × ZMod q)).map
      (Function.uncurry fun k v => ((P.sign (fun _ _ => v) sk m k).u, v)) =
      uniformOfFintype (G₁ × ZMod q) := by
  refine map_uniform_of_inj_card (fun p₁ p₂ hp => ?_) ?_
  · obtain ⟨hu, hv⟩ := Prod.ext_iff.mp hp
    dsimp only [Function.uncurry, sign] at hu hv
    rw [hv] at hu
    exact Prod.ext (smul_left_injective (ZMod q) hp₁ (add_left_cancel hu)) hv
  · rw [Fintype.card_prod, Fintype.card_prod, hcard, ZMod.card]

end Params

end Cslib.Crypto.Protocols.HessIBS
