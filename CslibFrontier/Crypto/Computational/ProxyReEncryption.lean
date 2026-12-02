/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Proxy re-encryption: the algebra of two ElGamal-style schemes

A proxy re-encryption scheme lets a proxy holding a re-encryption key turn a ciphertext for one
party into a ciphertext for another, without decrypting. This module proves the algebraic
identities of two classical schemes over a group of prime order `q`, written additively as a
`ZMod q`-module as in `CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean`: the textbook
`g ^ a` is `a • g`. Secret keys are nonzero scalars `a : ZMod q`, with public key `a • g`.

**The bidirectional scheme of Blaze, Bleumer and Strauss** (`BBS`). A message `m : G` is
encrypted under `pk = a • g` as `(r • pk, m + r • g)`. The re-encryption key from `a` to `b` is the
scalar `a⁻¹ * b`; multiplying the first component by it gives exactly the encryption of `m` under
`b • g` with the same randomness (`BBS.reEnc_enc`). Keys compose (`BBS.rk_mul_rk`) and invert
(`BBS.rk_inv`), so the scheme is multi-hop and bidirectional, and the proxy together with either
party computes the other party's secret key (`BBS.mul_rk`, `BBS.mul_rk_inv`).

**The unidirectional scheme of Ateniese, Fu, Green and Hohenberger** (`AFGH`), with a bilinear
pairing `pair : G × G → GT` and `Z = pair g g`. A second-level ciphertext for `a` is
`(r • (a • g), m + r • Z)` with `m : GT`; the re-encryption key is the group element
`(a⁻¹ * b) • g`, and pairing the first component with it gives exactly the first-level ciphertext
`(r • (b • Z), m + r • Z)` for `b` (`AFGH.Params.reEnc_enc2`). A first-level ciphertext is a
ciphertext of the first scheme in the target group, with generator `Z` and public key `b • Z`, so
`BBS.enc` and `BBS.dec` serve as first-level encryption and decryption. It lives in `GT × GT` and
the pairing takes arguments in `G`, so it cannot be re-encrypted again: the scheme is single-hop by
its types. The proxy and the delegatee together compute `a⁻¹ • g`, which decrypts the delegator's
second-level ciphertexts (`AFGH.Params.smul_rk`, `AFGH.Params.dec2Weak_enc2`).

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.BBS.rk`, `Cslib.Crypto.ProxyReEncryption.BBS.enc`,
  `Cslib.Crypto.ProxyReEncryption.BBS.reEnc`, `Cslib.Crypto.ProxyReEncryption.BBS.dec`: the
  bidirectional scheme.
* `Cslib.Crypto.ProxyReEncryption.AFGH.Params` with `Cslib.Crypto.ProxyReEncryption.AFGH.Params.Z`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.rk`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.enc2`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.reEnc`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.dec2`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.dec2Weak`: the unidirectional scheme; its first
  level is the first scheme in the target group.

## Main results

* `Cslib.Crypto.ProxyReEncryption.BBS.dec_enc_eq`, `Cslib.Crypto.ProxyReEncryption.BBS.dec_enc`,
  `Cslib.Crypto.ProxyReEncryption.BBS.reEnc_enc`,
  `Cslib.Crypto.ProxyReEncryption.BBS.dec_reEnc_enc`: decryption under any key, correctness, and
  re-encryption as an exact identity of ciphertexts.
* `Cslib.Crypto.ProxyReEncryption.BBS.rk_mul_rk`, `Cslib.Crypto.ProxyReEncryption.BBS.rk_inv`,
  `Cslib.Crypto.ProxyReEncryption.BBS.reEnc_rk_rk`,
  `Cslib.Crypto.ProxyReEncryption.BBS.reEnc_rk_symm`: multi-hop and bidirectional re-encryption.
* `Cslib.Crypto.ProxyReEncryption.BBS.mul_rk`, `Cslib.Crypto.ProxyReEncryption.BBS.mul_rk_inv`:
  collusion recovers secret keys.
* `Cslib.Crypto.ProxyReEncryption.BBS.enc_add`, `Cslib.Crypto.ProxyReEncryption.BBS.reEnc_add`,
  `Cslib.Crypto.ProxyReEncryption.BBS.dec_add`: additive homomorphisms.
* `Cslib.Crypto.ProxyReEncryption.BBS.map_reEnc_enc`: a re-encrypted fresh ciphertext is
  distributed as a fresh ciphertext for the delegatee.
* `Cslib.Crypto.ProxyReEncryption.AFGH.Params.dec2_enc2`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.reEnc_enc2`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.dec_reEnc_enc2`: correctness at the second level,
  re-encryption as an exact identity, and correctness after re-encryption. Correctness at the
  first level is `Cslib.Crypto.ProxyReEncryption.BBS.dec_enc`.
* `Cslib.Crypto.ProxyReEncryption.AFGH.Params.enc2_add`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.reEnc_add`: additive homomorphisms.
* `Cslib.Crypto.ProxyReEncryption.AFGH.Params.smul_rk`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.dec2Weak_enc2`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.Params.dec2Weak_smul_rk_enc2`: what a colluding proxy and
  delegatee compute, and what it decrypts.
* `Cslib.Crypto.ProxyReEncryption.AFGH.Params.map_reEnc_enc2`: a re-encrypted fresh second-level
  ciphertext is distributed as a fresh first-level ciphertext for the delegatee.

## Scope

The schemes follow Blaze, Bleumer and Strauss (EUROCRYPT 1998) and Ateniese, Fu, Green and
Hohenberger (NDSS 2005) as the authors of this module recall them. The papers were not at hand, so
no section or page locators are given, they have no entries in `references.bib`, and nothing here
is claimed to be a word-for-word rendering.

`BBS.enc` is not the ElGamal encryption of this library
(`Cslib.Crypto.elGamalExplicitCoinPKEWith`), which is `(r • g, r • pk + m)` and decrypts with the
key itself. Here the public key sits in the first component and decryption uses the inverse key;
that is what lets a scalar re-encrypt.

The pairing-based scheme is the variant with one secret scalar per party and re-encryption key
`(a⁻¹ * b) • g`. Refinements with more key components, which the paper also discusses as recalled,
are not formalized.

Everything is algebra in fixed groups and holds for every bilinear `pair`. Nothing is proved about
security: no semantic security, no assumption, no group family or key generation. In particular
the statements about collusion say what the colluding parties can compute, not that they can
compute nothing more: that the `AFGH` proxy and delegatee cannot recover the delegator's key or
decrypt its first-level ciphertexts is not formalized. Messages are group elements; encoding
plaintexts into the group is not treated.

## References

* M. Blaze, G. Bleumer, and M. Strauss, "Divertible Protocols and Atomic Proxy Cryptography",
  EUROCRYPT 1998.
* G. Ateniese, K. Fu, M. Green, and S. Hohenberger, "Improved Proxy Re-Encryption Schemes with
  Applications to Secure Distributed Storage", NDSS 2005.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Cslib.Probability

/-! ### The bidirectional scheme -/

namespace BBS

section Defs

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- The re-encryption key from secret key `a` to secret key `b`: the scalar `a⁻¹ * b`. -/
@[expose] def rk (a b : ZMod q) : ZMod q := a⁻¹ * b

/-- Encryption of `m` under the public key `pk` with randomness `r`:
`(r • pk, m + r • g)`. -/
@[expose] def enc (g pk m : G) (r : ZMod q) : G × G := (r • pk, m + r • g)

/-- Re-encryption with the key `k`: multiply the first component by `k`. -/
@[expose] def reEnc (k : ZMod q) (c : G × G) : G × G := (k • c.fst, c.snd)

/-- Decryption with the secret key `sk`: subtract `sk⁻¹` times the first component from the
second. -/
@[expose] def dec (sk : ZMod q) (c : G × G) : G := c.snd - sk⁻¹ • c.fst

/-- Re-encrypting twice is re-encrypting with the product of the keys. -/
theorem reEnc_reEnc (k₁ k₂ : ZMod q) (c : G × G) :
    reEnc k₂ (reEnc k₁ c) = reEnc (k₂ * k₁) c := by
  simp only [reEnc, smul_smul]

/-- Encryption is additive in the message and the randomness. -/
theorem enc_add (g pk m₁ m₂ : G) (r₁ r₂ : ZMod q) :
    enc g pk m₁ r₁ + enc g pk m₂ r₂ = enc g pk (m₁ + m₂) (r₁ + r₂) := by
  refine Prod.ext ?_ ?_
  · simp only [enc, Prod.fst_add, add_smul]
  · simp only [enc, Prod.snd_add, add_smul]
    abel

/-- Re-encryption is additive. -/
theorem reEnc_add (k : ZMod q) (c₁ c₂ : G × G) :
    reEnc k (c₁ + c₂) = reEnc k c₁ + reEnc k c₂ := by
  refine Prod.ext ?_ ?_
  · simp only [reEnc, Prod.fst_add, smul_add]
  · simp only [reEnc, Prod.snd_add]

/-- Decryption is additive. -/
theorem dec_add (sk : ZMod q) (c₁ c₂ : G × G) :
    dec sk (c₁ + c₂) = dec sk c₁ + dec sk c₂ := by
  simp only [dec, Prod.fst_add, Prod.snd_add, smul_add]
  abel

/-- Decrypting a ciphertext for `a` with an arbitrary key `sk` leaves the message plus a multiple
of `g` that vanishes when `sk⁻¹ * a = 1`. -/
theorem dec_enc_eq (g m : G) (a sk r : ZMod q) :
    dec sk (enc g (a • g) m r) = m + (r * (1 - sk⁻¹ * a)) • g := by
  simp only [dec, enc, smul_smul]
  module

end Defs

section Prime

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Collusion of the proxy with the delegator: `a` and the key from `a` to `b` give `b`. -/
theorem mul_rk {a : ZMod q} (ha : a ≠ 0) (b : ZMod q) : a * rk a b = b := by
  rw [rk, mul_inv_cancel_left₀ ha]

/-- Re-encryption keys compose: from `a` to `b` and then from `b` to `c` is from `a` to `c`. -/
theorem rk_mul_rk (a : ZMod q) {b : ZMod q} (hb : b ≠ 0) (c : ZMod q) :
    rk a b * rk b c = rk a c := by
  rw [rk, rk, rk, mul_assoc, mul_inv_cancel_left₀ hb]

/-- The key from `b` to `a` is the inverse of the key from `a` to `b`: the scheme is
bidirectional. -/
theorem rk_inv (a b : ZMod q) : (rk a b)⁻¹ = rk b a := by
  rw [rk, rk, mul_inv, inv_inv, mul_comm]

/-- Collusion of the proxy with the delegatee: `b` and the key from `a` to `b` give `a`. -/
theorem mul_rk_inv (a : ZMod q) {b : ZMod q} (hb : b ≠ 0) : b * (rk a b)⁻¹ = a := by
  rw [rk_inv, mul_rk hb]

/-- Correctness: a ciphertext for `a` decrypts under `a` to the message. -/
theorem dec_enc (g m : G) {a : ZMod q} (ha : a ≠ 0) (r : ZMod q) :
    dec a (enc g (a • g) m r) = m := by
  rw [dec_enc_eq, inv_mul_cancel₀ ha, sub_self, mul_zero, zero_smul, add_zero]

/-- Re-encrypting a ciphertext for `a` with the key from `a` to `b` gives the ciphertext for `b`
of the same message with the same randomness. -/
theorem reEnc_enc (g m : G) {a : ZMod q} (ha : a ≠ 0) (b r : ZMod q) :
    reEnc (rk a b) (enc g (a • g) m r) = enc g (b • g) m r := by
  have hk : rk a b * (r * a) = r * b := by
    rw [rk, show a⁻¹ * b * (r * a) = a⁻¹ * a * (r * b) by ring, inv_mul_cancel₀ ha, one_mul]
  simp only [reEnc, enc, smul_smul, hk]

/-- A re-encrypted ciphertext decrypts under the delegatee's key to the message. -/
theorem dec_reEnc_enc (g m : G) {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (r : ZMod q) :
    dec b (reEnc (rk a b) (enc g (a • g) m r)) = m := by
  rw [reEnc_enc g m ha, dec_enc g m hb]

/-- Multi-hop re-encryption: from `a` to `b` and then from `b` to `c` is re-encryption from `a`
to `c`, on every ciphertext. -/
theorem reEnc_rk_rk (a : ZMod q) {b : ZMod q} (hb : b ≠ 0) (c : ZMod q) (ct : G × G) :
    reEnc (rk b c) (reEnc (rk a b) ct) = reEnc (rk a c) ct := by
  rw [reEnc_reEnc, mul_comm, rk_mul_rk a hb]

/-- Re-encrypting from `a` to `b` and back gives the original ciphertext. -/
theorem reEnc_rk_symm {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (ct : G × G) :
    reEnc (rk b a) (reEnc (rk a b) ct) = ct := by
  rw [reEnc_rk_rk a hb, rk, inv_mul_cancel₀ ha, reEnc, one_smul]

/-- A fresh ciphertext for `a`, re-encrypted to `b`, has exactly the distribution of a fresh
ciphertext for `b`. -/
theorem map_reEnc_enc (g m : G) {a : ZMod q} (ha : a ≠ 0) (b : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => reEnc (rk a b) (enc g (a • g) m r)) =
      (PMF.uniformOfFintype (ZMod q)).map (enc g (b • g) m) :=
  congrArg (PMF.map · _) (funext fun r => reEnc_enc g m ha b r)

end Prime

end BBS

/-! ### The unidirectional scheme -/

namespace AFGH

/-- Parameters of the pairing-based scheme: a generator and a bilinear pairing. -/
structure Params (q : ℕ) (G GT : Type*) [AddCommGroup G] [Module (ZMod q) G]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- The public generator. -/
  g : G
  /-- The bilinear pairing. -/
  pair : G →ₗ[ZMod q] G →ₗ[ZMod q] GT

namespace Params

section Defs

variable {q : ℕ} {G GT : Type*} [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup GT] [Module (ZMod q) GT] (P : Params q G GT)

/-- The target generator `Z = pair g g`. -/
@[expose] def Z : GT := P.pair P.g P.g

/-- The re-encryption key from `a` to `b`: the group element `(a⁻¹ * b) • g`. -/
@[expose] def rk (a b : ZMod q) : G := (a⁻¹ * b) • P.g

/-- Second-level encryption of `m` under the public key `pk`, with randomness `r`:
`(r • pk, m + r • Z)`. Second-level ciphertexts can be re-encrypted. -/
@[expose] def enc2 (pk : G) (m : GT) (r : ZMod q) : G × GT := (r • pk, m + r • P.Z)

/-- Re-encryption with the key `k`: pair the first component with `k`. The result is a
first-level ciphertext, a `BBS` ciphertext in the target group. -/
@[expose] def reEnc (k : G) (c : G × GT) : GT × GT := (P.pair c.fst k, c.snd)

/-- Decryption of a second-level ciphertext with the secret key `a`. -/
@[expose] def dec2 (a : ZMod q) (c : G × GT) : GT := c.snd - a⁻¹ • P.pair c.fst P.g

/-- Decryption of a second-level ciphertext with a weak key `w : G`, which is `a⁻¹ • g` for the
owner `a`: pair the first component with `w`. -/
@[expose] def dec2Weak (w : G) (c : G × GT) : GT := c.snd - P.pair c.fst w

/-- The pairing of two multiples of the generator. -/
theorem pair_smul_smul (x y : ZMod q) : P.pair (x • P.g) (y • P.g) = (x * y) • P.Z := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm, Z]

/-- Second-level encryption is additive in the message and the randomness. -/
theorem enc2_add (pk : G) (m₁ m₂ : GT) (r₁ r₂ : ZMod q) :
    P.enc2 pk m₁ r₁ + P.enc2 pk m₂ r₂ = P.enc2 pk (m₁ + m₂) (r₁ + r₂) := by
  refine Prod.ext ?_ ?_
  · simp only [enc2, Prod.fst_add, add_smul]
  · simp only [enc2, Prod.snd_add, add_smul]
    abel

/-- Re-encryption is additive. -/
theorem reEnc_add (k : G) (c₁ c₂ : G × GT) :
    P.reEnc k (c₁ + c₂) = P.reEnc k c₁ + P.reEnc k c₂ := by
  refine Prod.ext ?_ ?_
  · simp only [reEnc, Prod.fst_add, map_add, LinearMap.add_apply]
  · simp only [reEnc, Prod.snd_add]

end Defs

section Prime

variable {q : ℕ} [Fact q.Prime] {G GT : Type*} [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup GT] [Module (ZMod q) GT] (P : Params q G GT)

/-- Correctness at the second level. -/
theorem dec2_enc2 {a : ZMod q} (ha : a ≠ 0) (m : GT) (r : ZMod q) :
    P.dec2 a (P.enc2 (a • P.g) m r) = m := by
  have hpair : P.pair ((r * a) • P.g) P.g = (r * a) • P.Z := by
    rw [map_smul, LinearMap.smul_apply, Z]
  have hk : a⁻¹ * (r * a) = r := by
    rw [mul_comm r a, inv_mul_cancel_left₀ ha]
  simp only [dec2, enc2, smul_smul, hpair, hk, add_sub_cancel_right]

/-- Re-encrypting a second-level ciphertext for `a` with the key from `a` to `b` gives the
first-level ciphertext for `b` of the same message with the same randomness: the `BBS` ciphertext
in the target group with generator `Z` and public key `b • Z`. -/
theorem reEnc_enc2 {a : ZMod q} (ha : a ≠ 0) (b : ZMod q) (m : GT) (r : ZMod q) :
    P.reEnc (P.rk a b) (P.enc2 (a • P.g) m r) = BBS.enc P.Z (b • P.Z) m r := by
  have hk : r * a * (a⁻¹ * b) = r * b := by
    rw [show r * a * (a⁻¹ * b) = a⁻¹ * a * (r * b) by ring, inv_mul_cancel₀ ha, one_mul]
  simp only [reEnc, enc2, BBS.enc, rk, smul_smul, pair_smul_smul, hk]

/-- A re-encrypted ciphertext decrypts under the delegatee's key, with first-level decryption
`BBS.dec`, to the message. -/
theorem dec_reEnc_enc2 {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (m : GT) (r : ZMod q) :
    BBS.dec b (P.reEnc (P.rk a b) (P.enc2 (a • P.g) m r)) = m := by
  rw [P.reEnc_enc2 ha, BBS.dec_enc P.Z m hb]

/-- Collusion of the proxy with the delegatee: `b` and the key from `a` to `b` give the weak key
`a⁻¹ • g` of the delegator, the inverse Diffie–Hellman value of its public key `a • g`
(`Cslib.Crypto.SolvesInvDH`). -/
theorem smul_rk (a : ZMod q) {b : ZMod q} (hb : b ≠ 0) : b⁻¹ • P.rk a b = a⁻¹ • P.g := by
  rw [rk, smul_smul, mul_comm a⁻¹ b, inv_mul_cancel_left₀ hb]

/-- The weak key `a⁻¹ • g` decrypts the second-level ciphertexts of `a`. -/
theorem dec2Weak_enc2 {a : ZMod q} (ha : a ≠ 0) (m : GT) (r : ZMod q) :
    P.dec2Weak (a⁻¹ • P.g) (P.enc2 (a • P.g) m r) = m := by
  have hk : r * a * a⁻¹ = r := by
    rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
  simp only [dec2Weak, enc2, smul_smul, pair_smul_smul, hk, add_sub_cancel_right]

/-- A colluding proxy and delegatee decrypt the second-level ciphertexts of the delegator. -/
theorem dec2Weak_smul_rk_enc2 {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (m : GT) (r : ZMod q) :
    P.dec2Weak (b⁻¹ • P.rk a b) (P.enc2 (a • P.g) m r) = m := by
  rw [P.smul_rk a hb, P.dec2Weak_enc2 ha]

/-- A fresh second-level ciphertext for `a`, re-encrypted to `b`, has exactly the distribution of
a fresh first-level ciphertext for `b`. -/
theorem map_reEnc_enc2 {a : ZMod q} (ha : a ≠ 0) (b : ZMod q) (m : GT) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => P.reEnc (P.rk a b) (P.enc2 (a • P.g) m r)) =
      (PMF.uniformOfFintype (ZMod q)).map (BBS.enc P.Z (b • P.Z) m) :=
  congrArg (PMF.map · _) (funext fun r => P.reEnc_enc2 ha b m r)

end Prime

end Params

end AFGH

end Cslib.Crypto.ProxyReEncryption
