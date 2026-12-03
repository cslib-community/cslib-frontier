/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Sakai–Kasahara Identity-Based Encryption: algebraic and exact-PMF core

Fixed-group algebraic and exact finite-`PMF` core of the Sakai–Kasahara identity-based encryption
scheme (Sakai and Kasahara, SCIS 2003; Chen and Cheng, IMA Cryptography and Coding 2005). While
the original formulation uses a symmetric pairing (`G₁ = G₂`), this module formalizes the standard
asymmetric `(G₁, G₂, GT)` generalization (`G₁` for extracted identity secret keys and `G₂` for the
master public key and ciphertext header, recovering the symmetric scheme when `G₁ = G₂`). Groups
`G₁`, `G₂`, and `GT` are written additively as `ZMod q`-modules with a bilinear pairing
`pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`: `a • g` denotes `g ^ a`, `+` denotes group addition, and
`0` is the identity.

For a master secret key `s : ZMod q`, the master public key is `mpk = s • g₂ : G₂`, and the
secret key for identity `id : ZMod q` (`s + id ≠ 0`) is `(s + id)⁻¹ • g₁ : G₁`. Encrypting
`m : GT` to `id` with randomness `r : ZMod q` produces `(r • (mpk + id • g₂), m + r • pair g₁ g₂)`
using additive `GT` masking, and decryption subtracts `pair sk ct.u` from `ct.v`.

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.Params`: bilinear pairing parameters `(g₁, g₂, pair)`.
* `Cslib.Crypto.SakaiKasaharaIBE.Ciphertext`: ciphertext `(u, v) : G₂ × GT` with decidable
  equality.
* `Cslib.Crypto.SakaiKasaharaIBE.Params.mpk`: master public key `s • g₂`.
* `Cslib.Crypto.SakaiKasaharaIBE.Params.extractKey`: identity secret key `(s + id)⁻¹ • g₁`.
* `Cslib.Crypto.SakaiKasaharaIBE.Params.encrypt`: encryption `(r • (pk + id • g₂), m + r • e)`.
* `Cslib.Crypto.SakaiKasaharaIBE.Params.decrypt`: decryption `ct.v - pair sk ct.u`.

## Main results

* `Cslib.Crypto.SakaiKasaharaIBE.Params.decrypt_encrypt`: decryption completeness whenever `q` is
  prime and `s + id ≠ 0`.
* `Cslib.Crypto.SakaiKasaharaIBE.Params.pair_extractKey`,
  `Cslib.Crypto.SakaiKasaharaIBE.Params.smul_eq_g₁_of_pair_eq`, and
  `Cslib.Crypto.SakaiKasaharaIBE.Params.eq_extractKey_of_pair_eq`: pairing characterization and
  uniqueness of identity secret keys under nondegeneracy at `g₂`.
* `Cslib.Crypto.SakaiKasaharaIBE.Params.decrypt_encrypt_of_add_eq_zero`: forbidden-identity
  collapse when `s + id = 0` (`ct.u = 0` and decryption leaves `r • pair g₁ g₂` uncancelled).
* `Cslib.Crypto.SakaiKasaharaIBE.Params.decrypt_extractKey_ne_of_ne`: wrong-identity decryption
  failure when `id' ≠ id`, `s + id' ≠ 0`, `r ≠ 0`, and `pair g₁ g₂ ≠ 0`.
* `Cslib.Crypto.SakaiKasaharaIBE.Params.map_encrypt_u_uniform` and
  `Cslib.Crypto.SakaiKasaharaIBE.Params.map_encrypt_v_uniform`: individual marginal uniformity of
  `ct.u` on `G₂` and `ct.v` on `GT` under uniform `r : ZMod q`.

## Scope

This module covers only fixed-group algebraic correctness, nondegenerate key uniqueness,
forbidden-identity and wrong-identity boundaries, and individual marginal `PMF` uniformity of
`ct.u` and `ct.v` (not joint `(u, v)` indistinguishability, which requires BDH / hash-based
masking). Computational `q`-BDHI / BDH assumptions, adaptive or selective IND-ID-CPA games (cf.
`Cslib.Crypto.IBE`), KDF hashing, and `PairingGroupFamily` word encodings are out of scope. Unlike
Boneh–Boyen signatures (where signatures `(s + m)⁻¹ • g₁` are verified publicly), here
`(s + id)⁻¹ • g₁` acts as a secret decryption key paired against `r • (s + id) • g₂`.

## References

* R. Sakai and M. Kasahara, "ID based cryptosystems with pairing on elliptic curve", SCIS 2003.
* L. Chen and Z. Cheng, "Security proof of Sakai–Kasahara's identity-based encryption scheme",
  IMA Cryptography and Coding 2005.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Cslib.Probability

/-! ### Pairing Parameters, Ciphertexts, and Scheme Operations -/

/-- Pairing parameters: generators `g₁ : G₁`, `g₂ : G₂`, and `ZMod q`-bilinear pairing `pair`. -/
structure Params (q : ℕ) (G₁ G₂ GT : Type*) [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Generator of the key group `G₁`. -/
  g₁ : G₁
  /-- Generator of the ciphertext/master-key group `G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- A Sakai–Kasahara ciphertext `(u, v)` with header `u : G₂` and masked payload `v : GT`. -/
@[ext] structure Ciphertext (G₂ GT : Type*) where
  /-- Ephemeral identity-bound element `u = r • (mpk + id • g₂)`. -/
  u : G₂
  /-- Masked message `v = m + r • pair g₁ g₂`. -/
  v : GT

/-- Componentwise decidable equality written explicitly so `decide` reduces in client modules. -/
instance {G₂ GT : Type*} [DecidableEq G₂] [DecidableEq GT] : DecidableEq (Ciphertext G₂ GT) :=
  fun c₁ c₂ => decidable_of_iff (c₁.u = c₂.u ∧ c₁.v = c₂.v) Ciphertext.ext_iff.symm

section Defs

variable {q : ℕ} {G₁ G₂ GT : Type*} [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT]

namespace Params

variable (P : Params q G₁ G₂ GT)

/-- Master public key `s • g₂ : G₂` for master secret `s : ZMod q`. -/
@[expose] def mpk (s : ZMod q) : G₂ :=
  s • P.g₂

/-- Identity secret key `(s + id)⁻¹ • g₁ : G₁` extracted for identity `id : ZMod q`. -/
@[expose] def extractKey (s id : ZMod q) : G₁ :=
  (s + id)⁻¹ • P.g₁

/-- Encrypt message `m : GT` under master public key `pk : G₂` to identity `id : ZMod q` using
ephemeral scalar `r : ZMod q`. -/
@[expose] def encrypt (pk : G₂) (id r : ZMod q) (m : GT) : Ciphertext G₂ GT where
  u := r • (pk + id • P.g₂)
  v := m + r • P.pair P.g₁ P.g₂

/-- Decrypt ciphertext `ct` with identity secret key `sk : G₁`. -/
@[expose] def decrypt (sk : G₁) (ct : Ciphertext G₂ GT) : GT :=
  ct.v - P.pair sk ct.u

private theorem mpk_add_id (s id : ZMod q) :
    P.mpk s + id • P.g₂ = (s + id) • P.g₂ := by
  rw [mpk, ← add_smul]

/-- Under nondegeneracy at `g₂`, any key `sk : G₁` satisfying the identity pairing equation obeys
`(s + id) • sk = g₁` for arbitrary modulus `q`. -/
theorem smul_eq_g₁_of_pair_eq (hnd : ∀ u : G₁, P.pair u P.g₂ = 0 → u = 0)
    (s id : ZMod q) {sk : G₁} (hpair : P.pair sk (P.mpk s + id • P.g₂) = P.pair P.g₁ P.g₂) :
    (s + id) • sk = P.g₁ := by
  rw [mpk_add_id, map_smul, ← LinearMap.smul_apply, ← map_smul, ← sub_eq_zero,
    ← LinearMap.sub_apply, ← map_sub] at hpair
  exact sub_eq_zero.mp (hnd _ hpair)

/-- Forbidden-identity collapse (`s + id = 0`): the ciphertext header `ct.u` vanishes
independently of `r`, and decryption with any `sk` leaves `r • pair g₁ g₂` uncancelled. -/
theorem decrypt_encrypt_of_add_eq_zero {s id : ZMod q} (hzero : s + id = 0)
    (sk : G₁) (r : ZMod q) (m : GT) :
    (P.encrypt (P.mpk s) id r m).u = 0 ∧
      P.decrypt sk (P.encrypt (P.mpk s) id r m) = m + r • P.pair P.g₁ P.g₂ := by
  have hu : (P.encrypt (P.mpk s) id r m).u = 0 := by
    rw [encrypt, mpk_add_id, hzero, zero_smul, smul_zero]
  refine ⟨hu, ?_⟩
  rw [decrypt, hu, map_zero, sub_zero]
  rfl

end Params

end Defs

/-! ### Prime-Order Completeness, Key Uniqueness, Wrong-Identity Failure, and Uniformity -/

section Prime

variable {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type*} [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT]

private theorem map_affine_smul_uniform {H : Type*} [AddCommGroup H] [Module (ZMod q) H]
    [Fintype H] (hcard : Fintype.card H = q) {v : H} (hv : v ≠ 0) (c : H) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r : ZMod q => c + r • v) =
      PMF.uniformOfFintype H := by
  have hinj : Function.Injective fun r : ZMod q => c + r • v :=
    (add_right_injective c).comp (smul_left_injective (ZMod q) hv)
  have hbij : Function.Bijective fun r : ZMod q => c + r • v :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)

namespace Params

variable (P : Params q G₁ G₂ GT)

private theorem decrypt_extractKey_encrypt {s id id' : ZMod q} (hs' : s + id' ≠ 0)
    (r : ZMod q) (m : GT) :
    P.decrypt (P.extractKey s id') (P.encrypt (P.mpk s) id r m) =
      m + (r * (s + id')⁻¹ * (id' - id)) • P.pair P.g₁ P.g₂ := by
  have hpair :
      P.pair (P.extractKey s id') (P.encrypt (P.mpk s) id r m).u =
        ((s + id')⁻¹ * (r * (s + id))) • P.pair P.g₁ P.g₂ := by
    rw [encrypt, mpk_add_id, smul_smul, extractKey, map_smul, map_smul, LinearMap.smul_apply,
      smul_smul, mul_comm (r * (s + id)) (s + id')⁻¹]
  have hsc : r - (s + id')⁻¹ * (r * (s + id)) = r * (s + id')⁻¹ * (id' - id) := by
    calc
      r - (s + id')⁻¹ * (r * (s + id))
          = r * ((s + id')⁻¹ * (s + id')) - r * ((s + id')⁻¹ * (s + id)) := by
            rw [inv_mul_cancel₀ hs', mul_one, mul_left_comm (s + id')⁻¹ r (s + id)]
      _ = r * (s + id')⁻¹ * (id' - id) := by ring
  rw [decrypt, hpair, encrypt, add_sub_assoc, ← sub_smul, hsc]

/-- Completeness: decrypting an encryption to `id` with `extractKey s id` recovers `m` whenever
`q` is prime and `s + id ≠ 0`. -/
theorem decrypt_encrypt {s id : ZMod q} (hs : s + id ≠ 0) (r : ZMod q) (m : GT) :
    P.decrypt (P.extractKey s id) (P.encrypt (P.mpk s) id r m) = m := by
  rw [decrypt_extractKey_encrypt P hs, sub_self, mul_zero, zero_smul, add_zero]

/-- Any extracted key `extractKey s id` (`s + id ≠ 0`) satisfies the identity pairing relation. -/
theorem pair_extractKey {s id : ZMod q} (hs : s + id ≠ 0) :
    P.pair (P.extractKey s id) (P.mpk s + id • P.g₂) = P.pair P.g₁ P.g₂ := by
  rw [extractKey, mpk_add_id, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ hs, one_smul]

/-- Uniqueness of identity secret keys: under prime `q`, nondegeneracy at `g₂`, and `s + id ≠ 0`,
`extractKey s id` is the unique `G₁` element satisfying the identity pairing equation. -/
theorem eq_extractKey_of_pair_eq (hnd : ∀ u : G₁, P.pair u P.g₂ = 0 → u = 0)
    {s id : ZMod q} (hs : s + id ≠ 0) {sk : G₁}
    (hpair : P.pair sk (P.mpk s + id • P.g₂) = P.pair P.g₁ P.g₂) :
    sk = P.extractKey s id := by
  have hsmul := P.smul_eq_g₁_of_pair_eq hnd s id hpair
  have h := congrArg (fun u : G₁ => (s + id)⁻¹ • u) hsmul
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h

/-- Wrong-identity failure: decrypting an encryption to `id` under `extractKey s id'` (`id' ≠ id`,
`s + id' ≠ 0`) fails to recover `m` whenever `r ≠ 0` and `pair g₁ g₂ ≠ 0`. -/
theorem decrypt_extractKey_ne_of_ne {s id id' : ZMod q} (hne : id' ≠ id) (hs' : s + id' ≠ 0)
    {r : ZMod q} (hr : r ≠ 0) (hgt : P.pair P.g₁ P.g₂ ≠ 0) (m : GT) :
    P.decrypt (P.extractKey s id') (P.encrypt (P.mpk s) id r m) ≠ m := by
  rw [decrypt_extractKey_encrypt P hs']
  have hcoeff : r * (s + id')⁻¹ * (id' - id) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr (inv_ne_zero hs')) (sub_ne_zero.mpr hne)
  simpa using smul_ne_zero hcoeff hgt

/-- Marginal uniformity of `ct.u`: when `|G₂| = q` and `pk + id • g₂ ≠ 0`, uniform ephemeral
randomness `r : ZMod q` makes the header `(P.encrypt pk id r m).u` uniform on `G₂`. -/
theorem map_encrypt_u_uniform [Fintype G₂] (hcard : Fintype.card G₂ = q)
    {pk : G₂} {id : ZMod q} (hpk : pk + id • P.g₂ ≠ 0) (m : GT) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => (P.encrypt pk id r m).u) =
      PMF.uniformOfFintype G₂ := by
  simpa [encrypt, zero_add] using map_affine_smul_uniform hcard hpk (0 : G₂)

/-- Marginal uniformity of `ct.v`: when `|GT| = q` and `pair g₁ g₂ ≠ 0`, uniform ephemeral
randomness `r : ZMod q` makes the payload `(P.encrypt pk id r m).v` uniform on `GT`. -/
theorem map_encrypt_v_uniform [Fintype GT] (hcard : Fintype.card GT = q)
    (hgt : P.pair P.g₁ P.g₂ ≠ 0) (pk : G₂) (id : ZMod q) (m : GT) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => (P.encrypt pk id r m).v) =
      PMF.uniformOfFintype GT :=
  map_affine_smul_uniform hcard hgt m

end Params

end Prime

end Cslib.Crypto.SakaiKasaharaIBE
