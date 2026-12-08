/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.ZMod.Defs

/-!
# Algebraic ElGamal encryption in a single `ZMod q`-module

The group operations of ElGamal encryption, written additively in one `ZMod q`-module `G` with
generator `g`: a public key `u`, a message `m`, and randomness `β` give the ciphertext
`(β • g, β • u + m)`, and a secret key `α` decrypts `(v, e)` to `e - α • v`. These are the
operations behind both the `PrimeOrderGroupFamily` encryption scheme in
`CslibFrontier.Crypto.Computational.ElGamal` and the re-encryption mix-net in
`CslibFrontier.Crypto.Protocols.ElGamalMixnet`; this module carries no complexity-theoretic
structure.

## Main definitions

* `Cslib.Crypto.ElGamal.encrypt`, `Cslib.Crypto.ElGamal.decrypt`: ElGamal encryption and
  decryption on pairs of group elements.

## Main results

* `Cslib.Crypto.ElGamal.encrypt_smul_generator`, `Cslib.Crypto.ElGamal.decrypt_encrypt`:
  encryption under a public key `α • g`, and correctness of decryption.
* `Cslib.Crypto.ElGamal.encrypt_add`, `Cslib.Crypto.ElGamal.decrypt_add`,
  `Cslib.Crypto.ElGamal.decrypt_zero`: the additive homomorphism of encryption and decryption.
-/

public section

namespace Cslib.Crypto.ElGamal

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- ElGamal encryption `(β • g, β • u + m)` of `m` under public key `u` with randomness `β`. -/
@[expose] def encrypt (g u m : G) (β : ZMod q) : G × G :=
  (β • g, β • u + m)

/-- ElGamal decryption `e - α • v` of a ciphertext `(v, e)` with secret key `α`. -/
@[expose] def decrypt (α : ZMod q) (ct : G × G) : G :=
  ct.snd - α • ct.fst

/-- Under a public key `u = α • g`, the second component is `(α * β) • g + m`. -/
theorem encrypt_smul_generator (g m : G) (α β : ZMod q) :
    encrypt g (α • g) m β = (β • g, (α * β) • g + m) := by
  simp only [encrypt, smul_smul, mul_comm β α]

/-- **Correctness**: decrypting an encryption under `u = α • g` with `α` recovers `m`. -/
theorem decrypt_encrypt (g m : G) (α β : ZMod q) : decrypt α (encrypt g (α • g) m β) = m := by
  simp only [decrypt, encrypt, smul_smul, mul_comm β α, add_sub_cancel_left]

/-- **Homomorphic encryption**: adding two ciphertexts under the same public key encrypts
`m₁ + m₂` with randomness `β₁ + β₂`. -/
theorem encrypt_add (g u m₁ m₂ : G) (β₁ β₂ : ZMod q) :
    encrypt g u m₁ β₁ + encrypt g u m₂ β₂ = encrypt g u (m₁ + m₂) (β₁ + β₂) := by
  simp only [encrypt, Prod.mk_add_mk, add_smul]
  exact Prod.ext rfl (add_add_add_comm _ _ _ _)

/-- **Homomorphic decryption**: decrypting a sum of ciphertexts gives the sum of decryptions. -/
theorem decrypt_add (α : ZMod q) (ct₁ ct₂ : G × G) :
    decrypt α (ct₁ + ct₂) = decrypt α ct₁ + decrypt α ct₂ := by
  simp only [decrypt, Prod.fst_add, Prod.snd_add, smul_add]
  exact add_sub_add_comm _ _ _ _

/-- The zero ciphertext decrypts to `0`. -/
theorem decrypt_zero (α : ZMod q) : decrypt α (0 : G × G) = 0 := by
  simp only [decrypt, Prod.fst_zero, Prod.snd_zero, smul_zero, sub_zero]

end Cslib.Crypto.ElGamal
