/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

/-!
# Quadratic RLWE Ciphertexts, Tensoring, and Relinearization

Degree-2 RLWE ciphertexts and the relinearization step shared by the RLWE schemes over
`Negacyclic (ZMod q) d`:

1. **Quadratic ciphertexts** (`QuadCiphertext`, `QuadCiphertext.map`, `QuadCiphertext.phase`):
   triples `(c0, c1, c2)` over `Negacyclic R d` with quadratic phase `c0 + c1 * s + c2 * s ^ 2`,
   and their componentwise image under a ring homomorphism (used by BFV's integer tensor).
2. **Modular tensoring** (`tensorMul`, `phase_tensorMul`): `(b₁ * b₂, -(a₁ * b₂ + a₂ * b₁),
   a₁ * a₂)`, whose quadratic phase is the product of the input phases.
3. **Relinearization** (`relin`, `mulRelin`, `relin_phase_and_noise_le`): key-switching the
   quadratic component from `s ^ 2` back to `s` with any key satisfying `IsKSK`, with the exact
   phase identity and the `ℓ_∞` key-switching noise upper bound `ℓ * d * (2 ^ b - 1) * B_ksk`.

## Scope

Deterministic phase identities and noise bounds only. Schemes whose relinearization keys carry a
scaled error (such as `t • e`) instantiate `IsKSK` with the scaled error polynomials. No
primary-source theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.QuadCiphertext`, `Cslib.Crypto.RLWE.QuadCiphertext.map`,
  `Cslib.Crypto.RLWE.QuadCiphertext.phase`: degree-2 ciphertexts and their phase.
* `Cslib.Crypto.RLWE.tensorMul`, `Cslib.Crypto.RLWE.relin`, `Cslib.Crypto.RLWE.mulRelin`:
  modular tensoring, relinearization, and their composition.

## Main results

* `Cslib.Crypto.RLWE.phase_tensorMul`: the tensor phase is the product of the input phases.
* `Cslib.Crypto.RLWE.relin_phase_and_noise_le`: relinearization phase identity and noise bound.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib
open scoped Matrix

/-- A 3-component degree-2 RLWE ciphertext `(c0, c1, c2)` over `Negacyclic R d` with quadratic
phase `c0 + c1 * s + c2 * s ^ 2`. -/
@[ext]
structure QuadCiphertext (R : Type*) (d : ℕ) where
  /-- Constant-degree component `c₀`. -/
  c0 : Negacyclic R d
  /-- Linear-degree component `c₁`. -/
  c1 : Negacyclic R d
  /-- Quadratic-degree component `c₂`. -/
  c2 : Negacyclic R d

namespace QuadCiphertext

/-- Apply a ring homomorphism `f` componentwise to a degree-2 ciphertext. -/
@[expose] def map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : Negacyclic R d →+* Negacyclic S d) (qct : QuadCiphertext R d) :
    QuadCiphertext S d where
  c0 := f qct.c0
  c1 := f qct.c1
  c2 := f qct.c2

/-- Quadratic decryption phase `c0 + c1 * s + c2 * s ^ 2` under secret `s`. -/
@[expose] def phase {R : Type*} [CommRing R] {d : ℕ} (s : Negacyclic R d)
    (qct : QuadCiphertext R d) : Negacyclic R d :=
  qct.c0 + qct.c1 * s + qct.c2 * s ^ 2

end QuadCiphertext

/-- Modular tensor product `(b₁ * b₂, -(a₁ * b₂ + a₂ * b₁), a₁ * a₂)` of two RLWE ciphertexts. -/
@[expose] def tensorMul {d q : ℕ} (ct₁ ct₂ : Ciphertext d q) : QuadCiphertext (ZMod q) d where
  c0 := ct₁.body * ct₂.body
  c1 := -(ct₁.mask * ct₂.body + ct₂.mask * ct₁.body)
  c2 := ct₁.mask * ct₂.mask

/-- The quadratic phase of `tensorMul ct₁ ct₂` is `ct₁.phase s * ct₂.phase s`. -/
theorem phase_tensorMul {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q) :
    (tensorMul ct₁ ct₂).phase s = ct₁.phase s * ct₂.phase s := by
  simp only [QuadCiphertext.phase, tensorMul, Ciphertext.phase]
  ring

/-- Relinearization of a degree-2 ciphertext `(c0, c1, c2)` back to `Ciphertext d q` via
`keySwitch` with a relinearization key `rlk` for `s ^ 2 → s`. -/
@[expose] def relin {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (qct : QuadCiphertext (ZMod q) d) : Ciphertext d q :=
  ⟨-qct.c1, qct.c0⟩ - keySwitch b ℓ rlk ⟨qct.c2, 0⟩

/-- Modular homomorphic multiplication: `tensorMul` followed by `relin`. -/
@[expose] def mulRelin {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) : Ciphertext d q :=
  relin b ℓ rlk (tensorMul ct₁ ct₂)

/-- Exact phase identity and `ℓ_∞` noise upper bound `≤ ℓ * d * (2^b - 1) * B_ksk` for
relinearization with a key satisfying `IsKSK b s (s ^ 2) rlk e_int`. -/
theorem relin_phase_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : QuadCiphertext (ZMod q) d) :
    let e_ks := polyDecomp b ℓ qct.c2 ⬝ᵥ e_int
    (relin b ℓ rlk qct).phase s = qct.phase s + castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ (ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hks_ph, hks_bd⟩ :=
    phase_keySwitch_noise_le b ℓ B_ksk hq s (s ^ 2) rlk e_int hrlk he ⟨qct.c2, 0⟩
  refine ⟨?_, fun i => by simpa only [Nat.cast_mul] using hks_bd i⟩
  rw [relin, Ciphertext.phase_sub, hks_ph]
  simp only [Ciphertext.phase, QuadCiphertext.phase]
  ring

end Cslib.Crypto.RLWE
