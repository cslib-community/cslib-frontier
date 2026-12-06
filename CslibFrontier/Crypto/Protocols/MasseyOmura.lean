/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF

/-!
# Massey–Omura Three-Pass Fixed-Group Core

Fixed-group algebraic and exact-`PMF` core of the Shamir three-pass and Massey–Omura
commutative encryption protocol (Shamir, 1980; Massey and Omura, 1983), together with
two classical passive structural weaknesses.

## Main definitions

- `Cslib.Crypto.Protocols.MasseyOmura.ValidKey`: key-validity predicate stating that raising any
  element to `e` then `d` acts as the identity.
- `Cslib.Crypto.Protocols.MasseyOmura.Transcript`: three-message public transcript of a protocol
  run.
- `Cslib.Crypto.Protocols.MasseyOmura.run`: three-pass multiplicative protocol execution over a
  monoid.
- `Cslib.Crypto.Protocols.MasseyOmura.decrypt`: recipient final decryption of pass 3.
- `Cslib.Crypto.Protocols.MasseyOmura.addRun`: additive-group analogue of the three-pass
  execution.
- `Cslib.Crypto.Protocols.MasseyOmura.addDecrypt`: recipient final subtraction in the additive
  analogue.
- `Cslib.Crypto.Protocols.MasseyOmura.addRecover`: passive eavesdropper recovery `c₁ - c₂ + c₃`
  for the additive/XOR-OTP three-pass variant.

## Main results

- `Cslib.Crypto.Protocols.MasseyOmura.validKey_of_modEq_card`: modular exponent inverse mod
  `Nat.card G` yields a valid key on any group `G`.
- `Cslib.Crypto.Protocols.MasseyOmura.validKey_zmodUnits`: modular inverse mod `Nat.totient n`
  yields a valid key on `(ZMod n)ˣ`.
- `Cslib.Crypto.Protocols.MasseyOmura.decrypt_run`: correctness of three-pass decryption under
  valid keys in any monoid.
- `Cslib.Crypto.Protocols.MasseyOmura.isSquare_pow_iff`: valid exponents preserve `IsSquare`,
  leaking quadratic residuosity on every pass.
- `Cslib.Crypto.Protocols.MasseyOmura.mem_subgroup_pow_iff`: valid exponents preserve membership
  in any subgroup `H`.
- `Cslib.Crypto.Protocols.MasseyOmura.map_pow_uniform`: raising a uniform monoid element to a
  valid key exponent yields the uniform `PMF`.
- `Cslib.Crypto.Protocols.MasseyOmura.addDecrypt_addRun`: correctness of the additive-group
  analogue.
- `Cslib.Crypto.Protocols.MasseyOmura.addRecover_addRun`: complete passive transcript
  key-cancellation recovery for the additive/XOR-OTP three-pass protocol.

## Scope

This module covers the fixed-group algebraic correctness, exact single-pass `PMF` uniformity
for uniformly random plaintexts, and passive structural attacks above. Note that
`map_pow_uniform` establishes only marginal single-pass uniformity when the plaintext `m` is
uniform over `G`; it does not give key-induced uniformity for a fixed or non-uniform plaintext
(for example, `m = 1` fixes all three passes at `1` for every key pair) and does not give joint
three-pass transcript indistinguishability (the three passes remain correlated via `IsSquare`
and subgroup membership). Asymptotic PPT hardness reductions (such as decisional Diffie–Hellman
or discrete-log families) and authenticated-channel defenses against active man-in-the-middle
adversaries are out of scope: because the protocol provides no entity authentication, an active
man-in-the-middle can intercept pass 1 (`m ^ eA`), play Bob using its own key, and recover
`m` directly.

## References

* Adi Shamir, three-pass secret communication protocol (Shamir, 1980).
* James L. Massey and Jimmy K. Omura, three-pass commutative encryption protocol
  (Massey and Omura, 1983).
-/

public section

namespace Cslib.Crypto.Protocols.MasseyOmura

open Cslib.Probability.PMF

/-- A key pair `(e, d)` is valid for `G` if raising any element to `e` then `d` returns the
element unchanged. -/
@[expose] def ValidKey (G : Type*) [Monoid G] (e d : ℕ) : Prop :=
  ∀ g : G, (g ^ e) ^ d = g

/-- A modular inverse `e * d ≡ 1 [MOD Nat.card G]` yields a valid key on any group `G`. -/
theorem validKey_of_modEq_card {G : Type*} [Group G] {e d : ℕ}
    (h : e * d ≡ 1 [MOD Nat.card G]) : ValidKey G e d := fun g => by
  rw [← pow_mul, pow_eq_pow_of_modEq h pow_card_eq_one', pow_one]

/-- A modular inverse `e * d ≡ 1 [MOD Nat.totient n]` yields a valid key on `(ZMod n)ˣ`. -/
theorem validKey_zmodUnits {n e d : ℕ} [NeZero n]
    (h : e * d ≡ 1 [MOD Nat.totient n]) : ValidKey (ZMod n)ˣ e d :=
  validKey_of_modEq_card (by rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient])

/-- Public three-message transcript produced by one execution of the three-pass protocol. -/
structure Transcript (α : Type*) where
  /-- First message sent from Alice to Bob. -/
  pass1 : α
  /-- Second message sent from Bob back to Alice. -/
  pass2 : α
  /-- Third message sent from Alice back to Bob. -/
  pass3 : α

/-- Transcripts are compared field by field; this instance reduces under `decide`. -/
instance {α : Type*} [DecidableEq α] : DecidableEq (Transcript α) := fun a b =>
  decidable_of_iff (a.pass1 = b.pass1 ∧ a.pass2 = b.pass2 ∧ a.pass3 = b.pass3) <| by
    cases a; cases b; simp only [Transcript.mk.injEq]

/-- Multiplicative three-pass execution with Alice's keys `(eA, dA)`, Bob's encryption key
`eB`, and message `m`. -/
@[expose] def run {G : Type*} [Monoid G] (eA eB dA : ℕ) (m : G) : Transcript G :=
  { pass1 := m ^ eA
    pass2 := (m ^ eA) ^ eB
    pass3 := ((m ^ eA) ^ eB) ^ dA }

/-- Bob's final decryption step on pass 3 using `dB`. -/
@[expose] def decrypt {G : Type*} [Monoid G] (dB : ℕ) (t : Transcript G) : G :=
  t.pass3 ^ dB

/-- Honest decryption of a three-pass transcript recovers the plaintext `m` whenever both
parties hold valid key pairs. -/
theorem decrypt_run {G : Type*} [Monoid G] {eA dA eB dB : ℕ}
    (hA : ValidKey G eA dA) (hB : ValidKey G eB dB) (m : G) :
    decrypt dB (run eA eB dA m) = m := by
  dsimp only [decrypt, run]
  rw [pow_right_comm _ eB dA, hA m, hB m]

/-- Valid encryption keys preserve quadratic residuosity (`IsSquare`), so every pass leaks
whether the plaintext is a square. -/
theorem isSquare_pow_iff {G : Type*} [Monoid G] {e d : ℕ}
    (h : ValidKey G e d) (m : G) : IsSquare (m ^ e) ↔ IsSquare m :=
  ⟨fun hm => h m ▸ hm.pow d, fun hm => hm.pow e⟩

/-- Valid encryption keys preserve membership in every subgroup `H : Subgroup G`, leaking
subgroup membership (such as small-order or prime-power factors). -/
theorem mem_subgroup_pow_iff {G : Type*} [Group G] (H : Subgroup G) {e d : ℕ}
    (h : ValidKey G e d) (m : G) : m ^ e ∈ H ↔ m ∈ H :=
  ⟨fun hm => h m ▸ H.pow_mem hm d, fun hm => H.pow_mem hm e⟩

/-- Raising a uniform element of a finite monoid `G` to a valid exponent `e` produces the
uniform distribution on `G`. -/
theorem map_pow_uniform {G : Type*} [Monoid G] [Fintype G] {e d : ℕ}
    (h : ValidKey G e d) :
    (uniformOfFintype G).map (· ^ e) = uniformOfFintype G :=
  uniformOfFintype_map_equiv
    (Equiv.ofBijective (· ^ e)
      (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective h)))

/-- Additive-group analogue of the three-pass protocol using secret masks `kA` and `kB`. -/
@[expose] def addRun {A : Type*} [AddCommGroup A] (kA kB m : A) : Transcript A :=
  { pass1 := m + kA
    pass2 := (m + kA) + kB
    pass3 := ((m + kA) + kB) - kA }

/-- Recipient decryption in the additive three-pass protocol. -/
@[expose] def addDecrypt {A : Type*} [AddCommGroup A] (kB : A) (t : Transcript A) : A :=
  t.pass3 - kB

/-- Honest decryption recovers `m` in the additive three-pass protocol. -/
theorem addDecrypt_addRun {A : Type*} [AddCommGroup A] (kA kB m : A) :
    addDecrypt kB (addRun kA kB m) = m := by
  dsimp only [addDecrypt, addRun]
  abel

/-- Passive eavesdropper plaintext recovery from a public additive-group transcript
(canceling both `kA` and `kB`, including XOR one-time pad over `ZMod 2`-modules). -/
@[expose] def addRecover {A : Type*} [AddCommGroup A] (t : Transcript A) : A :=
  t.pass1 - t.pass2 + t.pass3

/-- In any commutative additive group (including XOR-OTP bitstrings), a passive eavesdropper
observing the public three-pass transcript recovers `m` unconditionally. -/
theorem addRecover_addRun {A : Type*} [AddCommGroup A] (kA kB m : A) :
    addRecover (addRun kA kB m) = m := by
  dsimp only [addRecover, addRun]
  abel

end Cslib.Crypto.Protocols.MasseyOmura
