/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Units

/-!
# Chaum RSA blind signatures: algebraic and information-theoretic building block

This module formalizes an algebraic and information-theoretic building block for Chaum-style RSA
blind signatures (Chaum, CRYPTO 1982 / 1983) together with the 2-message malicious-signer
unlinkability experiment (Juels, Luby, and Ostrovsky, 1997; [PointchevalStern2000]; Bellare,
Namprempre, Pointcheval, and Semanko, 2003) over any commutative group `G` and concretely over
`(ZMod n)ˣ`:

1. **Blinding, blind signing, unblinding, and verification (`blind`, `blindSign`, `unblind`,
   `verify`, `verifyBool`)**: for public exponent `e`, secret exponent `d`, message `m : G`, and
   blinding factor `r : G`, the user computes `blind e m r = m * r ^ e`, the signer computes
   `blindSign d m' = m' ^ d`, the user computes `unblind s' r = s' * r⁻¹`, and verification checks
   `s ^ e = m`.
2. **RSA key validity & exact correctness (`ValidKey`, `unblind_blindSign_blind`)**: whenever
   `∀ x : G, x ^ (e * d) = x` (proved from `e * d ≡ 1 [MOD Fintype.card G]` for finite `G`, and
   specializing to `e * d ≡ 1 [MOD n.totient]` on `(ZMod n)ˣ` and `(p - 1) * (q - 1)` on
   `(ZMod (p * q))ˣ`), unblinding an honest blind signature deterministically yields `m ^ d` and
   passes verification. Against an arbitrary signer returning `s'` with `verify e (blind e m r) s'`,
   unblinding yields `m ^ d` (`eq_blindSign_of_verify`).
3. **Unconditional blindness & 2-message malicious-signer unlinkability (`blindDist`,
   `BlindnessView`, `blindnessView`)**: when `G` is finite and `Nat.Coprime e (Fintype.card G)`,
   `blindDist e m` equals `PMF.uniformOfFintype G` regardless of `m` (`blindDist_eq_uniform`). In
   the 2-message blindness experiment `blindnessView` with the both-must-verify `Option` guard
   against an arbitrary, computationally unbounded, stateful signer `signer : G × G → PMF (St × G ×
   G)`, valid keys give identical view-and-output distributions for `b = false` and `b = true`
   (`blindnessView_eq`) and distinguishing advantage `0` (`blindnessAdvantage_eq_zero`).
4. **Multiplicative homomorphism (`verify_mul`)**: textbook unhashed Chaum blind RSA preserves
   multiplication (`verify e (m₁ * m₂) (s₁ * s₂)`).

## Scope

* Standalone algebraic and information-theoretic building block only (primary source section and
  page locators were not consulted): Chaum (CRYPTO 1982 / 1983) covers the commuting RSA blinding
  equations and single-message blindness, while Juels–Luby–Ostrovsky (1997),
  [PointchevalStern2000], and Bellare–Namprempre–Pointcheval–Semanko (2003) formalize the 2-message
  malicious-signer blindness game with the both-must-verify `Option` guard.
* **Valid-key and unit-group restrictions:** `blindnessView_eq` and `blindnessAdvantage_eq_zero`
  assume a valid key pair (`ValidKey e d`); a maliciously chosen exponent with
  `gcd(e, φ(n)) ≠ 1` breaks blindness. Likewise, operating over `(ZMod n)ˣ` keeps blinding exact
  uniform over units: non-unit messages in `ZMod n` break blindness because
  `gcd(m * r ^ e, n) = gcd(m, n)` (separately, `ℕ`-based universal blinding on unhashed RSA lives
  in `Cslib.Crypto.rsaBlind` and `Cslib.Crypto.rsaUnblind` in `RSASignatureAttacks.lean`).
* One-more unforgeability (OM-RSA) and full-domain-hash / random-oracle instantiations are out of
  scope.

## Main definitions

* `Cslib.Crypto.Protocols.ChaumBlindRSA.blind`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.blindSign`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.unblind`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.verify`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.verifyBool`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.verifyBool_eq_true_iff`: Chaum blind RSA operations.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.ValidKey`: exponent validity `∀ x : G, x ^ (e * d) = x`.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.blindDist`: blinded message law under uniform blinding.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.BlindnessView`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.blindnessView`: the signer's view and the user's output in
  the 2-message malicious-signer blindness game.

## Main results

* `Cslib.Crypto.Protocols.ChaumBlindRSA.validKey_of_modEq_card`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.validKey_zmodUnits`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.validKey_zmodUnits_of_mul_primes`: key validity from
  modular inverses modulo `|G|`, `n.totient`, and `(p - 1) * (q - 1)`.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.unblind_blindSign_blind`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.verify_unblind_blindSign_blind`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.eq_blindSign_of_verify`: deterministic unblinding and
  correctness.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.blindDist_eq_uniform`: unconditional uniform blinding.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.blindnessView_eq`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.blindnessAdvantage_eq_zero`: exact information-theoretic
  2-message unlinkability under `ValidKey` against any unbounded, stateful signer strategy.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.verify_mul`: multiplicative homomorphism / existential
  combination property.
-/

public section

namespace Cslib.Crypto.Protocols.ChaumBlindRSA

open Cslib.Crypto
open Cslib.Probability

section AlgebraicCore

variable {G : Type*} [CommGroup G]

/-- Blind a group message `m` with public exponent `e` and blinding factor `r`: `m * r ^ e`. -/
@[expose] def blind (e : ℕ) (m r : G) : G :=
  m * r ^ e

/-- Sign a blinded message `m'` with secret exponent `d`: `m' ^ d`. -/
@[expose] def blindSign (d : ℕ) (m' : G) : G :=
  m' ^ d

/-- Unblind a blinded signature `s'` with blinding factor `r`: `s' * r⁻¹`. -/
@[expose] def unblind (s' r : G) : G :=
  s' * r⁻¹

/-- Verification relation for a signature `s` on message `m` under exponent `e`: `s ^ e = m`. -/
@[expose] def verify (e : ℕ) (m s : G) : Prop :=
  s ^ e = m

/-- Computable Boolean verification check `decide (s ^ e = m)`. -/
@[expose] def verifyBool [DecidableEq G] (e : ℕ) (m s : G) : Bool :=
  decide (s ^ e = m)

/-- `verifyBool` decides `verify`. -/
@[simp] theorem verifyBool_eq_true_iff [DecidableEq G] (e : ℕ) (m s : G) :
    verifyBool e m s = true ↔ verify e m s := by
  simp [verifyBool, verify]

/-- Key-pair validity on `G`: raising any element to `e * d` recovers it. -/
@[expose] def ValidKey (e d : ℕ) : Prop :=
  ∀ x : G, x ^ (e * d) = x

/-- Any finite group `[CommGroup G] [Fintype G]` satisfies `ValidKey e d` whenever
`e * d ≡ 1 [MOD Fintype.card G]`. -/
theorem validKey_of_modEq_card [Fintype G] {e d : ℕ} (hed : e * d ≡ 1 [MOD Fintype.card G]) :
    ValidKey (G := G) e d := by
  intro x
  simpa using pow_eq_pow_of_modEq hed (pow_card_eq_one (x := x))

/-- On `(ZMod n)ˣ` (`[NeZero n]`), `e * d ≡ 1 [MOD n.totient]` implies `ValidKey`. -/
theorem validKey_zmodUnits {n e d : ℕ} [NeZero n] (hed : e * d ≡ 1 [MOD n.totient]) :
    ValidKey (G := (ZMod n)ˣ) e d :=
  validKey_of_modEq_card (by rwa [ZMod.card_units_eq_totient])

/-- On `(ZMod (p * q))ˣ` for distinct primes `p` and `q`, `e * d ≡ 1 [MOD (p - 1) * (q - 1)]`
implies `ValidKey`. -/
theorem validKey_zmodUnits_of_mul_primes {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)]) :
    ValidKey (G := (ZMod (p * q))ˣ) e d := by
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have : NeZero (p * q) := ⟨hpos.ne'⟩
  have htot : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
      Nat.totient_prime hp, Nat.totient_prime hq]
  exact validKey_zmodUnits (by rwa [htot])

/-- Unblinding an honest blind signature on `blind e m r` deterministically recovers `m ^ d`. -/
theorem unblind_blindSign_blind {e d : ℕ} (hkey : ValidKey (G := G) e d) (m r : G) :
    unblind (blindSign d (blind e m r)) r = m ^ d := by
  simp only [unblind, blindSign, blind, mul_pow, ← pow_mul, hkey r, mul_inv_cancel_right]

/-- The unblinded blind signature `unblind (blindSign d (blind e m r)) r` verifies on `m`. -/
theorem verify_unblind_blindSign_blind {e d : ℕ} (hkey : ValidKey (G := G) e d) (m r : G) :
    verify e m (unblind (blindSign d (blind e m r)) r) := by
  rw [unblind_blindSign_blind hkey, verify, ← pow_mul, mul_comm, hkey m]

private theorem verify_unblind_iff {e : ℕ} (m r s' : G) :
    verify e m (unblind s' r) ↔ verify e (blind e m r) s' := by
  simp only [verify, unblind, blind, mul_pow, inv_pow, mul_inv_eq_iff_eq_mul]

/-- Under `ValidKey e d`, signatures are unique: any `s` satisfying `verify e m s` equals
`m ^ d`. -/
theorem eq_blindSign_of_verify {e d : ℕ} (hkey : ValidKey (G := G) e d) {m s : G}
    (hs : verify e m s) :
    s = m ^ d := by
  have h1 : s = s ^ (e * d) := (hkey s).symm
  rw [h1, pow_mul]
  exact congrArg (· ^ d) hs

private theorem unblind_eq_pow_of_verify {e d : ℕ} (hkey : ValidKey (G := G) e d) {m r s' : G}
    (hs' : verify e (blind e m r) s') :
    unblind s' r = m ^ d :=
  eq_blindSign_of_verify hkey ((verify_unblind_iff m r s').mpr hs')

/-- **Chosen-message multiplicative homomorphism**: any two valid signatures `(m₁, s₁)` and
`(m₂, s₂)` multiply to a valid signature `s₁ * s₂` on `m₁ * m₂`. -/
theorem verify_mul {e : ℕ} {m₁ m₂ s₁ s₂ : G} (h₁ : verify e m₁ s₁) (h₂ : verify e m₂ s₂) :
    verify e (m₁ * m₂) (s₁ * s₂) := by
  rw [verify, mul_pow, h₁, h₂]

private theorem verifyBool_unblind_eq [DecidableEq G] (e : ℕ) (a r s' : G) :
    verifyBool e a (unblind s' r) = verifyBool e (blind e a r) s' := by
  rw [Bool.eq_iff_iff, verifyBool_eq_true_iff, verifyBool_eq_true_iff]
  exact verify_unblind_iff a r s'

private theorem verified_unblind_option_eq [DecidableEq G] {e d : ℕ}
    (hkey : ValidKey (G := G) e d) (a₀ a₁ r₀ r₁ s'₀ s'₁ : G) :
    (if verifyBool e a₀ (unblind s'₀ r₀) && verifyBool e a₁ (unblind s'₁ r₁) then
        some (unblind s'₀ r₀, unblind s'₁ r₁)
      else none) =
      if verifyBool e (blind e a₀ r₀) s'₀ && verifyBool e (blind e a₁ r₁) s'₁ then
        some (a₀ ^ d, a₁ ^ d)
      else none := by
  rw [verifyBool_unblind_eq, verifyBool_unblind_eq]
  by_cases h₀ : verifyBool e (blind e a₀ r₀) s'₀ = true
  · by_cases h₁ : verifyBool e (blind e a₁ r₁) s'₁ = true
    · simp only [h₀, h₁, Bool.and_self, ↓reduceIte]
      have hu₀ := unblind_eq_pow_of_verify hkey ((verifyBool_eq_true_iff _ _ _).mp h₀)
      have hu₁ := unblind_eq_pow_of_verify hkey ((verifyBool_eq_true_iff _ _ _).mp h₁)
      rw [hu₀, hu₁]
    · simp only [h₀, h₁, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h₀, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem verified_unblind_swap_eq [DecidableEq G] {e d : ℕ}
    (hkey : ValidKey (G := G) e d) (m₀ m₁ r₀ r₁ s'₀ s'₁ : G) :
    (if verifyBool e m₀ (unblind s'₁ r₁) && verifyBool e m₁ (unblind s'₀ r₀) then
        some (unblind s'₁ r₁, unblind s'₀ r₀)
      else none) =
      if verifyBool e (blind e m₁ r₀) s'₀ && verifyBool e (blind e m₀ r₁) s'₁ then
        some (m₀ ^ d, m₁ ^ d)
      else none := by
  have h := verified_unblind_option_eq hkey m₀ m₁ r₁ r₀ s'₁ s'₀
  rw [Bool.and_comm (verifyBool e (blind e m₀ r₁) s'₁) (verifyBool e (blind e m₁ r₀) s'₀)] at h
  exact h

private theorem pow_bijective_of_validKey {e d : ℕ} (hkey : ValidKey (G := G) e d) :
    Function.Bijective (fun r : G => r ^ e) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => y ^ d, fun r => ?_, fun y => ?_⟩
  · dsimp only
    rw [← pow_mul]
    exact hkey r
  · dsimp only
    rw [← pow_mul, mul_comm]
    exact hkey y

private theorem blind_bijective_of_validKey {e d : ℕ} (hkey : ValidKey (G := G) e d) (m : G) :
    Function.Bijective (fun r : G => blind e m r) :=
  (Equiv.mulLeft m).bijective.comp (pow_bijective_of_validKey hkey)

end AlgebraicCore

section Blindness

variable {G : Type*} [CommGroup G] [Fintype G]

/-- Distribution of the blinded message `blind e m r` for a uniform blinding factor `r : G`. -/
@[expose] noncomputable def blindDist (e : ℕ) (m : G) : PMF G :=
  (PMF.uniformOfFintype G).map (fun r => blind e m r)

/-- **Exact unconditional blindness**: when `Nat.Coprime e (Fintype.card G)`, the blinded message
`blind e m r` is exactly uniform over `G` for every `m`. -/
theorem blindDist_eq_uniform {e : ℕ} (he : Nat.Coprime e (Fintype.card G)) (m : G) :
    blindDist (G := G) e m = PMF.uniformOfFintype G :=
  PMF.uniformOfFintype_map_equiv
    ((powCoprime (G := G) (by rw [Nat.card_eq_fintype_card]; exact he.symm)).trans
      (Equiv.mulLeft m))

/-! ### 2-message malicious-signer unlinkability / blindness experiment -/

/-- The view in the 2-message Chaum blindness game: the two blinded messages the signer receives,
the signer's private state and its two responses, and the user's output. -/
structure BlindnessView (St G : Type*) where
  /-- The first blinded message sent to the signer. -/
  q₀ : G
  /-- The second blinded message sent to the signer. -/
  q₁ : G
  /-- The signer's private state. -/
  st : St
  /-- The signer's response to `q₀`. -/
  s₀ : G
  /-- The signer's response to `q₁`. -/
  s₁ : G
  /-- The user's output: both unblinded signatures, in message order, if both verify. -/
  out : Option (G × G)

/-- The 2-message Chaum blindness game against an arbitrary (computationally unbounded, possibly
cheating or aborting, stateful) signer `signer : G × G → PMF (St × G × G)`:

* Given bit `b : Bool`, the user blinds `(a₀, a₁) := if b then (m₁, m₀) else (m₀, m₁)` with
  independent uniform blinding factors `r₀, r₁ : G` and sends `(q₀, q₁) = (blind e a₀ r₀,
  blind e a₁ r₁)` to the signer.
* The signer returns its state `st` and responses `(s'₀, s'₁)`. The user unblinds them and, if both
  unblinded signatures verify on `(m₀, m₁)` (reordered back by `b`), outputs them; otherwise
  `none`.

The result is the signer's whole view together with the user's output (`BlindnessView`). -/
@[expose] noncomputable def blindnessView {St : Type*} [DecidableEq G] (e : ℕ)
    (signer : G × G → PMF (St × G × G)) (m₀ m₁ : G) (b : Bool) : PMF (BlindnessView St G) :=
  (PMF.uniformOfFintype G).bind fun r₀ =>
    (PMF.uniformOfFintype G).bind fun r₁ =>
      (signer (blind e (if b then m₁ else m₀) r₀, blind e (if b then m₀ else m₁) r₁)).map
        fun (st, s'₀, s'₁) =>
          { q₀ := blind e (if b then m₁ else m₀) r₀
            q₁ := blind e (if b then m₀ else m₁) r₁
            st := st
            s₀ := s'₀
            s₁ := s'₁
            out :=
              if b then
                if verifyBool e m₀ (unblind s'₁ r₁) && verifyBool e m₁ (unblind s'₀ r₀) then
                  some (unblind s'₁ r₁, unblind s'₀ r₀)
                else none
              else
                if verifyBool e m₀ (unblind s'₀ r₀) && verifyBool e m₁ (unblind s'₁ r₁) then
                  some (unblind s'₀ r₀, unblind s'₁ r₁)
                else none }

/-- The blindness game in terms of the blinded messages: uniform `(q₀, q₁)`, the signer's
response, and the output `(m₀ ^ d, m₁ ^ d)` exactly when both responses verify. -/
private noncomputable def idealView {St : Type*} [DecidableEq G] (e d : ℕ)
    (signer : G × G → PMF (St × G × G)) (m₀ m₁ : G) : PMF (BlindnessView St G) :=
  (PMF.uniformOfFintype G).bind fun q₀ =>
    (PMF.uniformOfFintype G).bind fun q₁ =>
      (signer (q₀, q₁)).map fun (st, s'₀, s'₁) =>
        { q₀ := q₀, q₁ := q₁, st := st, s₀ := s'₀, s₁ := s'₁
          out := if verifyBool e q₀ s'₀ && verifyBool e q₁ s'₁ then some (m₀ ^ d, m₁ ^ d)
            else none }

/-- **Information-theoretic 2-message unlinkability**: for any valid key pair `(e, d)` and any
arbitrary (even malicious, aborting, stateful) signer `signer`, the signer's view together with the
user's output, `blindnessView e signer m₀ m₁ b`, is identical for `b = false` and `b = true`. -/
theorem blindnessView_eq {St : Type*} [DecidableEq G] {e d : ℕ} (hkey : ValidKey (G := G) e d)
    (signer : G × G → PMF (St × G × G)) (m₀ m₁ : G) :
    blindnessView e signer m₀ m₁ false = blindnessView e signer m₀ m₁ true := by
  have h (b : Bool) : blindnessView e signer m₀ m₁ b = idealView e d signer m₀ m₁ := by
    unfold blindnessView idealView
    refine PMF.uniformOfFintype_bind_bijective
      (blind_bijective_of_validKey hkey (if b then m₁ else m₀)) fun r₀ =>
      PMF.uniformOfFintype_bind_bijective
        (blind_bijective_of_validKey hkey (if b then m₀ else m₁)) fun r₁ =>
        congrArg (fun f => PMF.map f (signer _)) ?_
    funext ⟨st, s'₀, s'₁⟩
    cases b
    · exact congrArg (BlindnessView.mk _ _ st s'₀ s'₁)
        (verified_unblind_option_eq hkey m₀ m₁ r₀ r₁ s'₀ s'₁)
    · exact congrArg (BlindnessView.mk _ _ st s'₀ s'₁)
        (verified_unblind_swap_eq hkey m₀ m₁ r₀ r₁ s'₀ s'₁)
  exact (h false).trans (h true).symm

/-- **Zero distinguishing advantage in the 2-message blindness game**: every distinguisher
`distinguisher : BlindnessView St G → PMF Bool`, which sees everything the signer saw and produced
and the user's output, has exact advantage `0` between `b = false` and `b = true`. -/
theorem blindnessAdvantage_eq_zero {St : Type*} [DecidableEq G] {e d : ℕ}
    (hkey : ValidKey (G := G) e d) (signer : G × G → PMF (St × G × G)) (m₀ m₁ : G)
    (distinguisher : BlindnessView St G → PMF Bool) :
    Game.advantage ((blindnessView e signer m₀ m₁ false).bind distinguisher)
      ((blindnessView e signer m₀ m₁ true).bind distinguisher) = 0 := by
  rw [blindnessView_eq hkey signer m₀ m₁]
  simp [Game.advantage]

end Blindness

end Cslib.Crypto.Protocols.ChaumBlindRSA
