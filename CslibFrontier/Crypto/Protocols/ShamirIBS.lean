/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import Mathlib.GroupTheory.OrderOfElement

/-!
# Shamir Identity-Based Signatures: Fixed-Group Algebraic Core

This module formalizes the fixed-group and fixed-modulus algebraic core of Shamir's RSA-based
identity-based signature scheme (`ShamirIBS`) over an arbitrary commutative group `G` and
concretely over `(ZMod N)ˣ`.

Given public RSA exponent `e`, identity `id` mapped to group element `idVal : G`, and secret
user key `sk : G` satisfying `sk ^ e = idVal` (over `(ZMod N)ˣ`, `sk = idVal ^ d` for
`e * d ≡ 1 [MOD N.totient]`), signing message `m` with fresh randomness `r : G` produces
`⟨r ^ e, sk * r ^ H id (r ^ e) m⟩`, verified by `sig.s ^ e = idVal * sig.t ^ H id sig.t m`.

## Main definitions

* `Cslib.Crypto.Protocols.ShamirIBS.Signature`: signature pair `(t, s)` with computable
  `DecidableEq`.
* `Cslib.Crypto.Protocols.ShamirIBS.sign`: Shamir IBS signing `⟨r ^ e, sk * r ^ H id (r ^ e) m⟩`.
* `Cslib.Crypto.Protocols.ShamirIBS.Verify`: verification predicate
  `sig.s ^ e = idVal * sig.t ^ H id sig.t m` with computable `Decidable` instance
  `instDecidableVerify`.
* `Cslib.Crypto.Protocols.ShamirIBS.extractKey`: algebraic two-fork secret-key extractor over any
  commutative group `G` via extended Euclidean Bézout coefficients on `(e, c₁ - c₂)`.

## Main results

* `Cslib.Crypto.Protocols.ShamirIBS.verify_sign`,
  `Cslib.Crypto.Protocols.ShamirIBS.verify_sign_zmodUnits`:
  verification completeness over `[CommGroup G]` when `sk ^ e = idVal`, and over `(ZMod N)ˣ`
  when `e * d ≡ 1 [MOD N.totient]`.
* `Cslib.Crypto.Protocols.ShamirIBS.extractKey_pow_e`: two-fork extraction from
  `s₁ ^ e = idVal * t ^ c₁` and `s₂ ^ e = idVal * t ^ c₂` with
  `Nat.Coprime e ((c₁ : ℤ) - c₂).natAbs` recovers a root `w` satisfying `w ^ e = idVal`.
* `Cslib.Crypto.Protocols.ShamirIBS.eq_sign_of_verify_of_coprime`:
  when `Nat.Coprime e (Nat.card G)`, any valid signature with `sig.t = r ^ e` is uniquely
  determined as `sign H e id sk m r`.

## Scope

* Only the fixed-group / fixed-modulus algebraic identities above are modeled here; commitment
  uniformity, joint signature simulation, random-oracle EUF-ID-CMA reductions, RSA inversion
  hardness, and polynomial-time key generation are out of scope.
* Non-units of `ZMod N` (including `0`, where `⟨0, 0⟩` would satisfy the raw verification
  equation in a `CommMonoidWithZero`) are outside this `[CommGroup G]` / `(ZMod N)ˣ` model.
* Shamir (CRYPTO 1984) hashes `(t, m)` with identity `i` represented directly as a group element,
  whereas `H : ID → G → M → ℕ` additionally accepts `id` (recovering `(t, m)` when `H` ignores
  `id`) and `idVal : G` is supplied separately rather than via a bundled map `ID → G`.
* Unlike interactive Guillou–Quisquater identification (cf.
  `Cslib.Crypto.Protocols.SigmaProtocol.guillouQuisquater` in
  `CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater`), which verifies
  `z ^ e = t * y ^ ι c` for public key `y = x ^ e` and directly extracts the witness `x`, Shamir
  IBS places the challenge on the commitment (`s ^ e = idVal * t ^ c` with `t = r ^ e`), so
  two-fork extraction recovers a nonce root `r` via Shamir's trick and `sk = s₁ * (r ^ c₁)⁻¹`.

## References

* Adi Shamir, *Identity-Based Cryptosystems and Signature Schemes*, CRYPTO 1984.
-/

public section

namespace Cslib.Crypto.Protocols.ShamirIBS

section GroupCore

/-- Shamir identity-based signature pairing commitment `t` and response `s`. -/
@[ext] structure Signature (G : Type*) where
  /-- Commitment `r ^ e`. -/
  t : G
  /-- Response `sk * r ^ H id t m`. -/
  s : G

instance {G : Type*} [DecidableEq G] : DecidableEq (Signature G) := fun a b =>
  decidable_of_iff (a.t = b.t ∧ a.s = b.s) Signature.ext_iff.symm

/-- Shamir IBS signing algorithm: `⟨r ^ e, sk * r ^ H id (r ^ e) m⟩`. -/
@[expose] def sign {ID G M : Type*} [CommGroup G] (H : ID → G → M → ℕ) (e : ℕ) (id : ID)
    (sk : G) (m : M) (r : G) : Signature G :=
  ⟨r ^ e, sk * r ^ H id (r ^ e) m⟩

/-- Shamir IBS verification equation: `sig.s ^ e = idVal * sig.t ^ H id sig.t m`. -/
@[expose] def Verify {ID G M : Type*} [CommGroup G] (H : ID → G → M → ℕ) (e : ℕ) (id : ID)
    (idVal : G) (m : M) (sig : Signature G) : Prop :=
  sig.s ^ e = idVal * sig.t ^ H id sig.t m

/-- Computable `Decidable` instance for `Verify`. -/
instance instDecidableVerify {ID G M : Type*} [CommGroup G] [DecidableEq G]
    (H : ID → G → M → ℕ) (e : ℕ) (id : ID) (idVal : G) (m : M) (sig : Signature G) :
    Decidable (Verify H e id idVal m sig) :=
  inferInstanceAs (Decidable (sig.s ^ e = idVal * sig.t ^ H id sig.t m))

/-- Completeness over any commutative group `G`: any secret key `sk` with `sk ^ e = idVal`
produces signatures satisfying `Verify`. -/
theorem verify_sign {ID G M : Type*} [CommGroup G] (H : ID → G → M → ℕ) (e : ℕ) (id : ID)
    {sk idVal : G} (hsk : sk ^ e = idVal) (m : M) (r : G) :
    Verify H e id idVal m (sign H e id sk m r) := by
  rw [Verify, sign, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (H id (r ^ e) m) e, pow_mul, hsk]

/-- Completeness over `(ZMod N)ˣ`: when `e * d ≡ 1 [MOD N.totient]`, signing with `idVal ^ d`
always verifies against `idVal`. -/
theorem verify_sign_zmodUnits {ID M : Type*} {N e d : ℕ} (hed : e * d ≡ 1 [MOD N.totient])
    (H : ID → (ZMod N)ˣ → M → ℕ) (id : ID) (idVal : (ZMod N)ˣ) (m : M) (r : (ZMod N)ˣ) :
    Verify H e id idVal m (sign H e id (idVal ^ d) m r) := by
  refine verify_sign H e id ?_ m r
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Nat.totient_zero, Nat.modEq_zero_iff] at hed
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hed
    rw [pow_one, pow_one]
  · have : NeZero N := ⟨hN⟩
    have htot : idVal ^ N.totient = 1 := by
      simpa only [ZMod.card_units_eq_totient] using pow_card_eq_one (x := idVal)
    rw [← pow_mul, pow_eq_pow_of_modEq (Nat.mul_comm d e ▸ hed) htot, pow_one]

/-- Two-fork algebraic key extractor using Bézout coefficients for `(e, c₁ - c₂)`: extracts a
candidate `e`-th root of `idVal` from two signatures sharing commitment `t` with distinct
exponents `c₁, c₂`. -/
@[expose] def extractKey {G : Type*} [CommGroup G] (e c₁ c₂ : ℕ) (t s₁ s₂ : G) : G :=
  s₁ * ((t ^ Int.gcdA (e : ℤ) ((c₁ : ℤ) - c₂) *
    (s₁ * s₂⁻¹) ^ Int.gcdB (e : ℤ) ((c₁ : ℤ) - c₂)) ^ c₁)⁻¹

/-- **Two-fork key extraction**: given `s₁ ^ e = idVal * t ^ c₁` and `s₂ ^ e = idVal * t ^ c₂`
with `Nat.Coprime e ((c₁ : ℤ) - c₂).natAbs`, `extractKey e c₁ c₂ t s₁ s₂` is an `e`-th root of
`idVal`. -/
theorem extractKey_pow_e {G : Type*} [CommGroup G] {e c₁ c₂ : ℕ} {t s₁ s₂ idVal : G}
    (hcop : Nat.Coprime e ((c₁ : ℤ) - c₂).natAbs)
    (h₁ : s₁ ^ e = idVal * t ^ c₁) (h₂ : s₂ ^ e = idVal * t ^ c₂) :
    extractKey e c₁ c₂ t s₁ s₂ ^ e = idVal := by
  have hbez : (e : ℤ) * Int.gcdA (e : ℤ) ((c₁ : ℤ) - c₂) +
      ((c₁ : ℤ) - c₂) * Int.gcdB (e : ℤ) ((c₁ : ℤ) - c₂) = 1 := by
    have hg := (Int.gcd_eq_gcd_ab (e : ℤ) ((c₁ : ℤ) - c₂)).symm
    rw [Int.gcd_def, Int.natAbs_natCast, hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  have hdiv : (s₁ * s₂⁻¹) ^ (e : ℤ) = t ^ ((c₁ : ℤ) - c₂) := by
    rw [zpow_natCast, mul_pow, inv_pow, h₁, h₂, mul_inv, mul_mul_mul_comm, mul_inv_cancel,
      one_mul, zpow_sub, zpow_natCast, zpow_natCast]
  have hroot : (t ^ Int.gcdA (e : ℤ) ((c₁ : ℤ) - c₂) *
      (s₁ * s₂⁻¹) ^ Int.gcdB (e : ℤ) ((c₁ : ℤ) - c₂)) ^ e = t := by
    rw [← zpow_natCast]
    exact (Commute.all (s₁ * s₂⁻¹) t).zpow_mul_zpow_zpow_eq_right hbez hdiv
  dsimp only [extractKey]
  rw [mul_pow, inv_pow, pow_right_comm _ c₁ e, hroot, h₁, mul_inv_cancel_right]

/-- Uniqueness of valid signatures for fixed `(r, m)` when `e` is coprime to `Nat.card G`. -/
theorem eq_sign_of_verify_of_coprime {ID G M : Type*} [CommGroup G]
    (H : ID → G → M → ℕ) {e : ℕ} (hcop : Nat.Coprime e (Nat.card G)) (id : ID) {sk idVal : G}
    (hsk : sk ^ e = idVal) (m : M) {sig : Signature G} (hver : Verify H e id idVal m sig)
    (r : G) (ht : sig.t = r ^ e) :
    sig = sign H e id sk m r := by
  ext
  · exact ht
  · apply (powCoprime hcop.symm).injective
    change sig.s ^ e = (sign H e id sk m r).s ^ e
    rw [hver, ht]
    exact (verify_sign H e id hsk m r).symm

end GroupCore

end Cslib.Crypto.Protocols.ShamirIBS
