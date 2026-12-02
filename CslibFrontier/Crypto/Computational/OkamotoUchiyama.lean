/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.FieldTheory.Finite.Basic

/-!
# Okamoto–Uchiyama Additively Homomorphic Encryption

This module formalizes the algebraic and distributional core of the Okamoto–Uchiyama
additively homomorphic public-key encryption scheme over `n = p ^ 2 * q` for distinct odd primes
`p` and `q` (Okamoto and Uchiyama, EUROCRYPT 1998), reusing the square-modulus power lemmas and
discrete-logarithm helper `Paillier.logOneAdd` from
`CslibFrontier.Crypto.Computational.Paillier.Algebra`.

## Scope

This module formalizes the exact modular arithmetic, subgroup homomorphism, decryption correctness,
homomorphic addition and scalar multiplication, exact rerandomization distribution invariance, and
the algebraic 1-query chosen-ciphertext factoring recovery (`ccaFactor`), following the standard
textbook presentation of Okamoto and Uchiyama (EUROCRYPT 1998) without a local PDF check (so no
page or numbered theorem locators are claimed). The computational `p`-subgroup assumption (IND-CPA
security) and word-level polynomial-time key generation are left out of scope.

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.modulus`, `Cslib.Crypto.OkamotoUchiyama.reducePSq`,
  `Cslib.Crypto.OkamotoUchiyama.publicH`: the modulus `p ^ 2 * q`, canonical projection
  `ZMod (p ^ 2 * q) →+* ZMod (p ^ 2)`, and public element `h = g ^ (p ^ 2 * q)`.
* `Cslib.Crypto.OkamotoUchiyama.ValidKey`, `Cslib.Crypto.OkamotoUchiyama.enc`,
  `Cslib.Crypto.OkamotoUchiyama.dec`: valid base condition (`¬ p ∣ g.val` and `L(g ^ (p - 1)) ≠ 0`),
  encryption `g ^ m * h ^ r`, and decryption `L(c ^ (p - 1)) * L(g ^ (p - 1))⁻¹`.
* `Cslib.Crypto.OkamotoUchiyama.publicHUnit`, `Cslib.Crypto.OkamotoUchiyama.rerandMod`,
  `Cslib.Crypto.OkamotoUchiyama.encMod`, `Cslib.Crypto.OkamotoUchiyama.rerandSubgroup`,
  `Cslib.Crypto.OkamotoUchiyama.encSubgroup`: unit-level rerandomization and probabilistic
  encryption over `ZMod M` (with `orderOf publicHUnit ∣ M`) and over `Subgroup.zpowers`.
* `Cslib.Crypto.OkamotoUchiyama.ccaFactor`: 1-query chosen-ciphertext factoring recovery
  `Nat.gcd (m - (dec p q g (g ^ m)).val) (modulus p q)`.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.val_mod_eq_one_iff_cast_eq_one`,
  `Cslib.Crypto.OkamotoUchiyama.logOneAdd_mul_of_val_mod_eq_one`,
  `Cslib.Crypto.OkamotoUchiyama.logOneAdd_pow_of_val_mod_eq_one`: the `{u | u.val % p = 1}`
  subgroup of `ZMod (p ^ 2)` and the `Paillier.logOneAdd` group homomorphism `L(a * b) = L(a) +
  L(b)`.
* `Cslib.Crypto.OkamotoUchiyama.reducePSq_publicH_pow_sub_one`,
  `Cslib.Crypto.OkamotoUchiyama.reducePSq_enc_pow_sub_one`: Euler/Fermat cancellation eliminating
  `h ^ r` modulo `p ^ 2`.
* `Cslib.Crypto.OkamotoUchiyama.dec_enc`, `Cslib.Crypto.OkamotoUchiyama.dec_enc_zmod`,
  `Cslib.Crypto.OkamotoUchiyama.dec_mul_enc`, `Cslib.Crypto.OkamotoUchiyama.dec_pow_enc`: exact
  decryption correctness, additive homomorphism, and scalar homomorphism.
* `Cslib.Crypto.OkamotoUchiyama.eval_rerandMod_encMod`,
  `Cslib.Crypto.OkamotoUchiyama.eval_rerandSubgroup_encSubgroup`: exact rerandomization
  distribution invariance.
* `Cslib.Crypto.OkamotoUchiyama.ccaFactor_eq_left`: 1-query CCA decryption of `g ^ m` recovers the
  secret prime `p`.
-/

public section

namespace Cslib.Crypto.OkamotoUchiyama

open Cslib.Probability
open scoped NNReal

/-! ### Subgroup `1 mod p` in `ZMod (p ^ 2)` and `Paillier.logOneAdd` homomorphism -/

/-- For `1 < p`, `u : ZMod (p ^ 2)` has `u.val % p = 1` iff its cast modulo `p` equals `1`. -/
theorem val_mod_eq_one_iff_cast_eq_one {p : ℕ} (hp : 1 < p) (u : ZMod (p ^ 2)) :
    u.val % p = 1 ↔ ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) u = 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp
  have hcast : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) u = (u.val : ZMod p) := by
    rw [ZMod.castHom_apply]
    conv_lhs => rw [← ZMod.natCast_zmod_val u, ZMod.cast_natCast (dvd_pow_self p two_ne_zero)]
  rw [hcast, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff, Nat.ModEq, h1mod]

/-- Membership in `{u : ZMod (p ^ 2) | u.val % p = 1}` is closed under multiplication. -/
theorem mul_val_mod_eq_one {p : ℕ} (hp : 1 < p) {a b : ZMod (p ^ 2)}
    (ha : a.val % p = 1) (hb : b.val % p = 1) :
    (a * b).val % p = 1 := by
  rw [val_mod_eq_one_iff_cast_eq_one hp] at ha hb ⊢
  rw [map_mul, ha, hb, mul_one]

/-- Membership in `{u : ZMod (p ^ 2) | u.val % p = 1}` is closed under powers. -/
theorem pow_val_mod_eq_one {p : ℕ} (hp : 1 < p) {a : ZMod (p ^ 2)}
    (ha : a.val % p = 1) (k : ℕ) :
    (a ^ k).val % p = 1 := by
  rw [val_mod_eq_one_iff_cast_eq_one hp] at ha ⊢
  rw [map_pow, ha, one_pow]

/-- Every element `u : ZMod (p ^ 2)` with `u.val % p = 1` has the form `1 + k * p` where
`k = (u.val - 1) / p < p`. -/
theorem eq_one_add_div_mul_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {u : ZMod (p ^ 2)}
    (hu : u.val % p = 1) :
    u = 1 + (((u.val - 1) / p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have hq := Nat.div_add_mod u.val p
  rw [hu] at hq
  have hsub : u.val - 1 = p * (u.val / p) := by omega
  have hdiv' : (u.val - 1) / p = u.val / p := by
    rw [hsub, Nat.mul_div_right _ (by omega)]
  have hnat : u.val = 1 + (u.val - 1) / p * p := by
    rw [hdiv', Nat.mul_comm]
    omega
  calc
    u = (u.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val u).symm
    _ = ((1 + (u.val - 1) / p * p : ℕ) : ZMod (p ^ 2)) := congrArg Nat.cast hnat
    _ = 1 + (((u.val - 1) / p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by push_cast; ring

/-- Every `u : ZMod (p ^ 2)` with `u.val % p = 1` equals
`(1 + p) ^ (Paillier.logOneAdd p u).val`. -/
theorem eq_one_add_pow_logOneAdd_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {u : ZMod (p ^ 2)}
    (hu : u.val % p = 1) :
    u = (1 + (p : ZMod (p ^ 2))) ^ (Paillier.logOneAdd p u).val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have hlt2 : u.val < p * p := by
    have hlt := ZMod.val_lt u
    exact pow_two p ▸ hlt
  have hdivlt : (u.val - 1) / p < p := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have : NeZero p := ⟨by omega⟩
  have hval : (Paillier.logOneAdd p u).val = (u.val - 1) / p := by
    rw [Paillier.logOneAdd, ZMod.val_natCast_of_lt hdivlt]
  rw [hval, ZMod.one_add_natCast_pow]
  exact eq_one_add_div_mul_of_val_mod_eq_one hp hu

/-- `Paillier.logOneAdd p` recovers `k` modulo `p` from `(1 + p) ^ k` in `ZMod (p ^ 2)`. -/
theorem logOneAdd_one_add_pow {p : ℕ} (hp : 1 < p) (k : ℕ) :
    Paillier.logOneAdd p ((1 + (p : ZMod (p ^ 2))) ^ k) = k := by
  rw [ZMod.one_add_natCast_pow, Paillier.logOneAdd_one_add_natCast_mul hp]

/-- `Paillier.logOneAdd p` is a homomorphism on `{u : ZMod (p ^ 2) | u.val % p = 1}`:
`L(a * b) = L(a) + L(b)`. -/
theorem logOneAdd_mul_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {a b : ZMod (p ^ 2)}
    (ha : a.val % p = 1) (hb : b.val % p = 1) :
    Paillier.logOneAdd p (a * b) = Paillier.logOneAdd p a + Paillier.logOneAdd p b := by
  have ha1 := eq_one_add_pow_logOneAdd_of_val_mod_eq_one hp ha
  have hb1 := eq_one_add_pow_logOneAdd_of_val_mod_eq_one hp hb
  have hab : a * b = (1 + (p : ZMod (p ^ 2))) ^
      ((Paillier.logOneAdd p a).val + (Paillier.logOneAdd p b).val) := by
    calc
      a * b = (1 + (p : ZMod (p ^ 2))) ^ (Paillier.logOneAdd p a).val *
          (1 + (p : ZMod (p ^ 2))) ^ (Paillier.logOneAdd p b).val := by rw [← ha1, ← hb1]
      _ = (1 + (p : ZMod (p ^ 2))) ^
          ((Paillier.logOneAdd p a).val + (Paillier.logOneAdd p b).val) := (pow_add _ _ _).symm
  have : NeZero p := ⟨by omega⟩
  rw [hab, logOneAdd_one_add_pow hp]
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- Powers in `{u : ZMod (p ^ 2) | u.val % p = 1}` multiply `Paillier.logOneAdd p` by the
exponent: `L(a ^ k) = k * L(a)`. -/
theorem logOneAdd_pow_of_val_mod_eq_one {p : ℕ} (hp : 1 < p) {a : ZMod (p ^ 2)}
    (ha : a.val % p = 1) (k : ℕ) :
    Paillier.logOneAdd p (a ^ k) = (k : ZMod p) * Paillier.logOneAdd p a := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← pow_zero (1 + (p : ZMod (p ^ 2))), logOneAdd_one_add_pow hp 0, Nat.cast_zero]
  | succ k ih =>
    rw [pow_succ, logOneAdd_mul_of_val_mod_eq_one hp (pow_val_mod_eq_one hp ha k) ha, ih]
    push_cast
    ring

/-! ### Okamoto–Uchiyama scheme and Euler/Fermat cancellation -/

/-- Okamoto–Uchiyama modulus `n = p ^ 2 * q`. -/
abbrev modulus (p q : ℕ) : ℕ := p ^ 2 * q

/-- Canonical ring homomorphism reducing `ZMod (p ^ 2 * q)` modulo `p ^ 2`. -/
@[expose] def reducePSq (p q : ℕ) : ZMod (modulus p q) →+* ZMod (p ^ 2) :=
  ZMod.castHom (dvd_mul_right (p ^ 2) q) (ZMod (p ^ 2))

/-- Public key element `h = g ^ (p ^ 2 * q)` in `ZMod (p ^ 2 * q)`. -/
@[expose] def publicH (p q : ℕ) (g : ZMod (modulus p q)) : ZMod (modulus p q) :=
  g ^ modulus p q

/-- Okamoto–Uchiyama encryption of `m : ℕ` with randomness `r : ℕ`: `g ^ m * h ^ r` modulo
`p ^ 2 * q`. -/
@[expose] def enc (p q : ℕ) (g h : ZMod (modulus p q)) (m r : ℕ) : ZMod (modulus p q) :=
  g ^ m * h ^ r

/-- Okamoto–Uchiyama decryption of `c : ZMod (p ^ 2 * q)` using secret key `(p, q)` and base `g`:
`L(c ^ (p - 1) mod p ^ 2) * L(g ^ (p - 1) mod p ^ 2)⁻¹` modulo `p`. -/
@[expose] def dec (p q : ℕ) (g c : ZMod (modulus p q)) : ZMod p :=
  Paillier.logOneAdd p (reducePSq p q c ^ (p - 1)) *
    (Paillier.logOneAdd p (reducePSq p q g ^ (p - 1)))⁻¹

/-- Key validity condition for `(p, q, g)`: `p` does not divide `g.val` and
`L(g ^ (p - 1) mod p ^ 2) ≠ 0` (equivalently `g ^ (p - 1) ≢ 1 (mod p ^ 2)`). -/
@[expose] def ValidKey (p q : ℕ) (g : ZMod (modulus p q)) : Prop :=
  ¬ p ∣ g.val ∧ Paillier.logOneAdd p (reducePSq p q g ^ (p - 1)) ≠ 0

/-- Decidability of `ValidKey p q g` for executable key checks. -/
instance instDecidableValidKey (p q : ℕ) (g : ZMod (modulus p q)) :
    Decidable (ValidKey p q g) :=
  inferInstanceAs (Decidable (¬ p ∣ g.val ∧ Paillier.logOneAdd p (reducePSq p q g ^ (p - 1)) ≠ 0))

/-- Reducing `g` modulo `p ^ 2` preserves non-divisibility by `p`. -/
private theorem not_dvd_val_reducePSq {p q : ℕ} (hq0 : 0 < q) (hp0 : 0 < p)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) :
    ¬ p ∣ (reducePSq p q g).val := by
  have : NeZero (modulus p q) := ⟨mul_ne_zero (pow_ne_zero 2 hp0.ne') hq0.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0.ne'⟩
  have hval : (reducePSq p q g).val = g.val % p ^ 2 := by
    rw [reducePSq, ZMod.castHom_apply]
    conv_lhs => rw [← ZMod.natCast_zmod_val g]
    rw [ZMod.cast_natCast (dvd_mul_right (p ^ 2) q), ZMod.val_natCast]
  rw [hval]
  intro hdvd
  exact hg ((Nat.dvd_mod_iff (dvd_pow_self p two_ne_zero)).mp hdvd)

/-- If `p` is prime and `¬ p ∣ g.val`, then `(reducePSq p q g ^ (p - 1)).val % p = 1`. -/
theorem reducePSq_pow_sub_one_val_mod {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) :
    (reducePSq p q g ^ (p - 1)).val % p = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero (modulus p q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq0.ne'⟩
  rw [val_mod_eq_one_iff_cast_eq_one hp.one_lt, map_pow]
  have hcast : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (reducePSq p q g) =
      (g.val : ZMod p) := by
    rw [reducePSq, ZMod.castHom_apply, ZMod.castHom_apply]
    conv_lhs => rw [← ZMod.natCast_zmod_val g]
    rw [ZMod.cast_natCast (dvd_mul_right (p ^ 2) q), ZMod.cast_natCast (dvd_pow_self p two_ne_zero)]
  rw [hcast]
  have hne : (g.val : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hg
  simpa only [ZMod.card] using ZMod.pow_card_sub_one_eq_one hne

/-- **Euler/Fermat cancellation**: for prime `p`, `0 < q`, and `¬ p ∣ g.val`, raising
`h = g ^ (p ^ 2 * q)` to `p - 1` yields `1` modulo `p ^ 2`. -/
theorem reducePSq_publicH_pow_sub_one {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) :
    reducePSq p q (publicH p q g) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hcop : (reducePSq p q g).val.Coprime p :=
    (hp.coprime_iff_not_dvd).mpr (not_dvd_val_reducePSq hq0 hp.pos hg) |>.symm
  have hpow : ((reducePSq p q g).val : ZMod (p ^ 2)) ^ (p * p.totient) = 1 :=
    ZMod.natCast_pow_mul_totient hcop
  rw [ZMod.natCast_zmod_val, Nat.totient_prime hp] at hpow
  rw [publicH, map_pow, ← pow_mul]
  dsimp only [modulus]
  have hexp : p ^ 2 * q * (p - 1) = p * (p - 1) * (p * q) := by ring
  rw [hexp, pow_mul, hpow, one_pow]

/-- Raising an encryption `g ^ m * h ^ r` to `p - 1` modulo `p ^ 2` eliminates `h ^ r` and leaves
`(reducePSq p q g ^ (p - 1)) ^ m`. -/
theorem reducePSq_enc_pow_sub_one {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) (m r : ℕ) :
    reducePSq p q (enc p q g (publicH p q g) m r) ^ (p - 1) =
      (reducePSq p q g ^ (p - 1)) ^ m := by
  rw [enc, map_mul, map_pow, map_pow, mul_pow, pow_right_comm _ r (p - 1),
    reducePSq_publicH_pow_sub_one hq0 hg, one_pow, mul_one, pow_right_comm]

/-- If `reducePSq p q c ^ (p - 1)` lies in the `1 mod p` subgroup, then `dec` reads off its scaled
`logOneAdd` modulo `p`. -/
theorem dec_eq_logOneAdd_mul_inv {p q : ℕ} (g c : ZMod (modulus p q)) :
    dec p q g c = Paillier.logOneAdd p (reducePSq p q c ^ (p - 1)) *
      (Paillier.logOneAdd p (reducePSq p q g ^ (p - 1)))⁻¹ :=
  rfl

/-- **Exact decryption correctness**: for prime `p`, `0 < q`, and a valid key `g`,
`dec p q g (enc p q g (publicH p q g) m r) = (m : ZMod p)`. -/
theorem dec_enc {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m r : ℕ) :
    dec p q g (enc p q g (publicH p q g) m r) = (m : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hsub := reducePSq_pow_sub_one_val_mod hq0 hvalid.left
  rw [dec, reducePSq_enc_pow_sub_one hq0 hvalid.left m r,
    logOneAdd_pow_of_val_mod_eq_one hp.one_lt hsub m, mul_assoc, mul_inv_cancel₀ hvalid.right,
    mul_one]

/-- **Exact decryption correctness on `ZMod p`**: encrypting `m : ZMod p` via `m.val` decrypts
back to `m`. -/
theorem dec_enc_zmod {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m : ZMod p) (r : ℕ) :
    dec p q g (enc p q g (publicH p q g) m.val r) = m := by
  rw [dec_enc hq0 hvalid m.val r, ZMod.natCast_zmod_val]

/-! ### Additive and scalar homomorphisms -/

/-- Multiplying two encryptions multiplies their bases and adds their exponents `(m₁ + m₂,
r₁ + r₂)`. -/
theorem enc_mul_enc (p q : ℕ) (g h : ZMod (modulus p q)) (m₁ m₂ r₁ r₂ : ℕ) :
    enc p q g h m₁ r₁ * enc p q g h m₂ r₂ = enc p q g h (m₁ + m₂) (r₁ + r₂) := by
  simp only [enc, pow_add]
  ring

/-- Raising an encryption to power `k` scales both exponents by `k`. -/
theorem enc_pow (p q : ℕ) (g h : ZMod (modulus p q)) (m r k : ℕ) :
    enc p q g h m r ^ k = enc p q g h (k * m) (k * r) := by
  simp only [enc, mul_pow, ← pow_mul]
  rw [Nat.mul_comm m k, Nat.mul_comm r k]

/-- **Additive homomorphism of decryption**: whenever `c₁` and `c₂` lie in the valid ciphertext
domain (their `(p - 1)`-th powers modulo `p ^ 2` are `1 mod p`), `dec` preserves products as sums
modulo `p`. -/
theorem dec_mul {p q : ℕ} [Fact p.Prime] {g c₁ c₂ : ZMod (modulus p q)}
    (hc₁ : (reducePSq p q c₁ ^ (p - 1)).val % p = 1)
    (hc₂ : (reducePSq p q c₂ ^ (p - 1)).val % p = 1) :
    dec p q g (c₁ * c₂) = dec p q g c₁ + dec p q g c₂ := by
  have hp : p.Prime := Fact.out
  simp only [dec, map_mul, mul_pow]
  rw [logOneAdd_mul_of_val_mod_eq_one hp.one_lt hc₁ hc₂, add_mul]

/-- Every encryption output `enc p q g (publicH p q g) m r` satisfies the `1 mod p` invariant
needed by `dec_mul` and `dec_pow`. -/
theorem reducePSq_enc_pow_sub_one_val_mod {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q)
    {g : ZMod (modulus p q)} (hg : ¬ p ∣ g.val) (m r : ℕ) :
    (reducePSq p q (enc p q g (publicH p q g) m r) ^ (p - 1)).val % p = 1 := by
  have hp : p.Prime := Fact.out
  rw [reducePSq_enc_pow_sub_one hq0 hg m r]
  exact pow_val_mod_eq_one hp.one_lt (reducePSq_pow_sub_one_val_mod hq0 hg) m

/-- Decryption of the product of two encryptions equals the sum of the decrypted plaintexts. -/
theorem dec_mul_enc {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m₁ m₂ r₁ r₂ : ℕ) :
    dec p q g (enc p q g (publicH p q g) m₁ r₁ * enc p q g (publicH p q g) m₂ r₂) =
      (m₁ : ZMod p) + (m₂ : ZMod p) := by
  rw [dec_mul (reducePSq_enc_pow_sub_one_val_mod hq0 hvalid.left m₁ r₁)
    (reducePSq_enc_pow_sub_one_val_mod hq0 hvalid.left m₂ r₂),
    dec_enc hq0 hvalid m₁ r₁, dec_enc hq0 hvalid m₂ r₂]

/-- **Scalar homomorphism of decryption**: for any `c` satisfying the `1 mod p` invariant,
`dec p q g (c ^ k) = (k : ZMod p) * dec p q g c`. -/
theorem dec_pow {p q : ℕ} [Fact p.Prime] {g c : ZMod (modulus p q)}
    (hc : (reducePSq p q c ^ (p - 1)).val % p = 1) (k : ℕ) :
    dec p q g (c ^ k) = (k : ZMod p) * dec p q g c := by
  have hp : p.Prime := Fact.out
  simp only [dec, map_pow, ← pow_mul]
  rw [Nat.mul_comm k (p - 1), pow_mul, logOneAdd_pow_of_val_mod_eq_one hp.one_lt hc k, mul_assoc]

/-- Decryption of `c ^ k` for an encryption `c` of `m` yields `k * m` modulo `p`. -/
theorem dec_pow_enc {p q : ℕ} [Fact p.Prime] (hq0 : 0 < q) {g : ZMod (modulus p q)}
    (hvalid : ValidKey p q g) (m r k : ℕ) :
    dec p q g (enc p q g (publicH p q g) m r ^ k) = (k : ZMod p) * (m : ZMod p) := by
  rw [enc_pow, dec_enc hq0 hvalid (k * m) (k * r), Nat.cast_mul]

/-! ### Exact rerandomization distribution invariance -/

/-- When `g` is coprime to `p` and `q`, `g` lifts to a unit of `ZMod (p ^ 2 * q)`, and `publicH`
is a unit `publicHUnit`. -/
@[expose] def publicHUnit (p q : ℕ) (g : (ZMod (modulus p q))ˣ) : (ZMod (modulus p q))ˣ :=
  g ^ modulus p q

/-- The unit `publicHUnit p q g` has value `publicH p q g.val`. -/
theorem coe_publicHUnit (p q : ℕ) (g : (ZMod (modulus p q))ˣ) :
    (publicHUnit p q g : ZMod (modulus p q)) = publicH p q g.val := by
  simp only [publicHUnit, publicH, Units.val_pow_eq_pow_val]

/-- The order of `publicHUnit p q g` divides `(p - 1) * (q - 1)` for distinct primes `p, q`. -/
theorem orderOf_publicHUnit_dvd {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (g : (ZMod (modulus p q))ˣ) :
    orderOf (publicHUnit p q g) ∣ (p - 1) * (q - 1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero (modulus p q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  apply orderOf_dvd_of_pow_eq_one
  ext
  simp only [Units.val_pow_eq_pow_val, coe_publicHUnit, Units.val_one]
  have hcop : (g : ZMod (modulus p q)).val.Coprime (modulus p q) :=
    ZMod.val_coe_unit_coprime g
  have hcop_p : ¬ p ∣ (g : ZMod (modulus p q)).val := by
    intro hd
    have h1 := Nat.dvd_gcd hd (dvd_trans (dvd_pow_self p two_ne_zero) (dvd_mul_right (p ^ 2) q))
    rw [hcop] at h1
    exact hp.not_dvd_one h1
  have hcop_q : ¬ q ∣ (g : ZMod (modulus p q)).val := by
    intro hd
    have h1 := Nat.dvd_gcd hd (dvd_mul_left q (p ^ 2))
    rw [hcop] at h1
    exact hq.not_dvd_one h1
  have hmodp2 : ZMod.castHom (dvd_mul_right (p ^ 2) q) (ZMod (p ^ 2))
      (publicH p q (g : ZMod (modulus p q)) ^ ((p - 1) * (q - 1))) = 1 := by
    rw [map_pow, pow_mul]
    change (reducePSq p q (publicH p q (g : ZMod (modulus p q))) ^ (p - 1)) ^ (q - 1) = 1
    rw [reducePSq_publicH_pow_sub_one hq.pos hcop_p, one_pow]
  have hmodq : ZMod.castHom (dvd_mul_left q (p ^ 2)) (ZMod q)
      (publicH p q (g : ZMod (modulus p q)) ^ ((p - 1) * (q - 1))) = 1 := by
    rw [map_pow, publicH, map_pow]
    have hgq : (ZMod.castHom (dvd_mul_left q (p ^ 2)) (ZMod q) (g : ZMod (modulus p q))) ≠ 0 := by
      rw [ZMod.castHom_apply]
      conv_lhs => rw [← ZMod.natCast_zmod_val (g : ZMod (modulus p q))]
      rw [ZMod.cast_natCast (dvd_mul_left q (p ^ 2)), Ne, ZMod.natCast_eq_zero_iff]
      exact hcop_q
    have hfermat :
        (ZMod.castHom (dvd_mul_left q (p ^ 2)) (ZMod q) (g : ZMod (modulus p q))) ^ (q - 1) =
          1 := by
      simpa only [ZMod.card] using ZMod.pow_card_sub_one_eq_one hgq
    rw [← pow_mul]
    have hexp : modulus p q * ((p - 1) * (q - 1)) = (q - 1) * (modulus p q * (p - 1)) := by ring
    rw [hexp, pow_mul, hfermat, one_pow]
  set hpow := publicH p q (g : ZMod (modulus p q)) ^ ((p - 1) * (q - 1))
  have hpos : 1 ≤ hpow.val := by
    by_contra hlt
    have hz : hpow.val = 0 := by omega
    have h10 : (1 : ZMod (p ^ 2)) = 0 := by
      calc
        (1 : ZMod (p ^ 2)) = ZMod.castHom (dvd_mul_right (p ^ 2) q) (ZMod (p ^ 2)) hpow :=
          hmodp2.symm
        _ = (hpow.val : ZMod (p ^ 2)) := by
          conv_lhs =>
            rw [← ZMod.natCast_zmod_val hpow, ZMod.castHom_apply,
              ZMod.cast_natCast (dvd_mul_right (p ^ 2) q)]
        _ = 0 := by rw [hz, Nat.cast_zero]
    have : Fact (1 < p ^ 2) := ⟨one_lt_pow₀ hp.one_lt two_ne_zero⟩
    exact one_ne_zero h10
  have hdvd_p2 : p ^ 2 ∣ hpow.val - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero]
    calc
      (hpow.val : ZMod (p ^ 2)) =
          ZMod.castHom (dvd_mul_right (p ^ 2) q) (ZMod (p ^ 2)) hpow := by
        conv_rhs =>
          rw [← ZMod.natCast_zmod_val hpow, ZMod.castHom_apply,
            ZMod.cast_natCast (dvd_mul_right (p ^ 2) q)]
      _ = 1 := hmodp2
  have hdvd_q : q ∣ hpow.val - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero]
    calc
      (hpow.val : ZMod q) =
          ZMod.castHom (dvd_mul_left q (p ^ 2)) (ZMod q) hpow := by
        conv_rhs =>
          rw [← ZMod.natCast_zmod_val hpow, ZMod.castHom_apply,
            ZMod.cast_natCast (dvd_mul_left q (p ^ 2))]
      _ = 1 := hmodq
  have hcop_pq : Nat.Coprime (p ^ 2) q :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  have hdvd_n : modulus p q ∣ hpow.val - 1 :=
    hcop_pq.mul_dvd_of_dvd_of_dvd hdvd_p2 hdvd_q
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val,
    sub_eq_zero] at hdvd_n
  exact hdvd_n

/-- Rerandomize a ciphertext `c : ZMod (p ^ 2 * q)` by multiplying by `h ^ r` for uniform
`r : ZMod M`. -/
@[expose] noncomputable def rerandMod (p q M : ℕ) [NeZero M] (h c : ZMod (modulus p q)) :
    ProbComp (ZMod (modulus p q)) := do
  let r ← ProbComp.uniform (ZMod M)
  return c * h ^ r.val

/-- Probabilistic Okamoto–Uchiyama encryption drawing uniform randomness `r : ZMod M` (e.g.
`M = (p - 1) * (q - 1)` or `M = orderOf (publicHUnit p q g)`). -/
@[expose] noncomputable def encMod (p q M : ℕ) [NeZero M] (g h : ZMod (modulus p q))
    (m : ZMod p) : ProbComp (ZMod (modulus p q)) :=
  rerandMod p q M h (g ^ m.val)

private theorem pow_add_val_eq_mul_of_dvd {G : Type*} [Monoid G] {h : G} {M : ℕ} [NeZero M]
    (hord : orderOf h ∣ M) (r₀ r : ZMod M) :
    h ^ (r₀ + r).val = h ^ r₀.val * h ^ r.val := by
  have hmod : (r₀ + r).val = (r₀.val + r.val) % M := ZMod.val_add r₀ r
  rw [hmod, pow_eq_pow_mod ((r₀.val + r.val) % M) (pow_orderOf_eq_one h),
    Nat.mod_mod_of_dvd _ hord, ← pow_add, pow_eq_pow_mod (r₀.val + r.val) (pow_orderOf_eq_one h)]

/-- Multiplying `encMod` by `h ^ r₀.val` preserves the exact encryption distribution whenever
`orderOf hUnit ∣ M` (for example `M = (p - 1) * (q - 1)`). -/
theorem eval_mul_publicH_encMod {p q M : ℕ} [NeZero M] (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (hord : orderOf hUnit ∣ M) (m : ZMod p) (r₀ : ZMod M) :
    (ProbComp.eval (encMod p q M g (hUnit : ZMod (modulus p q)) m)).map
        (· * (hUnit : ZMod (modulus p q)) ^ r₀.val) =
      ProbComp.eval (encMod p q M g (hUnit : ZMod (modulus p q)) m) := by
  simp only [encMod, rerandMod, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addLeft r₀), PMF.bind_map]
  rw [PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod M))) (funext fun r => ?_)
  simp only [Function.comp_apply, PMF.pure_map, Equiv.coe_addLeft]
  have hpow : (hUnit : ZMod (modulus p q)) ^ (r₀ + r).val =
      (hUnit : ZMod (modulus p q)) ^ r₀.val * (hUnit : ZMod (modulus p q)) ^ r.val := by
    have hu := pow_add_val_eq_mul_of_dvd hord r₀ r
    simpa only [Units.val_pow_eq_pow_val, Units.val_mul] using congrArg Units.val hu
  refine congrArg PMF.pure ?_
  rw [hpow]
  ring

/-- **Exact rerandomization distribution invariance** over `ZMod M`: rerandomizing a fresh
ciphertext from `encMod` leaves the distribution of `encMod p q M g h m` completely invariant. -/
theorem eval_rerandMod_encMod {p q M : ℕ} [NeZero M] (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (hord : orderOf hUnit ∣ M) (m : ZMod p) :
    ProbComp.eval (do
        let c ← encMod p q M g (hUnit : ZMod (modulus p q)) m
        rerandMod p q M (hUnit : ZMod (modulus p q)) c) =
      ProbComp.eval (encMod p q M g (hUnit : ZMod (modulus p q)) m) := by
  simp only [rerandMod, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  have hcongr : ∀ r₀ : ZMod M,
      ((ProbComp.eval (encMod p q M g (hUnit : ZMod (modulus p q)) m)).bind fun c =>
        ProbComp.eval (pure (c * (hUnit : ZMod (modulus p q)) ^ r₀.val))) =
      ProbComp.eval (encMod p q M g (hUnit : ZMod (modulus p q)) m) := fun r₀ => by
    have hmap := eval_mul_publicH_encMod g hUnit hord m r₀
    rw [← PMF.bind_pure_comp] at hmap
    simpa only [ProbComp.eval_pure, Function.comp_def] using hmap
  have hstep : ∀ r₀ ∈ (ProbComp.eval (ProbComp.uniform (ZMod M))).support,
      ((ProbComp.eval (encMod p q M g (hUnit : ZMod (modulus p q)) m)).bind fun c =>
        ProbComp.eval (pure (c * (hUnit : ZMod (modulus p q)) ^ r₀.val))) =
      ProbComp.eval (encMod p q M g (hUnit : ZMod (modulus p q)) m) := fun r₀ _ => hcongr r₀
  exact (Cslib.Probability.PMF.bind_congr_on_support _ _ _ hstep).trans (PMF.bind_const _ _)

/-- Rerandomize `c : ZMod (p ^ 2 * q)` by multiplying by a uniform element of `Subgroup.zpowers
hUnit`. -/
@[expose] noncomputable def rerandSubgroup {p q : ℕ} [NeZero (modulus p q)]
    (hUnit : (ZMod (modulus p q))ˣ) (c : ZMod (modulus p q)) : ProbComp (ZMod (modulus p q)) :=
  open Classical in do
  let u ← ProbComp.uniform (Subgroup.zpowers hUnit)
  return c * (u.val : ZMod (modulus p q))

/-- Probabilistic encryption drawing uniform randomness directly from `Subgroup.zpowers hUnit`. -/
@[expose] noncomputable def encSubgroup {p q : ℕ} [NeZero (modulus p q)]
    (g : ZMod (modulus p q)) (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) :
    ProbComp (ZMod (modulus p q)) :=
  rerandSubgroup hUnit (g ^ m.val)

/-- Multiplying any element of `encSubgroup` by any `u₀ ∈ Subgroup.zpowers hUnit` yields the exact
distribution `encSubgroup`. -/
theorem eval_rerandSubgroup_of_mem {p q : ℕ} [NeZero (modulus p q)] (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) (u₀ : Subgroup.zpowers hUnit) :
    ProbComp.eval (rerandSubgroup hUnit (g ^ m.val * (u₀.val : ZMod (modulus p q)))) =
      ProbComp.eval (encSubgroup g hUnit m) := by
  classical
  simp only [encSubgroup, rerandSubgroup, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulLeft u₀), PMF.bind_map]
  congr 1 with u
  simp only [Function.comp_apply, Equiv.coe_mulLeft, Subgroup.coe_mul, Units.val_mul]
  rw [mul_assoc]

/-- **Exact coset rerandomization invariance** over `Subgroup.zpowers hUnit`. -/
theorem eval_rerandSubgroup_encSubgroup {p q : ℕ} [NeZero (modulus p q)] (g : ZMod (modulus p q))
    (hUnit : (ZMod (modulus p q))ˣ) (m : ZMod p) :
    ProbComp.eval (do
        let c ← encSubgroup g hUnit m
        rerandSubgroup hUnit c) =
      ProbComp.eval (encSubgroup g hUnit m) := by
  classical
  rw [ProbComp.eval_bind]
  have hcongr : ∀ c ∈ (ProbComp.eval (encSubgroup g hUnit m)).support,
      ProbComp.eval (rerandSubgroup hUnit c) = ProbComp.eval (encSubgroup g hUnit m) := by
    intro c hc
    simp only [encSubgroup, rerandSubgroup, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
      PMF.mem_support_pure_iff] at hc
    obtain ⟨u₀, rfl⟩ := hc
    exact eval_rerandSubgroup_of_mem g hUnit m u₀
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hcongr, PMF.bind_const]

/-! ### Algebraic 1-query CCA factoring attack witness -/

/-- One-query CCA factoring recovery: given `m` and the decryption oracle answer
`m' = dec p q g (g ^ m)`, compute `gcd (m - m'.val) n`. -/
@[expose] def ccaFactor (p q : ℕ) (g : ZMod (modulus p q)) (m : ℕ) : ℕ :=
  Nat.gcd (m - (dec p q g (g ^ m)).val) (modulus p q)

/-- **1-query CCA factoring witness**: decrypting the malformed ciphertext `c = g ^ m` whenever
`¬ p ∣ m / p` and `¬ q ∣ m / p` (for instance `m = p` or any `p ≤ m < p ^ 2` with `q ∤ m / p`)
recovers the secret factor `p`. -/
theorem ccaFactor_eq_left {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {g : ZMod (modulus p q)} (hvalid : ValidKey p q g)
    {m : ℕ} (hpdiv : ¬ p ∣ m / p) (hqdiv : ¬ q ∣ m / p) :
    ccaFactor p q g m = p := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hgm : g ^ m = enc p q g (publicH p q g) m 0 := by
    simp only [enc, pow_zero, mul_one]
  rw [ccaFactor, hgm, dec_enc hq.pos hvalid m 0, ZMod.val_natCast]
  have hdiff : m - m % p = p * (m / p) := by
    have hdiv := Nat.div_add_mod m p
    omega
  rw [hdiff, modulus]
  have hmod_mul : p ^ 2 * q = p * (p * q) := by ring
  rw [hmod_mul, Nat.gcd_mul_left]
  have hcop1 : Nat.Coprime (m / p) p := ((hp.coprime_iff_not_dvd).mpr hpdiv).symm
  have hcop2 : Nat.Coprime (m / p) q := ((hq.coprime_iff_not_dvd).mpr hqdiv).symm
  rw [(hcop1.mul_right hcop2).gcd_eq_one, mul_one]

/-- Specialized 1-query CCA factoring witness at `m = p`: `ccaFactor p q g p = p`. -/
theorem ccaFactor_self_eq_left {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {g : ZMod (modulus p q)} (hvalid : ValidKey p q g) :
    ccaFactor p q g p = p := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  exact ccaFactor_eq_left hvalid
    (by rw [Nat.div_self hp.pos]; exact hp.not_dvd_one)
    (by rw [Nat.div_self hp.pos]; exact hq.not_dvd_one)

end Cslib.Crypto.OkamotoUchiyama
