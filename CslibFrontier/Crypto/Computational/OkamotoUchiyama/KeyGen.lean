/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.OkamotoUchiyama
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Foundations.Data.Nat.ChineseRemainder
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.StatisticalDistance.UniformMod

/-!
# Okamoto–Uchiyama Key Generation and Encryption Algorithms

This module defines the word-level key generation, encryption, decryption, and homomorphic
ciphertext multiplication algorithms for the Okamoto–Uchiyama cryptosystem, together with
polynomial-time / uniform strict-PPT certificates, statistical closeness to ideal uniform base
selection, deterministic supported decryption correctness, and additive homomorphism.

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.pkModulus`
* `Cslib.Crypto.OkamotoUchiyama.pkBaseG`
* `Cslib.Crypto.OkamotoUchiyama.pkBaseH`
* `Cslib.Crypto.OkamotoUchiyama.skPrimeP`
* `Cslib.Crypto.OkamotoUchiyama.skBaseG`
* `Cslib.Crypto.OkamotoUchiyama.publicKeyOf`
* `Cslib.Crypto.OkamotoUchiyama.secretKeyOf`
* `Cslib.Crypto.OkamotoUchiyama.isValidBase`
* `Cslib.Crypto.OkamotoUchiyama.validBaseUnits`
* `Cslib.Crypto.OkamotoUchiyama.fallbackValidBase`
* `Cslib.Crypto.OkamotoUchiyama.validBaseSpec`
* `Cslib.Crypto.OkamotoUchiyama.sampleValidBase`
* `Cslib.Crypto.OkamotoUchiyama.publicKeyLaw`
* `Cslib.Crypto.OkamotoUchiyama.keyGen`
* `Cslib.Crypto.OkamotoUchiyama.validMessages`
* `Cslib.Crypto.OkamotoUchiyama.encryptNat`
* `Cslib.Crypto.OkamotoUchiyama.encryptMsg`
* `Cslib.Crypto.OkamotoUchiyama.decryptNat`
* `Cslib.Crypto.OkamotoUchiyama.decrypt`
* `Cslib.Crypto.OkamotoUchiyama.mulCiphertexts`

## Main theorems

* `Cslib.Crypto.OkamotoUchiyama.mem_validBaseUnits_iff_isValidBase`
* `Cslib.Crypto.OkamotoUchiyama.validKey_of_isValidBase`
* `Cslib.Crypto.OkamotoUchiyama.card_validBaseUnits`
* `Cslib.Crypto.OkamotoUchiyama.isValidBase_fallbackValidBase`
* `Cslib.Crypto.OkamotoUchiyama.closeTo_sampleValidBase`
* `Cslib.Crypto.OkamotoUchiyama.isValidBase_of_mem_support_sampleValidBase`
* `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_isValidBase`
* `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_fallbackValidBase`
* `Cslib.Crypto.OkamotoUchiyama.isPPTOn_sampleValidBase`
* `Cslib.Crypto.OkamotoUchiyama.isPPTOn_keyGen`
* `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_validMessages`
* `Cslib.Crypto.OkamotoUchiyama.isPPTOn_encryptMsg`
* `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_decryptNat`
* `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_decrypt`
* `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_mulCiphertexts`
* `Cslib.Crypto.OkamotoUchiyama.exists_of_mem_support_keyGen`
* `Cslib.Crypto.OkamotoUchiyama.exists_of_mem_support_encryptMsg`
* `Cslib.Crypto.OkamotoUchiyama.closeTo_keyGen_publicKeyLaw`
* `Cslib.Crypto.OkamotoUchiyama.decrypt_encryptMsg`
* `Cslib.Crypto.OkamotoUchiyama.closeTo_decrypt_encryptMsg_keyGen`
* `Cslib.Crypto.OkamotoUchiyama.decrypt_mulCiphertexts`
-/

public section

namespace Cslib.Crypto.OkamotoUchiyama

open scoped ENNReal NNReal
open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Key format accessors and constructors -/

/-- Extract the modulus `N = p^2 * q` from a serialized Okamoto–Uchiyama public key. -/
@[expose] def pkModulus (pk : List Bool) : ℕ :=
  ofBits (undelimit pk)

/-- Extract the generator `g` from a serialized Okamoto–Uchiyama public key. -/
@[expose] def pkBaseG (pk : List Bool) : ℕ :=
  ofBits (undelimit (dropDelimited pk))

/-- Extract the public base `h = g^N mod N` from a serialized Okamoto–Uchiyama public key. -/
@[expose] def pkBaseH (pk : List Bool) : ℕ :=
  ofBits (dropDelimited (dropDelimited pk))

/-- Extract the prime `p` from a serialized Okamoto–Uchiyama secret key. -/
@[expose] def skPrimeP (sk : List Bool) : ℕ :=
  ofBits (undelimit sk)

/-- Extract the generator `g` from a serialized Okamoto–Uchiyama secret key. -/
@[expose] def skBaseG (sk : List Bool) : ℕ :=
  ofBits (dropDelimited sk)

/-- Encode `(N, g, h)` as an Okamoto–Uchiyama public key bitstring. -/
@[expose] def publicKeyOf (N g h : ℕ) : List Bool :=
  encProd encNat (encProd encNat encNat) (N, (g, h))

/-- Encode `(p, g)` as an Okamoto–Uchiyama secret key bitstring. -/
@[expose] def secretKeyOf (p g : ℕ) : List Bool :=
  encProd encNat encNat (p, g)

@[simp] theorem pkModulus_publicKeyOf (N g h : ℕ) :
    pkModulus (publicKeyOf N g h) = N := by
  simp [pkModulus, publicKeyOf]

@[simp] theorem pkBaseG_publicKeyOf (N g h : ℕ) :
    pkBaseG (publicKeyOf N g h) = g := by
  simp [pkBaseG, publicKeyOf]

@[simp] theorem pkBaseH_publicKeyOf (N g h : ℕ) :
    pkBaseH (publicKeyOf N g h) = h := by
  simp [pkBaseH, publicKeyOf]

@[simp] theorem skPrimeP_secretKeyOf (p g : ℕ) :
    skPrimeP (secretKeyOf p g) = p := by
  simp [skPrimeP, secretKeyOf]

@[simp] theorem skBaseG_secretKeyOf (p g : ℕ) :
    skBaseG (secretKeyOf p g) = g := by
  simp [skBaseG, secretKeyOf]

/-! ### Valid bases, cardinality, and capped rejection sampling -/

/-- Whenever `p` and `q` are positive, `modulus p q = p ^ 2 * q` is nonzero. -/
instance instNeZeroModulus (p q : ℕ) [NeZero p] [NeZero q] : NeZero (modulus p q) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero 2 (NeZero.ne p)) (NeZero.ne q)⟩

/-- Decidable check that `0 < g < p^2 * q` is coprime to `p^2 * q` and
`powMod (p^2) g (p - 1) ≠ 1`. -/
@[expose] def isValidBase (p q g : ℕ) : Bool :=
  decide (0 < g) && decide (g < modulus p q) && decide (Nat.gcd g (modulus p q) = 1) &&
    !(powMod (p ^ 2) g (p - 1) == 1)

/-- The finite set of units `u ∈ (ZMod (p^2 * q))ˣ` whose projection modulo `p^2` satisfies
`u^(p - 1) ≠ 1`. -/
@[expose] def validBaseUnits (p q : ℕ) [NeZero (modulus p q)] : Finset (ZMod (modulus p q))ˣ :=
  Finset.univ.filter fun u => (reducePSq p q u.val) ^ (p - 1) ≠ 1

lemma isValidBase_iff {p q g : ℕ} :
    isValidBase p q g = true ↔
      0 < g ∧ g < modulus p q ∧ Nat.gcd g (modulus p q) = 1 ∧ powMod (p ^ 2) g (p - 1) ≠ 1 := by
  simp [isValidBase, Bool.and_eq_true, and_assoc]

lemma powMod_psq_eq_one_iff {p : ℕ} (hp : 1 < p) (g : ℕ) :
    powMod (p ^ 2) g (p - 1) = 1 ↔ (g : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have hpsq : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp
  have : Fact (1 < p ^ 2) := ⟨hpsq⟩
  rw [powMod_of_ne_zero (by omega), ← ZMod.val_natCast, Nat.cast_pow,
    ← ZMod.val_one (p ^ 2), (ZMod.val_injective (p ^ 2)).eq_iff]

lemma reducePSq_natCast (p q g : ℕ) :
    reducePSq p q (g : ZMod (modulus p q)) = (g : ZMod (p ^ 2)) := by
  simp

theorem mem_validBaseUnits_iff_isValidBase {p q : ℕ} (hp : 1 < p) (hq : 0 < q)
    [NeZero (modulus p q)] (u : (ZMod (modulus p q))ˣ) :
    u ∈ validBaseUnits p q ↔ isValidBase p q (u.val : ZMod (modulus p q)).val = true := by
  set g := (u.val : ZMod (modulus p q)).val
  have hg_lt : g < modulus p q := ZMod.val_lt _
  have hg_cast : (g : ZMod (modulus p q)) = u.val := ZMod.natCast_zmod_val u.val
  have hcop : Nat.gcd g (modulus p q) = 1 :=
    (ZMod.isUnit_iff_coprime g (modulus p q)).mp (hg_cast.symm ▸ u.isUnit)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := Nat.eq_zero_of_not_pos h0
    rw [hg0, Nat.gcd_zero_left] at hcop
    have hN : 1 < modulus p q := by unfold modulus; nlinarith
    omega
  have hred : reducePSq p q u.val = (g : ZMod (p ^ 2)) := by
    rw [← hg_cast, reducePSq_natCast]
  simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, isValidBase_iff,
    hg_pos, hg_lt, hcop, true_and, hred, ne_eq, powMod_psq_eq_one_iff hp]

lemma exists_unit_of_isValidBase {p q g : ℕ} (h : isValidBase p q g = true) :
    ∃ u : (ZMod (modulus p q))ˣ, (u.val : ZMod (modulus p q)) = g := by
  obtain ⟨_, _, hcop, _⟩ := isValidBase_iff.mp h
  exact (ZMod.isUnit_iff_coprime g (modulus p q)).mpr hcop

lemma prime_coprime_totient {p : ℕ} (hp : p.Prime) : p.Coprime p.totient := by
  rw [Nat.totient_prime hp]
  exact (Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)

lemma paillier_pow_sub_one {p : ℕ} [NeZero p] (hp : p.Prime)
    (a : Multiplicative (ZMod p)) (b : (ZMod p)ˣ) :
    (Paillier.unitsEquiv p (prime_coprime_totient hp) (a, b)) ^ (p - 1) =
      Paillier.oneAddPowHom p (Multiplicative.ofAdd (-Multiplicative.toAdd a)) := by
  have hb : b ^ (p - 1) = 1 := by
    rw [← Nat.totient_prime hp, ZMod.pow_totient]
  have ha : (p - 1 : ℕ) • Multiplicative.toAdd a = -Multiplicative.toAdd a := by
    rw [nsmul_eq_mul, Nat.cast_sub hp.pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
      neg_one_mul]
  change (Paillier.oneAddPowHom p a * Paillier.powSelfHom p b) ^ (p - 1) = _
  rw [mul_pow, ← map_pow, ← map_pow, hb, map_one, mul_one]
  exact congrArg (Paillier.oneAddPowHom p)
    (Multiplicative.toAdd.injective (by simp [toAdd_pow, ha]))

theorem validKey_of_isValidBase {p q g : ℕ} (hp : p.Prime) (_hq : 0 < q)
    (h : isValidBase p q g = true) :
    ValidKey p q (g : ZMod (modulus p q)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨_, hgN, hcop, hpow⟩ := isValidBase_iff.mp h
  have hval : ((g : ZMod (modulus p q))).val = g := ZMod.val_natCast_of_lt hgN
  have hndvd : ¬ p ∣ ((g : ZMod (modulus p q))).val := by
    rw [hval]
    intro hdvd
    have hpN : p ∣ modulus p q := ⟨p * q, by unfold modulus; ring⟩
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd hpN)
  have hcop_psq : Nat.Coprime g (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr (hval ▸ hndvd)).symm.pow_right 2
  obtain ⟨ug, hug⟩ := (ZMod.isUnit_iff_coprime g (p ^ 2)).mpr hcop_psq
  let eqv := Paillier.unitsEquiv p (prime_coprime_totient hp)
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ x, eqv x = ug := ⟨eqv.symm ug, eqv.apply_symm_apply ug⟩
  have hred : reducePSq p q (g : ZMod (modulus p q)) ^ (p - 1) =
      (Paillier.oneAddPowHom p (Multiplicative.ofAdd (-Multiplicative.toAdd a))).val := by
    rw [reducePSq_natCast, ← hug, ← Units.val_pow_eq_pow_val, ← hab, paillier_pow_sub_one hp]
  refine ⟨hndvd, fun hlog => hpow ?_⟩
  rw [hred, Paillier.logOneAdd_oneAddPowHom hp.one_lt, toAdd_ofAdd, neg_eq_zero] at hlog
  have ha1 : a = 1 := Multiplicative.toAdd.injective hlog
  rw [powMod_psq_eq_one_iff hp.one_lt, ← hug, ← Units.val_pow_eq_pow_val, ← hab,
    paillier_pow_sub_one hp, ha1]
  simp

lemma modulus_coprime_parts (d : ModulusDesc) : Nat.Coprime (d.p ^ 2) d.q := by
  have hpq : Nat.Coprime d.p d.q :=
    d.prime_p.coprime_iff_not_dvd.mpr fun h =>
      d.ne_pq ((Nat.prime_dvd_prime_iff_eq d.prime_p d.prime_q).mp h)
  exact hpq.pow_left 2

/-- CRT and Paillier unit-group equivalence for `(ZMod (modulus d.p d.q))ˣ`. -/
noncomputable def validBaseEquiv (d : ModulusDesc) :
    (ZMod (modulus d.p d.q))ˣ ≃* (Multiplicative (ZMod d.p) × (ZMod d.p)ˣ) × (ZMod d.q)ˣ :=
  letI : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  let eCrt := ZMod.unitsChineseRemainder (modulus_coprime_parts d)
  let eP := (Paillier.unitsEquiv d.p (prime_coprime_totient d.prime_p)).symm
  eCrt.trans (eP.prodCongr (MulEquiv.refl (ZMod d.q)ˣ))

private lemma chineseRemainder_fst_eq_reducePSq (d : ModulusDesc)
    (x : ZMod (modulus d.p d.q)) :
    (ZMod.chineseRemainder (modulus_coprime_parts d) x).1 = reducePSq d.p d.q x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, Prod.fst_natCast, map_natCast]

private lemma logOneAdd_one_eq_zero {p : ℕ} (hp : 1 < p) :
    Paillier.logOneAdd p (1 : ZMod (p ^ 2)) = 0 := by
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp⟩
  simp [Paillier.logOneAdd, ZMod.val_one]

/-- Projection of a unit modulo `p ^ 2 * q` onto the order-`p` additive component. -/
noncomputable def validBaseLeft (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    Multiplicative (ZMod d.p) :=
  let (ab, _) := validBaseEquiv d u
  let (a, _) := ab
  a

theorem reducePSq_pow_eq_one_iff (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1 ↔ validBaseLeft d u = 1 := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  let eP := Paillier.unitsEquiv d.p (prime_coprime_totient d.prime_p)
  have h1 : (eP (validBaseEquiv d u).fst).val = reducePSq d.p d.q u.val := by
    have he := eP.apply_symm_apply
      (ZMod.unitsChineseRemainder (modulus_coprime_parts d) u).1
    change (eP (eP.symm (ZMod.unitsChineseRemainder (modulus_coprime_parts d) u).1)).val = _
    rw [he]
    exact (ZMod.coe_unitsChineseRemainder_fst (modulus_coprime_parts d) u).trans
      (chineseRemainder_fst_eq_reducePSq d u.val)
  have hab : (validBaseEquiv d u).fst = (validBaseLeft d u, (validBaseEquiv d u).fst.snd) :=
    Prod.mk.eta.symm
  rw [← h1, hab, ← Units.val_pow_eq_pow_val, paillier_pow_sub_one d.prime_p]
  constructor
  · intro h
    have hlog := congrArg (Paillier.logOneAdd d.p) h
    rw [Paillier.logOneAdd_oneAddPowHom d.prime_p.one_lt,
      logOneAdd_one_eq_zero d.prime_p.one_lt, toAdd_ofAdd, neg_eq_zero] at hlog
    exact Multiplicative.toAdd.injective hlog
  · intro ha
    rw [ha]
    simp

theorem card_validBaseUnits (d : ModulusDesc) :
    (validBaseUnits d.p d.q).card = (d.p - 1) * (d.p - 1) * (d.q - 1) := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  let S : Finset ((Multiplicative (ZMod d.p) × (ZMod d.p)ˣ) × (ZMod d.q)ˣ) :=
    (Finset.univ.erase (1 : Multiplicative (ZMod d.p)) ×ˢ Finset.univ) ×ˢ Finset.univ
  have hcard : (validBaseUnits d.p d.q).card = S.card := by
    refine Finset.card_bij (fun u _ => validBaseEquiv d u) ?_ ?_ ?_
    · intro u hu
      simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        reducePSq_pow_eq_one_iff, validBaseLeft] at hu
      simp only [S, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, ne_eq, hu,
        not_false_eq_true, and_self]
    · intro u₁ _ u₂ _ h
      exact (validBaseEquiv d).injective h
    · intro y hy
      obtain ⟨⟨a, b⟩, c⟩ := y
      simp only [S, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      refine ⟨(validBaseEquiv d).symm ((a, b), c), ?_,
        (validBaseEquiv d).apply_symm_apply ((a, b), c)⟩
      simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        reducePSq_pow_eq_one_iff, validBaseLeft, MulEquiv.apply_symm_apply]
      exact hy
  rw [hcard]
  simp only [S, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_multiplicative, ZMod.card, ZMod.card_units_eq_totient,
    Nat.totient_prime d.prime_p, Nat.totient_prime d.prime_q]

instance instNonemptyValidBaseUnits (d : ModulusDesc) : Nonempty (validBaseUnits d.p d.q) := by
  have hpos : 0 < (validBaseUnits d.p d.q).card := by
    rw [card_validBaseUnits d]
    have hp := d.two_lt_p
    have hq := d.two_lt_q
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  exact (Finset.card_pos.mp hpos).to_subtype

/-- Deterministic valid base `g ≡ 1 + p (mod p^2)` and `g ≡ 1 (mod q)` used as cap fallback. -/
@[expose] def fallbackValidBase (p q : ℕ) : ℕ :=
  crtCombine (p ^ 2) q (1 + p) 1 (BinaryGcd.modInv (p ^ 2) q)

private noncomputable def fallbackUnit (d : ModulusDesc) : (ZMod (modulus d.p d.q))ˣ :=
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  (ZMod.unitsChineseRemainder (modulus_coprime_parts d)).symm (Paillier.oneAddUnit d.p, 1)

private lemma fallbackValidBase_eq_unit_val (d : ModulusDesc) :
    fallbackValidBase d.p d.q = ((fallbackUnit d).val : ZMod (modulus d.p d.q)).val := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  let hcop := modulus_coprime_parts d
  let up := Paillier.oneAddUnit d.p
  have h1p : 1 + d.p < d.p ^ 2 := by
    have := d.two_lt_p
    nlinarith
  have hu : ZMod.unitsChineseRemainder hcop (fallbackUnit d) = (up, 1) :=
    (ZMod.unitsChineseRemainder hcop).apply_symm_apply (up, 1)
  have hp1 : ((fallbackUnit d).val : ZMod (modulus d.p d.q)).val % d.p ^ 2 = 1 + d.p := by
    have hc : (ZMod.chineseRemainder hcop (fallbackUnit d).val).1 = up.val := by
      rw [← ZMod.coe_unitsChineseRemainder_fst hcop (fallbackUnit d), hu]
    rw [← ZMod.natCast_zmod_val (fallbackUnit d).val, map_natCast, Prod.fst_natCast] at hc
    have hmod : ((fallbackUnit d).val : ZMod (modulus d.p d.q)).val % d.p ^ 2 =
        (up.val : ZMod (d.p ^ 2)).val := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hc
    have hup_val : (up.val : ZMod (d.p ^ 2)).val = 1 + d.p := by
      have hcast : (1 + (d.p : ZMod (d.p ^ 2))) = ((1 + d.p : ℕ) : ZMod (d.p ^ 2)) := by
        push_cast; rfl
      rw [Paillier.coe_oneAddUnit, hcast, ZMod.val_natCast_of_lt h1p]
    exact hmod.trans hup_val
  have hq1 : ((fallbackUnit d).val : ZMod (modulus d.p d.q)).val % d.q = 1 := by
    have hc : (ZMod.chineseRemainder hcop (fallbackUnit d).val).2 = 1 := by
      rw [← ZMod.coe_unitsChineseRemainder_snd hcop (fallbackUnit d), hu, Units.val_one]
    rw [← ZMod.natCast_zmod_val (fallbackUnit d).val, map_natCast, Prod.snd_natCast] at hc
    have : Fact (1 < d.q) := ⟨d.prime_q.one_lt⟩
    simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hc
  have hinv : (BinaryGcd.modInv (d.p ^ 2) d.q : ZMod d.q) * (d.p ^ 2 : ℕ) = 1 := by
    have hm := BinaryGcd.mul_modInv_modEq_one d.prime_q.pos hcop
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, mul_comm] at hm
  exact crtCombine_eq (ZMod.val_lt _) hp1.symm hq1.symm _ hinv

theorem isValidBase_fallbackValidBase (d : ModulusDesc) :
    isValidBase d.p d.q (fallbackValidBase d.p d.q) = true := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  let hcop := modulus_coprime_parts d
  let up := Paillier.oneAddUnit d.p
  rw [fallbackValidBase_eq_unit_val d,
    ← mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt d.prime_q.pos (fallbackUnit d)]
  simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  have hu : ZMod.unitsChineseRemainder hcop (fallbackUnit d) = (up, 1) :=
    (ZMod.unitsChineseRemainder hcop).apply_symm_apply (up, 1)
  have hred : reducePSq d.p d.q (fallbackUnit d).val = up.val := by
    have hc := ZMod.coe_unitsChineseRemainder_fst hcop (fallbackUnit d)
    rw [hu] at hc
    exact (chineseRemainder_fst_eq_reducePSq d (fallbackUnit d).val).symm.trans hc.symm
  rw [hred, ← Units.val_pow_eq_pow_val]
  intro hpow
  have hlog := congrArg (Paillier.logOneAdd d.p) hpow
  have hone_val : (1 : ZMod d.p).val = 1 := by
    have : Fact (1 < d.p) := ⟨d.prime_p.one_lt⟩
    exact ZMod.val_one d.p
  have hup_hom : up = Paillier.oneAddPowHom d.p (Multiplicative.ofAdd 1) := by
    rw [Paillier.oneAddPowHom_apply, toAdd_ofAdd, hone_val, pow_one]
  have hpow_oneAdd :
      up ^ (d.p - 1) = Paillier.oneAddPowHom d.p (Multiplicative.ofAdd (-1)) := by
    rw [hup_hom, ← map_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub d.prime_p.pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  rw [hpow_oneAdd, logOneAdd_one_eq_zero d.prime_p.one_lt,
    Paillier.logOneAdd_oneAddPowHom d.prime_p.one_lt, toAdd_ofAdd, neg_eq_zero] at hlog
  exact one_ne_zero hlog

/-- Block rejection specification sampling a valid base `g < p^2 * q`. -/
@[expose] def validBaseSpec (p q : ℕ) : BlockRejectionSpec ℕ where
  width := (encNat (modulus p q)).length
  attempt w :=
    let g := BitString.binaryValue w
    if isValidBase p q g then some g else none

/-- Capped rejection sampler producing a valid Okamoto–Uchiyama generator `g`. -/
noncomputable def sampleValidBase (n p q : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped (validBaseSpec p q) (fallbackValidBase p q) (5 * (n + 1))

lemma width_bounds {N : ℕ} (hN : 0 < N) :
    N < 2 ^ (encNat N).length ∧ 2 ^ (encNat N).length ≤ 2 * N := by
  have hlen : (encNat N).length = N.size := by simp [encNat_apply, Nat.size_eq_bits_len]
  rw [hlen]
  refine ⟨Nat.size_le.mp le_rfl, ?_⟩
  have hpow : 2 ^ (N.size - 1) ≤ N := by
    by_contra hlt
    have hle : N.size ≤ N.size - 1 := Nat.size_le.mpr (not_le.mp hlt)
    have hpos : 0 < N.size := Nat.size_pos.mpr hN
    omega
  have hpos : 1 ≤ N.size := Nat.size_pos.mpr hN
  calc 2 ^ N.size = 2 * 2 ^ (N.size - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
    _ ≤ 2 * N := Nat.mul_le_mul_left 2 hpow

lemma validFin_card_eq (d : ModulusDesc) :
    (Finset.univ.filter fun x : Fin (2 ^ (validBaseSpec d.p d.q).width) =>
      isValidBase d.p d.q x.val = true).card = (validBaseUnits d.p d.q).card := by
  have hN_lt : modulus d.p d.q < 2 ^ (validBaseSpec d.p d.q).width :=
    (width_bounds (by have := d.prime_p.pos; have := d.prime_q.pos; unfold modulus; positivity)).1
  refine (Finset.card_bij
    (fun u _ => ⟨(u.val : ZMod (modulus d.p d.q)).val, lt_trans (ZMod.val_lt _) hN_lt⟩)
    ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt d.prime_q.pos u).mp hu
  · intro u₁ _ u₂ _ h
    exact Units.ext (ZMod.val_injective _ (congrArg Fin.val h))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨u, hu⟩ := exists_unit_of_isValidBase hx
    obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hx
    refine ⟨u, (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt d.prime_q.pos u).mpr ?_, ?_⟩
    · rwa [hu, ZMod.val_natCast_of_lt hg_lt]
    · ext
      simp [hu, ZMod.val_natCast_of_lt hg_lt]

lemma validBaseSpec_singleLaw_some (d : ModulusDesc) (g : ℕ) :
    (validBaseSpec d.p d.q).singleLaw (some g) =
      if isValidBase d.p d.q g = true then
        ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  have hN_lt : modulus d.p d.q < 2 ^ (validBaseSpec d.p d.q).width :=
    (width_bounds (by have := d.prime_p.pos; have := d.prime_q.pos; unfold modulus; positivity)).1
  let f : ℕ → Option ℕ := fun v => if isValidBase d.p d.q v then some v else none
  change ((BitString.uniformList (validBaseSpec d.p d.q).width).map
    (f ∘ BitString.binaryValue)) (some g) = _
  rw [← PMF.map_comp, BitString.uniformList_binaryValue, PMF.map_comp, PMF.map_apply,
    tsum_fintype]
  split_ifs with hg
  · obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hg
    rw [Finset.sum_eq_single ⟨g, lt_trans hg_lt hN_lt⟩]
    · simp [f, hg, PMF.uniformOfFintype_apply]
    · intro j _ hj
      refine ite_eq_right fun heq => hj (Fin.ext ?_)
      simp only [Function.comp_apply, f] at heq
      split_ifs at heq
      exact (Option.some.inj heq).symm
    · simp
  · refine Finset.sum_eq_zero fun j _ => ite_eq_right fun heq => ?_
    simp only [Function.comp_apply, f] at heq
    split_ifs at heq with hmem
    exact hg (Option.some.inj heq ▸ hmem)

lemma validBaseSpec_acceptProb (d : ModulusDesc) :
    (validBaseSpec d.p d.q).acceptProb =
      (((d.p - 1) * (d.p - 1) * (d.q - 1) : ℕ) : ℝ≥0∞) /
        (2 ^ (validBaseSpec d.p d.q).width : ℕ) := by
  rw [BlockRejectionSpec.acceptProb_eq_tsum_some]
  simp_rw [validBaseSpec_singleLaw_some]
  let validFin : Finset (Fin (2 ^ (validBaseSpec d.p d.q).width)) :=
    Finset.univ.filter fun x => isValidBase d.p d.q x.val = true
  have hN_lt : modulus d.p d.q < 2 ^ (validBaseSpec d.p d.q).width :=
    (width_bounds (by have := d.prime_p.pos; have := d.prime_q.pos; unfold modulus; positivity)).1
  have hsupp : ∀ g, (if isValidBase d.p d.q g = true then
      ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ else 0) ≠ 0 →
      g ∈ (validFin.image Fin.val) := by
    intro g hg
    by_cases hv : isValidBase d.p d.q g = true
    · obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hv
      exact Finset.mem_image.mpr ⟨⟨g, lt_trans hg_lt hN_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    · simp [hv] at hg
  rw [tsum_eq_sum (s := validFin.image Fin.val) fun g hg =>
      ite_eq_right fun hv => False.elim (hg (hsupp g (by simp [hv])))]
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
  have hcard : validFin.card = (d.p - 1) * (d.p - 1) * (d.q - 1) :=
    (validFin_card_eq d).trans (card_validBaseUnits d)
  have hite : ∀ x ∈ validFin,
      (if isValidBase d.p d.q x.val = true then
        ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ := fun x hx => by
    have hv : isValidBase d.p d.q x.val = true := (Finset.mem_filter.mp hx).2
    simp only [hv, ↓reduceIte]
  rw [Finset.sum_congr rfl hite, Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]

lemma validBaseSpec_rejectProb_le (d : ModulusDesc) :
    (validBaseSpec d.p d.q).rejectProb ≤ (23 / 27 : ℝ≥0∞) := by
  have hN_pos : 0 < modulus d.p d.q := by
    have := d.prime_p.pos
    have := d.prime_q.pos
    unfold modulus
    positivity
  have hw_le : 2 ^ (validBaseSpec d.p d.q).width ≤ 2 * modulus d.p d.q :=
    (width_bounds hN_pos).2
  have h1 : 2 * d.p ≤ 3 * (d.p - 1) := by have := d.two_lt_p; omega
  have h2 : 2 * d.q ≤ 3 * (d.q - 1) := by have := d.two_lt_q; omega
  have hnum :
      4 * 2 ^ (validBaseSpec d.p d.q).width ≤ 27 * ((d.p - 1) * (d.p - 1) * (d.q - 1)) := by
    calc 4 * 2 ^ (validBaseSpec d.p d.q).width
        ≤ 4 * (2 * modulus d.p d.q) := Nat.mul_le_mul_left 4 hw_le
      _ = (2 * d.p) * (2 * d.p) * (2 * d.q) := by unfold modulus; ring
      _ ≤ (3 * (d.p - 1)) * (3 * (d.p - 1)) * (3 * (d.q - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
      _ = 27 * ((d.p - 1) * (d.p - 1) * (d.q - 1)) := by ring
  have h2w_ne : ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hacc : (4 / 27 : ℝ≥0∞) ≤ (validBaseSpec d.p d.q).acceptProb := by
    rw [validBaseSpec_acceptProb,
      ENNReal.le_div_iff_mul_le (Or.inl h2w_ne) (Or.inl (ENNReal.natCast_ne_top _)),
      ← ENNReal.mul_le_mul_iff_left (by norm_num : (27 : ℝ≥0∞) ≠ 0) (by norm_num),
      mul_assoc, mul_left_comm (4 / 27 : ℝ≥0∞) _ 27,
      ENNReal.div_mul_cancel (by norm_num) (by norm_num), mul_comm _ 27]
    exact_mod_cast (mul_comm _ 4).trans_le hnum
  have hsum := (validBaseSpec d.p d.q).acceptProb_add_rejectProb
  have htop : (validBaseSpec d.p d.q).acceptProb ≠ ⊤ := by
    rw [BlockRejectionSpec.acceptProb]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hone : (1 : ℝ≥0∞) = (23 / 27 : ℝ≥0∞) + 4 / 27 := by
    rw [← ENNReal.add_div]
    norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
  rw [← ENNReal.add_le_add_iff_right htop]
  calc (validBaseSpec d.p d.q).rejectProb + (validBaseSpec d.p d.q).acceptProb
      = 1 := (add_comm _ _).trans hsum
    _ = (23 / 27 : ℝ≥0∞) + 4 / 27 := hone
    _ ≤ (23 / 27 : ℝ≥0∞) + (validBaseSpec d.p d.q).acceptProb := by gcongr

lemma validBaseSpec_singleLaw_eq_mul (d : ModulusDesc) (g : ℕ) :
    (validBaseSpec d.p d.q).singleLaw (some g) =
      (validBaseSpec d.p d.q).acceptProb *
        ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
          fun u => (u.val : ZMod (modulus d.p d.q)).val) g := by
  rw [validBaseSpec_singleLaw_some, validBaseSpec_acceptProb, PMF.map_apply]
  by_cases hg : isValidBase d.p d.q g = true
  · obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hg
    obtain ⟨u, hu⟩ := exists_unit_of_isValidBase hg
    have hu_val : (u.val : ZMod (modulus d.p d.q)).val = g :=
      (congrArg ZMod.val hu).trans (ZMod.val_natCast_of_lt hg_lt)
    have hu_mem : u ∈ validBaseUnits d.p d.q := by
      rwa [mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt d.prime_q.pos, hu_val]
    have huniq : ∀ u' : validBaseUnits d.p d.q,
        g = (u'.val.val : ZMod (modulus d.p d.q)).val ↔ u' = ⟨u, hu_mem⟩ := fun u' => by
      constructor
      · intro h'
        exact Subtype.ext (Units.ext (ZMod.val_injective _ (h'.symm.trans hu_val.symm)))
      · rintro rfl
        exact hu_val.symm
    rw [tsum_eq_single ⟨u, hu_mem⟩ fun u' hu' => by simp [(huniq u').not.mpr hu']]
    simp only [hg, ↓reduceIte, huniq ⟨u, hu_mem⟩, PMF.uniformOfFintype_apply,
      Fintype.card_coe, card_validBaseUnits d]
    have hcard0 : (d.p - 1) * (d.p - 1) * (d.q - 1) ≠ 0 := by
      have hp := d.two_lt_p
      have hq := d.two_lt_q
      exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr hcard0) (ENNReal.natCast_ne_top _), one_mul]
  · have hno : ∀ u' : validBaseUnits d.p d.q,
        g ≠ (u'.val.val : ZMod (modulus d.p d.q)).val := by
      rintro u' rfl
      exact hg ((mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt d.prime_q.pos
        u'.val).mp u'.property)
    simp [hg, hno]

theorem closeTo_sampleValidBase (d : ModulusDesc) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleValidBase n d.p d.q))
      ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
        fun u => (u.val : ZMod (modulus d.p d.q)).val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [sampleValidBase, ProbComp.eval_sampleBlockCapped]
  refine ((validBaseSpec d.p d.q).closeTo_runCapped (validBaseSpec_singleLaw_eq_mul d)
    (fallbackValidBase d.p d.q) (5 * (n + 1))).mono ?_
  have h5_nn : (23 / 27 : ℝ≥0) ^ 5 ≤ (1 / 2 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have h5 : (23 / 27 : ℝ≥0∞) ^ 5 ≤ (1 / 2 : ℝ≥0∞) := by
    have hcoe : (((23 / 27 : ℝ≥0) ^ 5 : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr h5_nn
    have h23 : (((23 / 27 : ℝ≥0) ^ 5 : ℝ≥0) : ℝ≥0∞) = (23 / 27 : ℝ≥0∞) ^ 5 := by
      rw [ENNReal.coe_pow, ENNReal.coe_div (by norm_num)]
      rfl
    have h12 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num)]
      rfl
    exact h23 ▸ h12 ▸ hcoe
  have hhalf : (1 / 2 : ℝ≥0∞) ^ (n + 1) = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    have hr : ((1 / 2 : ℝ≥0) ^ (n + 1) : ℝ≥0) = 1 / 2 ^ (n + 1) := by
      rw [one_div, one_div, inv_pow]
    have hcoe := congrArg ENNReal.ofNNReal hr
    have hlhs : (1 / 2 : ℝ≥0∞) ^ (n + 1) = (((1 / 2 : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_pow, ENNReal.coe_div (by norm_num)]
      rfl
    exact hlhs.trans hcoe
  calc (validBaseSpec d.p d.q).rejectProb ^ (5 * (n + 1))
      ≤ (23 / 27 : ℝ≥0∞) ^ (5 * (n + 1)) :=
        pow_le_pow_left' (validBaseSpec_rejectProb_le d) _
    _ = ((23 / 27 : ℝ≥0∞) ^ 5) ^ (n + 1) := pow_mul _ 5 (n + 1)
    _ ≤ (1 / 2 : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left' h5 _
    _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := hhalf

theorem isValidBase_of_mem_support_sampleValidBase (d : ModulusDesc) (n : ℕ) {g : ℕ}
    (hg : g ∈ (ProbComp.eval (sampleValidBase n d.p d.q)).support) :
    isValidBase d.p d.q g = true := by
  rw [sampleValidBase, ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    PMF.mem_support_map_iff] at hg
  obtain ⟨o, ho, hget⟩ := hg
  cases o with
  | none =>
    rw [Option.getD_none] at hget
    rw [← hget]
    exact isValidBase_fallbackValidBase d
  | some a =>
    rw [Option.getD_some] at hget
    subst hget
    rw [PMF.mem_support_iff, BlockRejectionSpec.runTrials_some] at ho
    have hsingle : (validBaseSpec d.p d.q).singleLaw (some a) ≠ 0 :=
      left_ne_zero_of_mul ho
    rw [← PMF.mem_support_iff, BlockRejectionSpec.singleLaw, PMF.mem_support_map_iff] at hsingle
    obtain ⟨w, _, hw⟩ := hsingle
    simp only [validBaseSpec] at hw
    by_cases hv : isValidBase d.p d.q (BitString.binaryValue w) = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hw
      rwa [← hw]
    · simp [hv] at hw

/-! ### Word-level Okamoto–Uchiyama scheme -/

/-- Ideal public key distribution induced by a modulus setup distribution `setup`. -/
noncomputable def publicKeyLaw (setup : ℕ → PMF ModulusDesc) (n : ℕ) : PMF (List Bool) := do
  let d ← setup n
  let u ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let N := modulus d.p d.q
  let g := (u.val : ZMod N).val
  let h := powMod N g N
  return publicKeyOf N g h

/-- Definitional unfolding of `publicKeyLaw`. -/
theorem publicKeyLaw_eq (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    publicKeyLaw setup n = do
      let d ← setup n
      let u ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
      let N := modulus d.p d.q
      let g := (u.val : ZMod N).val
      let h := powMod N g N
      return publicKeyOf N g h := by
  unfold publicKeyLaw
  rfl

/-- Probabilistic key generation algorithm for the Okamoto–Uchiyama scheme. -/
noncomputable def keyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  let g ← sampleValidBase n d.p d.q
  let N := modulus d.p d.q
  let h := powMod N g N
  return (publicKeyOf N g h, secretKeyOf d.p g)

/-- Predicate checking that two messages lie in `[0, N)`. -/
@[expose] def validMessages (_n : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < pkModulus pk) && decide (m₁ < pkModulus pk)

/-- Arithmetic Okamoto–Uchiyama encryption `g^m * h^r mod N`. -/
@[expose] def encryptNat (N g h m r : ℕ) : ℕ :=
  powMod N g m * powMod N h r % N

/-- Probabilistic encryption algorithm for the Okamoto–Uchiyama scheme. -/
noncomputable def encryptMsg (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) := do
  let N := pkModulus pk
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (encryptNat N (pkBaseG pk) (pkBaseH pk) m r)

@[simp] theorem eval_encryptMsg (n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp.eval (encryptMsg n pk m) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (pkModulus pk)).length)
        (pkModulus pk))).map fun r =>
        encNat (encryptNat (pkModulus pk) (pkBaseG pk) (pkBaseH pk) m r) := by
  simp only [encryptMsg, ProbComp.eval_bind, ProbComp.eval_pure]
  exact PMF.bind_pure_comp _ _

/-- Arithmetic Okamoto–Uchiyama decryption `L(c^(p-1) mod p^2) * L(g^(p-1) mod p^2)^(-1) mod p`. -/
@[expose] def decryptNat (p g c : ℕ) : ℕ :=
  (powMod (p ^ 2) c (p - 1) - 1) / p *
    powMod p ((powMod (p ^ 2) g (p - 1) - 1) / p) (p - 2) % p

/-- Word-level Okamoto–Uchiyama decryption. -/
@[expose] def decrypt (sk ct : List Bool) : List Bool :=
  encNat (decryptNat (skPrimeP sk) (skBaseG sk) (ofBits ct))

/-- Word-level homomorphic ciphertext multiplication modulo `pkModulus pk`. -/
@[expose] def mulCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  encNat (ofBits ct₁ * ofBits ct₂ % pkModulus pk)

/-! ### Polynomial-time computability and PPT theorems -/

theorem computableInPolyTime_isValidBase :
    ComputableInPolyTime (fun ⟨p, q, g⟩ => isValidBase p q g)
      (encProd encNat (encProd encNat encNat)) encBool := by
  let h := ComputableInPolyTime.id' (encIn := encProd encNat (encProd encNat encNat))
  have hp := h.fst'
  have hq := h.snd'.fst'
  have hg := h.snd'.snd'
  have hpsq : ComputableInPolyTime (fun ⟨p, _, _⟩ => p ^ 2)
      (encProd encNat (encProd encNat encNat)) encNat := by
    simpa only [sq] using ComputableInPolyTime.binary_mul' hp hp
  have hmod : ComputableInPolyTime (fun ⟨p, q, _⟩ => modulus p q)
      (encProd encNat (encProd encNat encNat)) encNat :=
    ComputableInPolyTime.binary_mul' hpsq hq
  have hp1 := ComputableInPolyTime.binary_sub' hp (.const 1)
  have hpow := computableInPolyTime_powMod hpsq hg hp1
  have hc1 := ComputableInPolyTime.binary_lt' (.const 0) hg
  have hc2 := ComputableInPolyTime.binary_lt' hg hmod
  have hc3 := (ComputableInPolyTime.binary_gcd' hg hmod).beq (.const 1)
  have hc4 := ComputableInPolyTime.bool_not.comp (hpow.beq (.const 1))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4

theorem computableInPolyTime_fallbackValidBase :
    ComputableInPolyTime (fun ⟨p, q⟩ => fallbackValidBase p q)
      (encProd encNat encNat) encNat := by
  let h := ComputableInPolyTime.id' (encIn := encProd encNat encNat)
  have hp := h.fst'
  have hq := h.snd'
  have hpsq : ComputableInPolyTime (fun ⟨p, _⟩ => p ^ 2) (encProd encNat encNat) encNat := by
    simpa only [sq] using ComputableInPolyTime.binary_mul' hp hp
  have h1p := ComputableInPolyTime.binary_add' (.const 1) hp
  have hinv := ComputableInPolyTime.binary_modInv' hpsq hq
  exact ComputableInPolyTime.crtCombine' hpsq hq h1p (.const 1) hinv

theorem isPPTOn_sampleValidBase {α : Type} {input : α ↪ List Bool} {n p q : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat) :
    IsPPTOn input encNat (fun x => sampleValidBase (n x) (p x) (q x)) := by
  have hsq : (fun x => p x ^ 2) = fun x => p x * p x := funext fun x => sq (p x)
  have hpsq : ComputableInPolyTime (fun x => p x ^ 2) input encNat :=
    hsq ▸ ComputableInPolyTime.binary_mul' hp hp
  have hmod : ComputableInPolyTime (fun x => modulus (p x) (q x)) input encNat :=
    ComputableInPolyTime.binary_mul' hpsq hq
  have htrials : ComputableInPolyTime (fun x => 5 * (n x + 1)) input encUnary := by fun_prop
  have hwidth : ComputableInPolyTime (fun x => (validBaseSpec (p x) (q x)).width) input encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp hmod
  have hatt : ComputableInPolyTime (fun pair : α × List Bool =>
      (validBaseSpec (p pair.1) (q pair.1)).attempt pair.2)
      (encProd input encBits) (encOption encNat) := by
    let hp' := hp.comp (ComputableInPolyTime.fst input encBits)
    let hq' := hq.comp (ComputableInPolyTime.fst input encBits)
    let hg' := ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.snd input encBits)
    have hcond := computableInPolyTime_isValidBase.comp (hp'.prod (hq'.prod hg'))
    have hyes := (ComputableInPolyTime.optionSome encNat).comp hg'
    exact ComputableInPolyTime.ite hcond hyes (.const none)
  have hfb : ComputableInPolyTime (fun x => fallbackValidBase (p x) (q x)) input encNat :=
    computableInPolyTime_fallbackValidBase.comp (hp.prod hq)
  exact isPPTOn_sampleBlockCapped htrials hwidth hatt hfb

private lemma computableInPolyTime_keyPost :
    ComputableInPolyTime
      (fun ⟨⟨_, d⟩, g⟩ =>
        let N := modulus d.p d.q
        (publicKeyOf N g (powMod N g N), secretKeyOf d.p g))
      (encProd (encProd encUnary encModulusDesc) encNat) (encProd encBits encBits) := by
  have hf := ComputableInPolyTime.fst (encProd encUnary encModulusDesc) encNat
  have hd := (ComputableInPolyTime.of_eq (f := ModulusDesc.toPair)
    (encIn := encModulusDesc) (encOut := encProd encNat encNat) fun _ => rfl).comp
    ((ComputableInPolyTime.snd encUnary encModulusDesc).comp hf)
  have hp := hd.fst'
  have hq := hd.snd'
  have hg := ComputableInPolyTime.snd (encProd encUnary encModulusDesc) encNat
  have hsq :
      (fun x : (ℕ × ModulusDesc) × ℕ => (Prod.fst x).snd.p ^ 2) =
        fun x => (ModulusDesc.toPair (Prod.fst x).snd).fst *
          (ModulusDesc.toPair (Prod.fst x).snd).fst :=
    funext fun _ => sq _
  have hpsq : ComputableInPolyTime (fun x : (ℕ × ModulusDesc) × ℕ =>
      (Prod.fst x).snd.p ^ 2) (encProd (encProd encUnary encModulusDesc) encNat) encNat :=
    hsq ▸ ComputableInPolyTime.binary_mul' hp hp
  have hmod := ComputableInPolyTime.binary_mul' hpsq hq
  have hh := computableInPolyTime_powMod hmod hg hmod
  exact ((hmod.prod (hg.prod hh)).encoding_comp).prod ((hp.prod hg).encoding_comp)

theorem isPPTOn_keyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  have hn := ComputableInPolyTime.fst encUnary encModulusDesc
  have hd := (ComputableInPolyTime.of_eq (f := ModulusDesc.toPair)
    (encIn := encModulusDesc) (encOut := encProd encNat encNat) fun _ => rfl).comp
    (ComputableInPolyTime.snd encUnary encModulusDesc)
  have hg_prog : IsPPTOn (encProd encUnary encModulusDesc) encNat (fun x : ℕ × ModulusDesc =>
      sampleValidBase x.1 x.2.p x.2.q) :=
    isPPTOn_sampleValidBase hn hd.fst' hd.snd'
  unfold keyGen
  exact IsPPTOn.bind_with hgen (IsPPTOn.bind_with hg_prog computableInPolyTime_keyPost.isPPTOn)

lemma computableInPolyTime_pkModulus :
    ComputableInPolyTime pkModulus encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp ComputableInPolyTime.undelimit

lemma computableInPolyTime_pkBaseG :
    ComputableInPolyTime pkBaseG encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.undelimit.comp ComputableInPolyTime.dropDelimited)

lemma computableInPolyTime_pkBaseH :
    ComputableInPolyTime pkBaseH encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited)

lemma computableInPolyTime_skPrimeP :
    ComputableInPolyTime skPrimeP encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp ComputableInPolyTime.undelimit

lemma computableInPolyTime_skBaseG :
    ComputableInPolyTime skBaseG encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp ComputableInPolyTime.dropDelimited

theorem computableInPolyTime_validMessages :
    ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => validMessages n pk m₀ m₁)
      (encProd encUnary (encProd encBits (encProd encNat encNat))) encBool := by
  let encIn := encProd encUnary (encProd encBits (encProd encNat encNat))
  let h := ComputableInPolyTime.id' (encIn := encIn)
  have hN := computableInPolyTime_pkModulus.comp h.snd'.fst'
  have hm0 := h.snd'.snd'.fst'
  have hm1 := h.snd'.snd'.snd'
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_lt' hm0 hN) (ComputableInPolyTime.binary_lt' hm1 hN)

theorem isPPTOn_encryptMsg :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encryptMsg n pk m) := by
  let encIn := encProd encUnary (encProd encBits encNat)
  have hn := ComputableInPolyTime.fst encUnary (encProd encBits encNat)
  have hpk := (ComputableInPolyTime.fst encBits encNat).comp
    (ComputableInPolyTime.snd encUnary (encProd encBits encNat))
  have hm := (ComputableInPolyTime.snd encBits encNat).comp
    (ComputableInPolyTime.snd encUnary (encProd encBits encNat))
  have hN := computableInPolyTime_pkModulus.comp hpk
  have hlen := (ComputableInPolyTime.encoding_length encNat).comp hN
  have hbits := ComputableInPolyTime.unary_add.comp (hn.prod hlen)
  have hsamp : IsPPTOn encIn encNat (fun x : ℕ × List Bool × ℕ =>
      ProbComp.sampleModNat (x.1 + (encNat (pkModulus (Prod.fst (Prod.snd x)))).length)
        (pkModulus (Prod.fst (Prod.snd x)))) :=
    isPPTOn_sampleModNat hbits hN
  have hf := ComputableInPolyTime.fst encIn encNat
  have hr := ComputableInPolyTime.snd encIn encNat
  have hgm := computableInPolyTime_powMod (hN.comp hf)
    (computableInPolyTime_pkBaseG.comp (hpk.comp hf)) (hm.comp hf)
  have hhr := computableInPolyTime_powMod (hN.comp hf)
    (computableInPolyTime_pkBaseH.comp (hpk.comp hf)) hr
  have henc := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hgm hhr) (hN.comp hf)
  have henc' : ComputableInPolyTime
      (fun pair : (ℕ × List Bool × ℕ) × ℕ =>
        encNat (encryptNat (pkModulus (Prod.fst (Prod.snd pair.1)))
          (pkBaseG (Prod.fst (Prod.snd pair.1))) (pkBaseH (Prod.fst (Prod.snd pair.1)))
          (Prod.snd (Prod.snd pair.1)) pair.2))
      (encProd encIn encNat) encBits := by
    simpa only [Function.comp_def, encryptNat] using henc.encoding_comp
  refine (hsamp.map_with (f := fun x r =>
    encNat (encryptNat (pkModulus (Prod.fst (Prod.snd x)))
      (pkBaseG (Prod.fst (Prod.snd x))) (pkBaseH (Prod.fst (Prod.snd x)))
      (Prod.snd (Prod.snd x)) r)) henc').congr ?_
  rintro ⟨n, pk, m⟩
  rw [eval_encryptMsg, ProbComp.eval_map]

theorem computableInPolyTime_decryptNat :
    ComputableInPolyTime (fun ⟨p, g, c⟩ => decryptNat p g c)
      (encProd encNat (encProd encNat encNat)) encNat := by
  let encIn := encProd encNat (encProd encNat encNat)
  let h := ComputableInPolyTime.id' (encIn := encIn)
  have hp := h.fst'
  have hg := h.snd'.fst'
  have hc := h.snd'.snd'
  have hpsq : ComputableInPolyTime (fun ⟨p, _, _⟩ => p ^ 2) encIn encNat := by
    simpa only [sq] using ComputableInPolyTime.binary_mul' hp hp
  have hp1 := ComputableInPolyTime.binary_sub' hp (.const 1)
  have hp2 := ComputableInPolyTime.binary_sub' hp (.const 2)
  have hcpow := computableInPolyTime_powMod hpsq hc hp1
  have hgpow := computableInPolyTime_powMod hpsq hg hp1
  have hlc := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' hcpow (.const 1)) hp
  have hlg := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' hgpow (.const 1)) hp
  have hinv := computableInPolyTime_powMod hp hlg hp2
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hlc hinv) hp

theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun ⟨sk, ct⟩ => decrypt sk ct) (encProd encBits encBits) encBits := by
  let h := ComputableInPolyTime.id' (encIn := encProd encBits encBits)
  have hp := computableInPolyTime_skPrimeP.comp h.fst'
  have hg := computableInPolyTime_skBaseG.comp h.fst'
  have hc := ComputableInPolyTime.bitsToNat.comp h.snd'
  exact (computableInPolyTime_decryptNat.comp (hp.prod (hg.prod hc))).encoding_comp

theorem computableInPolyTime_mulCiphertexts :
    ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => mulCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  let h := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  have hN := computableInPolyTime_pkModulus.comp h.fst'
  have hc1 := ComputableInPolyTime.bitsToNat.comp h.snd'.fst'
  have hc2 := ComputableInPolyTime.bitsToNat.comp h.snd'.snd'
  have hmul := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc1 hc2) hN
  exact hmul.encoding_comp

/-! ### Support characterization, closeness, correctness, and homomorphism -/

theorem exists_of_mem_support_keyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    {keys : List Bool × List Bool}
    (h : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ g : ℕ,
      isValidBase d.p d.q g = true ∧
      keys = (publicKeyOf (modulus d.p d.q) g
        (powMod (modulus d.p d.q) g (modulus d.p d.q)), secretKeyOf d.p g) := by
  rw [keyGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨d, hd, hg_bind⟩ := h
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hg_bind
  obtain ⟨g, hg, hkeys⟩ := hg_bind
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
  exact ⟨d, hd, g, isValidBase_of_mem_support_sampleValidBase d n hg, hkeys⟩

theorem exists_of_mem_support_encryptMsg (n : ℕ) (pk : List Bool) (m : ℕ)
    {ct : List Bool}
    (h : ct ∈ (ProbComp.eval (encryptMsg n pk m)).support) :
    ∃ r : ℕ,
      r ∈ (ProbComp.eval (ProbComp.sampleModNat
        (n + (encNat (pkModulus pk)).length) (pkModulus pk))).support ∧
      ct = encNat (encryptNat (pkModulus pk) (pkBaseG pk) (pkBaseH pk) m r) := by
  rw [encryptMsg, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨r, hr, hct⟩ := h
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  exact ⟨r, hr, hct⟩

theorem closeTo_keyGen_publicKeyLaw (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    CloseTo ((ProbComp.eval (keyGen gen n)).map Prod.fst)
      (publicKeyLaw (fun k => ProbComp.eval (gen k)) n)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hlhs : (ProbComp.eval (keyGen gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (sampleValidBase n d.p d.q)).map fun g =>
          let N := modulus d.p d.q
          publicKeyOf N g (powMod N g N) := by
    simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    refine congrArg (PMF.bind (ProbComp.eval (gen n))) (funext fun d => ?_)
    exact PMF.bind_pure_comp _ _
  have hrhs : publicKeyLaw (fun k => ProbComp.eval (gen k)) n =
      (ProbComp.eval (gen n)).bind fun d =>
        ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
          fun u => (u.val : ZMod (modulus d.p d.q)).val).map fun g =>
          let N := modulus d.p d.q
          publicKeyOf N g (powMod N g N) := by
    simp only [publicKeyLaw, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (ProbComp.eval (gen n))) (funext fun d => ?_)
    exact (PMF.bind_pure_comp _ _).symm
  rw [hlhs, hrhs]
  exact CloseTo.bind_right (ProbComp.eval (gen n)) fun d _ => (closeTo_sampleValidBase d n).map _

lemma decryptNat_eq_val_dec {p q : ℕ} (hp : p.Prime) (_hq : 0 < q) (g c : ℕ)
    (hvalid : ValidKey p q (g : ZMod (modulus p q))) :
    decryptNat p g c = (dec p q (g : ZMod (modulus p q)) (c : ZMod (modulus p q))).val := by
  have : Fact p.Prime := ⟨hp⟩
  have hpsq_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have hlog_pow (x : ℕ) :
      Paillier.logOneAdd p (reducePSq p q (x : ZMod (modulus p q)) ^ (p - 1)) =
        (((powMod (p ^ 2) x (p - 1) - 1) / p : ℕ) : ZMod p) := by
    rw [reducePSq_natCast, Paillier.logOneAdd, powMod_of_ne_zero hpsq_ne,
      ← ZMod.val_natCast, Nat.cast_pow]
  set lg := Paillier.logOneAdd p (reducePSq p q (g : ZMod (modulus p q)) ^ (p - 1))
  have hinv : lg⁻¹ = lg ^ (p - 2) := by
    have hflt : lg ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hvalid.2
    have hp2 : p - 1 = 1 + (p - 2) := by have := hp.two_le; omega
    rw [hp2, pow_add, pow_one] at hflt
    exact inv_eq_of_mul_eq_one_right hflt
  have hcast : ((decryptNat p g c : ℕ) : ZMod p) =
      dec p q (g : ZMod (modulus p q)) (c : ZMod (modulus p q)) := by
    rw [dec, hinv, decryptNat, ZMod.natCast_mod, Nat.cast_mul,
      powMod_of_ne_zero hp.ne_zero, ZMod.natCast_mod, Nat.cast_pow,
      ← hlog_pow c, ← hlog_pow g]
  calc decryptNat p g c
      = ((decryptNat p g c : ℕ) : ZMod p).val := (ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)).symm
    _ = (dec p q (g : ZMod (modulus p q)) (c : ZMod (modulus p q))).val := congrArg ZMod.val hcast

lemma decryptNat_encryptNat_eq {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (g m r : ℕ)
    (hvalid : ValidKey p q (g : ZMod (modulus p q))) (hm : m < p) :
    decryptNat p g (encryptNat (modulus p q) g (powMod (modulus p q) g (modulus p q)) m r) = m := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne'⟩
  have henc_cast :
      ((encryptNat (modulus p q) g (powMod (modulus p q) g (modulus p q)) m r : ℕ) :
        ZMod (modulus p q)) =
      enc p q (g : ZMod (modulus p q)) (publicH p q (g : ZMod (modulus p q))) m r := by
    simp [encryptNat, powMod_of_ne_zero (NeZero.ne _), enc, publicH]
  rw [decryptNat_eq_val_dec hp hq _ _ hvalid, henc_cast, dec_enc hq hvalid m r,
    ZMod.val_natCast_of_lt hm]

theorem decrypt_encryptMsg (gen : ℕ → ProbComp ModulusDesc) (n m : ℕ)
    {keys : List Bool × List Bool} {ct : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (hct : ct ∈ (ProbComp.eval (encryptMsg n keys.1 m)).support)
    (hm : m < skPrimeP keys.2) :
    decrypt keys.2 ct = encNat m := by
  obtain ⟨d, _, g, hg, rfl⟩ := exists_of_mem_support_keyGen gen n hkeys
  obtain ⟨r, _, rfl⟩ := exists_of_mem_support_encryptMsg n _ m hct
  simp only [skPrimeP_secretKeyOf] at hm
  have hvalid : ValidKey d.p d.q (g : ZMod (modulus d.p d.q)) :=
    validKey_of_isValidBase d.prime_p d.prime_q.pos hg
  simp only [decrypt, skPrimeP_secretKeyOf, skBaseG_secretKeyOf, ofBits_encNat,
    pkModulus_publicKeyOf, pkBaseG_publicKeyOf, pkBaseH_publicKeyOf]
  rw [decryptNat_encryptNat_eq d.prime_p d.prime_q.pos g m r hvalid hm]

theorem closeTo_decrypt_encryptMsg_keyGen (gen : ℕ → ProbComp ModulusDesc) (n m : ℕ)
    (hm : ∀ d ∈ (ProbComp.eval (gen n)).support, m < d.p) :
    CloseTo
      (ProbComp.eval (do
        let keys ← keyGen gen n
        let ct ← encryptMsg n keys.1 m
        return decrypt keys.2 ct))
      (PMF.pure (encNat m))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have heq : ProbComp.eval (do
      let keys ← keyGen gen n
      let ct ← encryptMsg n keys.1 m
      return decrypt keys.2 ct) = PMF.pure (encNat m) := by
    have hsupp : ∀ x ∈ (ProbComp.eval (do
        let keys ← keyGen gen n
        let ct ← encryptMsg n keys.1 m
        return decrypt keys.2 ct)).support, x = encNat m := by
      intro x hx
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
      obtain ⟨keys, hkeys, hx⟩ := hx
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
      obtain ⟨ct, hct, hx⟩ := hx
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
      obtain ⟨d, hd, _, _, hkeys_eq⟩ := exists_of_mem_support_keyGen gen n hkeys
      have hm_sk : m < skPrimeP keys.2 := hkeys_eq ▸ by simpa using hm d hd
      rw [hx]
      exact decrypt_encryptMsg gen n m hkeys hct hm_sk
    ext z
    by_cases hz : z = encNat m
    · subst hz
      have htsum := (ProbComp.eval (do
        let keys ← keyGen gen n
        let ct ← encryptMsg n keys.1 m
        return decrypt keys.2 ct)).tsum_coe
      rw [tsum_eq_single (encNat m)] at htsum
      · simpa using htsum
      · exact fun b hb => by_contra fun hb0 => hb (hsupp b ((PMF.mem_support_iff _ b).mpr hb0))
    · have hz0 : (ProbComp.eval (do
          let keys ← keyGen gen n
          let ct ← encryptMsg n keys.1 m
          return decrypt keys.2 ct)) z = 0 :=
        not_not.mp ((PMF.mem_support_iff _ z).not.mp fun h => hz (hsupp z h))
      simp only [hz0, PMF.pure_apply, hz, ↓reduceIte]
  rw [heq]
  exact (CloseTo.refl _).mono (by simp)

theorem decrypt_mulCiphertexts (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    {keys : List Bool × List Bool} {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (hct₁ : ct₁ ∈ (ProbComp.eval (encryptMsg n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encryptMsg n keys.1 m₂)).support) :
    decrypt keys.2 (mulCiphertexts keys.1 ct₁ ct₂) = encNat ((m₁ + m₂) % skPrimeP keys.2) := by
  obtain ⟨d, _, g, hg, rfl⟩ := exists_of_mem_support_keyGen gen n hkeys
  obtain ⟨r₁, _, rfl⟩ := exists_of_mem_support_encryptMsg n _ m₁ hct₁
  obtain ⟨r₂, _, rfl⟩ := exists_of_mem_support_encryptMsg n _ m₂ hct₂
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have hvalid : ValidKey d.p d.q (g : ZMod (modulus d.p d.q)) :=
    validKey_of_isValidBase d.prime_p d.prime_q.pos hg
  have hN_ne : modulus d.p d.q ≠ 0 := NeZero.ne _
  simp only [decrypt, mulCiphertexts, skPrimeP_secretKeyOf, skBaseG_secretKeyOf,
    pkModulus_publicKeyOf, pkBaseG_publicKeyOf, pkBaseH_publicKeyOf, ofBits_encNat]
  rw [decryptNat_eq_val_dec d.prime_p d.prime_q.pos g _ hvalid]
  have hcast :
      ((encryptNat (modulus d.p d.q) g (powMod (modulus d.p d.q) g (modulus d.p d.q)) m₁ r₁ *
        encryptNat (modulus d.p d.q) g (powMod (modulus d.p d.q) g (modulus d.p d.q)) m₂ r₂ %
        modulus d.p d.q : ℕ) : ZMod (modulus d.p d.q)) =
      enc d.p d.q (g : ZMod (modulus d.p d.q))
        (publicH d.p d.q (g : ZMod (modulus d.p d.q))) m₁ r₁ *
      enc d.p d.q (g : ZMod (modulus d.p d.q))
        (publicH d.p d.q (g : ZMod (modulus d.p d.q))) m₂ r₂ := by
    simp [encryptNat, powMod_of_ne_zero hN_ne, enc, publicH]
  rw [hcast, dec_mul_enc d.prime_q.pos hvalid m₁ m₂ r₁ r₂, ← Nat.cast_add, ZMod.val_natCast]

end Cslib.Crypto.OkamotoUchiyama
