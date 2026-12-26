/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Concrete
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Okamoto–Uchiyama Key Generation and Homomorphic Multiplication

This module builds word-level key generation (`keyGenFromModulus`) and homomorphic ciphertext
multiplication (`mulCiphertexts`) on top of the encryption and decryption algorithms of
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.Concrete`. Given a prime-pair sampler
`gen : ℕ → ProbComp ModulusDesc`, `keyGenFromModulus gen` samples a valid unit generator
`g ∈ validBaseUnits d.p d.q` via capped rejection sampling (`sampleValidBase`), computes
`h = g ^ N mod N`, and outputs keys in the same bitstring format used by `encrypt` and `decrypt`.

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.pkModulus`, `Cslib.Crypto.OkamotoUchiyama.skPrimeP`,
  `Cslib.Crypto.OkamotoUchiyama.secretKeyOf`: key-format accessors and secret-key constructor
  matching `OkamotoUchiyama.Concrete`.
* `Cslib.Crypto.OkamotoUchiyama.validBaseUnits`,
  `Cslib.Crypto.OkamotoUchiyama.validBaseLeftHom`, `Cslib.Crypto.OkamotoUchiyama.sampleValidBase`:
  unit finset (over `isValidBase` from `OkamotoUchiyama.Concrete`), order-`p` projection, and
  capped rejection sampler.
* `Cslib.Crypto.OkamotoUchiyama.publicKeyLaw`,
  `Cslib.Crypto.OkamotoUchiyama.keyGenFromModulus`,
  `Cslib.Crypto.OkamotoUchiyama.mulCiphertexts`: ideal public-key law, modulus-driven key
  generation, and word-level homomorphic ciphertext multiplication.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.validKey_of_isValidBase`: every base accepted by `isValidBase`
  satisfies `ValidKey`.
* `Cslib.Crypto.OkamotoUchiyama.card_validBaseUnits`:
  `#(validBaseUnits d.p d.q) =`
  `(d.p - 1) * ((d.p - 2) * (d.q - 2) - gcd(d.q, d.p - 1) * gcd(d.p ^ 2, d.q - 1))`.
* `Cslib.Crypto.OkamotoUchiyama.closeTo_sampleValidBase`,
  `Cslib.Crypto.OkamotoUchiyama.closeTo_keyGenFromModulus_publicKeyLaw`: statistical closeness of
  capped rejection sampling and `keyGenFromModulus` to the ideal uniform-base distribution.
* `Cslib.Crypto.OkamotoUchiyama.decrypt_encrypt_keyGenFromModulus`,
  `Cslib.Crypto.OkamotoUchiyama.eval_decrypt_encrypt_keyGenFromModulus`: exact decryption
  correctness for `keyGenFromModulus`, `encrypt`, and `decrypt`.
* `Cslib.Crypto.OkamotoUchiyama.decrypt_mulCiphertexts`: additive homomorphism modulo `p` of
  `mulCiphertexts` on encrypted ciphertexts.

## Scope

* **Valid-base domain vs. Okamoto-Uchiyama §2.2:** Section 2.2 of Okamoto and Uchiyama (EUROCRYPT
  1998) chooses a unit `g ∈ (ℤ/Nℤ)ˣ` whose `(p - 1)`-th power modulo `p ^ 2` has order `p`. Here
  `validBaseUnits` and `isValidBase` additionally require `IsUnit (u.val - 1)` (equivalently
  `Nat.gcd (g - 1) N = 1`, so `g ≢ 1` modulo both `p` and `q`) and `u ^ N ≠ -1` (equivalently
  `powMod N g N ≠ N - 1`), excluding bases that leak a nontrivial divisor of `N = p ^ 2 * q`
  through `Nat.gcd (g - 1) N` or collapse `h = g ^ N mod N` to `1` or order-2 `N - 1`.
* **Capped rejection sampling:** `sampleValidBase` runs `47 * (n + 1)` capped block-rejection
  trials of width `(encNat N).length` (acceptance probability at least `2 / 135` across all distinct
  odd primes `2 < p, q`) and uses a deterministic polynomial-time CRT fallback selecting residues
  in `{2, 4}` (switching from `2` to `4` on the larger prime factor when `2 ^ N ≡ -1`, and
  multiplying by `1 + p` modulo `p ^ 2` when `a ^ (p - 1) ≡ 1 (mod p ^ 2)`), achieving statistical
  distance at most `2 ^ (-(n + 1))` from uniform over `validBaseUnits d.p d.q`.

## References

* Tatsuaki Okamoto and Shigenori Uchiyama, *A new public-key cryptosystem as secure as factoring*,
  EUROCRYPT 1998 (Section 2.2 cited as background for the strengthened valid-base domain).
-/

public section

namespace Cslib.Crypto.OkamotoUchiyama

open scoped ENNReal NNReal
open Cslib.Crypto Cslib.ForMathlib.ZMod Cslib.Probability Turing.MultiTapeTM

/-! ### Key format accessors and constructors -/

/-- Extract the modulus `N = p^2 * q` from a serialized Okamoto–Uchiyama public key. -/
@[expose] def pkModulus (pk : List Bool) : ℕ :=
  ofBits (undelimit pk)

/-- Extract the prime `p` from a serialized Okamoto–Uchiyama secret key. -/
@[expose] def skPrimeP (sk : List Bool) : ℕ :=
  ofBits (undelimit sk)

/-- Encode `(p, q, g)` as an Okamoto-Uchiyama secret key bitstring. -/
@[expose] def secretKeyOf (p q g : ℕ) : List Bool :=
  encProd encNat (encProd encNat encNat) (p, (q, g))

@[simp] theorem pkModulus_publicKeyOf (N g h : ℕ) :
    pkModulus (publicKeyOf N g h) = N := by
  simp [pkModulus, publicKeyOf]

@[simp] theorem skPrimeP_secretKeyOf (p q g : ℕ) :
    skPrimeP (secretKeyOf p q g) = p := by
  simp [skPrimeP, secretKeyOf]

/-! ### Valid bases, cardinality, and capped rejection sampling -/

/-- The finite set of units `u ∈ (ZMod (p ^ 2 * q))ˣ` such that `u.val - 1` is also a unit modulo
`p ^ 2 * q` (`u ≢ 1` modulo `p` and `q`), `u ^ (p ^ 2 * q) ≠ -1`, and
`(reducePSq p q u.val) ^ (p - 1) ≠ 1`. -/
@[expose] def validBaseUnits (p q : ℕ) [NeZero (modulus p q)] : Finset (ZMod (modulus p q))ˣ :=
  Finset.univ.filter fun u =>
    (IsUnit (u.val - 1) ∧ u ^ modulus p q ≠ -1) ∧ (reducePSq p q u.val) ^ (p - 1) ≠ 1

/-- Arithmetic `powMod (p ^ 2) g (p - 1) = 1` agrees with `(g : ZMod (p ^ 2)) ^ (p - 1) = 1`. -/
theorem powMod_psq_eq_one_iff {p : ℕ} (hp : 1 < p) (g : ℕ) :
    powMod (p ^ 2) g (p - 1) = 1 ↔ (g : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp⟩
  rw [powMod_of_ne_zero (pow_ne_zero 2 (by omega)), nat_pow_mod_eq_one_iff_zmod]

private theorem val_neg_one_zmod {m : ℕ} (hm : 1 < m) : ((-1 : ZMod m)).val = m - 1 := by
  have : NeZero m := ⟨by omega⟩
  have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem powMod_eq_sub_one_iff_zmod {m x e : ℕ} (hm : 1 < m) :
    powMod m x e = m - 1 ↔ (x : ZMod m) ^ e = -1 := by
  have : NeZero m := ⟨by omega⟩
  rw [powMod_of_ne_zero (by omega), ← val_neg_one_zmod hm,
    ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.natCast_mod, Nat.cast_pow]
  exact ⟨fun h => ZMod.val_injective m h, congrArg ZMod.val⟩

/-- Unit membership in `validBaseUnits p q` agrees with the decidable check `isValidBase`. -/
theorem mem_validBaseUnits_iff_isValidBase {p q : ℕ} (hp : 1 < p)
    [NeZero (modulus p q)] (u : (ZMod (modulus p q))ˣ) :
    u ∈ validBaseUnits p q ↔ isValidBase p q (u.val : ZMod (modulus p q)).val = true := by
  set g := (u.val : ZMod (modulus p q)).val
  have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (modulus p q)))
  have hg_lt : g < modulus p q := ZMod.val_lt _
  have hg_cast : (g : ZMod (modulus p q)) = u.val := ZMod.natCast_zmod_val u.val
  have hcop : Nat.gcd g (modulus p q) = 1 :=
    (ZMod.isUnit_iff_coprime g (modulus p q)).mp (hg_cast.symm ▸ u.isUnit)
  have hN2 : 2 < modulus p q := by
    unfold modulus
    nlinarith
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := Nat.eq_zero_of_not_pos h0
    rw [hg0, Nat.gcd_zero_left] at hcop
    omega
  have hsub_cast : ((g - 1 : ℕ) : ZMod (modulus p q)) = u.val - 1 := by
    rw [Nat.cast_sub hg_pos, hg_cast, Nat.cast_one]
  have hcop_sub : IsUnit (u.val - 1) ↔ Nat.gcd (g - 1) (modulus p q) = 1 := by
    rw [← hsub_cast, ZMod.isUnit_iff_coprime]
  have hred : reducePSq p q u.val = (g : ZMod (p ^ 2)) := by
    rw [← hg_cast, map_natCast]
  have hpow_neg1 : u ^ modulus p q = -1 ↔
      powMod (modulus p q) g (modulus p q) = modulus p q - 1 := by
    rw [powMod_eq_sub_one_iff_zmod (by omega), hg_cast, ← Units.val_pow_eq_pow_val]
    exact ⟨fun h => by rw [h, Units.val_neg, Units.val_one],
      fun h => Units.ext (by simpa only [Units.val_neg, Units.val_one] using h)⟩
  simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, isValidBase_iff,
    hg_pos, hg_lt, hcop, true_and, hcop_sub, hred, ne_eq, powMod_psq_eq_one_iff hp, hpow_neg1,
    and_assoc]
  exact and_congr_right' and_comm

private theorem exists_unit_of_isValidBase {p q g : ℕ} (h : isValidBase p q g = true) :
    ∃ u : (ZMod (modulus p q))ˣ, (u.val : ZMod (modulus p q)) = g := by
  obtain ⟨_, _, hcop, _, _, _⟩ := isValidBase_iff.mp h
  exact (ZMod.isUnit_iff_coprime g (modulus p q)).mpr hcop

/-- Every generator accepted by `isValidBase` satisfies `ValidKey`. -/
theorem validKey_of_isValidBase {p q g : ℕ} (hp : p.Prime)
    (h : isValidBase p q g = true) :
    ValidKey p q (g : ZMod (modulus p q)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨_, hgN, hcop, _, hpow, _⟩ := isValidBase_iff.mp h
  have hval : ((g : ZMod (modulus p q))).val = g := ZMod.val_natCast_of_lt hgN
  have hndvd : ¬ p ∣ ((g : ZMod (modulus p q))).val := by
    rw [hval]
    intro hdvd
    have hpN : p ∣ modulus p q := ⟨p * q, by unfold modulus; ring⟩
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd hpN)
  have hcop_psq : Nat.Coprime g (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr (hval ▸ hndvd)).symm.pow_right 2
  obtain ⟨ug, hug⟩ := (ZMod.isUnit_iff_coprime g (p ^ 2)).mpr hcop_psq
  let eqv := Paillier.unitsEquiv p (Paillier.prime_coprime_totient hp)
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ x, eqv x = ug := ⟨eqv.symm ug, eqv.apply_symm_apply ug⟩
  have hred : reducePSq p q (g : ZMod (modulus p q)) ^ (p - 1) =
      (Paillier.oneAddPowHom p (Multiplicative.ofAdd (-Multiplicative.toAdd a))).val := by
    rw [map_natCast, ← hug, ← Units.val_pow_eq_pow_val, ← hab,
      Paillier.unitsEquiv_pow_prime_sub_one hp]
  refine ⟨hndvd, fun hlog => hpow ?_⟩
  rw [hred, Paillier.logOneAdd_oneAddPowHom hp.one_lt, toAdd_ofAdd, neg_eq_zero] at hlog
  have ha1 : a = 1 := Multiplicative.toAdd.injective hlog
  rw [powMod_psq_eq_one_iff hp.one_lt, ← hug, ← Units.val_pow_eq_pow_val, ← hab,
    Paillier.unitsEquiv_pow_prime_sub_one hp, ha1]
  simp

/-- For distinct primes `p ≠ q` in a `ModulusDesc`, `p ^ 2` and `q` are coprime. -/
theorem modulus_coprime_parts (d : ModulusDesc) : Nat.Coprime (d.p ^ 2) d.q := by
  have hpq : Nat.Coprime d.p d.q :=
    d.prime_p.coprime_iff_not_dvd.mpr fun h =>
      d.ne_pq ((Nat.prime_dvd_prime_iff_eq d.prime_p d.prime_q).mp h)
  exact hpq.pow_left 2

/-- Every unit `u ∈ validBaseUnits d.p d.q` induces a valid Okamoto-Uchiyama public key
`publicKeyOf (modulus d.p d.q) g (powMod (modulus d.p d.q) g (modulus d.p d.q))`. -/
theorem isValidOUPublicKey_of_mem_validBaseUnits (d : ModulusDesc) {u : (ZMod (modulus d.p d.q))ˣ}
    (hu : u ∈ validBaseUnits d.p d.q) :
    isValidOUPublicKey
      (publicKeyOf (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val
        (powMod (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val (modulus d.p d.q))) = true :=
  isValidOUPublicKey_of_isValidBase d.prime_p d.prime_q d.two_lt_p d.two_lt_q
    ((mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u).mp hu)

/-- CRT and Paillier unit-group equivalence for `(ZMod (modulus d.p d.q))ˣ`. -/
private noncomputable def validBaseEquiv (d : ModulusDesc) :
    (ZMod (modulus d.p d.q))ˣ ≃* (Multiplicative (ZMod d.p) × (ZMod d.p)ˣ) × (ZMod d.q)ˣ :=
  letI : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  let eCrt := unitsChineseRemainder (modulus_coprime_parts d)
  let eP := (Paillier.unitsEquiv d.p (Paillier.prime_coprime_totient d.prime_p)).symm
  eCrt.trans (eP.prodCongr (MulEquiv.refl (ZMod d.q)ˣ))

/-- Group homomorphism projecting `(ZMod (modulus d.p d.q))ˣ` onto its order-`p` component
`Multiplicative (ZMod d.p)`. -/
noncomputable def validBaseLeftHom (d : ModulusDesc) :
    (ZMod (modulus d.p d.q))ˣ →* Multiplicative (ZMod d.p) :=
  (MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp (validBaseEquiv d).toMonoidHom)

private theorem chineseRemainder_fst_eq_reducePSq (d : ModulusDesc)
    (x : ZMod (modulus d.p d.q)) :
    (ZMod.chineseRemainder (modulus_coprime_parts d) x).1 = reducePSq d.p d.q x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, Prod.fst_natCast, map_natCast]

private theorem logOneAdd_one_eq_zero {p : ℕ} (hp : 1 < p) :
    Paillier.logOneAdd p (1 : ZMod (p ^ 2)) = 0 := by
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp⟩
  simp [Paillier.logOneAdd, ZMod.val_one]

/-- A unit's `(p - 1)`-th power modulo `p ^ 2` is `1` iff its order-`p` projection is trivial. -/
theorem reducePSq_pow_eq_one_iff (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1 ↔ validBaseLeftHom d u = 1 := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  let eP := Paillier.unitsEquiv d.p (Paillier.prime_coprime_totient d.prime_p)
  have h1 : (eP (validBaseEquiv d u).fst).val = reducePSq d.p d.q u.val := by
    have he := eP.apply_symm_apply
      (unitsChineseRemainder (modulus_coprime_parts d) u).1
    change (eP (eP.symm (unitsChineseRemainder (modulus_coprime_parts d) u).1)).val = _
    rw [he]
    exact (coe_unitsChineseRemainder_fst (modulus_coprime_parts d) u).trans
      (chineseRemainder_fst_eq_reducePSq d u.val)
  rcases hpair : validBaseEquiv d u with ⟨⟨a, b⟩, c⟩
  have hleft : validBaseLeftHom d u = a := by simp [validBaseLeftHom, hpair]
  rw [hpair] at h1
  rw [← h1, ← Units.val_pow_eq_pow_val, Paillier.unitsEquiv_pow_prime_sub_one d.prime_p, hleft]
  constructor
  · intro h
    have hlog := congrArg (Paillier.logOneAdd d.p) h
    rw [Paillier.logOneAdd_oneAddPowHom d.prime_p.one_lt,
      logOneAdd_one_eq_zero d.prime_p.one_lt, toAdd_ofAdd, neg_eq_zero] at hlog
    exact Multiplicative.toAdd.injective hlog
  · intro ha
    rw [ha]
    simp

private theorem castHom_unitsEquiv_eq_snd {p : ℕ} (hp : p.Prime) [NeZero p]
    (a : Multiplicative (ZMod p)) (b : (ZMod p)ˣ) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      ((Paillier.unitsEquiv p (Paillier.prime_coprime_totient hp) (a, b)).val) = b.val := by
  have : Fact p.Prime := ⟨hp⟩
  have hcoe := Paillier.coe_unitsEquiv_ofAdd p (Paillier.prime_coprime_totient hp)
    (Multiplicative.toAdd a) b
  rw [ofAdd_toAdd] at hcoe
  rw [hcoe, map_mul, map_pow, map_add, map_one, map_natCast, ZMod.natCast_self, add_zero,
    one_pow, one_mul, map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]

private theorem isUnit_unitsEquiv_sub_one_iff {p : ℕ} (hp : p.Prime) [NeZero p]
    (a : Multiplicative (ZMod p)) (b : (ZMod p)ˣ) :
    IsUnit ((Paillier.unitsEquiv p (Paillier.prime_coprime_totient hp) (a, b)).val - 1) ↔
      b ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  set x := (Paillier.unitsEquiv p (Paillier.prime_coprime_totient hp) (a, b)).val - 1
  have hπ : π x = b.val - 1 := by
    rw [map_sub, map_one, castHom_unitsEquiv_eq_snd hp a b]
  have hb : b.val - 1 ≠ 0 ↔ b ≠ 1 :=
    sub_ne_zero.trans (not_congr Units.val_eq_one)
  rw [← hb, ← isUnit_iff_ne_zero, ← hπ]
  refine ⟨RingHom.isUnit_map π, fun h => ?_⟩
  have hne : (x.val : ZMod p) ≠ 0 := by
    simpa only [π, ZMod.castHom_apply, ZMod.cast_eq_val] using h.ne_zero
  have hndvd : ¬ p ∣ x.val := by rwa [ne_eq, ZMod.natCast_eq_zero_iff] at hne
  have hcop : Nat.Coprime x.val (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val (p ^ 2)).mpr hcop

private theorem isUnit_sub_one_iff_validBaseEquiv (d : ModulusDesc)
    (u : (ZMod (modulus d.p d.q))ˣ) :
    IsUnit (u.val - 1) ↔ (validBaseEquiv d u).1.2 ≠ 1 ∧ (validBaseEquiv d u).2 ≠ 1 := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  let hcop := modulus_coprime_parts d
  let eP := Paillier.unitsEquiv d.p (Paillier.prime_coprime_totient d.prime_p)
  have h1 : (eP (validBaseEquiv d u).1).val = (ZMod.chineseRemainder hcop u.val).1 := by
    have he := eP.apply_symm_apply (unitsChineseRemainder hcop u).1
    change (eP (eP.symm (unitsChineseRemainder hcop u).1)).val = _
    rw [he]
    exact coe_unitsChineseRemainder_fst hcop u
  have h2 : ((validBaseEquiv d u).2 : ZMod d.q) = (ZMod.chineseRemainder hcop u.val).2 :=
    coe_unitsChineseRemainder_snd hcop u
  have hcrt : IsUnit (u.val - 1) ↔
      IsUnit ((ZMod.chineseRemainder hcop u.val).1 - 1) ∧
        IsUnit ((ZMod.chineseRemainder hcop u.val).2 - 1) := by
    rw [← MulEquiv.isUnit_map (ZMod.chineseRemainder hcop).toMulEquiv]
    change IsUnit (ZMod.chineseRemainder hcop (u.val - 1)) ↔ _
    rw [map_sub, map_one, Prod.isUnit_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_one, Prod.snd_one]
  rcases hpair : validBaseEquiv d u with ⟨⟨a, b⟩, c⟩
  rw [hpair] at h1 h2
  dsimp only at h1 h2 ⊢
  rw [hcrt, ← h1, ← h2, isUnit_unitsEquiv_sub_one_iff d.prime_p a b, isUnit_iff_ne_zero,
    sub_ne_zero, (ne_eq (c : ZMod d.q) 1), Units.val_eq_one]

private theorem validBaseEquiv_neg_one (d : ModulusDesc) :
    validBaseEquiv d (-1) = ((1, -1), -1) := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  let hcop := modulus_coprime_parts d
  let eP := Paillier.unitsEquiv d.p (Paillier.prime_coprime_totient d.prime_p)
  obtain ⟨k, hk⟩ := d.prime_p.odd_of_ne_two (by have := d.two_lt_p; omega)
  have ha : validBaseLeftHom d (-1) = 1 := by
    rw [← reducePSq_pow_eq_one_iff, Units.val_neg, Units.val_one, map_neg, map_one,
      show d.p - 1 = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
  have h1 : (eP (validBaseEquiv d (-1)).1).val = -1 := by
    have he := eP.apply_symm_apply (unitsChineseRemainder hcop (-1)).1
    change (eP (eP.symm (unitsChineseRemainder hcop (-1)).1)).val = -1
    rw [he, coe_unitsChineseRemainder_fst, Units.val_neg, Units.val_one, map_neg, map_one,
      Prod.fst_neg, Prod.fst_one]
  have h2 : ((validBaseEquiv d (-1)).2 : ZMod d.q) = -1 := by
    change ((unitsChineseRemainder hcop (-1)).2 : ZMod d.q) = -1
    rw [coe_unitsChineseRemainder_snd, Units.val_neg, Units.val_one, map_neg, map_one,
      Prod.snd_neg, Prod.snd_one]
  rcases hpair : validBaseEquiv d (-1) with ⟨⟨a, b⟩, c⟩
  have ha1 : a = 1 := by simpa only [validBaseLeftHom, MonoidHom.comp_apply,
    MonoidHom.coe_fst, MulEquiv.coe_toMonoidHom, hpair] using ha
  rw [hpair] at h1 h2
  have hb : b = -1 := Units.ext <| by
    rw [← castHom_unitsEquiv_eq_snd d.prime_p a b, h1, map_neg, map_one, Units.val_neg,
      Units.val_one]
  exact Prod.ext (Prod.ext ha1 hb)
    (Units.ext (by simpa only [Units.val_neg, Units.val_one] using h2))

private theorem pow_modulus_eq_neg_one_iff_validBaseEquiv (d : ModulusDesc)
    (u : (ZMod (modulus d.p d.q))ˣ) :
    u ^ modulus d.p d.q = -1 ↔
      (validBaseEquiv d u).1.2 ^ modulus d.p d.q = -1 ∧
        (validBaseEquiv d u).2 ^ modulus d.p d.q = -1 := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  rw [← (validBaseEquiv d).injective.eq_iff, map_pow, validBaseEquiv_neg_one]
  rcases validBaseEquiv d u with ⟨⟨a, b⟩, c⟩
  have ha1 : a ^ modulus d.p d.q = 1 := by
    have hap : a ^ d.p = 1 := by
      simpa only [Fintype.card_multiplicative, ZMod.card] using pow_card_eq_one (x := a)
    rw [show modulus d.p d.q = d.p * (d.p * d.q) by unfold modulus; ring, pow_mul, hap, one_pow]
  change ((a ^ modulus d.p d.q, b ^ modulus d.p d.q), c ^ modulus d.p d.q) = ((1, -1), -1) ↔ _
  simp only [Prod.mk.injEq, ha1, true_and]

private theorem card_units_pow_eq_one {r : ℕ} [NeZero r] (hr : r.Prime) (N : ℕ) :
    (Finset.univ.filter fun x : (ZMod r)ˣ => x ^ N = 1).card = Nat.gcd N (r - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod r)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hg₀
  set m := r - 1
  set k := Nat.gcd N m
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hr.one_lt
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right N hm_pos
  have hk_dvd_m : k ∣ m := Nat.gcd_dvd_right N m
  let ζ : (ZMod r)ˣ := g₀ ^ (m / k)
  have hord_ζ : orderOf ζ = k := by
    rw [orderOf_pow, hg₀, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk_dvd_m),
      Nat.div_div_self hk_dvd_m hm_pos.ne']
  have hmem_iff (x : (ZMod r)ˣ) : x ^ N = 1 ↔ x ∈ Subgroup.zpowers ζ := by
    have htop : Subgroup.zpowers g₀ = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hg₀, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hr])
    obtain ⟨i, rfl⟩ := (isOfFinOrder_of_finite g₀).mem_powers_iff_mem_zpowers.mpr
      (htop.symm ▸ Subgroup.mem_top x)
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg₀]
    constructor
    · intro hdvd
      have hdvd' : k * (m / k) ∣ i * (k * (N / k)) := by
        rwa [Nat.mul_div_cancel' hk_dvd_m, Nat.mul_div_cancel' (Nat.gcd_dvd_left N m)]
      rw [mul_left_comm i k (N / k), Nat.mul_dvd_mul_iff_left hk_pos] at hdvd'
      obtain ⟨j, rfl⟩ := (Nat.coprime_div_gcd_div_gcd hk_pos).symm.dvd_of_dvd_mul_right hdvd'
      exact Subgroup.mem_zpowers_iff.mpr ⟨j, by rw [zpow_natCast, ← pow_mul]⟩
    · intro hmem
      obtain ⟨j, hj⟩ := (isOfFinOrder_of_finite ζ).mem_powers_iff_mem_zpowers.mpr hmem
      dsimp only at hj
      rw [← hg₀, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hj, ← pow_mul,
        show j * N = k * (j * (N / k)) by
          rw [mul_left_comm k j, Nat.mul_div_cancel' (Nat.gcd_dvd_left N m)],
        pow_mul, ← hord_ζ, pow_orderOf_eq_one, one_pow]
  simp_rw [hmem_iff]
  rw [← Fintype.card_of_subtype _ fun _ => Finset.mem_filter_univ _,
    show Fintype.card {x // x ∈ Subgroup.zpowers ζ} = Fintype.card (Subgroup.zpowers ζ) from rfl,
    Fintype.card_zpowers, hord_ζ]

private theorem card_units_pow_eq_neg_one {r N : ℕ} [NeZero r] (hr : r.Prime) (hN_odd : Odd N) :
    (Finset.univ.filter fun b : (ZMod r)ˣ => b ^ N = -1).card = Nat.gcd N (r - 1) := by
  have hneg : (-1 : (ZMod r)ˣ) ^ N = -1 := hN_odd.neg_one_pow
  rw [← card_units_pow_eq_one hr N]
  refine Finset.card_bij (fun b _ => -b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter_univ] at hb ⊢
    rw [show -b = (-1 : (ZMod r)ˣ) * b by simp, mul_pow, hneg, hb, neg_one_mul, neg_neg]
  · intro b₁ _ b₂ _ h
    exact neg_injective h
  · intro x hx
    rw [Finset.mem_filter_univ] at hx
    refine ⟨-x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg x⟩
    rw [show -x = (-1 : (ZMod r)ˣ) * x by simp, mul_pow, hneg, hx, mul_one]

private theorem unit_ne_one_of_pow_eq_neg_one {r N : ℕ} (hr2 : 2 < r)
    {x : (ZMod r)ˣ} (hx : x ^ N = -1) : x ≠ 1 := by
  rintro rfl
  have : Fact (1 < r) := ⟨by omega⟩
  have hv := congrArg (fun u : (ZMod r)ˣ => (u.val : ZMod r).val) hx
  simp only [one_pow, Units.val_one, Units.val_neg, ZMod.val_one,
    val_neg_one_zmod (m := r) (by omega)] at hv
  omega

/-- The exact number of valid bases modulo `p ^ 2 * q` is
`(p - 1) * ((p - 2) * (q - 2) - gcd(q, p - 1) * gcd(p ^ 2, q - 1))`. -/
theorem card_validBaseUnits (d : ModulusDesc) :
    (validBaseUnits d.p d.q).card =
      (d.p - 1) * ((d.p - 2) * (d.q - 2) -
        Nat.gcd d.q (d.p - 1) * Nat.gcd (d.p ^ 2) (d.q - 1)) := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  set N := modulus d.p d.q
  have hN_odd : Odd N :=
    ((d.prime_p.odd_of_ne_two d.two_lt_p.ne').pow).mul
      (d.prime_q.odd_of_ne_two d.two_lt_q.ne')
  let A : Finset (Multiplicative (ZMod d.p)) := Finset.univ.erase 1
  let B₀ : Finset (ZMod d.p)ˣ := Finset.univ.erase 1
  let C₀ : Finset (ZMod d.q)ˣ := Finset.univ.erase 1
  let B₁ : Finset (ZMod d.p)ˣ := Finset.univ.filter fun b => b ^ N = -1
  let C₁ : Finset (ZMod d.q)ˣ := Finset.univ.filter fun c => c ^ N = -1
  have hsub : B₁ ×ˢ C₁ ⊆ B₀ ×ˢ C₀ := by
    intro ⟨b, c⟩ hbc
    simp only [B₁, C₁, B₀, C₀, Finset.mem_product, Finset.mem_filter_univ, Finset.mem_erase,
      Finset.mem_univ, and_true] at hbc ⊢
    exact ⟨unit_ne_one_of_pow_eq_neg_one d.two_lt_p hbc.1,
      unit_ne_one_of_pow_eq_neg_one d.two_lt_q hbc.2⟩
  have hcard : (validBaseUnits d.p d.q).card = A.card * ((B₀ ×ˢ C₀) \ (B₁ ×ˢ C₁)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun u _ => ((validBaseEquiv d u).1.1,
        ((validBaseEquiv d u).1.2, (validBaseEquiv d u).2))) ?_ ?_ ?_
    · intro u hu
      simp only [validBaseUnits, ne_eq, Finset.mem_filter_univ, isUnit_sub_one_iff_validBaseEquiv,
        pow_modulus_eq_neg_one_iff_validBaseEquiv, reducePSq_pow_eq_one_iff, validBaseLeftHom,
        MonoidHom.comp_apply, MonoidHom.coe_fst, MulEquiv.coe_toMonoidHom] at hu
      simp only [A, B₀, C₀, B₁, C₁, N, ne_eq, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_filter_univ, Finset.mem_univ, and_true]
      exact ⟨hu.2, ⟨hu.1.1.1, hu.1.1.2⟩, hu.1.2⟩
    · intro u₁ _ u₂ _ h
      simp only [Prod.mk.injEq] at h
      exact (validBaseEquiv d).injective (Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    · intro ⟨a, b, c⟩ hy
      simp only [A, B₀, C₀, B₁, C₁, N, ne_eq, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_filter_univ, Finset.mem_univ, and_true] at hy
      refine ⟨(validBaseEquiv d).symm ((a, b), c), ?_, by simp only [MulEquiv.apply_symm_apply]⟩
      simp only [validBaseUnits, ne_eq, Finset.mem_filter_univ, isUnit_sub_one_iff_validBaseEquiv,
        pow_modulus_eq_neg_one_iff_validBaseEquiv, reducePSq_pow_eq_one_iff, validBaseLeftHom,
        MonoidHom.comp_apply, MonoidHom.coe_fst, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply]
      exact ⟨⟨hy.2.1, hy.2.2⟩, hy.1⟩
  have hcp : Nat.Coprime (d.p ^ 2) (d.p - 1) :=
    ((Nat.coprime_self_sub_right d.prime_p.one_le).mpr (Nat.coprime_one_right d.p)).pow_left 2
  have hcq : Nat.Coprime d.q (d.q - 1) :=
    (Nat.coprime_self_sub_right d.prime_q.one_le).mpr (Nat.coprime_one_right d.q)
  rw [hcard, Finset.card_sdiff_of_subset hsub]
  simp only [A, B₀, C₀, B₁, C₁, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_multiplicative,
    ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime d.prime_p,
    Nat.totient_prime d.prime_q, Nat.sub_sub, Nat.reduceAdd,
    card_units_pow_eq_neg_one d.prime_p hN_odd, card_units_pow_eq_neg_one d.prime_q hN_odd]
  rw [show N = d.p ^ 2 * d.q from rfl, hcp.gcd_mul_left_cancel d.q,
    hcq.gcd_mul_right_cancel (d.p ^ 2)]

private theorem odd_gcd_sub_one_bound {r s k : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr2 : 2 < r) (hrs : r < s) :
    5 * (s - 2 - Nat.gcd (r ^ k) (s - 1)) ≥ 2 * (s - 2) := by
  set g := Nat.gcd (r ^ k) (s - 1)
  have hcop2 : Nat.Coprime 2 g :=
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left (r ^ k) (s - 1))
      ((Nat.coprime_two_left.mpr (hr.odd_of_ne_two (by omega))).pow_right k)
  by_cases hs5 : s = 5
  · subst hs5
    have hg4 : g ∣ 4 := Nat.gcd_dvd_right (r ^ k) 4
    have hg1 : g = 1 := Nat.eq_one_of_dvd_coprimes (hcop2.pow_left 2) hg4 (dvd_refl g)
    omega
  · have hs7 : 7 ≤ s := by
      by_contra hlt
      have hs_cases : s = 4 ∨ s = 6 := by omega
      rcases hs_cases with rfl | rfl
      · exact absurd hs (by decide)
      · exact absurd hs (by decide)
    have h2dvd : 2 ∣ s - 1 := by
      obtain ⟨m, hm⟩ := hs.odd_of_ne_two (by omega)
      exact ⟨m, by omega⟩
    have h2g : 2 * g ≤ s - 1 :=
      Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2dvd (Nat.gcd_dvd_right _ _))
    omega

private theorem two_mul_le_five_mul_card_validBaseUnits (d : ModulusDesc) :
    2 * ((d.p - 1) * (d.p - 2) * (d.q - 2)) ≤ 5 * (validBaseUnits d.p d.q).card := by
  rw [card_validBaseUnits d]
  rcases lt_or_gt_of_ne d.ne_pq with hpq | hqp
  · have hgcd1 : Nat.gcd d.q (d.p - 1) = 1 :=
      (d.prime_q.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt d.prime_p.one_lt) (by omega))).gcd_eq_one
    have hb := odd_gcd_sub_one_bound d.prime_p d.prime_q d.two_lt_p hpq (k := 2)
    rw [hgcd1, one_mul]
    calc 2 * ((d.p - 1) * (d.p - 2) * (d.q - 2))
        = (d.p - 1) * (d.p - 2) * (2 * (d.q - 2)) := by ring
      _ ≤ (d.p - 1) * (d.p - 2) * (5 * (d.q - 2 - Nat.gcd (d.p ^ 2) (d.q - 1))) :=
          Nat.mul_le_mul_left _ hb
      _ = 5 * ((d.p - 1) * ((d.p - 2) * (d.q - 2 - Nat.gcd (d.p ^ 2) (d.q - 1)))) := by ring
      _ = 5 * ((d.p - 1) * ((d.p - 2) * (d.q - 2) - (d.p - 2) * Nat.gcd (d.p ^ 2) (d.q - 1))) := by
          rw [Nat.mul_sub]
      _ ≤ 5 * ((d.p - 1) * ((d.p - 2) * (d.q - 2) - Nat.gcd (d.p ^ 2) (d.q - 1))) := by
          have hp2 : 1 ≤ d.p - 2 := by have := d.two_lt_p; omega
          gcongr
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2
  · have hgcd1 : Nat.gcd (d.p ^ 2) (d.q - 1) = 1 :=
      ((d.prime_p.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt d.prime_q.one_lt) (by omega))).pow_left
          2).gcd_eq_one
    have hb := odd_gcd_sub_one_bound d.prime_q d.prime_p d.two_lt_q hqp (k := 1)
    rw [pow_one] at hb
    rw [hgcd1, mul_one]
    calc 2 * ((d.p - 1) * (d.p - 2) * (d.q - 2))
        = (d.p - 1) * (d.q - 2) * (2 * (d.p - 2)) := by ring
      _ ≤ (d.p - 1) * (d.q - 2) * (5 * (d.p - 2 - Nat.gcd d.q (d.p - 1))) :=
          Nat.mul_le_mul_left _ hb
      _ = 5 * ((d.p - 1) * ((d.p - 2 - Nat.gcd d.q (d.p - 1)) * (d.q - 2))) := by ring
      _ = 5 * ((d.p - 1) * ((d.p - 2) * (d.q - 2) - Nat.gcd d.q (d.p - 1) * (d.q - 2))) := by
          rw [Nat.sub_mul (d.p - 2)]
      _ ≤ 5 * ((d.p - 1) * ((d.p - 2) * (d.q - 2) - Nat.gcd d.q (d.p - 1))) := by
          have hq2 : 1 ≤ d.q - 2 := by have := d.two_lt_q; omega
          gcongr
          exact le_mul_of_one_le_right (Nat.zero_le _) hq2

private theorem card_validBaseUnits_pos (d : ModulusDesc) :
    0 < (validBaseUnits d.p d.q).card := by
  have hp := d.two_lt_p
  have hq := d.two_lt_q
  have hlow : 0 < 2 * ((d.p - 1) * (d.p - 2) * (d.q - 2)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have h5 := hlow.trans_le (two_mul_le_five_mul_card_validBaseUnits d)
  omega

instance instNonemptyValidBaseUnits (d : ModulusDesc) : Nonempty (validBaseUnits d.p d.q) :=
  (Finset.card_pos.mp (card_validBaseUnits_pos d)).to_subtype

private def fallbackChoice (r N : ℕ) : ℕ :=
  if powMod r 2 N == r - 1 then 4 else 2

private def fallbackBasePSq (a p : ℕ) : ℕ :=
  if powMod (p ^ 2) a (p - 1) == 1 then a * (1 + p) else a

/-- Deterministic valid base used as cap fallback: selects `a, b ∈ {2, 4}` (switching from `2` to
`4 = 2 ^ 2` on `max p q ≥ 5` when `2 ^ N ≡ -1`) and lifts `a` modulo `p ^ 2` via
`fallbackBasePSq a p`. -/
private def fallbackValidBase (p q : ℕ) : ℕ :=
  let N := modulus p q
  let a := if q < p then fallbackChoice p N else 2
  let b := if p < q then fallbackChoice q N else 2
  crtCombine (p ^ 2) q (fallbackBasePSq a p) b (BinaryGcd.modInv (p ^ 2) q)

private theorem coprime_and_sub_one_of_mod_lt {r g a : ℕ} (hr : r.Prime)
    (ha1 : 1 < a) (har : a < r) (hmod : g % r = a) :
    Nat.Coprime g r ∧ Nat.Coprime (g - 1) r := by
  have hndvd : ¬ r ∣ g := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod]
    omega
  have hndvd1 : ¬ r ∣ g - 1 := by
    have hdiv := Nat.div_add_mod g r
    rw [hmod] at hdiv
    have hsub : g - 1 = (a - 1) + r * (g / r) := by omega
    rw [Nat.dvd_iff_mod_eq_zero, hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨(hr.coprime_iff_not_dvd.mpr hndvd).symm, (hr.coprime_iff_not_dvd.mpr hndvd1).symm⟩

private theorem powMod_fallbackBasePSq_ne_one {a p : ℕ} (hp : p.Prime) :
    ((fallbackBasePSq a p : ℕ) : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  unfold fallbackBasePSq
  split_ifs with ha
  · have haeq := (powMod_psq_eq_one_iff hp.one_lt a).mp (beq_iff_eq.mp ha)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, haeq, one_mul,
      ZMod.one_add_natCast_pow]
    intro hpow
    have hlog := congrArg (Paillier.logOneAdd p) hpow
    rw [Paillier.logOneAdd_one_add_natCast_mul hp.one_lt, logOneAdd_one_eq_zero hp.one_lt,
      Nat.cast_sub hp.pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub, neg_eq_zero] at hlog
    exact one_ne_zero hlog
  · exact (powMod_psq_eq_one_iff hp.one_lt a).not.mp (beq_iff_eq.not.mp ha)

private theorem fallbackChoice_bounds {r N : ℕ} (hr4 : 4 < r) :
    1 < fallbackChoice r N ∧ fallbackChoice r N < r := by
  unfold fallbackChoice
  split_ifs <;> omega

private theorem fallbackChoice_pow_ne_neg_one {r N : ℕ} (hr4 : 4 < r) :
    ((fallbackChoice r N : ℕ) : ZMod r) ^ N ≠ -1 := by
  have : Fact (1 < r) := ⟨by omega⟩
  unfold fallbackChoice
  split_ifs with h2
  · have h2neg := (powMod_eq_sub_one_iff_zmod (by omega)).mp (beq_iff_eq.mp h2)
    rw [show ((4 : ℕ) : ZMod r) = ((2 : ℕ) : ZMod r) ^ 2 by norm_num, ← pow_mul, mul_comm 2 N,
      pow_mul, h2neg, neg_one_sq]
    intro h1
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_one, val_neg_one_zmod (by omega)] at hv
    omega
  · exact (powMod_eq_sub_one_iff_zmod (by omega)).not.mp (beq_iff_eq.not.mp h2)

private theorem prime_four_lt_of_lt {r s : ℕ} (hs : s.Prime) (hr2 : 2 < r) (hrs : r < s) :
    4 < s := by
  by_contra hle
  exact absurd ((show s = 4 by omega) ▸ hs) (by decide)

private theorem fallbackChoice_ite_bounds {r s N : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hs2 : 2 < s) :
    1 < (if s < r then fallbackChoice r N else 2) ∧
      (if s < r then fallbackChoice r N else 2) < r := by
  split_ifs with hsr
  · exact fallbackChoice_bounds (prime_four_lt_of_lt hr hs2 hsr)
  · exact ⟨by decide, hr2⟩

private theorem isValidBase_fallbackValidBase (d : ModulusDesc) :
    isValidBase d.p d.q (fallbackValidBase d.p d.q) = true := by
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  set N := modulus d.p d.q
  set a := if d.q < d.p then fallbackChoice d.p N else 2
  set b := if d.p < d.q then fallbackChoice d.q N else 2
  set g := fallbackValidBase d.p d.q
  have ha_bounds : 1 < a ∧ a < d.p := fallbackChoice_ite_bounds d.prime_p d.two_lt_p d.two_lt_q
  have hb_bounds : 1 < b ∧ b < d.q := fallbackChoice_ite_bounds d.prime_q d.two_lt_q d.two_lt_p
  have ha_lt : fallbackBasePSq a d.p < d.p ^ 2 := by
    unfold fallbackBasePSq
    split_ifs <;> nlinarith [ha_bounds.1, ha_bounds.2]
  have hg_psq : g ≡ fallbackBasePSq a d.p [MOD d.p ^ 2] := crtCombine_modEq_left ..
  have hinv : (BinaryGcd.modInv (d.p ^ 2) d.q : ZMod d.q) * (d.p ^ 2 : ℕ) = 1 := by
    simpa only [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, mul_comm] using
      BinaryGcd.mul_modInv_modEq_one d.prime_q.pos (modulus_coprime_parts d)
  have hg_q : g % d.q = b :=
    Eq.trans (crtCombine_modEq_right d.prime_q.pos hinv (fallbackBasePSq a d.p) b)
      (Nat.mod_eq_of_lt hb_bounds.2)
  have hg_p : g % d.p = a := by
    rw [show g % d.p = fallbackBasePSq a d.p % d.p from
      hg_psq.of_dvd (dvd_pow_self d.p two_ne_zero)]
    unfold fallbackBasePSq
    split_ifs
    · rw [show a * (1 + d.p) = a + d.p * a by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha_bounds.2]
    · exact Nat.mod_eq_of_lt ha_bounds.2
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 => by
    linarith [(Nat.zero_mod d.p).symm.trans (h0 ▸ hg_p), ha_bounds.1]
  obtain ⟨hcp, hcp1⟩ := coprime_and_sub_one_of_mod_lt d.prime_p ha_bounds.1 ha_bounds.2 hg_p
  obtain ⟨hcq, hcq1⟩ := coprime_and_sub_one_of_mod_lt d.prime_q hb_bounds.1 hb_bounds.2 hg_q
  have hpow : powMod (d.p ^ 2) g (d.p - 1) ≠ 1 := by
    simpa only [ne_eq, powMod_psq_eq_one_iff d.prime_p.one_lt,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hg_psq] using powMod_fallbackBasePSq_ne_one d.prime_p
  have hpow_neg1 : powMod N g N ≠ N - 1 := fun hneg => by
    have hN2 : 2 < N := by nlinarith [d.two_lt_p, d.two_lt_q, show N = d.p ^ 2 * d.q from rfl]
    have hpowZ : (g : ZMod N) ^ N = -1 := (powMod_eq_sub_one_iff_zmod (by omega)).mp hneg
    have hcontra {r s : ℕ} (hr : r.Prime) (hs2 : 2 < s) (hsr : s < r) (hdvd : r ∣ N)
        (hmod : g % r = fallbackChoice r N) : False :=
      fallbackChoice_pow_ne_neg_one (prime_four_lt_of_lt hr hs2 hsr) (by
        simpa only [map_pow, map_natCast, map_neg, map_one, ← ZMod.natCast_mod g r, hmod] using
          congrArg (ZMod.castHom hdvd (ZMod r)) hpowZ)
    rcases lt_or_gt_of_ne d.ne_pq with hpq | hqp
    · exact hcontra d.prime_q d.two_lt_p hpq (dvd_mul_left d.q (d.p ^ 2))
        (by simpa only [b, hpq, ↓reduceIte] using hg_q)
    · exact hcontra d.prime_p d.two_lt_q hqp
        (dvd_mul_of_dvd_left (dvd_pow_self d.p two_ne_zero) d.q)
        (by simpa only [a, hqp, ↓reduceIte] using hg_p)
  exact isValidBase_iff.mpr ⟨hg_pos, crtCombine_lt ha_lt d.prime_q.pos _ _,
    (hcp.pow_right 2).mul_right hcq, (hcp1.pow_right 2).mul_right hcq1, hpow, hpow_neg1⟩

private def validBaseSpec (p q : ℕ) : BlockRejectionSpec ℕ where
  width := (encNat (modulus p q)).length
  attempt w :=
    let g := BitString.binaryValue w
    if isValidBase p q g then some g else none

/-- Capped rejection sampler producing a valid Okamoto-Uchiyama generator `g`. -/
noncomputable def sampleValidBase (n p q : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped (validBaseSpec p q) (fallbackValidBase p q) (47 * (n + 1))

private theorem modulus_lt_two_pow_width (d : ModulusDesc) :
    modulus d.p d.q < 2 ^ (validBaseSpec d.p d.q).width := by
  simpa only [validBaseSpec, encNat_apply, Nat.size_eq_bits_len] using
    Nat.lt_size_self (modulus d.p d.q)

private theorem validFin_card_eq (d : ModulusDesc) :
    (Finset.univ.filter fun x : Fin (2 ^ (validBaseSpec d.p d.q).width) =>
      isValidBase d.p d.q x.val = true).card = (validBaseUnits d.p d.q).card := by
  have hN_lt := modulus_lt_two_pow_width d
  refine (Finset.card_bij
    (fun u _ => ⟨(u.val : ZMod (modulus d.p d.q)).val, lt_trans (ZMod.val_lt _) hN_lt⟩)
    ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u).mp hu
  · intro u₁ _ u₂ _ h
    exact Units.ext (ZMod.val_injective _ (congrArg Fin.val h))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨u, hu⟩ := exists_unit_of_isValidBase hx
    obtain ⟨_, hg_lt, _, _, _, _⟩ := isValidBase_iff.mp hx
    refine ⟨u, (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u).mpr ?_, ?_⟩
    · rwa [hu, ZMod.val_natCast_of_lt hg_lt]
    · ext
      simp [hu, ZMod.val_natCast_of_lt hg_lt]

private theorem validBaseSpec_singleLaw_some (d : ModulusDesc) (g : ℕ) :
    (validBaseSpec d.p d.q).singleLaw (some g) =
      if isValidBase d.p d.q g = true then
        ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  have hN_lt := modulus_lt_two_pow_width d
  let f : ℕ → Option ℕ := fun v => if isValidBase d.p d.q v then some v else none
  change ((BitString.uniformList (validBaseSpec d.p d.q).width).map
    (f ∘ BitString.binaryValue)) (some g) = _
  rw [← PMF.map_comp, BitString.uniformList_binaryValue, PMF.map_comp, PMF.map_apply,
    tsum_fintype]
  split_ifs with hg
  · obtain ⟨_, hg_lt, _, _, _, _⟩ := isValidBase_iff.mp hg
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

private theorem validBaseSpec_acceptProb (d : ModulusDesc) :
    (validBaseSpec d.p d.q).acceptProb =
      (((validBaseUnits d.p d.q).card : ℕ) : ℝ≥0∞) /
        (2 ^ (validBaseSpec d.p d.q).width : ℕ) := by
  rw [BlockRejectionSpec.acceptProb_eq_tsum_some]
  simp_rw [validBaseSpec_singleLaw_some]
  let validFin : Finset (Fin (2 ^ (validBaseSpec d.p d.q).width)) :=
    Finset.univ.filter fun x => isValidBase d.p d.q x.val = true
  have hN_lt := modulus_lt_two_pow_width d
  have hsupp : ∀ g, (if isValidBase d.p d.q g = true then
      ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ else 0) ≠ 0 →
      g ∈ (validFin.image Fin.val) := by
    intro g hg
    by_cases hv : isValidBase d.p d.q g = true
    · obtain ⟨_, hg_lt, _, _, _, _⟩ := isValidBase_iff.mp hv
      exact Finset.mem_image.mpr ⟨⟨g, lt_trans hg_lt hN_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    · simp [hv] at hg
  rw [tsum_eq_sum (s := validFin.image Fin.val) fun g hg =>
      ite_eq_right fun hv => False.elim (hg (hsupp g (by simp [hv])))]
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
  have hcard : validFin.card = (validBaseUnits d.p d.q).card := validFin_card_eq d
  have hite : ∀ x ∈ validFin,
      (if isValidBase d.p d.q x.val = true then
        ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ := fun x hx => by
    have hv : isValidBase d.p d.q x.val = true := (Finset.mem_filter.mp hx).2
    simp only [hv, ↓reduceIte]
  rw [Finset.sum_congr rfl hite, Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]

private theorem validBaseSpec_rejectProb_le (d : ModulusDesc) :
    (validBaseSpec d.p d.q).rejectProb ≤ (133 / 135 : ℝ≥0∞) := by
  have hN_pos : 0 < modulus d.p d.q := modulus_pos d.prime_p.pos d.prime_q.pos
  have hw_le : 2 ^ (validBaseSpec d.p d.q).width ≤ 2 * modulus d.p d.q := by
    have hpos : 1 ≤ (modulus d.p d.q).size := Nat.size_pos.mpr hN_pos
    have hlow : 2 ^ ((modulus d.p d.q).size - 1) ≤ modulus d.p d.q :=
      Nat.lt_size.mp (by omega)
    calc 2 ^ (validBaseSpec d.p d.q).width
        = 2 ^ (modulus d.p d.q).size := by simp [validBaseSpec, encNat_apply, Nat.size_eq_bits_len]
      _ = 2 * 2 ^ ((modulus d.p d.q).size - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * modulus d.p d.q := Nat.mul_le_mul_left 2 hlow
  have hp := d.two_lt_p
  have hq := d.two_lt_q
  have h1 : 2 * d.p ≤ 3 * (d.p - 1) := by omega
  have h2 : d.p ≤ 3 * (d.p - 2) := by omega
  have h3 : d.q ≤ 3 * (d.q - 2) := by omega
  have hnum0 : 2 * modulus d.p d.q ≤ 27 * ((d.p - 1) * (d.p - 2) * (d.q - 2)) := by
    calc 2 * modulus d.p d.q
        = (2 * d.p) * d.p * d.q := by
            unfold modulus
            ring
      _ ≤ (3 * (d.p - 1)) * (3 * (d.p - 2)) * (3 * (d.q - 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = 27 * ((d.p - 1) * (d.p - 2) * (d.q - 2)) := by ring
  have hnum : 2 * 2 ^ (validBaseSpec d.p d.q).width ≤ 135 * (validBaseUnits d.p d.q).card := by
    calc 2 * 2 ^ (validBaseSpec d.p d.q).width
        ≤ 2 * (2 * modulus d.p d.q) := Nat.mul_le_mul_left 2 hw_le
      _ ≤ 2 * (27 * ((d.p - 1) * (d.p - 2) * (d.q - 2))) := Nat.mul_le_mul_left 2 hnum0
      _ = 27 * (2 * ((d.p - 1) * (d.p - 2) * (d.q - 2))) := by ring
      _ ≤ 27 * (5 * (validBaseUnits d.p d.q).card) :=
          Nat.mul_le_mul_left 27 (two_mul_le_five_mul_card_validBaseUnits d)
      _ = 135 * (validBaseUnits d.p d.q).card := by ring
  have h2w_ne : ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hacc : (2 / 135 : ℝ≥0∞) ≤ (validBaseSpec d.p d.q).acceptProb := by
    rw [validBaseSpec_acceptProb,
      ENNReal.le_div_iff_mul_le (Or.inl h2w_ne) (Or.inl (ENNReal.natCast_ne_top _)),
      ← ENNReal.mul_le_mul_iff_left (by norm_num : (135 : ℝ≥0∞) ≠ 0) (by norm_num),
      mul_assoc, mul_left_comm (2 / 135 : ℝ≥0∞) _ 135,
      ENNReal.div_mul_cancel (by norm_num) (by norm_num), mul_comm _ 135]
    exact_mod_cast (mul_comm _ 2).trans_le hnum
  have hsum := (validBaseSpec d.p d.q).acceptProb_add_rejectProb
  have htop : (validBaseSpec d.p d.q).acceptProb ≠ ⊤ := by
    rw [BlockRejectionSpec.acceptProb]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hone : (1 : ℝ≥0∞) = (133 / 135 : ℝ≥0∞) + 2 / 135 := by
    rw [← ENNReal.add_div]
    norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
  rw [← ENNReal.add_le_add_iff_right htop]
  calc (validBaseSpec d.p d.q).rejectProb + (validBaseSpec d.p d.q).acceptProb
      = 1 := (add_comm _ _).trans hsum
    _ = (133 / 135 : ℝ≥0∞) + 2 / 135 := hone
    _ ≤ (133 / 135 : ℝ≥0∞) + (validBaseSpec d.p d.q).acceptProb := by gcongr

private theorem validBaseSpec_singleLaw_eq_mul (d : ModulusDesc) (g : ℕ) :
    (validBaseSpec d.p d.q).singleLaw (some g) =
      (validBaseSpec d.p d.q).acceptProb *
        ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
          fun u => (u.val : ZMod (modulus d.p d.q)).val) g := by
  rw [validBaseSpec_singleLaw_some, validBaseSpec_acceptProb, PMF.map_apply]
  by_cases hg : isValidBase d.p d.q g = true
  · obtain ⟨_, hg_lt, _, _, _, _⟩ := isValidBase_iff.mp hg
    obtain ⟨u, hu⟩ := exists_unit_of_isValidBase hg
    have hu_val : (u.val : ZMod (modulus d.p d.q)).val = g :=
      (congrArg ZMod.val hu).trans (ZMod.val_natCast_of_lt hg_lt)
    have hu_mem : u ∈ validBaseUnits d.p d.q := by
      rwa [mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt, hu_val]
    have huniq : ∀ u' : validBaseUnits d.p d.q,
        g = (u'.val.val : ZMod (modulus d.p d.q)).val ↔ u' = ⟨u, hu_mem⟩ := fun u' => by
      constructor
      · intro h'
        exact Subtype.ext (Units.ext (ZMod.val_injective _ (h'.symm.trans hu_val.symm)))
      · rintro rfl
        exact hu_val.symm
    rw [tsum_eq_single ⟨u, hu_mem⟩ fun u' hu' => by simp [(huniq u').not.mpr hu']]
    simp only [hg, ↓reduceIte, huniq ⟨u, hu_mem⟩, PMF.uniformOfFintype_apply, Fintype.card_coe]
    have hcard0 : (validBaseUnits d.p d.q).card ≠ 0 := (card_validBaseUnits_pos d).ne'
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr hcard0) (ENNReal.natCast_ne_top _), one_mul]
  · have hno : ∀ u' : validBaseUnits d.p d.q,
        g ≠ (u'.val.val : ZMod (modulus d.p d.q)).val := by
      rintro u' rfl
      exact hg ((mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u'.val).mp u'.property)
    simp [hg, hno]

/-- `sampleValidBase` is within statistical distance `2 ^ (-(n + 1))` of uniform over
`validBaseUnits d.p d.q`. -/
theorem closeTo_sampleValidBase (d : ModulusDesc) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleValidBase n d.p d.q))
      ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
        fun u => (u.val : ZMod (modulus d.p d.q)).val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [sampleValidBase, ProbComp.eval_sampleBlockCapped]
  refine ((validBaseSpec d.p d.q).closeTo_runCapped (validBaseSpec_singleLaw_eq_mul d)
    (fallbackValidBase d.p d.q) (47 * (n + 1))).mono ?_
  have h47 : (133 / 135 : ℝ≥0∞) ^ 47 ≤ (1 / 2 : ℝ≥0∞) := by
    rw [show (133 / 135 : ℝ≥0∞) = ((133 / 135 : ℝ≥0) : ℝ≥0∞) by simp,
      show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; norm_num)
  calc (validBaseSpec d.p d.q).rejectProb ^ (47 * (n + 1))
      ≤ ((133 / 135 : ℝ≥0∞) ^ 47) ^ (n + 1) := by
        rw [← pow_mul]
        exact pow_le_pow_left (validBaseSpec_rejectProb_le d) _
    _ ≤ (1 / 2 : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left h47 _
    _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
        simp [one_div, ENNReal.inv_pow, ENNReal.coe_inv (pow_ne_zero _ two_ne_zero)]

/-- Every base in the support of `sampleValidBase` passes `isValidBase`. -/
theorem isValidBase_of_mem_support_sampleValidBase (d : ModulusDesc) (n : ℕ) {g : ℕ}
    (hg : g ∈ (ProbComp.eval (sampleValidBase n d.p d.q)).support) :
    isValidBase d.p d.q g = true := by
  rw [sampleValidBase, ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    PMF.mem_support_map_iff] at hg
  obtain ⟨o, ho, hget⟩ := hg
  cases o with
  | none =>
    simpa only [Option.getD_none, ← hget] using isValidBase_fallbackValidBase d
  | some a =>
    rw [Option.getD_some] at hget
    subst hget
    rw [PMF.mem_support_iff, BlockRejectionSpec.runTrials_some, validBaseSpec_singleLaw_some] at ho
    by_contra hnv
    simp [hnv] at ho

/-! ### Modulus-driven key generation and homomorphic multiplication -/

/-- Ideal public key distribution induced by a modulus setup distribution `setup`. -/
@[expose] noncomputable def publicKeyLaw (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    PMF (List Bool) := do
  let d ← setup n
  let u ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let N := modulus d.p d.q
  let g := (u.val : ZMod N).val
  let h := powMod N g N
  return publicKeyOf N g h

/-- Probabilistic Okamoto–Uchiyama key generation from a modulus generator `gen`: draws `(p, q)`
from `gen n`, samples a valid unit base `g ← sampleValidBase n d.p d.q`, and outputs keys in the
bitstring format of `OkamotoUchiyama.Concrete`. -/
noncomputable def keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  let g ← sampleValidBase n d.p d.q
  let N := modulus d.p d.q
  let h := powMod N g N
  return (publicKeyOf N g h, secretKeyOf d.p d.q g)

/-- Word-level homomorphic ciphertext multiplication modulo `pkModulus pk`. -/
@[expose] def mulCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  encNat (ofBits ct₁ * ofBits ct₂ % pkModulus pk)

/-! ### Polynomial-time computability and PPT certificates -/

attribute [local fun_prop] computableInPolyTime_powMod

private theorem computableInPolyTime_fallbackValidBase :
    ComputableInPolyTime (fun ⟨p, q⟩ => fallbackValidBase p q)
      (encProd encNat encNat) encNat := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => BinaryGcd.modInv p.1 p.2)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_modInv' (.fst _ _) (.snd _ _)
  have _ : ComputableInPolyTime
      (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => crtCombine t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))) encNat := by
    let h := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat))))
    exact ComputableInPolyTime.crtCombine' h.fst' h.snd'.fst' h.snd'.snd'.fst'
      h.snd'.snd'.snd'.fst' h.snd'.snd'.snd'.snd'
  have hsq : ∀ p : ℕ, p ^ 2 = p * p := sq
  simp only [fallbackValidBase, fallbackBasePSq, fallbackChoice, modulus, hsq]
  realize_ppt

/-- `sampleValidBase` is uniformly strict PPT in `(n, p, q)`. -/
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
  have htrials : ComputableInPolyTime (fun x => 47 * (n x + 1)) input encUnary := by fun_prop
  have hwidth : ComputableInPolyTime (fun x => (validBaseSpec (p x) (q x)).width) input encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp hmod
  have hatt : ComputableInPolyTime (fun pair : α × List Bool =>
      (validBaseSpec (p pair.1) (q pair.1)).attempt pair.2)
      (encProd input encBits) (encOption encNat) := by
    have _ : ComputableInPolyTime (fun x => p x) input encNat := hp
    have _ : ComputableInPolyTime (fun x => q x) input encNat := hq
    have _ : ComputableInPolyTime (fun ⟨p', q', g'⟩ => isValidBase p' q' g')
        (encProd encNat (encProd encNat encNat)) encBool :=
      computableInPolyTime_isValidBase (by fun_prop) (by fun_prop) (by fun_prop)
    dsimp only [validBaseSpec]
    realize_ppt
  have hfb : ComputableInPolyTime (fun x => fallbackValidBase (p x) (q x)) input encNat :=
    computableInPolyTime_fallbackValidBase.comp (hp.prod hq)
  exact isPPTOn_sampleBlockCapped htrials hwidth hatt hfb

/-- `keyGenFromModulus gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGenFromModulus {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGenFromModulus gen) := by
  have hd : ComputableInPolyTime ModulusDesc.toPair encModulusDesc (encProd encNat encNat) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime ModulusDesc.p encModulusDesc encNat := hd.fst'
  have _ : ComputableInPolyTime ModulusDesc.q encModulusDesc encNat := hd.snd'
  have _ : IsPPTOn (encProd encUnary encModulusDesc) encNat
      (fun x : ℕ × ModulusDesc => sampleValidBase x.1 x.2.p x.2.q) :=
    isPPTOn_sampleValidBase (.fst _ _) (hd.fst'.comp (.snd _ _)) (hd.snd'.comp (.snd _ _))
  unfold keyGenFromModulus
  simp only [modulus, sq, publicKeyOf, secretKeyOf]
  realize_ppt

/-- `mulCiphertexts` is computable in polynomial time. -/
theorem computableInPolyTime_mulCiphertexts :
    ComputableInPolyTime (fun (pk, ct₁, ct₂) => mulCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  realize_ppt [mulCiphertexts, pkModulus]

/-! ### Support characterization, closeness, correctness, and homomorphism -/

/-- Every key pair in the support of `keyGenFromModulus gen n` arises from a modulus in `gen n`
and a valid base `g`. -/
theorem exists_of_mem_support_keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    {keys : List Bool × List Bool}
    (h : keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support) :
    ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ g : ℕ,
      isValidBase d.p d.q g = true ∧
      keys = (publicKeyOf (modulus d.p d.q) g
        (powMod (modulus d.p d.q) g (modulus d.p d.q)), secretKeyOf d.p d.q g) := by
  rw [keyGenFromModulus, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨d, hd, hg_bind⟩ := h
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hg_bind
  obtain ⟨g, hg, hkeys⟩ := hg_bind
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
  exact ⟨d, hd, g, isValidBase_of_mem_support_sampleValidBase d n hg, hkeys⟩

/-- The public-key marginal of `keyGenFromModulus gen n` is within `2 ^ (-(n + 1))` of
`publicKeyLaw`. -/
theorem closeTo_keyGenFromModulus_publicKeyLaw (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    CloseTo ((ProbComp.eval (keyGenFromModulus gen n)).map Prod.fst)
      (publicKeyLaw (fun k => ProbComp.eval (gen k)) n)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hlhs : (ProbComp.eval (keyGenFromModulus gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (sampleValidBase n d.p d.q)).map fun g =>
          let N := modulus d.p d.q
          publicKeyOf N g (powMod N g N) := by
    simp only [keyGenFromModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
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

private theorem natCast_encryptNat_eq {p q : ℕ} [NeZero (modulus p q)] (g m r : ℕ) :
    ((powMod (modulus p q) g m *
        powMod (modulus p q) (powMod (modulus p q) g (modulus p q)) r %
        modulus p q : ℕ) : ZMod (modulus p q)) =
    enc p q (g : ZMod (modulus p q))
      (publicH p q (g : ZMod (modulus p q))) m r := by
  have hN : modulus p q ≠ 0 := NeZero.ne _
  rw [ZMod.natCast_mod, Nat.cast_mul, natCast_powMod hN, natCast_powMod hN,
    natCast_powMod hN, enc, publicH]

private theorem decryptNat_validBase (d : ModulusDesc) {g c : ℕ}
    (hg : isValidBase d.p d.q g = true) (hcN : c < modulus d.p d.q)
    (hcop : Nat.Coprime c (modulus d.p d.q)) :
    decryptNat d.p d.q g c = some (dec d.p d.q (g : ZMod (modulus d.p d.q))
      (c : ZMod (modulus d.p d.q))).val :=
  decryptNat_eq d.prime_p d.two_lt_p d.two_lt_q d.ne_pq hg hcN hcop

private theorem coprime_encryptNat_of_isValidBase {p q g : ℕ}
    (hg : isValidBase p q g = true) (m r : ℕ) :
    Nat.Coprime (powMod (modulus p q) g m *
      powMod (modulus p q) (powMod (modulus p q) g (modulus p q)) r % modulus p q)
      (modulus p q) :=
  have hgcop : Nat.Coprime g (modulus p q) := (isValidBase_iff.mp hg).2.2.1
  (ZMod.coprime_mod_iff_coprime _ _).mpr
    ((coprime_powMod hgcop m).mul_left (coprime_powMod (coprime_powMod hgcop _) r))

private theorem unpack_keyGenFromModulus {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support) :
    ∃ d : ModulusDesc, ∃ g : ℕ, isValidBase d.p d.q g = true ∧
      isValidOUPublicKey
        (publicKeyOf (modulus d.p d.q) g (powMod (modulus d.p d.q) g (modulus d.p d.q))) = true ∧
      keys.1 = publicKeyOf (modulus d.p d.q) g (powMod (modulus d.p d.q) g (modulus d.p d.q)) ∧
      keys.2 = secretKeyOf d.p d.q g := by
  obtain ⟨d, _, g, hg, hk⟩ := exists_of_mem_support_keyGenFromModulus gen n hkeys
  exact ⟨d, g, hg, isValidOUPublicKey_of_isValidBase d.prime_p d.prime_q d.two_lt_p d.two_lt_q hg,
    congrArg Prod.fst hk, congrArg Prod.snd hk⟩

/-- Every ciphertext in the support of `encrypt` under a `keyGenFromModulus` key decrypts exactly
to `some (encNat m)` whenever `m < skPrimeP keys.2`. -/
theorem decrypt_encrypt_keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n m : ℕ)
    {keys : List Bool × List Bool} {ct : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support)
    (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support)
    (hm : m < skPrimeP keys.2) :
    decrypt keys.2 ct = some (encNat m) := by
  obtain ⟨d, g, hg, hpk, hk1, hk2⟩ := unpack_keyGenFromModulus hkeys
  rw [hk1] at hct
  rw [hk2] at hm ⊢
  obtain ⟨r, _, _, rfl⟩ := exists_of_mem_support_encrypt hpk hct
  simp only [skPrimeP_secretKeyOf] at hm
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have hNpos : 0 < modulus d.p d.q := modulus_pos d.prime_p.pos d.prime_q.pos
  simp only [decrypt, secretKeyOf, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decryptNat_validBase d hg (Nat.mod_lt _ hNpos) (coprime_encryptNat_of_isValidBase hg m r),
    Option.map_some, natCast_encryptNat_eq,
    dec_enc d.prime_q.pos (validKey_of_isValidBase d.prime_p hg) m r, ZMod.val_natCast_of_lt hm]

/-- Exact probabilistic decryption correctness: encrypting and decrypting any message `m` smaller
than every prime `d.p` in the support of `gen n` equals `PMF.pure (some (encNat m))`. -/
theorem eval_decrypt_encrypt_keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n m : ℕ)
    (hm : ∀ d ∈ (ProbComp.eval (gen n)).support, m < d.p) :
    ProbComp.eval (do
      let keys ← keyGenFromModulus gen n
      let ct ← encrypt n keys.1 m
      return decrypt keys.2 ct) = PMF.pure (some (encNat m)) := by
  rw [ProbComp.eval_bind, ← PMF.bind_const (ProbComp.eval (keyGenFromModulus gen n))
    (PMF.pure (some (encNat m)))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  obtain ⟨d, hd, _, _, hkeys_eq⟩ := exists_of_mem_support_keyGenFromModulus gen n hkeys
  have hm_sk : m < skPrimeP keys.2 := hkeys_eq ▸ by simpa using hm d hd
  rw [ProbComp.eval_bind, ← PMF.bind_const (ProbComp.eval (encrypt n keys.1 m))
    (PMF.pure (some (encNat m)))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  rw [ProbComp.eval_pure, decrypt_encrypt_keyGenFromModulus gen n m hkeys hct hm_sk]

/-- Additive homomorphism: multiplying two ciphertexts modulo `N` sums their plaintexts modulo
`p`. -/
theorem decrypt_mulCiphertexts (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    {keys : List Bool × List Bool} {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support)
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 m₂)).support) :
    decrypt keys.2 (mulCiphertexts keys.1 ct₁ ct₂) =
      some (encNat ((m₁ + m₂) % skPrimeP keys.2)) := by
  obtain ⟨d, g, hg, hpk, hk1, hk2⟩ := unpack_keyGenFromModulus hkeys
  rw [hk1] at hct₁ hct₂ ⊢
  rw [hk2]
  obtain ⟨r₁, _, _, rfl⟩ := exists_of_mem_support_encrypt hpk hct₁
  obtain ⟨r₂, _, _, rfl⟩ := exists_of_mem_support_encrypt hpk hct₂
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have hNpos : 0 < modulus d.p d.q := modulus_pos d.prime_p.pos d.prime_q.pos
  have hcop := (ZMod.coprime_mod_iff_coprime _ _).mpr
    ((coprime_encryptNat_of_isValidBase hg m₁ r₁).mul_left
      (coprime_encryptNat_of_isValidBase hg m₂ r₂))
  simp only [decrypt, mulCiphertexts, secretKeyOf, publicKeyOf, pkModulus,
    undelimit_encProd, dropDelimited_encProd, ofBits_encNat, skPrimeP,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decryptNat_validBase d hg (Nat.mod_lt _ hNpos) hcop, Option.map_some, ZMod.natCast_mod,
    Nat.cast_mul, natCast_encryptNat_eq, natCast_encryptNat_eq,
    dec_mul_enc d.prime_q.pos (validKey_of_isValidBase d.prime_p hg) m₁ m₂ r₁ r₂,
    ← Nat.cast_add, ZMod.val_natCast]

end Cslib.Crypto.OkamotoUchiyama
