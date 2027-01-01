/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Paillier encryption

Paillier's public-key encryption scheme ([KatzLindell2020], Construction 15.11, locator not
verified) over a modulus generator `gen` that outputs valid descriptions `(p, q)` of balanced
moduli `N = p * q`:

* key generation draws `(p, q) ← gen n` and outputs the public key `N` and the secret key
  `⟨N, φ(N)⟩`;
* encryption of `m` draws a unit `r` modulo `N` and outputs `c = (1 + N) ^ m * r ^ N mod N ^ 2`;
* decryption validates canonical secret-key and ciphertext encodings together with
  `1 < N`, `gcd(N, t) = 1`, `c < N ^ 2`, and `gcd(c, N) = 1`, and outputs
  `some (((c ^ φ(N) mod N ^ 2) - 1) / N * φ(N)⁻¹ mod N)` (or `none` on invalid inputs).

Decryption is correct because raising `c` to the power `φ(N)` removes the randomness and leaves
`1 + m * φ(N) * N` modulo `N ^ 2`. Multiplying two ciphertexts modulo `N ^ 2` preserves plaintext
addition under decryption modulo `N`.

The randomness `r` is drawn by capped fair-bit rejection sampling (`sampleNontrivialUnitMod`)
over `3 * (n + 1)` blocks of `|N|` bits accepting nontrivial units `1 < r < N` with
`gcd(r, N) = 1` (falling back to `N - 1` when `2 < N` and `1` otherwise), after validating
`validModulusKey pk` (failing closed to `pure []` on malformed, `N ≤ 1`, or trailing-`false`
padded keys). Thus every supported ciphertext for a balanced modulus `N ≥ 15` uses a nontrivial
unit `1 < r < N` coprime to `N`, excluding the unblinded `r = 1` ciphertext while keeping
decryption exact on the entire support. Decryption computes `φ(N)⁻¹ mod N` as
`φ(N) ^ (φ(N) - 1) mod N`, which is the inverse by Euler's theorem because `gcd(N, φ(N)) = 1`.
Modular exponentiation is square-and-multiply.

The modulus generator is a parameter: validity of its outputs is part of their type, and its
efficiency is a hypothesis of the polynomial-time statements. Constructing such a generator is not
part of this file.

## Main definitions

* `Cslib.Crypto.Paillier.validModulusKey`: canonical public-key predicate (`encNat N = pk ∧ 1 < N`).
* `Cslib.Crypto.Paillier.sampleNontrivialUnitMod`: capped fair-bit rejection sampler for
  nontrivial units `1 < r < N` coprime to `N`.
* `Cslib.Crypto.Paillier.validCiphertext`: canonical unit ciphertext predicate modulo `N ^ 2`.
* `Cslib.Crypto.Paillier.keyGen`, `Cslib.Crypto.Paillier.encrypt`, `Cslib.Crypto.Paillier.decrypt`:
  the Paillier scheme on binary words (`decrypt` returns `Option (List Bool)`).
* `Cslib.Crypto.Paillier.addCiphertexts`: validated multiplication of canonical unit ciphertexts
  modulo `N ^ 2` (returning `[]` on invalid inputs).

## Main results

* `Cslib.Crypto.Paillier.ciphertext_lt`, `Cslib.Crypto.Paillier.coprime_ciphertext`: range and
  coprimality invariants of `ciphertext`.
* `Cslib.Crypto.Paillier.decryptNat_eq`: decryption correctness on natural numbers.
* `Cslib.Crypto.Paillier.validCiphertext_encNat`: `encNat` encodes unit residues below `N ^ 2` to
  valid ciphertexts.
* `Cslib.Crypto.Paillier.decrypt_eq_none_iff`, `Cslib.Crypto.Paillier.decrypt_encNat`: exact
  rejection characterization and evaluation of word-level `decrypt`.
* `Cslib.Crypto.Paillier.addCiphertexts_eq_nil_iff`,
  `Cslib.Crypto.Paillier.addCiphertexts_encNat`: exact rejection characterization and evaluation of
  `addCiphertexts`.
* `Cslib.Crypto.Paillier.isPPTOn_keyGen`, `Cslib.Crypto.Paillier.isPPTOn_encrypt`,
  `Cslib.Crypto.Paillier.computableInPolyTime_decrypt`,
  `Cslib.Crypto.Paillier.computableInPolyTime_addCiphertexts`: key generation and encryption are
  uniform strict PPT, and decryption and homomorphic addition are polynomial-time.
* `Cslib.Crypto.Paillier.closeTo_sampleNontrivialUnitMod`: `5 / 2 ^ n` statistical closeness of
  `sampleNontrivialUnitMod` to uniform units on `(ZMod N)ˣ` for `n`-bit balanced moduli.
* `Cslib.Crypto.Paillier.not_mem_support_encrypt_one`: unblinded `r = 1` ciphertexts never lie in
  the support of `encrypt` for any balanced modulus.
* `Cslib.Crypto.Paillier.decrypt_encrypt`: perfect correctness.
* `Cslib.Crypto.Paillier.decrypt_addCiphertexts`: preservation of plaintext addition under
  decryption (the first condition of [KatzLindell2020], Definition 15.14).

## Scope and limitations

* `decrypt_addCiphertexts` establishes preservation of plaintext addition under decryption,
  corresponding to the first condition of [KatzLindell2020], Definition 15.14. It does not
  establish the second condition (equality of the multiplied-encryption distribution with fresh
  encryptions of the sum), which is generally false for the implemented capped nontrivial-unit
  sampler: fresh encryption of `0` excludes `r = 1` (so `encNat 1` has zero mass), while
  multiplying two independent encryptions of `0` places `encNat 1` in support whenever
  `r₁ * r₂ ≡ 1 (mod N)` (for example `r₁ = 2`, `r₂ = 18` at `N = 35`). The scheme at a fixed
  modulus with exactly uniform randomness, in `CslibFrontier.Crypto.Computational.Paillier.Finite`,
  satisfies both conditions. `CslibFrontier.Crypto.Computational.Paillier.Statistical` bounds the
  statistical distance for the implemented word algorithms by `10 / 2 ^ n` when both modulus
  factors have at least `n` bits. The IND-CPA reduction ([KatzLindell2020], Theorem 15.13, locator
  not verified) is in `CslibFrontier.Crypto.Computational.Paillier.Security`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Construction 15.11 and Example 15.12 (locators not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Arithmetic on natural numbers -/

/-- The Paillier ciphertext `(1 + N) ^ m * r ^ N mod N ^ 2` ([KatzLindell2020],
Construction 15.11, locator not verified). -/
def ciphertext (N m r : ℕ) : ℕ := powMod (N ^ 2) (1 + N) m * powMod (N ^ 2) r N % N ^ 2

/-- Paillier decryption of `c` with modulus `N` and totient `t` ([KatzLindell2020],
Construction 15.11, locator not verified): validates `1 < N`, `N.Coprime t`, `c < N ^ 2`, and
`c.Coprime N`, returning `some (((c ^ t mod N ^ 2) - 1) / N * t⁻¹ mod N)` where `t⁻¹ mod N` is
computed as `t ^ (t - 1) mod N`, or `none` if validation fails. -/
def decryptNat (N t c : ℕ) : Option ℕ :=
  if 1 < N ∧ N.Coprime t ∧ c < N ^ 2 ∧ c.Coprime N then
    some ((powMod (N ^ 2) c t - 1) / N * powMod N t (t - 1) % N)
  else
    none

/-- Exact rejection characterization for `decryptNat`. -/
theorem decryptNat_eq_none_iff {N t c : ℕ} :
    decryptNat N t c = none ↔ ¬ (1 < N ∧ N.Coprime t ∧ c < N ^ 2 ∧ c.Coprime N) := by
  unfold decryptNat
  split_ifs with h <;> simp [h]

/-- Every `ciphertext N m r` lies strictly below `N ^ 2` when `N ≠ 0`. -/
theorem ciphertext_lt {N : ℕ} (hN : N ≠ 0) (m r : ℕ) : ciphertext N m r < N ^ 2 :=
  Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero hN) 2)

/-- Every `ciphertext N m r` is coprime to `N` whenever `r` is coprime to `N`. -/
theorem coprime_ciphertext {N m r : ℕ} (hr : r.Coprime N) :
    (ciphertext N m r).Coprime N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [ciphertext, powMod]
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have h1 : ciphertext N m r ≡ (1 + N) ^ m * r ^ N [MOD N ^ 2] := by
    simpa only [ciphertext, powMod_of_ne_zero hN2] using
      (Nat.mod_modEq _ (N ^ 2)).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
  have h2 : (1 + N) ^ m * r ^ N ≡ 1 ^ m * r ^ N [MOD N] :=
    ((by simp [Nat.ModEq] : 1 + N ≡ 1 [MOD N]).pow m).mul_right _
  have hmod : ciphertext N m r % N = r ^ N % N := by
    simpa only [Nat.ModEq, one_pow, one_mul] using
      (h1.of_dvd (dvd_pow_self N two_ne_zero)).trans h2
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hr.pow_left N

/-- A Paillier ciphertext is `(1 + N) ^ m * r ^ N` modulo `N ^ 2`. -/
theorem natCast_ciphertext {N : ℕ} (hN : N ≠ 0) (m r : ℕ) :
    (ciphertext N m r : ZMod (N ^ 2)) = (1 + N) ^ m * (r : ZMod (N ^ 2)) ^ N := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  simp only [ciphertext, powMod_of_ne_zero hN2, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]

/-- Word-level `ciphertext N m r` equals the canonical natural representative of the algebraic
group-homomorphism product `oneAddPowHom N (ofAdd m) * powSelfHom N r` in `(ZMod (N ^ 2))ˣ`. -/
theorem ciphertext_eq_val (N : ℕ) [NeZero N] (m r : ℕ) (hr : r.Coprime N) :
    ciphertext N m r =
      ((oneAddPowHom N (.ofAdd (m : ZMod N)) *
        powSelfHom N (ZMod.unitOfCoprime r hr) : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val := by
  have h : (ciphertext N m r : ZMod (N ^ 2)) =
      (oneAddPowHom N (.ofAdd (m : ZMod N)) *
        powSelfHom N (ZMod.unitOfCoprime r hr) : (ZMod (N ^ 2))ˣ) := by
    rw [natCast_ciphertext (NeZero.ne N)]
    simp only [oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast, ← oneAddUnit_pow_mod,
      powSelfHom_apply, Units.val_mul, Units.val_pow_eq_pow_val, coe_oneAddUnit, coe_liftUnit,
      ZMod.coe_unitOfCoprime, ← ZMod.natCast_pow_self_mod]
  rw [← h, ZMod.val_natCast]
  simp only [ciphertext, Nat.mod_mod]

/-- Correctness of Paillier decryption ([KatzLindell2020], Construction 15.11, locator not
verified; source audit tracked in #6060): if `c < N ^ 2` satisfies
`c ≡ (1 + N) ^ m * r ^ N (mod N ^ 2)` for some `r` coprime to `N`, and `gcd(N, φ(N)) = 1`, then
decryption with the totient `φ(N)` returns `some (m mod N)`. -/
theorem decryptNat_eq {N c m r : ℕ} (hN : 1 < N) (hcop : N.Coprime N.totient)
    (hlt : c < N ^ 2) (hr : r.Coprime N)
    (hc : (c : ZMod (N ^ 2)) = (1 + N) ^ m * (r : ZMod (N ^ 2)) ^ N) :
    decryptNat N N.totient c = some (m % N) := by
  have hN0 : N ≠ 0 := by lia
  -- Raising `c` to the power `φ(N)` leaves `1 + (m * φ(N) mod N) * N`.
  have hpow : c ^ N.totient % N ^ 2 = 1 + m * N.totient % N * N := by
    rw [← ZMod.val_one_add_natCast_mul hN, ← one_add_pow_mul_pow_pow_totient m hr, ← hc,
      ← Nat.cast_pow, ZMod.val_natCast]
  have hc_cop : c.Coprime N := by
    have hmod : c ^ N.totient % N = 1 := by
      have hm := congrArg (· % N) hpow
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self N two_ne_zero), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hN] at hm
    have hpow_cop : (c ^ N.totient).Coprime N := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_one_left]
    exact (Nat.coprime_pow_left_iff (Nat.totient_pos.mpr (by lia)) c N).mp hpow_cop
  -- `φ(N) ^ (φ(N) - 1)` inverts `φ(N)` modulo `N`, by Euler's theorem.
  have heuler : (N.totient : ZMod N) ^ N.totient = 1 := by
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime N.totient hcop.symm))
  rw [decryptNat, ite_eq_left ⟨hN, hcop, hlt, hc_cop⟩]
  refine congrArg some ?_
  rw [powMod_of_ne_zero (pow_ne_zero 2 hN0), powMod_of_ne_zero hN0, hpow,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (show 0 < N by lia),
    ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow]
  calc (m : ZMod N) * N.totient * (N.totient : ZMod N) ^ (N.totient - 1)
      = m * (N.totient : ZMod N) ^ (N.totient - 1 + 1) := by rw [pow_succ]; ring
    _ = m := by rw [Nat.sub_add_cancel (Nat.totient_pos.mpr (by lia)), heuler, mul_one]

/-! ### The scheme on binary words -/

/-- Paillier key generation ([KatzLindell2020], Construction 15.11, locator not verified; source
audit tracked in #6060) over a modulus generator `gen`: draw `(p, q) ← gen n` and output the public
key `N = p * q` and the secret key `⟨N, φ(N)⟩`, with `φ(N) = (p - 1) * (q - 1)`. -/
noncomputable def keyGen (gen : ℕ → ProbComp Desc) (n : ℕ) : ProbComp (List Bool × List Bool) :=
  do
  let d ← gen n
  return (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))

/-- Canonical public-key validation: `pk` is the canonical `encNat` encoding of an integer
`N > 1` (`encNat (ofBits pk) = pk ∧ 1 < ofBits pk`). -/
def validModulusKey (pk : List Bool) : Bool :=
  let N := ofBits pk
  (encNat N == pk) && decide (1 < N)

/-- Exact characterization of `validModulusKey`. -/
theorem validModulusKey_eq_true_iff {pk : List Bool} :
    validModulusKey pk = true ↔ encNat (ofBits pk) = pk ∧ 1 < ofBits pk := by
  simp only [validModulusKey, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- `validModulusKey` on a canonically encoded natural `encNat N`. -/
theorem validModulusKey_encNat (N : ℕ) : validModulusKey (encNat N) = decide (1 < N) := by
  simp [validModulusKey]

/-- Capped fair-bit rejection sampler for nontrivial units `{r ∈ (ZMod N)ˣ | 1 < r}` at security
parameter `n`: runs `3 * (n + 1)` independent `(encNat N).length`-bit blocks testing
`1 < r ∧ r < N ∧ r.Coprime N`, falling back to `N - 1` when `2 < N` (which is itself a nontrivial
unit strictly between `1` and `N`) and `1` otherwise. -/
noncomputable def sampleNontrivialUnitMod (n N : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped
    (natPredRejectionSpec (encNat N).length (fun r => decide (1 < r ∧ r < N ∧ r.Coprime N)))
    (if 2 < N then N - 1 else 1) (3 * (n + 1))

/-- Paillier encryption ([KatzLindell2020], Construction 15.11, locator not verified; source audit
tracked in #6060) of `m` under the public key `pk = encNat N`: validates `validModulusKey pk`
(failing closed to `pure []` on malformed, `N ≤ 1`, or trailing-`false` padded keys), draws a
nontrivial unit `r ← sampleNontrivialUnitMod n N`, and outputs `encNat (ciphertext N m r)`. -/
noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) :=
  if validModulusKey pk then do
    let N := ofBits pk
    let r ← sampleNontrivialUnitMod n N
    return encNat (ciphertext N m r)
  else
    pure []

/-- Whether `ct` is the canonical `encNat` encoding of a unit residue strictly below `N ^ 2`
(`encNat (ofBits ct) = ct`, `0 < ofBits ct < N ^ 2`, and `(ofBits ct).Coprime N`). -/
def validCiphertext (N : ℕ) (ct : List Bool) : Bool :=
  let c := ofBits ct
  (encNat c == ct) && decide (0 < c ∧ c < N ^ 2 ∧ c.Coprime N)

/-- Exact characterization of `validCiphertext`. -/
theorem validCiphertext_eq_true_iff {N : ℕ} {ct : List Bool} :
    validCiphertext N ct = true ↔
      encNat (ofBits ct) = ct ∧ 0 < ofBits ct ∧ ofBits ct < N ^ 2 ∧ (ofBits ct).Coprime N := by
  simp only [validCiphertext, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- Any residue `c < N ^ 2` coprime to `N > 1` encodes via `encNat` to a valid ciphertext. -/
theorem validCiphertext_encNat {N c : ℕ} (hN : 1 < N) (hlt : c < N ^ 2) (hcop : c.Coprime N) :
    validCiphertext N (encNat c) = true := by
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_left] at hcop
    omega
  rw [validCiphertext_eq_true_iff]
  simp only [ofBits_encNat, true_and]
  exact ⟨hc0, hlt, hcop⟩

/-- Paillier decryption ([KatzLindell2020], Construction 15.11, locator not verified; source audit
tracked in #6060) of `ct` under the secret key `sk = ⟨N, φ(N)⟩`: enforces canonical
`encProd encNat encNat` secret-key framing and canonical `encNat` ciphertext encoding before
delegating to `decryptNat`. -/
def decrypt (sk ct : List Bool) : Option (List Bool) :=
  let N := ofBits (undelimit sk)
  let t := ofBits (dropDelimited sk)
  if (encProd encNat encNat (N, t) == sk) && (encNat (ofBits ct) == ct) then
    (decryptNat N t (ofBits ct)).map encNat
  else
    none

/-- Homomorphic addition: multiply two validated canonical unit ciphertexts modulo `N ^ 2` under a
canonical public key `pk = encNat N`, returning `[]` if `pk`, `ct₁`, or `ct₂` is invalid. -/
def addCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  let N := ofBits pk
  if (encNat N == pk) && validCiphertext N ct₁ && validCiphertext N ct₂ then
    encNat (ofBits ct₁ * ofBits ct₂ % N ^ 2)
  else
    []

/-! ### Efficiency -/

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_gcd'

/-- Squaring is computable in polynomial time. -/
theorem computableInPolyTime_sq {α : Type} {input : α ↪ List Bool} {N : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) :
    ComputableInPolyTime (fun a => N a ^ 2) input encNat := by
  simpa only [sq] using ComputableInPolyTime.binary_mul' hN hN

/-- `ciphertext` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_ciphertext {α : Type} {input : α ↪ List Bool} {N m r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hm : ComputableInPolyTime m input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => ciphertext (N a) (m a) (r a)) input encNat := by
  realize_ppt [ciphertext]

/-- `decryptNat` is computable in polynomial time. -/
theorem computableInPolyTime_decryptNat {α : Type} {input : α ↪ List Bool} {N t c : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (ht : ComputableInPolyTime t input encNat)
    (hc : ComputableInPolyTime c input encNat) :
    ComputableInPolyTime (fun a => decryptNat (N a) (t a) (c a)) input
      (encSilentOption encNat) := by
  realize_ppt [decryptNat, Nat.Coprime]

/-- Forgetting validity does not change the encoding of a description. -/
private theorem computableInPolyTime_val :
    ComputableInPolyTime (Subtype.val : Desc → ℕ × ℕ) encDesc (encProd encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_encNat_bits {α : Type} {input : α ↪ List Bool} {m : α → ℕ}
    (hm : ComputableInPolyTime m input encNat) :
    ComputableInPolyTime (fun a => (encNat (m a) : List Bool)) input encBits :=
  hm.encoding_comp

private theorem computableInPolyTime_encProd_encNat_bits {α : Type} {input : α ↪ List Bool}
    {a b : α → ℕ} (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat) :
    ComputableInPolyTime (fun x => (encProd encNat encNat (a x, b x) : List Bool)) input
      encBits :=
  (ha.prod hb).encoding_comp

attribute [local fun_prop] computableInPolyTime_decryptNat computableInPolyTime_val
  computableInPolyTime_encNat_bits computableInPolyTime_encProd_encNat_bits

/-- `validModulusKey` is computable in polynomial time. -/
theorem computableInPolyTime_validModulusKey {α : Type} {input : α ↪ List Bool}
    {pk : α → List Bool} (hpk : ComputableInPolyTime pk input encBits) :
    ComputableInPolyTime (fun a => validModulusKey (pk a)) input encBool := by
  realize_ppt [validModulusKey]

/-- `sampleNontrivialUnitMod` is uniformly strict PPT. -/
theorem isPPTOn_sampleNontrivialUnitMod {α : Type} {input : α ↪ List Bool}
    {n N : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hN : ComputableInPolyTime N input encNat) :
    IsPPTOn input encNat (fun x => sampleNontrivialUnitMod (n x) (N x)) := by
  refine isPPTOn_sampleBlockCapped (by realize_ppt) (by realize_ppt [natPredRejectionSpec]) ?_
    (by realize_ppt)
  refine ComputableInPolyTime.ite (by realize_ppt) ?_ (.const none)
  exact ComputableInPolyTime.ite (by realize_ppt [Nat.Coprime])
    ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)

/-- `keyGen gen` is uniformly strict PPT whenever the modulus generator `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp Desc} (hgen : IsPPTOn encUnary encDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  realize_ppt [keyGen, BalancedModulus.Desc.modulus, BalancedModulus.Desc.totient]

/-- `encrypt` is uniformly strict PPT. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  unfold encrypt
  refine IsPPTOn.ite (computableInPolyTime_validModulusKey (by realize_ppt)) ?_ (by realize_ppt)
  refine IsPPTOn.bind_with (isPPTOn_sampleNontrivialUnitMod ?_ ?_) ?_
  · realize_ppt
  · realize_ppt
  · realize_ppt

/-- `decrypt` is computable in polynomial time. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
  realize_ppt [decrypt]

/-- `addCiphertexts` is computable in polynomial time. -/
theorem computableInPolyTime_addCiphertexts :
    ComputableInPolyTime
      (fun ⟨pk, ct₁, ct₂⟩ => addCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  realize_ppt [addCiphertexts, validCiphertext, Nat.Coprime]

/-! ### Correctness and the additive homomorphism -/

/-- Exact rejection characterization for word-level `decrypt`. -/
theorem decrypt_eq_none_iff {sk ct : List Bool} :
    decrypt sk ct = none ↔
      ¬ (encProd encNat encNat (ofBits (undelimit sk), ofBits (dropDelimited sk)) = sk ∧
        encNat (ofBits ct) = ct ∧
        1 < ofBits (undelimit sk) ∧
        (ofBits (undelimit sk)).Coprime (ofBits (dropDelimited sk)) ∧
        ofBits ct < ofBits (undelimit sk) ^ 2 ∧
        (ofBits ct).Coprime (ofBits (undelimit sk))) := by
  dsimp only [decrypt]
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [Option.map_eq_none_iff, decryptNat_eq_none_iff, h.1, h.2, true_and]
  · simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h
    refine ⟨fun _ h' => h h'.1 h'.2.1, fun _ => rfl⟩

/-- Evaluation of `decrypt` on canonically encoded `(N, t)` and `c`. -/
theorem decrypt_encNat (N t c : ℕ) :
    decrypt (encProd encNat encNat (N, t)) (encNat c) = (decryptNat N t c).map encNat := by
  simp only [decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]

/-- Exact rejection characterization for `addCiphertexts`. -/
theorem addCiphertexts_eq_nil_iff {pk ct₁ ct₂ : List Bool} :
    addCiphertexts pk ct₁ ct₂ = [] ↔
      ¬ (encNat (ofBits pk) = pk ∧ validCiphertext (ofBits pk) ct₁ = true ∧
        validCiphertext (ofBits pk) ct₂ = true) := by
  dsimp only [addCiphertexts]
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨_, hv₁⟩, hv₂⟩
    rw [validCiphertext_eq_true_iff] at hv₁ hv₂
    have hN1 : 1 < ofBits pk := by
      by_contra hle
      have : ofBits pk ^ 2 ≤ 1 := by nlinarith
      omega
    have hprod_cop : (ofBits ct₁ * ofBits ct₂ % ofBits pk ^ 2).Coprime (ofBits pk) := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec,
        Nat.mod_mod_of_dvd _ (dvd_pow_self (ofBits pk) two_ne_zero), ← Nat.gcd_rec, Nat.gcd_comm]
      exact hv₁.2.2.2.mul_left hv₂.2.2.2
    have hne0 : ofBits ct₁ * ofBits ct₂ % ofBits pk ^ 2 ≠ 0 := fun h0 => by
      rw [h0, Nat.coprime_zero_left] at hprod_cop
      omega
    have hne_nil : encNat (ofBits ct₁ * ofBits ct₂ % ofBits pk ^ 2) ≠ [] := fun hnil =>
      hne0 (encNat.injective (hnil.trans (by rfl : [] = encNat 0)))
    simp only [hne_nil, false_iff, not_not]
    exact ⟨‹encNat (ofBits pk) = pk›, validCiphertext_eq_true_iff.mpr hv₁,
      validCiphertext_eq_true_iff.mpr hv₂⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, not_and, and_assoc] at h ⊢
    exact ⟨fun _ => h, fun _ => trivial⟩

/-- Evaluation of `addCiphertexts` on a canonical `encNat` public key and unit ciphertexts below
`N ^ 2`. -/
theorem addCiphertexts_encNat {N c₁ c₂ : ℕ}
    (h₁_lt : c₁ < N ^ 2) (h₁_cop : c₁.Coprime N)
    (h₂_lt : c₂ < N ^ 2) (h₂_cop : c₂.Coprime N) :
    addCiphertexts (encNat N) (encNat c₁) (encNat c₂) = encNat (c₁ * c₂ % N ^ 2) := by
  rcases lt_or_ge 1 N with hN | hN
  · simp only [addCiphertexts, ofBits_encNat, beq_self_eq_true,
      validCiphertext_encNat hN h₁_lt h₁_cop, validCiphertext_encNat hN h₂_lt h₂_cop,
      Bool.and_self, ↓reduceIte]
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · omega
    · obtain rfl : c₁ = 0 := by omega
      obtain rfl : c₂ = 0 := by omega
      decide

/-- Key pairs in the support of `keyGen gen n` come from a valid description. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d : Desc, keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨d, _, rfl⟩ := hkeys
  exact ⟨d, rfl⟩

/-- `encrypt` on an invalid public key deterministically fails closed to `pure []`. -/
theorem encrypt_of_validModulusKey_false (n : ℕ) {pk : List Bool}
    (hpk : validModulusKey pk = false) (m : ℕ) :
    encrypt n pk m = pure [] := by
  simp [encrypt, hpk]

/-- Every output in the support of `sampleNontrivialUnitMod n N` is coprime to `N`. -/
theorem coprime_of_mem_support_sampleNontrivialUnitMod {n N r : ℕ}
    (hr : r ∈ (ProbComp.eval (sampleNontrivialUnitMod n N)).support) :
    r.Coprime N := by
  rw [sampleNontrivialUnitMod, ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    PMF.mem_support_map_iff] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  cases o with
  | none =>
    split_ifs with h2
    · have hN : N = (N - 1) + 1 := by omega
      conv_rhs => rw [hN]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    · exact Nat.coprime_one_left N
  | some a =>
    rw [BlockRejectionSpec.runTrials, PMF.mem_support_map_iff] at ho
    obtain ⟨w, _, hw⟩ := ho
    exact (decide_eq_true_eq.mp (pred_of_decodeTrials_natPredRejectionSpec_eq_some hw)).2.2

/-- For `2 < N`, every output in the support of `sampleNontrivialUnitMod n N` is a nontrivial unit
strictly between `1` and `N`. -/
theorem nontrivial_of_mem_support_sampleNontrivialUnitMod {n N r : ℕ} (hN : 2 < N)
    (hr : r ∈ (ProbComp.eval (sampleNontrivialUnitMod n N)).support) :
    1 < r ∧ r < N ∧ r.Coprime N := by
  rw [sampleNontrivialUnitMod, ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    PMF.mem_support_map_iff] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  cases o with
  | none =>
    simp only [Option.getD_none, hN, ↓reduceIte]
    have hEq : N = (N - 1) + 1 := by omega
    refine ⟨by omega, by omega, ?_⟩
    conv_rhs => rw [hEq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  | some a =>
    rw [BlockRejectionSpec.runTrials, PMF.mem_support_map_iff] at ho
    obtain ⟨w, _, hw⟩ := ho
    exact decide_eq_true_eq.mp (pred_of_decodeTrials_natPredRejectionSpec_eq_some hw)

/-- Ciphertexts in the support of `encrypt n (encNat N) m` (for nonzero `N`) are
`encNat (ciphertext N m r)` for some `r` coprime to `N`. -/
theorem exists_of_mem_support_encrypt {n N m : ℕ} [NeZero N] {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat N) m)).support) :
    ∃ r : ℕ, r.Coprime N ∧ ct = encNat (ciphertext N m r) := by
  by_cases hN : 1 < N
  · simp only [encrypt, validModulusKey_encNat, hN, decide_true, ↓reduceIte, ofBits_encNat,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hct
    obtain ⟨r, hr, rfl⟩ := hct
    exact ⟨r, coprime_of_mem_support_sampleNontrivialUnitMod hr, rfl⟩
  · have hN1 : N = 1 := by
      have := NeZero.pos N
      omega
    subst hN1
    simp only [encrypt, validModulusKey_encNat, lt_self_iff_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    refine ⟨1, Nat.coprime_one_left 1, hct.trans ?_⟩
    simp only [ciphertext, one_pow, Nat.mod_one]
    rfl

/-- For `2 < N`, every ciphertext in the support of `encrypt n (encNat N) m` is
`encNat (ciphertext N m r)` for a nontrivial unit `1 < r < N` coprime to `N`. -/
theorem exists_nontrivial_of_mem_support_encrypt {n N m : ℕ} (hN : 2 < N) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat N) m)).support) :
    ∃ r : ℕ, 1 < r ∧ r < N ∧ r.Coprime N ∧ ct = encNat (ciphertext N m r) := by
  have h1 : 1 < N := by omega
  simp only [encrypt, validModulusKey_encNat, h1, decide_true, ↓reduceIte, ofBits_encNat,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hct
  obtain ⟨r, hr, rfl⟩ := hct
  obtain ⟨hr1, hrN, hcop⟩ := nontrivial_of_mem_support_sampleNontrivialUnitMod hN hr
  exact ⟨r, hr1, hrN, hcop, rfl⟩

private theorem four_le_factors (d : Desc) : 4 ≤ d.p ∧ 4 ≤ d.q := by
  have hp2 := d.property.two_lt_fst
  have hq2 := d.property.two_lt_snd
  have hne := d.property.fst_ne_snd
  have hsz := d.property.size_eq
  have h3 (a b : ℕ) (ha : 2 < a) (hb : 2 < b) (hab : a ≠ b) (hs : a.size = b.size) : 4 ≤ a := by
    by_contra hlt
    have ha3 : a = 3 := by omega
    have hsb : b.size = 2 := by rw [← hs, ha3]; decide
    have hb4 : b < 4 := Nat.size_le.mp (le_of_eq hsb)
    omega
  exact ⟨h3 d.p d.q hp2 hq2 hne hsz, h3 d.q d.p hq2 hp2 hne.symm hsz.symm⟩

/-- For every balanced modulus `d`, the unblinded `r = 1` ciphertext
`encNat (ciphertext d.modulus m 1)` never lies in the support of `encrypt n (encNat d.modulus) m`.
-/
theorem not_mem_support_encrypt_one (d : Desc) (n m : ℕ) :
    encNat (ciphertext d.modulus m 1) ∉
      (ProbComp.eval (encrypt n (encNat d.modulus) m)).support := by
  intro hct
  have h2 : 2 < d.modulus := by
    have := four_le_factors d
    change 2 < d.p * d.q
    nlinarith
  obtain ⟨r, hr1, hrN, hcop, heq⟩ := exists_nontrivial_of_mem_support_encrypt h2 hct
  have hcEq : ciphertext d.modulus m 1 = ciphertext d.modulus m r := encNat.injective heq
  have hcast : (ciphertext d.modulus m 1 : ZMod (d.modulus ^ 2)) =
      (ciphertext d.modulus m r : ZMod (d.modulus ^ 2)) := congrArg Nat.cast hcEq
  have hu : unitsEquiv d.modulus d.coprime_totient (Multiplicative.ofAdd (m : ZMod d.modulus), 1) =
      unitsEquiv d.modulus d.coprime_totient
        (Multiplicative.ofAdd (m : ZMod d.modulus), ZMod.unitOfCoprime r hcop) := by
    apply Units.ext
    change ((oneAddPowHom d.modulus (Multiplicative.ofAdd (m : ZMod d.modulus)) *
        powSelfHom d.modulus 1 : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)) =
      ((oneAddPowHom d.modulus (Multiplicative.ofAdd (m : ZMod d.modulus)) *
        powSelfHom d.modulus (ZMod.unitOfCoprime r hcop) : (ZMod (d.modulus ^ 2))ˣ) :
        ZMod (d.modulus ^ 2))
    rw [natCast_ciphertext (NeZero.ne d.modulus) m 1,
      natCast_ciphertext (NeZero.ne d.modulus) m r] at hcast
    simpa only [Units.val_mul, oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
      ← oneAddUnit_pow_mod, Units.val_pow_eq_pow_val, coe_oneAddUnit, powSelfHom_apply,
      coe_liftUnit, ZMod.coe_unitOfCoprime, ← ZMod.natCast_pow_self_mod, map_one, Units.val_one,
      Nat.cast_one, one_pow] using hcast
  have hrUnit : (1 : (ZMod d.modulus)ˣ) = ZMod.unitOfCoprime r hcop :=
    (Prod.mk.inj ((unitsEquiv d.modulus d.coprime_totient).injective hu)).2
  have hval := congrArg (fun u : (ZMod d.modulus)ˣ => (u : ZMod d.modulus).val) hrUnit
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  rw [Units.val_one, ZMod.val_one d.modulus, ZMod.coe_unitOfCoprime,
    ZMod.val_natCast_of_lt hrN] at hval
  omega

/-! ### Statistical closeness of `sampleNontrivialUnitMod` to uniform units -/

private def nontrivialUnits (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  Finset.univ.erase 1

private theorem nontrivialUnits_card (d : Desc) :
    (nontrivialUnits d.modulus).card = d.totient - 1 := by
  rw [nontrivialUnits, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card_units_eq_totient, d.totient_eq]

private theorem nontrivialUnits_nonempty (d : Desc) : Nonempty (nontrivialUnits d.modulus) := by
  have ⟨hp4, hq4⟩ := four_le_factors d
  have hp1 : 3 ≤ d.p - 1 := by omega
  have hq1 : 3 ≤ d.q - 1 := by omega
  have hpos : 0 < (nontrivialUnits d.modulus).card := by
    rw [nontrivialUnits_card, Desc.totient]
    have : 9 ≤ (d.p - 1) * (d.q - 1) := by nlinarith
    omega
  exact ⟨⟨(Finset.card_pos.mp hpos).choose, (Finset.card_pos.mp hpos).choose_spec⟩⟩

private theorem nontrivialUnits_injOn (N : ℕ) [NeZero N] :
    Set.InjOn (fun u : (ZMod N)ˣ => u.val.val) (nontrivialUnits N) :=
  fun _ _ _ _ huv => Units.ext (ZMod.val_injective N huv)

private theorem nontrivialUnits_lt_two_pow (N : ℕ) [NeZero N] :
    ∀ u ∈ nontrivialUnits N, u.val.val < 2 ^ (encNat N).length := fun u _ => by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact lt_trans u.val.val_lt (Nat.lt_size_self N)

private theorem nontrivialUnitPred_iff_mem {N : ℕ} [NeZero N] (hN : 1 < N) (r : ℕ) :
    decide (1 < r ∧ r < N ∧ r.Coprime N) = true ↔
      ∃ u ∈ nontrivialUnits N, u.val.val = r := by
  have : Fact (1 < N) := ⟨hN⟩
  simp only [decide_eq_true_eq, nontrivialUnits]
  constructor
  · rintro ⟨hr1, hrN, hcop⟩
    refine ⟨ZMod.unitOfCoprime r hcop, Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩, ?_⟩
    · have hv := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N).val) heq
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hrN, Units.val_one, ZMod.val_one N] at hv
      omega
    · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hrN]
  · rintro ⟨u, hu, rfl⟩
    have hne : u ≠ 1 := (Finset.mem_erase.mp hu).1
    have hcop := ZMod.val_coe_unit_coprime u
    have hne0 : u.val.val ≠ 0 := fun h0 => hN.ne' ((Nat.coprime_zero_left _).mp (h0 ▸ hcop))
    have hne1 : u.val.val ≠ 1 := fun h1 => hne (Units.ext (by
      rw [← ZMod.natCast_zmod_val u.val, h1, Nat.cast_one, Units.val_one]))
    exact ⟨by omega, u.val.val_lt, hcop⟩

private def nontrivialUnitSpec (N : ℕ) : BlockRejectionSpec ℕ :=
  natPredRejectionSpec (encNat N).length (fun r => decide (1 < r ∧ r < N ∧ r.Coprime N))

private theorem rejectProb_nontrivialUnitSpec_le (d : Desc) :
    (nontrivialUnitSpec d.modulus).rejectProb ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hsz : 1 ≤ d.modulus.size := Nat.size_pos.mpr (NeZero.pos d.modulus)
  have hpow_le : 2 ^ (d.modulus.size - 1) ≤ d.modulus := Nat.lt_size.mp (Nat.sub_lt hsz one_pos)
  have ⟨hp4, hq4⟩ := four_le_factors d
  have h2tot : d.modulus ≤ 2 * (d.totient - 1) := by
    zify [show 1 ≤ d.p by omega, show 1 ≤ d.q by omega,
      Nat.mul_pos (by omega : 0 < d.p - 1) (by omega : 0 < d.q - 1)]
    nlinarith
  refine rejectProb_natPredRejectionSpec_le (nontrivialUnits_injOn d.modulus)
    (nontrivialUnits_lt_two_pow d.modulus) (nontrivialUnitPred_iff_mem d.one_lt_modulus)
    (k := 4) (by norm_num) ?_
  rw [encNat_apply, Nat.size_eq_bits_len, nontrivialUnits_card, ← Nat.sub_add_cancel hsz, pow_succ']
  omega

private theorem closeTo_nontrivialUnits_units (d : Desc) :
    letI : Nonempty (nontrivialUnits d.modulus) := nontrivialUnits_nonempty d
    CloseTo ((PMF.uniformOfFintype (nontrivialUnits d.modulus)).map Subtype.val)
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ) ((d.modulus.totient : ℝ≥0∞)⁻¹) := by
  let _ : Nonempty (nontrivialUnits d.modulus) := nontrivialUnits_nonempty d
  have hsdiff : (Finset.univ \ nontrivialUnits d.modulus : Finset (ZMod d.modulus)ˣ) = {1} := by
    ext x
    simp [nontrivialUnits]
  rw [closeTo_iff_ofReal_dist_le, Probability.PMF.uniformOfFintype_finset_map_val,
    show PMF.uniformOfFintype (ZMod d.modulus)ˣ =
      PMF.uniformOfFinset Finset.univ Finset.univ_nonempty from rfl,
    Probability.PMF.dist_uniformOfFinset_of_card_le (Finset.nonempty_coe_sort.mp inferInstance)
      Finset.univ_nonempty (Finset.card_le_univ _), hsdiff, Finset.card_singleton, Nat.cast_one,
    Finset.card_univ, ZMod.card_units_eq_totient, one_div,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))),
    ENNReal.ofReal_natCast]

/-- For every balanced modulus `d : Desc` whose primes have at least `n` bits,
`sampleNontrivialUnitMod n d.modulus` is within `5 / 2 ^ n` statistical distance (`CloseTo`) of a
uniform unit in `(ZMod d.modulus)ˣ`. -/
theorem closeTo_sampleNontrivialUnitMod (d : Desc) (n : ℕ) (hn : n ≤ d.p.size) :
    CloseTo (ProbComp.eval (sampleNontrivialUnitMod n d.modulus))
      ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u => u.val.val)
      ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let _ : Nonempty (nontrivialUnits d.modulus) := nontrivialUnits_nonempty d
  have hsingle := singleLaw_natPredRejectionSpec_eq_mul (nontrivialUnits_injOn d.modulus)
    (nontrivialUnits_lt_two_pow d.modulus) (nontrivialUnitPred_iff_mem d.one_lt_modulus)
  have hpow : (nontrivialUnitSpec d.modulus).rejectProb ^ (3 * (n + 1)) ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [pow_mul, ← one_div_pow, ENNReal.coe_pow]
    refine pow_le_pow_left ((pow_le_pow_left (rejectProb_nontrivialUnitSpec_le d) 3).trans ?_) _
    rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hcap : CloseTo (ProbComp.eval (sampleNontrivialUnitMod n d.modulus))
      ((PMF.uniformOfFintype (nontrivialUnits d.modulus)).map fun u => u.val.val.val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [sampleNontrivialUnitMod, ProbComp.eval_sampleBlockCapped]
    exact ((nontrivialUnitSpec d.modulus).closeTo_runCapped hsingle _ (3 * (n + 1))).mono hpow
  have htot_ge : 2 ^ n ≤ d.modulus.totient := by
    have ⟨hp4, hq4⟩ := four_le_factors d
    rw [← d.totient_eq, Desc.totient]
    cases n with
    | zero => exact Nat.mul_pos (by omega) (by omega)
    | succ m =>
      have hm : 2 ^ m ≤ d.p := Nat.lt_size.mp hn
      have h2p : 2 * d.p ≤ (d.p - 1) * (d.q - 1) := by
        zify [show 1 ≤ d.p by omega, show 1 ≤ d.q by omega]
        nlinarith
      rw [pow_succ']
      omega
  have hsum : ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) + (d.modulus.totient : ℝ≥0∞)⁻¹ ≤
      ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have h1 : ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_le_coe]
      exact div_le_div_of_nonneg_left zero_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    have h2 : (d.modulus.totient : ℝ≥0∞)⁻¹ ≤ ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, one_div,
        ENNReal.coe_pow, ENNReal.coe_ofNat]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast htot_ge)
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hmap : CloseTo
      ((PMF.uniformOfFintype (nontrivialUnits d.modulus)).map fun u => u.val.val.val)
      ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u => u.val.val)
      ((d.modulus.totient : ℝ≥0∞)⁻¹) := by
    simpa only [PMF.map_comp, Function.comp_def] using
      (closeTo_nontrivialUnits_units d).map (fun u : (ZMod d.modulus)ˣ => u.val.val)
  exact (hcap.trans hmap).mono hsum

/-- Perfect correctness of Paillier encryption ([KatzLindell2020], Construction 15.11, locator not
verified; source audit tracked in #6060): for every key pair in the support of `keyGen gen n`,
every message `m < N`, and every ciphertext `ct` in the support of `encrypt n pk m`, decryption
returns `some (encNat m)`. -/
theorem decrypt_encrypt {gen : ℕ → ProbComp Desc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m : ℕ} (hm : m < ofBits keys.1)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = some (encNat m) := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hm hct ⊢
  obtain ⟨r, hr, hct_eq⟩ := exists_of_mem_support_encrypt hct
  rw [hct_eq, decrypt_encNat, d.totient_eq, decryptNat_eq d.one_lt_modulus d.coprime_totient
    (ciphertext_lt (NeZero.ne _) m r) hr (natCast_ciphertext (NeZero.ne _) m r),
    Nat.mod_eq_of_lt hm, Option.map_some]

/-- **Preservation of plaintext addition under decryption** ([KatzLindell2020], Definition 15.14
and the discussion of Paillier encryption that follows it): for every key pair in the support of
`keyGen gen n` and ciphertexts `ct₁`, `ct₂` in the supports of `encrypt n pk m₁` and
`encrypt n pk m₂`, the product `addCiphertexts pk ct₁ ct₂` decrypts to `some ((m₁ + m₂) mod N)`.

Note: [KatzLindell2020], Definition 15.14 additionally requires equality of the
multiplied-ciphertext distribution with fresh encryptions of the sum. That distribution clause is
not established here (and fails for the capped nontrivial-unit sampler: fresh encryption of `0`
excludes `r = 1` so `encNat 1` has zero mass, whereas multiplying two independent encryptions of
`0` hits `encNat 1` with positive probability whenever `r₁ * r₂ ≡ 1 (mod N)`). The fixed-modulus
scheme in `CslibFrontier.Crypto.Computational.Paillier.Finite` satisfies it
(`Cslib.Crypto.eval_mul_paillierEncrypt`). For the word algorithm,
`Cslib.Crypto.Paillier.closeTo_addCiphertexts` in `Paillier.Statistical` bounds the statistical
distance by `10 / 2 ^ n` when both modulus factors have at least `n` bits. -/
theorem decrypt_addCiphertexts {gen : ℕ → ProbComp Desc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 m₂)).support) :
    decrypt keys.2 (addCiphertexts keys.1 ct₁ ct₂) =
      some (encNat ((m₁ + m₂) % ofBits keys.1)) := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hct₁ hct₂ ⊢
  obtain ⟨r₁, hr₁, hct₁_eq⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, hr₂, hct₂_eq⟩ := exists_of_mem_support_encrypt hct₂
  have hN : d.modulus ≠ 0 := NeZero.ne _
  rw [hct₁_eq, hct₂_eq, addCiphertexts_encNat (ciphertext_lt hN m₁ r₁)
    (coprime_ciphertext hr₁) (ciphertext_lt hN m₂ r₂) (coprime_ciphertext hr₂),
    decrypt_encNat, d.totient_eq, decryptNat_eq (m := m₁ + m₂) d.one_lt_modulus d.coprime_totient
      (Nat.mod_lt _ (pow_pos (NeZero.pos d.modulus) 2)) (Nat.Coprime.mul_left hr₁ hr₂) ?_,
    Option.map_some]
  rw [ZMod.natCast_mod, Nat.cast_mul, natCast_ciphertext hN, natCast_ciphertext hN]
  push_cast
  ring

end Cslib.Crypto.Paillier
