/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Scheme
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests and Instantiations for Word-Level Boneh–Boyen (`BB1`) Selective-ID IBE

Tests `Cslib.Crypto.BonehBoyenIBE.Scheme` and `Cslib.Crypto.BonehBoyenIBE.Security` on the
shared prime-field pairing fixture of `CslibFrontierTests.Crypto.Pairing`:

1. **Concrete `FullDecodablePairingGroupFamily` (`bbFullDecodablePairing`):**
   `primeDecodablePairing` with the canonical decoder `primeDecode` on `G₁` and `GT` as well.
2. **Concrete `ZMod 7` execution (`bb1Word_zmod7_correct_and_boundaries`):** `bb1WordDecrypt`
   recovers the message under the matching identity, returns a different message under a wrong
   identity, and rejects a tampered ciphertext, a tampered secret key and a non-canonical identity
   word.
3. **Asymptotic instantiation (`bb1WordIBE_ibeSelectiveOn_bertrand`):** `bb1WordIBE_ibeSelectiveOn`
   on the Bertrand primes `bertrandPrime`, conditional on `DecisionBDH` there. The assumption is
   false for these groups (a discrete logarithm is read off the encoding), so this checks only
   that the hypotheses of the theorem can be discharged.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.FullDecodablePairingGroupFamily
open Cslib.Probability Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.Pairing
open scoped NNReal ENNReal

/-- Concrete `FullDecodablePairingGroupFamily` over `primeFields` (`ZMod p` for `G₀`, `G₁`, and
`GT`) with the canonical binary word decoder `primeDecode` on all three groups. -/
private abbrev bbFullDecodablePairing : FullDecodablePairingGroupFamily where
  toDecodablePairingGroupFamily := primeDecodablePairing
  decode₁ := primeDecode
  decode₁_encode := primeDecode_encode
  encode_eq_of_decode₁_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem₁ := computableInPolyTime_primeIsElem
  decodeT := primeDecode
  decodeT_encode := primeDecode_encode
  encode_eq_of_decodeT_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElemT := computableInPolyTime_primeIsElem

private theorem exists_bertrandPrime (n : ℕ) :
    ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

/-- The least prime `p` with `2 ^ n < p ≤ 2 * 2 ^ n`, as group parameters at security parameter
`n`. -/
private noncomputable def bertrandPrime (n : ℕ) : bbFullDecodablePairing.G₀.Desc :=
  ⟨Nat.find (exists_bertrandPrime n), (Nat.find_spec (exists_bertrandPrime n)).1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (bbFullDecodablePairing.G₀.encDesc (bertrandPrime n)).length := by
  refine (PolynomiallyBounded.id.add (PolynomiallyBounded.const 2)).mono
    (Filter.Eventually.of_forall fun n => ?_)
  have hle : (bertrandPrime n).val ≤ 2 * 2 ^ n := (Nat.find_spec (exists_bertrandPrime n)).2.2
  have hlt : (bertrandPrime n).val < 2 ^ (n + 2) := by
    have hpow : 0 < 2 ^ n := Nat.one_le_two_pow
    calc (bertrandPrime n).val ≤ 2 * 2 ^ n := hle
      _ < 2 * 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 2) := by ring
  change ((bertrandPrime n).val.bits).length ≤ n + 2
  have hlen := @Nat.size_eq_bits_len (bertrandPrime n).val
  rw [hlen]
  exact Nat.size_le.mpr hlt

/-- The master key pair of the `ZMod 7` checks: exponents `α = 2`, `β = 4`, `δ = 5`. -/
private def bb1ZMod7Keys : List Bool × List Bool := bbFullDecodablePairing.bb1SetupWords d7 2 4 5

/-- The identity key of the identity `id` under `bb1ZMod7Keys`, with exponent `r = 6`. -/
private def bb1ZMod7SK (id : ℕ) : List Bool :=
  bbFullDecodablePairing.bb1KeyGenWords d7 bb1ZMod7Keys.2 (Nat.bits id) 6

/-- The encryption of `5 : ZMod 7` to the identity `3` under `bb1ZMod7Keys`, with exponent
`s = 3`. -/
private def bb1ZMod7CT : List Bool :=
  bbFullDecodablePairing.bb1EncryptWords d7 bb1ZMod7Keys.1 (Nat.bits 3)
    (bbFullDecodablePairing.GT.encode d7 (5 : ZMod d7.val)) 3

private theorem primeSMul_bits (p : PrimeDesc) (a : ℕ) (x : ZMod p.val) :
    primeSMul (p, a, x.val.bits) = ((a : ZMod p.val) * x).val.bits :=
  primeFields.smul_encode p a x

private theorem primeAdd_bits (p : PrimeDesc) (x y : ZMod p.val) :
    primeAdd (p, x.val.bits, y.val.bits) = (x + y).val.bits :=
  primeFields.add_encode p x y

private theorem primePairEncoded_bits (p : PrimeDesc) (u v : ZMod p.val) :
    primePairEncoded (p, u.val.bits, v.val.bits) = (u * v).val.bits := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp [primePairEncoded, ZMod.val_mul]

private theorem bb1ZMod7Keys_eq :
    bb1ZMod7Keys =
      (bb1EncMPK ((2 : ZMod 7).val.bits, (2 : ZMod 7).val.bits, (5 : ZMod 7).val.bits,
        (5 : ZMod 7).val.bits, (1 : ZMod 7).val.bits),
      bb1EncMSK ((1 : ZMod 7).val.bits, (2 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7Keys, bb1SetupWords]
  simp only [primeSMul_bits, primePairEncoded_bits]
  rfl

private theorem bb1ZMod7SK_match_eq :
    bb1ZMod7SK 3 = bb1EncSK ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7SK, bb1ZMod7Keys_eq]
  simp only [bb1KeyGenWords, bb1DecMSK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7SK_wrong_eq :
    bb1ZMod7SK 4 = bb1EncSK ((2 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7SK, bb1ZMod7Keys_eq]
  simp only [bb1KeyGenWords, bb1DecMSK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7CT_eq :
    bb1ZMod7CT =
      bb1EncCT ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7CT, bb1ZMod7Keys_eq]
  simp only [bb1EncryptWords, bb1DecMPK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1Word_zmod7_decrypt_val (d₀ d₁ : ZMod 7) :
    bbFullDecodablePairing.bb1WordDecrypt d7
      (bb1EncSK (d₀.val.bits, d₁.val.bits))
      (bb1EncCT ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) =
      some (1 + (7 - 1 : ZMod 7) * (d₀ * 3) + d₁ * 5 : ZMod 7).val.bits := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  have h0 : primeDecodablePairing.isElem₀ (d7, d₀.val.bits) = true :=
    bbFullDecodablePairing.isElem₀_encode d7 d₀
  have h1 : primeDecodablePairing.isElem₀ (d7, d₁.val.bits) = true :=
    bbFullDecodablePairing.isElem₀_encode d7 d₁
  have hT : bbFullDecodablePairing.isElemT (d7, (ZMod.val (1 : ZMod 7)).bits) = true :=
    bbFullDecodablePairing.isElemT_encode d7 1
  have h13 : bbFullDecodablePairing.isElem₁ (d7, (ZMod.val (3 : ZMod 7)).bits) = true :=
    bbFullDecodablePairing.isElem₁_encode d7 3
  have h15 : bbFullDecodablePairing.isElem₁ (d7, (ZMod.val (5 : ZMod 7)).bits) = true :=
    bbFullDecodablePairing.isElem₁_encode d7 5
  dsimp only [bb1WordDecrypt]
  simp only [bb1DecSK.decode_enc, bb1DecCT.decode_enc, beq_self_eq_true,
    h0, h1, hT, h13, h15, Bool.and_self, ↓reduceIte,
    primePairEncoded_bits, primeSMul_bits, primeAdd_bits]
  rw [show ((7 - 1 : ℕ) : ZMod 7) = (7 - 1 : ZMod 7) by decide]

/-- Concrete `ZMod 7` tests for word-level `BB1`, on keys and a ciphertext computed by the
scheme's own `bb1SetupWords`, `bb1KeyGenWords` and `bb1EncryptWords`: matching-identity decryption
succeeds, wrong identity fails to recover `m`, and tampered ciphertexts / secret keys /
non-canonical identity words are rejected. -/
private theorem bb1Word_zmod7_correct_and_boundaries :
    let mW := bbFullDecodablePairing.GT.encode d7 (5 : ZMod d7.val)
    let skMatch := bb1ZMod7SK 3
    let skWrong := bb1ZMod7SK 4
    let ct := bb1ZMod7CT
    bbFullDecodablePairing.bb1WordDecrypt d7 skMatch ct = some mW ∧
    bbFullDecodablePairing.bb1WordDecrypt d7 skWrong ct ≠ some mW ∧
    bbFullDecodablePairing.bb1WordDecrypt d7 skMatch (ct ++ [true]) = none ∧
    bbFullDecodablePairing.bb1WordDecrypt d7 (skMatch ++ [false]) ct = none ∧
    bb1IsValidId bbFullDecodablePairing.toPairingGroupFamily d7 [false, false] = false ∧
    bb1IsValidId bbFullDecodablePairing.toPairingGroupFamily d7 (Nat.bits 3) = true := by
  dsimp only
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7SK_match_eq, bb1ZMod7SK_wrong_eq, bb1ZMod7CT_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bb1Word_zmod7_decrypt_val, show (1 + (7 - 1 : ZMod 7) * (4 * 3) + 6 * 5 : ZMod 7) = 5
      by decide]
  · rw [bb1Word_zmod7_decrypt_val, show (1 + (7 - 1 : ZMod 7) * (2 * 3) + 6 * 5 : ZMod 7) = 4
      by decide]
    intro h
    have hval := congrArg ofBits (Option.some.inj h)
    simp only [ofBits_bits] at hval
    revert hval; decide
  · have hct : bb1EncCT ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
        (5 : ZMod 7).val.bits) ++ [true] =
        bb1EncCT ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
          (5 : ZMod 7).val.bits ++ [true]) := by
      simp [bb1EncCT, encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₁ (d7, (5 : ZMod 7).val.bits ++ [true]) = false := by
      simp only [isElem₁, toDecodableG₁, DecodablePrimeOrderGroupFamily.isElem, primeDecode]
      decide
    rw [hct, bb1WordDecrypt, bb1DecSK.decode_enc, bb1DecCT.decode_enc]
    simp only [hbad, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · have hsk : bb1EncSK ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) ++ [false] =
        bb1EncSK ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits ++ [false]) := by
      simp [bb1EncSK, encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₀ (d7, (6 : ZMod 7).val.bits ++ [false]) = false := by
      simp only [DecodablePairingGroupFamily.isElem₀, DecodablePairingGroupFamily.toDecodableG₀,
        DecodablePrimeOrderGroupFamily.isElem, primeDecode]
      decide
    rw [hsk, bb1WordDecrypt, bb1DecSK.decode_enc, bb1DecCT.decode_enc]
    simp only [hbad, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [bb1IsValidId]; decide
  · simp only [bb1IsValidId]; decide

/-- Conditional asymptotic selective-ID security instantiation for word-level `BB1` on
`bbFullDecodablePairing` at `bertrandPrime`. -/
private theorem bb1WordIBE_ibeSelectiveOn_bertrand
    (hDBDH : bbFullDecodablePairing.DecisionBDH fun n => PMF.pure (bertrandPrime n)) :
    Encryption.IBESelectiveOn (bbFullDecodablePairing.bb1Valid bertrandPrime) encBits
      (bbFullDecodablePairing.bb1WordIBE bertrandPrime) :=
  bbFullDecodablePairing.bb1WordIBE_ibeSelectiveOn hDBDH
    polynomiallyBounded_bertrandPrime

end CslibFrontierTests.Crypto.BonehBoyenIBESecurity
