/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests and Instantiations for Word-Level Boneh–Boyen (`BB1`) Selective-ID IBE

Tests `Cslib.Crypto.BonehBoyenIBE.Scheme` and `Cslib.Crypto.BonehBoyenIBE.Security` on the
prime-field pairing fixture of `CslibFrontierTests.Crypto.PrimeFieldGroups`:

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

public section

namespace CslibFrontierTests.Crypto.BonehBoyenIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.FullDecodablePairingGroupFamily
open Cslib.Probability Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal ENNReal

/-- Concrete `FullDecodablePairingGroupFamily` over `primeFields` (`ZMod p` for `G₀`, `G₁`, and
`GT`) with the canonical binary word decoder `primeDecode` on all three groups. -/
abbrev bbFullDecodablePairing : FullDecodablePairingGroupFamily where
  toDecodablePairingGroupFamily := primeDecodablePairing
  decode₁ := primeDecode
  decode₁_encode := primeDecode_encode
  encode_eq_of_decode₁_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem₁ := computableInPolyTime_primeIsElem
  decodeT := primeDecode
  decodeT_encode := primeDecode_encode
  encode_eq_of_decodeT_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElemT := computableInPolyTime_primeIsElem

abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

theorem exists_bertrandPrime (n : ℕ) :
    ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

noncomputable def bertrandPrime (n : ℕ) : bbFullDecodablePairing.G₀.Desc :=
  ⟨Nat.find (exists_bertrandPrime n), (Nat.find_spec (exists_bertrandPrime n)).1⟩

theorem polynomiallyBounded_bertrandPrime :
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

def bb1ZMod7SK (α β δ id r : ZMod d7.val) : List Bool :=
  let g₀W := bbFullDecodablePairing.G₀.encode d7 (bbFullDecodablePairing.G₀.generator d7)
  let g₁₀W := bbFullDecodablePairing.G₀.smul (d7, α.val, g₀W)
  let h₀W := bbFullDecodablePairing.G₀.smul (d7, δ.val, g₀W)
  let msk₀W := bbFullDecodablePairing.G₀.smul (d7, β.val, g₁₀W)
  let d₀W := bbFullDecodablePairing.G₀.add (d7, msk₀W,
    bbFullDecodablePairing.G₀.smul (d7, r.val,
      bbFullDecodablePairing.G₀.add (d7,
        bbFullDecodablePairing.G₀.smul (d7, id.val, g₁₀W), h₀W)))
  let d₁W := bbFullDecodablePairing.G₀.smul (d7, r.val, g₀W)
  encProd encBits encBits (d₀W, d₁W)

def bb1ZMod7CT (α β δ id s m : ZMod d7.val) : List Bool :=
  let g₀W := bbFullDecodablePairing.G₀.encode d7 (bbFullDecodablePairing.G₀.generator d7)
  let g₁W := bbFullDecodablePairing.G₁.encode d7 (bbFullDecodablePairing.G₁.generator d7)
  let g₁₁W := bbFullDecodablePairing.G₁.smul (d7, α.val, g₁W)
  let h₁W := bbFullDecodablePairing.G₁.smul (d7, δ.val, g₁W)
  let e₁₂W := bbFullDecodablePairing.pairEncoded
    (d7, bbFullDecodablePairing.G₀.smul (d7, β.val, g₀W), g₁₁W)
  let mW := bbFullDecodablePairing.GT.encode d7 m
  let c₀W := bbFullDecodablePairing.GT.add (d7, mW,
    bbFullDecodablePairing.GT.smul (d7, s.val, e₁₂W))
  let c₁W := bbFullDecodablePairing.G₁.smul (d7, s.val, g₁W)
  let c₂W := bbFullDecodablePairing.G₁.smul (d7, s.val,
    bbFullDecodablePairing.G₁.add (d7,
      bbFullDecodablePairing.G₁.smul (d7, id.val, g₁₁W), h₁W))
  encProd encBits (encProd encBits encBits) (c₀W, c₁W, c₂W)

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

private theorem bb1ZMod7SK_match_eq :
    bb1ZMod7SK 2 4 5 3 6 =
      encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7SK]
  simp only [primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7SK_wrong_eq :
    bb1ZMod7SK 2 4 5 4 6 =
      encProd encBits encBits ((2 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7SK]
  simp only [primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7CT_eq :
    bb1ZMod7CT 2 4 5 3 3 5 = encProd encBits (encProd encBits encBits)
      ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
      (5 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7CT]
  simp only [primeSMul_bits, primeAdd_bits, primePairEncoded_bits]
  rfl

private theorem bb1Word_zmod7_decrypt_val (d₀ d₁ : ZMod 7) :
    bbFullDecodablePairing.bb1WordDecrypt d7
      (encProd encBits encBits (d₀.val.bits, d₁.val.bits))
      (encProd encBits (encProd encBits encBits)
        ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) =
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
  simp only [(Decoder.bits.pair Decoder.bits).decode_enc,
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc, beq_self_eq_true,
    h0, h1, hT, h13, h15, Bool.and_self, ↓reduceIte,
    primePairEncoded_bits, primeSMul_bits, primeAdd_bits]
  rw [show ((7 - 1 : ℕ) : ZMod 7) = (7 - 1 : ZMod 7) by decide]

/-- Concrete `ZMod 7` tests for word-level `BB1`: matching-identity decryption succeeds, wrong
identity fails to recover `m`, and tampered ciphertexts / secret keys / non-canonical identity
words are rejected. -/
theorem bb1Word_zmod7_correct_and_boundaries :
    let mW := bbFullDecodablePairing.GT.encode d7 (5 : ZMod d7.val)
    let skMatch := bb1ZMod7SK 2 4 5 3 6
    let skWrong := bb1ZMod7SK 2 4 5 4 6
    let ct := bb1ZMod7CT 2 4 5 3 3 5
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
  · have hct : encProd encBits (encProd encBits encBits) ((1 : ZMod 7).val.bits,
        (3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits) ++ [true] =
        encProd encBits (encProd encBits encBits) ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
          (5 : ZMod 7).val.bits ++ [true]) := by
      simp [encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₁ (d7, (5 : ZMod 7).val.bits ++ [true]) = false := by
      simp only [isElem₁, toDecodableG₁, DecodablePrimeOrderGroupFamily.isElem, primeDecode]
      decide
    rw [hct, bb1WordDecrypt, (Decoder.bits.pair Decoder.bits).decode_enc,
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc]
    simp only [hbad, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · have hsk : encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) ++ [false] =
        encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits ++ [false]) := by
      simp [encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₀ (d7, (6 : ZMod 7).val.bits ++ [false]) = false := by
      simp only [DecodablePairingGroupFamily.isElem₀, DecodablePairingGroupFamily.toDecodableG₀,
        DecodablePrimeOrderGroupFamily.isElem, primeDecode]
      decide
    rw [hsk, bb1WordDecrypt, (Decoder.bits.pair Decoder.bits).decode_enc,
      (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc]
    simp only [hbad, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [bb1IsValidId]; decide
  · simp only [bb1IsValidId]; decide

/-- Conditional asymptotic selective-ID security instantiation for word-level `BB1` on
`bbFullDecodablePairing` at `bertrandPrime`. -/
theorem bb1WordIBE_ibeSelectiveOn_bertrand
    (hDBDH : bbFullDecodablePairing.DecisionBDH fun n => PMF.pure (bertrandPrime n)) :
    Encryption.IBESelectiveOn (bbFullDecodablePairing.bb1Valid bertrandPrime) encBits
      (bbFullDecodablePairing.bb1WordIBE bertrandPrime) :=
  bbFullDecodablePairing.bb1WordIBE_ibeSelectiveOn hDBDH
    polynomiallyBounded_bertrandPrime

end CslibFrontierTests.Crypto.BonehBoyenIBESecurity
