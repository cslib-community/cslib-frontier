/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for Word-Level Boneh–Boyen (`BB1`) IBE Scheme and Checked Bit Layouts

Tests `Cslib.Crypto.BonehBoyenIBE.Scheme` and `Cslib.Crypto.FullDecodablePairingGroupFamily` on
the shared prime-field pairing fixture of `CslibFrontierTests.Crypto.Pairing`:

1. **Concrete `FullDecodablePairingGroupFamily` (`bbFullDecodablePairing`):** extends
   `biDecodablePrimePairing` with `primeDecode` on `GT`.
2. **Checked `enc_structure` bit layouts:** `bb1EncMPK`, `bb1EncMSK`, `bb1EncSK`, and `bb1EncCT`
   equal the framed nested `encProd` layouts verbatim.
3. **Concrete `ZMod 7` execution and `bb1IsValidId` boundary:** `bb1WordDecrypt` recovers the
   message under the matching identity (both nonzero `3` and canonical zero `0`), fails under a
   wrong identity, and rejects tampered ciphertexts and secret keys, while `bb1IsValidId` accepts
   canonical `0` (`[]`) and `3` and rejects non-canonical `[false, false]` and group order `7`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.FullDecodablePairingGroupFamily
open Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.Pairing

/-- Concrete `FullDecodablePairingGroupFamily` over `primeFields`, extending
`biDecodablePrimePairing` with the canonical binary decoder `primeDecode` on `GT`. -/
private abbrev bbFullDecodablePairing : FullDecodablePairingGroupFamily where
  toBiDecodablePairingGroupFamily := biDecodablePrimePairing
  decodeT := primeDecode
  decodeT_encode := primeDecode_encode
  encodeT_eq_of_decodeT_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElemT := computableInPolyTime_primeIsElem

/-! ### Checked bit-layout compatibility with framed tuple encodings -/

example (g₁₀ g₁₁ h₀ h₁ e₁₂ : List Bool) :
    bb1EncMPK ⟨g₁₀, g₁₁, h₀, h₁, e₁₂⟩ =
      encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits)))
        (g₁₀, g₁₁, h₀, h₁, e₁₂) :=
  bb1EncMPK_apply _

example (msk₀ g₁₀ h₀ : List Bool) :
    bb1EncMSK ⟨msk₀, g₁₀, h₀⟩ =
      encProd encBits (encProd encBits encBits) (msk₀, g₁₀, h₀) :=
  bb1EncMSK_apply _

example (d₀ d₁ : List Bool) :
    bb1EncSK ⟨d₀, d₁⟩ = encProd encBits encBits (d₀, d₁) :=
  bb1EncSK_apply _

example (c₀ c₁ c₂ : List Bool) :
    bb1EncCT ⟨c₀, c₁, c₂⟩ =
      encProd encBits (encProd encBits encBits) (c₀, c₁, c₂) :=
  bb1EncCT_apply _

/-! ### Concrete `ZMod 7` execution and `bb1IsValidId` boundary checks -/

/-- The master key pair of the `ZMod 7` checks: exponents `α = 2`, `β = 4`, `δ = 5`. -/
private def bb1ZMod7Keys : List Bool × List Bool := bbFullDecodablePairing.bb1SetupWords d7 2 4 5

/-- The identity key of the identity `id` under `bb1ZMod7Keys`, with exponent `r = 6`. -/
private def bb1ZMod7SK (id : ℕ) : List Bool :=
  bbFullDecodablePairing.bb1KeyGenWords d7 bb1ZMod7Keys.2 (Nat.bits id) 6

/-- Encryption of `5 : ZMod 7` to identity `id` under `bb1ZMod7Keys`, with exponent `s = 3`. -/
private def bb1ZMod7CT (id : ℕ) : List Bool :=
  bbFullDecodablePairing.bb1EncryptWords d7 bb1ZMod7Keys.1 (Nat.bits id)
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
      (bb1EncMPK ⟨(2 : ZMod 7).val.bits, (2 : ZMod 7).val.bits, (5 : ZMod 7).val.bits,
        (5 : ZMod 7).val.bits, (1 : ZMod 7).val.bits⟩,
      bb1EncMSK ⟨(1 : ZMod 7).val.bits, (2 : ZMod 7).val.bits, (5 : ZMod 7).val.bits⟩) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7Keys, bb1SetupWords]
  simp only [primeSMul_bits, primePairEncoded_bits]
  rfl

private theorem bb1ZMod7SK_match_eq :
    bb1ZMod7SK 3 = bb1EncSK ⟨(4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits⟩ := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7SK, bb1ZMod7Keys_eq]
  simp only [bb1KeyGenWords, bb1DecMSK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7SK_zero_eq :
    bb1ZMod7SK 0 = bb1EncSK ⟨(3 : ZMod 7).val.bits, (6 : ZMod 7).val.bits⟩ := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7SK, bb1ZMod7Keys_eq]
  simp only [bb1KeyGenWords, bb1DecMSK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7SK_wrong_eq :
    bb1ZMod7SK 4 = bb1EncSK ⟨(2 : ZMod 7).val.bits, (6 : ZMod 7).val.bits⟩ := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7SK, bb1ZMod7Keys_eq]
  simp only [bb1KeyGenWords, bb1DecMSK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7CT_eq :
    bb1ZMod7CT 3 =
      bb1EncCT ⟨(1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits⟩ := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7CT, bb1ZMod7Keys_eq]
  simp only [bb1EncryptWords, bb1DecMPK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7CT_zero_eq :
    bb1ZMod7CT 0 =
      bb1EncCT ⟨(1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits, (1 : ZMod 7).val.bits⟩ := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7CT, bb1ZMod7Keys_eq]
  simp only [bb1EncryptWords, bb1DecMPK.decode_enc, primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1Word_zmod7_decrypt_val (d₀ d₁ : ZMod 7) (c₁ c₂ : ZMod 7) :
    bbFullDecodablePairing.bb1WordDecrypt d7
      (bb1EncSK ⟨d₀.val.bits, d₁.val.bits⟩)
      (bb1EncCT ⟨(1 : ZMod 7).val.bits, c₁.val.bits, c₂.val.bits⟩) =
      some (1 + (7 - 1 : ZMod 7) * (d₀ * c₁) + d₁ * c₂ : ZMod 7).val.bits := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  have h0 : bbFullDecodablePairing.isElem₀ (d7, d₀.val.bits) = true :=
    bbFullDecodablePairing.isElem₀_encode d7 d₀
  have h1 : bbFullDecodablePairing.isElem₀ (d7, d₁.val.bits) = true :=
    bbFullDecodablePairing.isElem₀_encode d7 d₁
  have hT : bbFullDecodablePairing.isElemT (d7, (ZMod.val (1 : ZMod 7)).bits) = true :=
    bbFullDecodablePairing.isElemT_encode d7 1
  have hc₁ : bbFullDecodablePairing.isElem₁ (d7, c₁.val.bits) = true :=
    bbFullDecodablePairing.isElem₁_encode d7 c₁
  have hc₂ : bbFullDecodablePairing.isElem₁ (d7, c₂.val.bits) = true :=
    bbFullDecodablePairing.isElem₁_encode d7 c₂
  dsimp only [bb1WordDecrypt]
  simp only [bb1DecSK.decode_enc, bb1DecCT.decode_enc, beq_self_eq_true,
    h0, h1, hT, hc₁, hc₂, Bool.and_self, ↓reduceIte,
    primePairEncoded_bits, primeSMul_bits, primeAdd_bits]
  rw [show ((7 - 1 : ℕ) : ZMod 7) = (7 - 1 : ZMod 7) by decide]

/-- Concrete `ZMod 7` checks for `BB1` execution and `bb1IsValidId` identity boundaries. -/
private theorem bb1Word_zmod7_correct_and_boundaries :
    let mW := bbFullDecodablePairing.GT.encode d7 (5 : ZMod d7.val)
    let skMatch := bb1ZMod7SK 3
    let skZero := bb1ZMod7SK 0
    let skWrong := bb1ZMod7SK 4
    let ct := bb1ZMod7CT 3
    let ctZero := bb1ZMod7CT 0
    bbFullDecodablePairing.bb1WordDecrypt d7 skMatch ct = some mW ∧
    bbFullDecodablePairing.bb1WordDecrypt d7 skZero ctZero = some mW ∧
    bbFullDecodablePairing.bb1WordDecrypt d7 skWrong ct ≠ some mW ∧
    bbFullDecodablePairing.bb1WordDecrypt d7 skMatch (ct ++ [true]) = none ∧
    bbFullDecodablePairing.bb1WordDecrypt d7 (skMatch ++ [false]) ct = none ∧
    bb1IsValidId bbFullDecodablePairing.toPairingGroupFamily d7 (Nat.bits 0) = true ∧
    bb1IsValidId bbFullDecodablePairing.toPairingGroupFamily d7 [false, false] = false ∧
    bb1IsValidId bbFullDecodablePairing.toPairingGroupFamily d7 (Nat.bits 3) = true ∧
    bb1IsValidId bbFullDecodablePairing.toPairingGroupFamily d7 (Nat.bits 7) = false := by
  dsimp only
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  rw [bb1ZMod7SK_match_eq, bb1ZMod7SK_zero_eq, bb1ZMod7SK_wrong_eq, bb1ZMod7CT_eq,
    bb1ZMod7CT_zero_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bb1Word_zmod7_decrypt_val, show (1 + (7 - 1 : ZMod 7) * (4 * 3) + 6 * 5 : ZMod 7) = 5
      by decide]
  · rw [bb1Word_zmod7_decrypt_val, show (1 + (7 - 1 : ZMod 7) * (3 * 3) + 6 * 1 : ZMod 7) = 5
      by decide]
  · rw [bb1Word_zmod7_decrypt_val, show (1 + (7 - 1 : ZMod 7) * (2 * 3) + 6 * 5 : ZMod 7) = 4
      by decide]
    intro h
    have hval := congrArg ofBits (Option.some.inj h)
    simp only [ofBits_bits] at hval
    revert hval; decide
  · have hct : bb1EncCT ⟨(1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
        (5 : ZMod 7).val.bits⟩ ++ [true] =
        bb1EncCT ⟨(1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
          (5 : ZMod 7).val.bits ++ [true]⟩ := by
      simp [bb1EncCT_apply, encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₁ (d7, (5 : ZMod 7).val.bits ++ [true]) = false := by
      simp only [BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
        DecodablePrimeOrderGroupFamily.isElem, primeDecode]
      decide
    rw [hct, bb1WordDecrypt, bb1DecSK.decode_enc, bb1DecCT.decode_enc]
    simp only [hbad, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · have hsk : bb1EncSK ⟨(4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits⟩ ++ [false] =
        bb1EncSK ⟨(4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits ++ [false]⟩ := by
      simp [bb1EncSK_apply, encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₀ (d7, (6 : ZMod 7).val.bits ++ [false]) = false := by
      simp only [DecodablePairingGroupFamily.isElem₀, DecodablePairingGroupFamily.toDecodableG₀,
        DecodablePrimeOrderGroupFamily.isElem, primeDecode]
      decide
    rw [hsk, bb1WordDecrypt, bb1DecSK.decode_enc, bb1DecCT.decode_enc]
    simp only [hbad, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [bb1IsValidId]; decide
  · simp only [bb1IsValidId]; decide
  · simp only [bb1IsValidId]; decide
  · simp only [bb1IsValidId]; decide

end CslibFrontierTests.Crypto.BonehBoyenIBESecurity
