/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.ProxyReEncryption.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime

/-!
# Proxy re-encryption word-level correctness and `InvDBDH` nonvacuity tests

An ordinary private `module` client of `CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme`
and `CslibFrontier.Crypto.Computational.ProxyReEncryption.Security`:

1. **Symmetric pairing fixture (`primePairing`):** instantiates `PairingGroupFamily` over
   `primeFields` (`ZMod p` with multiplication as the pairing).
2. **Concrete word-level correctness and collusion checks over `ZMod 7`:** exercises `BBS` and
   `AFGH` re-keying, re-encryption, decryption, and delegatee-proxy weak-key recovery with
   `decide +kernel`, plus support-level multi-bit correctness theorems.
3. **Nonvacuity witness (`not_invDBDH_const`):** proves that `InvDBDH` fails on every constant
   fixed-group setup law `fun _ => PMF.pure d`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ProxyReEncryptionSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.ProxyReEncryption Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### 1. Symmetric pairing fixture over `primeFields` -/

/-- Encoded multiplication modulo `p.val` for `primePairing`. -/
private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric pairing family over `primeFields` (`G₀ = G₁ = GT = ZMod p` with `e(u, v) = u * v`). -/
private abbrev primePairing : PairingGroupFamily where
  G₀ := primeFields
  G₁ := primeFields.self
  GT := primeFields.self
  pair d := LinearMap.mul (ZMod d.val) (ZMod d.val)
  pair_generator _ := by simp [primeFields]
  pairEncoded := primePairEncoded
  pairEncoded_encode p u v := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp [primePairEncoded, primeFields, ofBits_bits, ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (computableInPolyTime_val.comp hp.fst')).encoding_comp

private theorem hsym_primePairing : primePairing.G₁ = primePairing.G₀.self := rfl

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

private abbrev d7Const : ℕ → PrimeDesc := fun _ => d7

/-! ### 2. Concrete word-level PRE and collusion checks over `ZMod 7` -/

private theorem primeSMul_bits (p : PrimeDesc) (a : ℕ) (x : ZMod p.val) :
    primeSMul (p, a, x.val.bits) = ((a : ZMod p.val) • x).val.bits :=
  primeFields.smul_encode p a x

private theorem primePairEncoded_bits (p : PrimeDesc) (x y : ZMod p.val) :
    primePairEncoded (p, x.val.bits, y.val.bits) = (primePairing.pair p x y).val.bits :=
  primePairing.pairEncoded_encode p x y

private theorem wordSub_primeFields_bits (p : PrimeDesc) (y x : ZMod p.val) :
    primeFields.wordSub p y.val.bits x.val.bits = (y - x).val.bits :=
  primeFields.wordSub_encode p y x

private theorem wordSub_primeSelf_bits (p : PrimeDesc) (y x : ZMod p.val) :
    primeFields.self.toFamily.wordSub p y.val.bits x.val.bits = (y - x).val.bits :=
  primePairing.GT.toFamily.wordSub_encode p y x

-- Concrete `BBS` re-keying, encoded re-encryption, and decryption over `ZMod 7` (`skA = 2`,
-- `skB = 5`, randomness `r = 2`, message `m = 4` -> `c₁ = 4`, `c₂ = 6`).
example :
    let skA := Nat.bits 2
    let skB := Nat.bits 5
    let rk := BBS.bbsReKeyGen primeFields d7Const 0 skA skB
    let ct := encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)
    rk = Nat.bits 6 ∧
      BBS.bbsDecryptEncoded primeFields d7Const 0 skA ct = Nat.bits 4 ∧
      BBS.bbsDecryptEncoded primeFields d7Const 0 skB
        (BBS.bbsReEncrypt primeFields d7Const 0 rk ct) = Nat.bits 4 := by
  have hinv2 : BinaryGcd.modInv 2 7 = 4 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  have hinv5 : BinaryGcd.modInv 5 7 = 3 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  have hct1 : undelimit (encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)) =
      (4 : ZMod 7).val.bits := by
    simp only [encProd_apply, encBits_apply, undelimit_delimit_append]
  have hct2 : dropDelimited
      (encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)) =
      (6 : ZMod 7).val.bits := by
    simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append]
  have hrk : BBS.bbsReKeyGen primeFields d7Const 0 (Nat.bits 2) (Nat.bits 5) = Nat.bits 6 := by
    dsimp only [BBS.bbsReKeyGen, d7Const]
    rw [ofBits_bits, ofBits_bits, hinv2]
    decide
  refine ⟨hrk, ?_, ?_⟩
  · dsimp only [BBS.bbsDecryptEncoded, d7Const]
    rw [ofBits_bits, hinv2, hct1, hct2,
      primeSMul_bits, wordSub_primeFields_bits]
    rw [show ((6 : ZMod 7) - ((4 : ℕ) : ZMod 7) • (4 : ZMod 7)) = (4 : ZMod 7) by decide +kernel]
    decide
  · dsimp only [BBS.bbsDecryptEncoded, BBS.bbsReEncrypt, d7Const]
    rw [hrk, ofBits_bits, ofBits_bits, hinv5, hct1, hct2,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      primeSMul_bits, primeSMul_bits]
    dsimp only [encBits_apply]
    rw [wordSub_primeFields_bits,
      show ((6 : ZMod 7) - ((3 : ℕ) : ZMod 7) • ((6 : ℕ) : ZMod 7) • (4 : ZMod 7)) =
        (4 : ZMod 7) by decide +kernel]
    decide

-- Concrete `AFGH` level-2 decryption, level-2 -> level-1 re-encryption, and collusion weak-key
-- recovery over `primePairing` at `d7` (`skA = 2`, `skB = 5`, `r = 2`, `m = 3` -> `ct₂ = (4, 5)`).
example :
    let skA := Nat.bits 2
    let skB := Nat.bits 5
    let rk := AFGH.afghReKeyGen primePairing d7Const 0 skA skB
    let w := AFGH.afghColludeWeakKey primePairing d7Const 0 skB rk
    let ct₂ := encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)
    rk = Nat.bits 6 ∧ w = Nat.bits 4 ∧
      AFGH.afghDecrypt₂Encoded primePairing d7Const 0 skA ct₂ = Nat.bits 3 ∧
      AFGH.afghDecrypt₁Encoded primePairing d7Const 0 skB
        (AFGH.afghReEncrypt primePairing d7Const 0 rk ct₂) = Nat.bits 3 ∧
      AFGH.afghDecrypt₂WeakEncoded primePairing d7Const 0 w ct₂ = Nat.bits 3 := by
  have hinv2 : BinaryGcd.modInv 2 7 = 4 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  have hinv5 : BinaryGcd.modInv 5 7 = 3 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  have hc1 : undelimit (encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) =
      (4 : ZMod 7).val.bits := by
    simp only [encProd_apply, encBits_apply, undelimit_delimit_append]
  have hc2 : dropDelimited
      (encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) =
      (5 : ZMod 7).val.bits := by
    simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append]
  have hrk : AFGH.afghReKeyGen primePairing d7Const 0 (Nat.bits 2) (Nat.bits 5) = Nat.bits 6 := by
    dsimp only [AFGH.afghReKeyGen, d7Const]
    rw [ofBits_bits, ofBits_bits]
    change primeSMul (d7, BinaryGcd.modInv 2 7 * 5 % 7, (1 : ZMod 7).val.bits) = Nat.bits 6
    rw [hinv2, primeSMul_bits,
      show (((4 * 5 % 7 : ℕ) : ZMod 7) • (1 : ZMod 7)) = (6 : ZMod 7) by decide +kernel]
    decide
  have hw : AFGH.afghColludeWeakKey primePairing d7Const 0 (Nat.bits 5) (Nat.bits 6) =
      Nat.bits 4 := by
    dsimp only [AFGH.afghColludeWeakKey, d7Const]
    rw [ofBits_bits]
    change primeSMul (d7, BinaryGcd.modInv 5 7, (6 : ZMod 7).val.bits) = Nat.bits 4
    rw [hinv5, primeSMul_bits, show ((3 : ℕ) : ZMod 7) • (6 : ZMod 7) = (4 : ZMod 7) by
      decide +kernel]
    decide
  refine ⟨hrk, ?_, ?_, ?_, ?_⟩
  · rw [hrk]; exact hw
  · dsimp only [AFGH.afghDecrypt₂Encoded, d7Const]
    rw [ofBits_bits]
    change primeFields.self.toFamily.wordSub d7 (dropDelimited _)
      (primeSMul (d7, BinaryGcd.modInv 2 7, primePairEncoded (d7, undelimit _,
        (1 : ZMod 7).val.bits))) = Nat.bits 3
    rw [hinv2, hc1, hc2, primePairEncoded_bits, primeSMul_bits, wordSub_primeSelf_bits,
      show ((5 : ZMod 7) - ((4 : ℕ) : ZMod 7) • primePairing.pair d7 4 1) =
        (3 : ZMod 7) by decide +kernel]
    decide
  · dsimp only [AFGH.afghDecrypt₁Encoded, BBS.bbsDecryptEncoded, AFGH.afghReEncrypt, d7Const]
    rw [hrk, ofBits_bits, hc1, hc2, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append]
    change primeFields.self.toFamily.wordSub d7 (5 : ZMod 7).val.bits
      (primeSMul (d7, BinaryGcd.modInv 5 7, primePairEncoded (d7, (4 : ZMod 7).val.bits,
        (6 : ZMod 7).val.bits))) = Nat.bits 3
    rw [hinv5, primePairEncoded_bits, primeSMul_bits, wordSub_primeSelf_bits,
      show ((5 : ZMod 7) - ((3 : ℕ) : ZMod 7) • primePairing.pair d7 4 6) =
        (3 : ZMod 7) by decide +kernel]
    decide
  · dsimp only [AFGH.afghDecrypt₂WeakEncoded, d7Const]
    rw [hrk, hw, hc1, hc2]
    change primeFields.self.toFamily.wordSub d7 (5 : ZMod 7).val.bits
      (primePairEncoded (d7, (4 : ZMod 7).val.bits, (4 : ZMod 7).val.bits)) = Nat.bits 3
    rw [primePairEncoded_bits, wordSub_primeSelf_bits,
      show ((5 : ZMod 7) - primePairing.pair d7 4 4) = (3 : ZMod 7) by decide +kernel]
    decide

-- Multi-bit word correctness on `primeFields` and `primePairing` at `d7Const`.
example {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (BBS.bbsKeyGen primeFields d7Const 0)).support)
    (hB : keysB ∈ (ProbComp.eval (BBS.bbsKeyGen primeFields d7Const 0)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (BBS.bbsWordEncrypt primeFields d7Const 0 keysA.1 bits)).support) :
    BBS.bbsWordDecrypt primeFields d7Const 0 keysA.2 ct = bits ∧
      BBS.bbsWordDecrypt primeFields d7Const 0 keysB.2
        (BBS.bbsWordReEncrypt primeFields d7Const 0
          (BBS.bbsReKeyGen primeFields d7Const 0 keysA.2 keysB.2) ct) = bits :=
  ⟨BBS.bbsWordDecrypt_bbsWordEncrypt (F := primeFields) d7Const 0 hA bits hct,
   BBS.bbsWordDecrypt_bbsWordReEncrypt_bbsWordEncrypt (F := primeFields) d7Const 0 hA hB bits hct⟩

example {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (AFGH.afghKeyGen primePairing d7Const 0)).support)
    (hB : keysB ∈ (ProbComp.eval (AFGH.afghKeyGen primePairing d7Const 0)).support)
    (bits : List Bool) {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈
      (ProbComp.eval (AFGH.afghWordEncrypt₁ primePairing d7Const 0 keysA.1 bits)).support)
    (hct₂ : ct₂ ∈
      (ProbComp.eval (AFGH.afghWordEncrypt₂ primePairing d7Const 0 keysA.1 bits)).support) :
    AFGH.afghWordDecrypt₁ primePairing d7Const 0 keysA.2 ct₁ = bits ∧
      AFGH.afghWordDecrypt₂ primePairing d7Const 0 keysA.2 ct₂ = bits ∧
      AFGH.afghWordDecrypt₁ primePairing d7Const 0 keysB.2
        (AFGH.afghWordReEncrypt primePairing d7Const 0
          (AFGH.afghReKeyGen primePairing d7Const 0 keysA.2 keysB.2) ct₂) = bits :=
  ⟨AFGH.afghWordDecrypt₁_afghWordEncrypt₁ (P := primePairing) hsym_primePairing d7Const 0 hA bits
      hct₁,
   AFGH.afghWordDecrypt₂_afghWordEncrypt₂ (P := primePairing) hsym_primePairing d7Const 0 hA bits
      hct₂,
   AFGH.afghWordDecrypt₁_afghWordReEncrypt_afghWordEncrypt₂ (P := primePairing) hsym_primePairing
      d7Const 0 hA hB bits hct₂⟩

/-! ### 3. Nonvacuity witness for `InvDBDH` -/

/-- `InvDBDH` fails for every fixed pairing group `d` (`fun _ => PMF.pure d`), since `(order d)⁻¹`
is a positive constant and therefore not negligible. -/
private theorem not_invDBDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ InvDBDH P fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    h.negligible_inv_order

end CslibFrontierTests.Crypto.ProxyReEncryptionSecurity
