/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.ProxyReEncryption.Security
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime

/-!
# Proxy re-encryption asymptotic security and nonvacuity tests

An ordinary `module` client of `CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme`
and `CslibFrontier.Crypto.Computational.ProxyReEncryption.Security`:

1. **Decodable prime-field pairing fixture:** constructs `primeDecodableFields` and `primePairing`
   over `primeFields` (`ZMod p` with multiplication as the pairing).
2. **Word-level correctness and collusion checks over `ZMod 7`:** exercises `BBS` and `AFGH`
   re-keying, re-encryption, decryption, and delegatee-proxy weak-key recovery with
   `decide +kernel`, plus support-level multi-bit correctness theorems.
3. **Nonvacuity witnesses:** proves `not_invDBDH_const`, showing `InvDBDH` fails on every constant
   fixed-group setup law `fun _ => PMF.pure d`, alongside fixed-group refutations for `DDH` and
   `DecisionBDH` via their free `1 / order` bounds.
4. **Asymptotic instantiations and axiom guards:** instantiates word `IND-CPA`, `WordINDCPA`, and
   `WordINDCPAOracle` theorems for `BBS`, `AFGH` level 1, and `AFGH` level 2 (with PRE key
   disclosure), and guards the axiom footprint of every public security theorem.
-/

public section

namespace CslibFrontierTests.Crypto.ProxyReEncryptionSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.ProxyReEncryption Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### 1. Decodable prime-field pairing fixture -/

/-- Canonical decoder for `primeFields`: accepts `w` iff it is the canonical binary encoding of its
reduced residue modulo `p.val`. -/
def primeDecode (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if w == ((ofBits w % p.val).bits) then some (ofBits w : ZMod p.val) else none

theorem primeDecode_encode (p : PrimeDesc) (x : ZMod p.val) :
    primeDecode p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hxlt : x.val < p.val := ZMod.val_lt x
  simp only [primeDecode, ofBits_bits, Nat.mod_eq_of_lt hxlt, beq_self_eq_true,
    ↓reduceIte, ZMod.natCast_zmod_val]

theorem primeEncode_eq_of_decode_eq_some {p : PrimeDesc} {w : List Bool} {x : ZMod p.val}
    (h : primeDecode p w = some x) : w = primeFields.encode p x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp only [primeDecode] at h
  split at h
  · rename_i heq
    rw [Option.some.injEq] at h
    have hw : w = (ofBits w % p.val).bits := beq_iff_eq.mp heq
    have hval : x.val = ofBits w % p.val := by rw [← h, ZMod.val_natCast]
    simpa only [primeFields, hval] using hw
  · cases h

theorem computableInPolyTime_primeIsElem :
    ComputableInPolyTime (fun p : PrimeDesc × List Bool => (primeDecode p.1 p.2).isSome)
      (encProd encPrime encBits) encBool := by
  have h1 : ComputableInPolyTime (fun p : PrimeDesc × List Bool => p.1)
      (encProd encPrime encBits) encPrime := by fun_prop
  have h2 : ComputableInPolyTime (fun p : PrimeDesc × List Bool => p.2)
      (encProd encPrime encBits) encBits := by fun_prop
  have hmodBits :
      ComputableInPolyTime (fun p : PrimeDesc × List Bool => ((ofBits p.2 % p.1.val).bits))
        (encProd encPrime encBits) encBits :=
    ((Decoder.nat.computableInPolyTime.comp h2).binary_mod'
      (computableInPolyTime_val.comp h1)).encoding_comp
  refine (h2.beq hmodBits).of_enc_eq fun p => ?_
  dsimp only [primeDecode]
  cases hbeq : p.2 == ((ofBits p.2 % p.1.val).bits) <;> simp

/-- `primeFields` equipped with its canonical binary decoder. -/
abbrev primeDecodableFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := primeDecode
  decode_encode := primeDecode_encode
  encode_eq_of_decode_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem := computableInPolyTime_primeIsElem

/-- Encoded multiplication modulo `p.val` for `primePairing`. -/
def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric pairing family over `primeFields` (`G₀ = G₁ = GT = ZMod p` with `e(u, v) = u * v`). -/
abbrev primePairing : PairingGroupFamily where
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

theorem hsym_primePairing : primePairing.G₁ = primePairing.G₀.self := rfl

/-- Prime order `7` as a concrete group descriptor. -/
abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

/-- Constant schedule on `d7`, computable in polynomial time. -/
abbrev d7Const : ℕ → PrimeDesc := fun _ => d7

theorem computableInPolyTime_d7Const : ComputableInPolyTime d7Const encUnary encPrime :=
  ComputableInPolyTime.const d7

/-! ### 2. Concrete word-level PRE and collusion checks over `ZMod 7` -/

private theorem primeSMul_bits (p : PrimeDesc) (a : ℕ) (x : ZMod p.val) :
    primeSMul (p, a, x.val.bits) = ((a : ZMod p.val) • x).val.bits :=
  primeFields.smul_encode p a x

private theorem primePairEncoded_bits (p : PrimeDesc) (x y : ZMod p.val) :
    primePairEncoded (p, x.val.bits, y.val.bits) = (primePairing.pair p x y).val.bits :=
  primePairing.pairEncoded_encode p x y

private theorem groupSub_primeFields_bits (p : PrimeDesc) (y x : ZMod p.val) :
    groupSub primeFields p y.val.bits x.val.bits = (y - x).val.bits :=
  groupSub_encode primeFields p y x

private theorem groupSub_primeSelf_bits (p : PrimeDesc) (y x : ZMod p.val) :
    groupSub primeFields.self.toFamily p y.val.bits x.val.bits = (y - x).val.bits :=
  groupSub_encode primePairing.GT.toFamily p y x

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
      primeSMul_bits, groupSub_primeFields_bits]
    rw [show ((6 : ZMod 7) - ((4 : ℕ) : ZMod 7) • (4 : ZMod 7)) = (4 : ZMod 7) by decide +kernel]
    decide
  · dsimp only [BBS.bbsDecryptEncoded, BBS.bbsReEncrypt, d7Const]
    rw [hrk, ofBits_bits, ofBits_bits, hinv5, hct1, hct2,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      primeSMul_bits, primeSMul_bits]
    dsimp only [encBits_apply]
    rw [groupSub_primeFields_bits,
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
    change groupSub primeFields.self.toFamily d7 (dropDelimited _)
      (primeSMul (d7, BinaryGcd.modInv 2 7, primePairEncoded (d7, undelimit _,
        (1 : ZMod 7).val.bits))) = Nat.bits 3
    rw [hinv2, hc1, hc2, primePairEncoded_bits, primeSMul_bits, groupSub_primeSelf_bits,
      show ((5 : ZMod 7) - ((4 : ℕ) : ZMod 7) • primePairing.pair d7 4 1) =
        (3 : ZMod 7) by decide +kernel]
    decide
  · dsimp only [AFGH.afghDecrypt₁Encoded, BBS.bbsDecryptEncoded, AFGH.afghReEncrypt, d7Const]
    rw [hrk, ofBits_bits, hc1, hc2, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append]
    change groupSub primeFields.self.toFamily d7 (5 : ZMod 7).val.bits
      (primeSMul (d7, BinaryGcd.modInv 5 7, primePairEncoded (d7, (4 : ZMod 7).val.bits,
        (6 : ZMod 7).val.bits))) = Nat.bits 3
    rw [hinv5, primePairEncoded_bits, primeSMul_bits, groupSub_primeSelf_bits,
      show ((5 : ZMod 7) - ((3 : ℕ) : ZMod 7) • primePairing.pair d7 4 6) =
        (3 : ZMod 7) by decide +kernel]
    decide
  · dsimp only [AFGH.afghDecrypt₂WeakEncoded, d7Const]
    rw [hrk, hw, hc1, hc2]
    change groupSub primeFields.self.toFamily d7 (5 : ZMod 7).val.bits
      (primePairEncoded (d7, (4 : ZMod 7).val.bits, (4 : ZMod 7).val.bits)) = Nat.bits 3
    rw [primePairEncoded_bits, groupSub_primeSelf_bits,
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

/-! ### 3. Nonvacuity witnesses for `InvDBDH`, `DDH`, and `DecisionBDH` -/

/-- `InvDBDH` fails for every fixed pairing group `d` (`fun _ => PMF.pure d`), since `(order d)⁻¹`
is a positive constant and therefore not negligible. -/
theorem not_invDBDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ InvDBDH P fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    h.negligible_inv_order

-- Confirm the free `1 / order` bounds also directly refute constant setups for `DDH` and
-- `DecisionBDH`.
example (F : PrimeOrderGroupFamily) (d : F.Desc) : ¬ F.DDH fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))
    h.negligible_inv_order

example (P : PairingGroupFamily) (d : P.G₀.Desc) : ¬ P.DecisionBDH fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    h.negligible_inv_order

/-! ### 4. Conditional asymptotic security instantiations -/

-- Under `DDH` on any polytime prime schedule `d`, `BBS` satisfies group-level `INDCPAOn`,
-- `WordINDCPA`, and `WordINDCPAOracle` both for encryption and for honest-delegatee PRE.
example (d : ℕ → PrimeDesc) (hd : ComputableInPolyTime d encUnary encPrime)
    (hDDH : primeDecodableFields.toPrimeOrderGroupFamily.DDH fun n => PMF.pure (d n)) :
    Encryption.INDCPAOn (primeDecodableFields.elGamalGroupValid d) encBits
        (BBS.bbsKeyGen primeFields d) (BBS.bbsEncryptEncoded primeFields d) ∧
      Encryption.INDCPAOn (primeDecodableFields.elGamalGroupValid d) encBits
        (BBS.bbsPreKeyGen primeFields d) (BBS.bbsPreEncryptEncoded primeFields d) ∧
      Encryption.WordINDCPA (BBS.bbsKeyGen primeFields d) (BBS.bbsWordEncrypt primeFields d) ∧
      Encryption.WordINDCPAOracle (BBS.bbsKeyGen primeFields d)
        (BBS.bbsWordEncrypt primeFields d) ∧
      Encryption.WordINDCPA (BBS.bbsPreKeyGen primeFields d) (bbsPreWordEncrypt primeFields d) ∧
      Encryption.WordINDCPAOracle (BBS.bbsPreKeyGen primeFields d)
        (bbsPreWordEncrypt primeFields d) :=
  ⟨indcpaOn_bbsGroupEncrypt hDDH hd, indcpaOn_bbsGroupPreEncrypt hDDH hd,
   wordINDCPA_bbsWordEncrypt hDDH hd, wordINDCPAOracle_bbsWordEncrypt hDDH hd,
   wordINDCPA_bbsPreWordEncrypt hDDH hd, wordINDCPAOracle_bbsPreWordEncrypt hDDH hd⟩

-- Under `DecisionBDH` on a symmetric pairing schedule `d`, `AFGH` level 1 satisfies
-- recognizer-based `INDCPAOn`, `WordINDCPA`, and `WordINDCPAOracle` directly and for PRE.
example (d : ℕ → PrimeDesc) (hd : ComputableInPolyTime d encUnary encPrime)
    (hDBDH : primePairing.DecisionBDH fun n => PMF.pure (d n)) :
    Encryption.INDCPAOn
        (fun n _ m₀ m₁ => primeDecodableFields.isElem (d n, m₀) &&
          primeDecodableFields.isElem (d n, m₁)) encBits
        (AFGH.afghKeyGen primePairing d) (AFGH.afghEncrypt₁Encoded primePairing d) ∧
      Encryption.INDCPAOn
        (fun n _ m₀ m₁ => primeDecodableFields.isElem (d n, m₀) &&
          primeDecodableFields.isElem (d n, m₁)) encBits
        (AFGH.afghLevel1PreKeyGen primePairing d)
        (AFGH.afghLevel1PreEncryptEncoded primePairing d) ∧
      Encryption.WordINDCPA (AFGH.afghKeyGen primePairing d)
        (AFGH.afghWordEncrypt₁ primePairing d) ∧
      Encryption.WordINDCPAOracle (AFGH.afghKeyGen primePairing d)
        (AFGH.afghWordEncrypt₁ primePairing d) ∧
      Encryption.WordINDCPA (AFGH.afghLevel1PreKeyGen primePairing d)
        (afghLevel1PreWordEncrypt primePairing d) ∧
      Encryption.WordINDCPAOracle (AFGH.afghLevel1PreKeyGen primePairing d)
        (afghLevel1PreWordEncrypt primePairing d) :=
  ⟨indcpaOn_afghGroupEncrypt₁ hDBDH hsym_primePairing hd
      primeDecodableFields.computableInPolyTime_isElem
      (fun desc w hw => (primeDecodableFields.isElem_eq_true_iff desc w).mp hw),
   indcpaOn_afghGroupLevel1PreEncrypt hDBDH hsym_primePairing hd
      primeDecodableFields.computableInPolyTime_isElem
      (fun desc w hw => (primeDecodableFields.isElem_eq_true_iff desc w).mp hw),
   wordINDCPA_afghWordEncrypt₁ hDBDH hsym_primePairing hd,
   wordINDCPAOracle_afghWordEncrypt₁ hDBDH hsym_primePairing hd,
   wordINDCPA_afghLevel1PreWordEncrypt hDBDH hsym_primePairing hd,
   wordINDCPAOracle_afghLevel1PreWordEncrypt hDBDH hsym_primePairing hd⟩

-- Under `InvDBDH` on a polytime pairing schedule `d`, `AFGH` level 2 satisfies recognizer-based
-- `INDCPAOn`, `WordINDCPA`, and `WordINDCPAOracle` both directly and with honest-delegatee PRE.
example (d : ℕ → PrimeDesc) (hd : ComputableInPolyTime d encUnary encPrime)
    (hInv : InvDBDH primePairing fun n => PMF.pure (d n)) :
    Encryption.INDCPAOn
        (fun n _ m₀ m₁ => primeDecodableFields.isElem (d n, m₀) &&
          primeDecodableFields.isElem (d n, m₁)) encBits
        (AFGH.afghKeyGen primePairing d) (AFGH.afghEncrypt₂Encoded primePairing d) ∧
      Encryption.INDCPAOn
        (fun n _ m₀ m₁ => primeDecodableFields.isElem (d n, m₀) &&
          primeDecodableFields.isElem (d n, m₁)) encBits
        (AFGH.afghLevel2PreKeyGen primePairing d)
        (AFGH.afghLevel2PreEncryptEncoded primePairing d) ∧
      Encryption.WordINDCPA (AFGH.afghKeyGen primePairing d)
        (AFGH.afghWordEncrypt₂ primePairing d) ∧
      Encryption.WordINDCPAOracle (AFGH.afghKeyGen primePairing d)
        (AFGH.afghWordEncrypt₂ primePairing d) ∧
      Encryption.WordINDCPA (AFGH.afghLevel2PreKeyGen primePairing d)
        (afghLevel2PreWordEncrypt primePairing d) ∧
      Encryption.WordINDCPAOracle (AFGH.afghLevel2PreKeyGen primePairing d)
        (afghLevel2PreWordEncrypt primePairing d) :=
  ⟨indcpaOn_afghGroupEncrypt₂_of_invDBDH hInv hd
      primeDecodableFields.computableInPolyTime_isElem
      (fun desc w hw => (primeDecodableFields.isElem_eq_true_iff desc w).mp hw),
   indcpaOn_afghGroupLevel2PreEncrypt_of_invDBDH hInv hd
      primeDecodableFields.computableInPolyTime_isElem
      (fun desc w hw => (primeDecodableFields.isElem_eq_true_iff desc w).mp hw),
   wordINDCPA_afghWordEncrypt₂_of_invDBDH hInv hd,
   wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH hInv hd,
   wordINDCPA_afghLevel2PreWordEncrypt_of_invDBDH hInv hd,
   wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH hInv hd⟩

/-! ### 5. Axiom hygiene guards -/

/--
info: 'Cslib.Crypto.ProxyReEncryption.InvDBDH.negligible_inv_order' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.ProxyReEncryption.InvDBDH.negligible_inv_order

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_inv_order' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_inv_order

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.negligible_inv_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.PairingGroupFamily.DecisionBDH.negligible_inv_order

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsEncryptEncoded' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsEncryptEncoded

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsGroupEncrypt' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsGroupEncrypt

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPA_bbsWordEncrypt' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.ProxyReEncryption.wordINDCPA_bbsWordEncrypt

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsWordEncrypt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsWordEncrypt

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsPreEncryptEncoded' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsPreEncryptEncoded

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPA_bbsPreWordEncrypt' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.ProxyReEncryption.wordINDCPA_bbsPreWordEncrypt

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsPreWordEncrypt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsPreWordEncrypt

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₁Encoded' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₁Encoded

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_afghGroupEncrypt₁' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.indcpaOn_afghGroupEncrypt₁

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghWordEncrypt₁' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghWordEncrypt₁

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₁

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel1PreEncryptEncoded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel1PreEncryptEncoded

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghLevel1PreWordEncrypt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghLevel1PreWordEncrypt

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel1PreWordEncrypt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel1PreWordEncrypt

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₂Encoded_of_invDBDH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₂Encoded_of_invDBDH

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_afghGroupEncrypt₂_of_invDBDH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.indcpaOn_afghGroupEncrypt₂_of_invDBDH

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghWordEncrypt₂_of_invDBDH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghWordEncrypt₂_of_invDBDH

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH

/--
info: 'Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghLevel2PreWordEncrypt_of_invDBDH' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPA_afghLevel2PreWordEncrypt_of_invDBDH

/--
info: 'Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH

end CslibFrontierTests.Crypto.ProxyReEncryptionSecurity
