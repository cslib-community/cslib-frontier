/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Security
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests and Instantiations for Word-Level Boneh–Boyen (`BB1`) Selective-ID IBE

Tests `Cslib.Crypto.BonehBoyenIBE.Scheme` and `Cslib.Crypto.BonehBoyenIBE.Security` on a
concrete prime-field pairing fixture (`bbFullDecodablePairing` / `d7` and `bertrandPrime`):

1. **Concrete `FullDecodablePairingGroupFamily` instantiation (`bbFullDecodablePairing`):**
   extends `primeFields` (`ZMod p` for `G₀`, `G₁`, and `GT`) via `DecodablePairingGroupFamily`
   and `FullDecodablePairingGroupFamily.ofDecodable`.
2. **Concrete `ZMod 7` correctness, wrong-identity failure, and malformed-word rejection:**
   - Word-level `bb1WordDecrypt` correctness vs wrong-identity, non-canonical identity, and
     tampered ciphertext / secret-key rejection.
   - Support instantiation of `bb1WordScheme_correct`.
3. **Asymptotic `DecisionBDH → IBESelectiveOn` instantiation and nonvacuity:**
   - A concrete uniform strict PPT selective adversary `constZeroIBEAdversary` instantiating
     `advantage_bb1WordIBE_le_dbdh` on `bertrandPrime`.
   - Conditional `Encryption.IBESelectiveOn` instantiation under `DecisionBDH` at `bertrandPrime`,
     alongside `not_decisionBDH_const_d7` showing fixed-group nonvacuity.
4. **Compiled `#guard_msgs (whitespace := lax) in #print axioms` guards** on the main
   correctness, PPT certificate, reduction, and security theorems.
-/

public section

namespace CslibFrontierTests.Crypto.BonehBoyenIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.FullDecodablePairingGroupFamily
open Cslib.Probability Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal ENNReal

def bbPrimeDecode (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if w == (ofBits w).bits && decide (ofBits w < p.val) then
    some (ofBits w : ZMod p.val)
  else
    none

theorem bbPrimeDecode_encode (p : PrimeDesc) (x : ZMod p.val) :
    bbPrimeDecode p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp [bbPrimeDecode, ZMod.val_lt]

theorem bbPrimeEncode_eq_of_decode_eq_some {p : PrimeDesc} {w : List Bool}
    {x : ZMod p.val} (h : bbPrimeDecode p w = some x) :
    w = primeFields.encode p x := by
  dsimp only [bbPrimeDecode] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    have hx : (ofBits w : ZMod p.val) = x := Option.some.inj h
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    rw [← hx]
    change w = ((ofBits w : ZMod p.val)).val.bits
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hcond.2]
    exact hcond.1
  · simp at h

theorem computableInPolyTime_bbIsElem :
    ComputableInPolyTime (fun q : PrimeDesc × List Bool => (bbPrimeDecode q.1 q.2).isSome)
      (encProd encPrime encBits) encBool := by
  have h1 : (fun q : PrimeDesc × List Bool => (bbPrimeDecode q.1 q.2).isSome) =
      fun q => q.2 == (ofBits q.2).bits && decide (ofBits q.2 < q.1.val) := by
    funext q; dsimp only [bbPrimeDecode]; split <;> simp [*]
  rw [h1]
  have hq₂ : ComputableInPolyTime (fun q : PrimeDesc × List Bool => q.2)
      (encProd encPrime encBits) encBits := by fun_prop
  have hdec := Decoder.nat.computableInPolyTime.comp hq₂
  exact (hq₂.beq hdec.encoding_comp).bool_and'
    (hdec.binary_lt' (computableInPolyTime_val.comp (by fun_prop)))

abbrev bbDecodableFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := bbPrimeDecode
  decode_encode := bbPrimeDecode_encode
  encode_eq_of_decode_eq_some := bbPrimeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem := computableInPolyTime_bbIsElem

def bbPrimePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, u, v) => (ofBits u * ofBits v % p.val).bits

theorem computableInPolyTime_bbPrimePairEncoded :
    ComputableInPolyTime bbPrimePairEncoded (encDescBitsPair encPrime) encBits := by
  have hdesc : ComputableInPolyTime (fun q : PrimeDesc × List Bool × List Bool => q.1)
      (encDescBitsPair encPrime) encPrime := by fun_prop
  have hu : ComputableInPolyTime (fun q : PrimeDesc × List Bool × List Bool => q.2.1)
      (encDescBitsPair encPrime) encBits := by fun_prop
  have hv : ComputableInPolyTime (fun q : PrimeDesc × List Bool × List Bool => q.2.2)
      (encDescBitsPair encPrime) encBits := by fun_prop
  exact (ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (Decoder.nat.computableInPolyTime.comp hu)
      (Decoder.nat.computableInPolyTime.comp hv))
    (computableInPolyTime_val.comp hdesc)).encoding_comp

abbrev bbDecodablePairing : DecodablePairingGroupFamily :=
  DecodablePairingGroupFamily.ofDecodable bbDecodableFields
    primeFields.self primeFields.self
    (fun _ => LinearMap.mul (ZMod _) (ZMod _))
    (fun _ => mul_one 1)
    bbPrimePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp [bbPrimePairEncoded, ZMod.val_mul])
    computableInPolyTime_bbPrimePairEncoded

/-- Concrete `FullDecodablePairingGroupFamily` over `primeFields` (`ZMod p` for `G₀`, `G₁`, and
`GT`) with canonical binary word decoders `bbPrimeDecode`. -/
abbrev bbFullDecodablePairing : FullDecodablePairingGroupFamily :=
  FullDecodablePairingGroupFamily.ofDecodable
    bbDecodablePairing
    bbPrimeDecode bbPrimeDecode_encode
    bbPrimeEncode_eq_of_decode_eq_some computableInPolyTime_bbIsElem
    bbPrimeDecode bbPrimeDecode_encode
    bbPrimeEncode_eq_of_decode_eq_some computableInPolyTime_bbIsElem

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
  enc2Bits (d₀W, d₁W)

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
  enc3Bits (c₀W, c₁W, c₂W)

private theorem primeSMul_bits (p : PrimeDesc) (a : ℕ) (x : ZMod p.val) :
    primeSMul (p, a, x.val.bits) = ((a : ZMod p.val) * x).val.bits :=
  primeFields.smul_encode p a x

private theorem primeAdd_bits (p : PrimeDesc) (x y : ZMod p.val) :
    primeAdd (p, x.val.bits, y.val.bits) = (x + y).val.bits :=
  primeFields.add_encode p x y

private theorem bbPrimePairEncoded_bits (p : PrimeDesc) (u v : ZMod p.val) :
    bbPrimePairEncoded (p, u.val.bits, v.val.bits) = (u * v).val.bits := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp [bbPrimePairEncoded, ZMod.val_mul]

private theorem bb1ZMod7SK_match_eq :
    bb1ZMod7SK 2 4 5 3 6 = enc2Bits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7SK]
  simp only [primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7SK_wrong_eq :
    bb1ZMod7SK 2 4 5 4 6 = enc2Bits ((2 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7SK]
  simp only [primeSMul_bits, primeAdd_bits]
  rfl

private theorem bb1ZMod7CT_eq :
    bb1ZMod7CT 2 4 5 3 3 5 = enc3Bits ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
      (5 : ZMod 7).val.bits) := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  dsimp only [bb1ZMod7CT]
  simp only [primeSMul_bits, primeAdd_bits, bbPrimePairEncoded_bits]
  rfl

private theorem bb1Word_zmod7_decrypt_val (d₀ d₁ : ZMod 7) :
    bbFullDecodablePairing.bb1WordDecrypt d7
      (enc2Bits (d₀.val.bits, d₁.val.bits))
      (enc3Bits ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) =
      some (1 + (7 - 1 : ZMod 7) * (d₀ * 3) + d₁ * 5 : ZMod 7).val.bits := by
  have : NeZero d7.val := ⟨d7.property.ne_zero⟩
  have h0 : bbDecodablePairing.isElem₀ (d7, d₀.val.bits) = true :=
    bbFullDecodablePairing.isElem₀_encode d7 d₀
  have h1 : bbDecodablePairing.isElem₀ (d7, d₁.val.bits) = true :=
    bbFullDecodablePairing.isElem₀_encode d7 d₁
  have hT : bbFullDecodablePairing.isElemT (d7, (ZMod.val (1 : ZMod 7)).bits) = true :=
    bbFullDecodablePairing.isElemT_encode d7 1
  have h13 : bbFullDecodablePairing.isElem₁ (d7, (ZMod.val (3 : ZMod 7)).bits) = true :=
    bbFullDecodablePairing.isElem₁_encode d7 3
  have h15 : bbFullDecodablePairing.isElem₁ (d7, (ZMod.val (5 : ZMod 7)).bits) = true :=
    bbFullDecodablePairing.isElem₁_encode d7 5
  dsimp only [bb1WordDecrypt]
  simp only [dec2Bits_enc2Bits, dec3Bits_enc3Bits, beq_self_eq_true,
    h0, h1, hT, h13, h15, Bool.and_self, ↓reduceIte,
    bbPrimePairEncoded_bits, primeSMul_bits, primeAdd_bits]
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
  · have hct : enc3Bits ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
        (5 : ZMod 7).val.bits) ++ [true] =
        enc3Bits ((1 : ZMod 7).val.bits, (3 : ZMod 7).val.bits,
          (5 : ZMod 7).val.bits ++ [true]) := by
      simp [enc3Bits, enc2Bits, encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₁ (d7, (5 : ZMod 7).val.bits ++ [true]) = false := by
      simp only [isElem₁, toDecodableG₁, DecodablePrimeOrderGroupFamily.isElem, bbPrimeDecode]
      decide
    rw [hct]; dsimp only [bb1WordDecrypt]
    rw [dec2Bits_enc2Bits, dec3Bits_enc3Bits, hbad]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · have hsk : enc2Bits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) ++ [false] =
        enc2Bits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits ++ [false]) := by
      simp [enc2Bits, encProd, List.append_assoc]
    have hbad : bbFullDecodablePairing.isElem₀ (d7, (6 : ZMod 7).val.bits ++ [false]) = false := by
      simp only [DecodablePairingGroupFamily.isElem₀, DecodablePairingGroupFamily.toDecodableG₀,
        DecodablePrimeOrderGroupFamily.isElem, bbPrimeDecode]
      decide
    rw [hsk]; dsimp only [bb1WordDecrypt]
    rw [dec2Bits_enc2Bits, dec3Bits_enc3Bits, hbad]
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [bb1IsValidId]; decide
  · simp only [bb1IsValidId]; decide

/-- Word-level support completeness specialized to `bbFullDecodablePairing` at `d7`. -/
theorem bb1WordScheme_d7_support_correct {keys : List Bool × List Bool} {idW mW skW ctW : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (bbFullDecodablePairing.bb1WordSetup 4 d7)).support)
    (hid : bb1IsValidId bbFullDecodablePairing.toPairingGroupFamily d7 idW = true)
    (hm : bbFullDecodablePairing.isElemT (d7, mW) = true)
    (hsk : skW ∈ (ProbComp.eval (bbFullDecodablePairing.bb1WordKeyGen 4 d7 keys.2 idW)).support)
    (hct : ctW ∈ (ProbComp.eval
      (bbFullDecodablePairing.bb1WordEncrypt 4 d7 keys.1 idW mW)).support) :
    bbFullDecodablePairing.bb1WordDecrypt d7 skW ctW = some mW :=
  bbFullDecodablePairing.bb1WordScheme_correct 4 d7 hkeys hid hm hsk hct

/-- Trivial uniform strict PPT selective adversary targeting `id* = 1`, zero messages `(0, 0)`,
and constant output `false`. -/
def constZeroIBEAdversary : SelectiveIBEAdversaryOf (List Bool) where
  target _ := return (Nat.bits 1, [])
  choose _ _ _ := return (([], []), [])
  guess _ _ _ := return false

theorem isPPT_constZeroIBEAdversary :
    constZeroIBEAdversary.IsPPT encBits := by
  refine ⟨?_, ?_, ?_⟩
  · have ht : ComputableInPolyTime (fun _ : ℕ => (Nat.bits 1, ([] : List Bool))) encUnary
        (encProd encBits encBits) :=
      (ComputableInPolyTime.const (Nat.bits 1)).prod (ComputableInPolyTime.const ([] : List Bool))
    exact ht.isPPTOn.congr fun _ => rfl
  · have hch : ComputableInPolyTime
        (fun _ : ℕ × List Bool × List Bool =>
          ((([] : List Bool), ([] : List Bool)), ([] : List Bool)))
        (encProd encUnary (encProd encBits encBits)) (encChoiceOut encBits) :=
      ComputableInPolyTime.const _
    exact hch.isOraclePPTOn.congr fun ⟨_, _, _⟩ _ _ _ => rfl
  · have hgu : ComputableInPolyTime (fun _ : ℕ × List Bool × List Bool => false)
        encGuessInput encBool := ComputableInPolyTime.const false
    exact hgu.isOraclePPTOn.congr fun ⟨_, _, _⟩ _ _ _ => rfl

/-- Concrete `advantage_bb1WordIBE_le_dbdh` instantiation at `bertrandPrime` on
`constZeroIBEAdversary`. -/
theorem advantage_constZero_bb1WordIBE_le_dbdh :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n : ℕ,
      Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn
          (bbFullDecodablePairing.bb1Valid bertrandPrime)
          (bbFullDecodablePairing.bb1WordIBE bertrandPrime)
          constZeroIBEAdversary.toAdaptive.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn
          (bbFullDecodablePairing.bb1Valid bertrandPrime)
          (bbFullDecodablePairing.bb1WordIBE bertrandPrime)
          constZeroIBEAdversary.toAdaptive.toPrivate true n)) ≤
        2 * Game.advantage
          (bbFullDecodablePairing.dbdhRealGame (fun m => PMF.pure (bertrandPrime m))
            (bbFullDecodablePairing.bb1ToDBDH constZeroIBEAdversary) n)
          (bbFullDecodablePairing.dbdhRandomGame (fun m => PMF.pure (bertrandPrime m))
            (bbFullDecodablePairing.bb1ToDBDH constZeroIBEAdversary) n) +
          (Q n : ℝ≥0) / 2 ^ n :=
  bbFullDecodablePairing.advantage_bb1WordIBE_le_dbdh bertrandPrime
    polynomiallyBounded_bertrandPrime isPPT_constZeroIBEAdversary

/-- Conditional asymptotic selective-ID security instantiation for word-level `BB1` on
`bbFullDecodablePairing` at `bertrandPrime`. -/
theorem bb1WordIBE_ibeSelectiveOn_bertrand
    (hDBDH : bbFullDecodablePairing.DecisionBDH fun n => PMF.pure (bertrandPrime n)) :
    Encryption.IBESelectiveOn (bbFullDecodablePairing.bb1Valid bertrandPrime) encBits
      (bbFullDecodablePairing.bb1WordIBE bertrandPrime) :=
  PairingGroupFamily.DecisionBDH.bb1WordIBE_ibeSelectiveOn bbFullDecodablePairing hDBDH
    polynomiallyBounded_bertrandPrime

noncomputable def bbDbdhZeroTest : bbFullDecodablePairing.DBDHDistinguisher :=
  fun _ _ u _ _ _ z => pure (decide (u = 0) && decide (z = 0))

theorem bbDbdhZeroTest_isPPT : bbDbdhZeroTest.IsPPT := by
  have hflat : ComputableInPolyTime
      (fun x : bbFullDecodablePairing.DBDHInput =>
        (x.secParam, x.groupParameters, bbFullDecodablePairing.G₀.encode _ x.leftZero,
          bbFullDecodablePairing.G₁.encode _ x.leftOne,
          bbFullDecodablePairing.G₀.encode _ x.rightZero,
          bbFullDecodablePairing.G₁.encode _ x.thirdOne,
          bbFullDecodablePairing.GT.encode _ x.candidateTarget))
      bbFullDecodablePairing.encDBDHInput bbFullDecodablePairing.encWordDBDHInput :=
    (ComputableInPolyTime.id' (encIn := bbFullDecodablePairing.encDBDHInput)).of_enc_eq fun y =>
      (bbFullDecodablePairing.encDBDHInput_apply y).symm
  have hd := hflat.snd'.fst'
  have hu₀ := hflat.snd'.snd'.fst'
  have hz := hflat.snd'.snd'.snd'.snd'.snd'.snd'
  have hzero₀_eq :
      (fun x : bbFullDecodablePairing.DBDHInput =>
        bbFullDecodablePairing.G₀.encode x.groupParameters 0) =
      (fun x : bbFullDecodablePairing.DBDHInput =>
        bbFullDecodablePairing.G₀.smul (x.groupParameters, 0,
          bbFullDecodablePairing.G₀.encode x.groupParameters
            (bbFullDecodablePairing.G₀.generator x.groupParameters))) := by
    funext x; rw [bbFullDecodablePairing.G₀.smul_encode]; simp
  have hzero₀ : ComputableInPolyTime
      (fun x : bbFullDecodablePairing.DBDHInput =>
        bbFullDecodablePairing.G₀.encode x.groupParameters 0)
      bbFullDecodablePairing.encDBDHInput encBits := by
    rw [hzero₀_eq]
    exact bbFullDecodablePairing.G₀.computableInPolyTime_smul_comp hd (ComputableInPolyTime.const 0)
      (bbFullDecodablePairing.G₀.computableInPolyTime_encode_generator hd)
  have hzeroT_eq :
      (fun x : bbFullDecodablePairing.DBDHInput =>
        bbFullDecodablePairing.GT.encode x.groupParameters 0) =
      (fun x : bbFullDecodablePairing.DBDHInput =>
        bbFullDecodablePairing.GT.smul (x.groupParameters, 0,
          bbFullDecodablePairing.GT.encode x.groupParameters
            (bbFullDecodablePairing.GT.generator x.groupParameters))) := by
    funext x; rw [bbFullDecodablePairing.GT.smul_encode]; simp
  have hzeroT : ComputableInPolyTime
      (fun x : bbFullDecodablePairing.DBDHInput =>
        bbFullDecodablePairing.GT.encode x.groupParameters 0)
      bbFullDecodablePairing.encDBDHInput encBits := by
    rw [hzeroT_eq]
    exact bbFullDecodablePairing.GT.computableInPolyTime_smul.comp
      (hd.prod ((ComputableInPolyTime.const 0).prod
        (bbFullDecodablePairing.GT.computableInPolyTime_encode_generator hd)))
  refine ((hu₀.beq hzero₀).bool_and' (hz.beq hzeroT)).isPPTOn.congr fun x => ?_
  have : NeZero x.groupParameters.val := ⟨x.groupParameters.property.ne_zero⟩
  have hbit : ∀ y : ZMod x.groupParameters.val,
      (y.val.bits == (0 : ℕ).bits) = decide (y = 0) := by
    intro y; by_cases hy : y = 0
    · simp [hy]
    · have hnz : y.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hy
      have hnil : y.val.bits ≠ [] := by simp [hnz]
      simp [hy, hnil]
  simpa [bbDbdhZeroTest, primeFields] using
    congrArg PMF.pure (congrArg₂ (· && ·) (hbit x.leftZero) (hbit x.candidateTarget))

theorem succProbability_dbdhRealGame_bbDbdhZeroTest (n : ℕ) :
    Game.succProbability (bbFullDecodablePairing.dbdhRealGame (fun _ => PMF.pure d7)
      bbDbdhZeroTest n) = (7 : ℝ≥0)⁻¹ := by
  have ha : ∀ a b c : ZMod 7,
      (decide (a • (1 : ZMod 7) = 0) && decide ((a * b * c) • (1 : ZMod 7) = 0)) =
        decide (a = 0) := by
    intro a b c; by_cases h : a = 0 <;> simp [h]
  simp only [PairingGroupFamily.dbdhRealGame, Game.withSetup_pure, eval_dbdhRealExperiment,
    bbDbdhZeroTest, ProbComp.eval_pure]
  change (((PMF.uniformOfFintype (ZMod 7)).bind fun a =>
    (PMF.uniformOfFintype (ZMod 7)).bind fun b =>
      (PMF.uniformOfFintype (ZMod 7)).bind fun c =>
        PMF.pure (decide (a • (1 : ZMod 7) = 0) &&
          decide ((a * b * c) • (1 : ZMod 7) = 0))) true).toNNReal = (7 : ℝ≥0)⁻¹
  simp_rw [ha, PMF.bind_const]
  rw [PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  norm_num

theorem succProbability_dbdhRandomGame_bbDbdhZeroTest (n : ℕ) :
    Game.succProbability (bbFullDecodablePairing.dbdhRandomGame (fun _ => PMF.pure d7)
      bbDbdhZeroTest n) = (7 : ℝ≥0)⁻¹ ^ 2 := by
  simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup_pure, eval_dbdhRandomExperiment,
    bbDbdhZeroTest, ProbComp.eval_pure, PMF.bind_const]
  rw [Game.succProbability]
  have hr : ∀ a d : ZMod 7,
      (decide (a • (1 : ZMod 7) = 0) && decide (d • (1 : ZMod 7) = 0)) =
        (decide (a = 0) && decide (d = 0)) := by
    simp
  change (((PMF.uniformOfFintype (ZMod 7)).bind fun a =>
    (PMF.uniformOfFintype (ZMod 7)).bind fun d =>
      PMF.pure (decide (a • (1 : ZMod 7) = 0) &&
        decide (d • (1 : ZMod 7) = 0))) true).toNNReal = (7 : ℝ≥0)⁻¹ ^ 2
  simp_rw [hr]
  rw [← ENNReal.toNNReal_coe ((7 : ℝ≥0)⁻¹ ^ 2)]
  congr 1
  simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and,
    Finset.sum_ite_eq', sq]

/-- Fixed-group `d7` nonvacuity witness: `DecisionBDH` fails on the constant group `d7`, confirming
that the asymptotic hypothesis in `bb1WordIBE_ibeSelectiveOn_bertrand` is non-trivial. -/
theorem not_decisionBDH_const_d7 :
    ¬ bbFullDecodablePairing.DecisionBDH (fun _ => PMF.pure d7) := by
  intro h
  have hnegl := h bbDbdhZeroTest bbDbdhZeroTest_isPPT
  have hconst : (fun n => Game.advantage
      (bbFullDecodablePairing.dbdhRealGame (fun _ => PMF.pure d7) bbDbdhZeroTest n)
      (bbFullDecodablePairing.dbdhRandomGame (fun _ => PMF.pure d7) bbDbdhZeroTest n)) =
      fun _ => nndist ((7 : ℝ≥0)⁻¹) ((7 : ℝ≥0)⁻¹ ^ 2) := by
    funext n
    rw [Game.advantage, succProbability_dbdhRealGame_bbDbdhZeroTest,
      succProbability_dbdhRandomGame_bbDbdhZeroTest]
  rw [hconst] at hnegl
  exact not_negligible_const
    (by rw [← NNReal.coe_ne_zero, coe_nndist, NNReal.dist_eq]; norm_num) hnegl

/-! ### Axiom guards -/

/--
info: 'Cslib.Crypto.PairingGroupFamily.bb1TypedIBE_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PairingGroupFamily.bb1TypedIBE_correct

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordScheme_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.bb1WordScheme_correct

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.isPPTOn_bb1WordSetup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.isPPTOn_bb1WordSetup

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.isPPTOn_bb1WordKeyGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.isPPTOn_bb1WordKeyGen

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.isPPTOn_bb1WordEncrypt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.isPPTOn_bb1WordEncrypt

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.computableInPolyTime_bb1WordDecrypt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.computableInPolyTime_bb1WordDecrypt

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.isPPT_bb1ToDBDH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.isPPT_bb1ToDBDH

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.advantage_bb1WordIBE_le_dbdh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.advantage_bb1WordIBE_le_dbdh

/--
info: 'Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordIBE_ibeSelectiveOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FullDecodablePairingGroupFamily.bb1WordIBE_ibeSelectiveOn

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.bb1WordIBE_ibeSelectiveOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PairingGroupFamily.DecisionBDH.bb1WordIBE_ibeSelectiveOn

/--
info: 'CslibFrontierTests.Crypto.BonehBoyenIBESecurity.bb1WordIBE_ibeSelectiveOn_bertrand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bb1WordIBE_ibeSelectiveOn_bertrand

end CslibFrontierTests.Crypto.BonehBoyenIBESecurity
