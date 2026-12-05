/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for word-level BGLS verifiably encrypted signatures and asymptotic security

An ordinary `module` client of `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Scheme`
and `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security`:

1. **Decodable pairing fixture:** constructs `primeDecodableFields` and `primeDecodablePairing`
   over the prime-order additive groups `ZMod p` from `CslibFrontierTests.Crypto.PrimeFieldGroups`.
2. **Concrete word-level execution and encoding boundaries over `ZMod 7`:** exercises
   `vesAdjKeyCheckWord`, `isValidVES`, `vesVerifyWord`, and `vesAdjudicateWord` on honest,
   re-randomized, tampered, wrong-key, non-canonical, and malformed inputs.
3. **Asymptotic endpoint ergonomics:** certifies adaptive `VESForger` and `VESOpacityAdversary`
   witnesses and instantiates `CoCDH.vesUnforgeable` and `CoCDH.vesOpaque` on Bertrand primes.
4. **Nonvacuity witnesses:** proves `not_vesUnforgeable_const` and `not_vesOpaque_const`, showing
   both security notions fail for every fixed-group constant parameter sequence `fun _ => d`.
5. **Axiom guards:** verifies via `#guard_msgs` that all main public theorems depend only on
   `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.VerifiablyEncryptedSigSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DecodablePairingGroupFamily
open Cslib.Crypto.VerifiablyEncryptedSig Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### Decodable pairing fixture over `primeFields` -/

private def primeDecode (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if w == ((ofBits w % p.val).bits) then some (ofBits w : ZMod p.val) else none

private theorem primeDecode_encode (p : PrimeDesc) (x : ZMod p.val) :
    primeDecode p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hxlt : x.val < p.val := ZMod.val_lt x
  simp only [primeDecode, ofBits_bits, Nat.mod_eq_of_lt hxlt, beq_self_eq_true,
    ↓reduceIte, ZMod.natCast_zmod_val]

private theorem primeEncode_eq_of_decode_eq_some {p : PrimeDesc} {w : List Bool} {x : ZMod p.val}
    (h : primeDecode p w = some x) : w = primeFields.encode p x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  simp only [primeDecode] at h
  split at h
  · rename_i heq
    rw [Option.some.injEq] at h
    have hw : w = (ofBits w % p.val).bits := beq_iff_eq.mp heq
    have hval : x.val = ofBits w % p.val := by
      rw [← h, ZMod.val_natCast]
    simpa only [primeFields, hval] using hw
  · cases h

private theorem computableInPolyTime_primeIsElem :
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

private abbrev primeDecodableFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := primeDecode
  decode_encode := primeDecode_encode
  encode_eq_of_decode_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElem := computableInPolyTime_primeIsElem

private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

private abbrev primeDecodablePairing : DecodablePairingGroupFamily :=
  DecodablePairingGroupFamily.ofDecodable primeDecodableFields primeFields.self primeFields.self
    (fun d => LinearMap.mul (ZMod d.val) (ZMod d.val))
    (fun _ => by simp [primeDecodableFields, primeFields, self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp [primePairEncoded, primeFields, self, primeDecodableFields, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-! ### Concrete word-level execution and encoding boundaries over `ZMod 7` -/

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

private abbrev P7 : PairingGroupFamily := primeDecodablePairing.toPairingGroupFamily

private def pkS7 : List Bool :=
  primeDecodablePairing.G₁.encode d7 ((3 : ZMod 7) • primeDecodablePairing.G₁.generator d7)
private def pkA₁7 : List Bool :=
  primeDecodablePairing.G₀.encode d7 ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7)
private def pkA₂7 : List Bool :=
  primeDecodablePairing.G₁.encode d7 ((4 : ZMod 7) • primeDecodablePairing.G₁.generator d7)
private def skA7 : List Bool := primeDecodablePairing.G₀.encScalar d7 (4 : ZMod 7)
private def h5Word7 : List Bool := primeDecodablePairing.G₀.encode d7 (5 : ZMod 7)
private def sig5Word7 : List Bool :=
  primeDecodablePairing.G₀.encode d7 ((3 : ZMod 7) • (5 : ZMod 7))

private def vesWord7 (r : ZMod 7) : List Bool :=
  encodeVES primeDecodablePairing.toPairingGroupFamily d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).createVES (3 : ZMod 7)
      ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) (5 : ZMod 7) r)

private def rerandWord7 (r r' : ZMod 7) : List Bool :=
  encodeVES primeDecodablePairing.toPairingGroupFamily d7
    ((toParams primeDecodablePairing.toPairingGroupFamily d7).reRand
      ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) r'
      ((toParams primeDecodablePairing.toPairingGroupFamily d7).createVES (3 : ZMod 7)
        ((4 : ZMod 7) • primeDecodablePairing.G₀.generator d7) (5 : ZMod 7) r))

theorem vesWord_zmod7_encoding_boundaries :
    vesAdjKeyCheckWord primeDecodablePairing d7 pkA₁7 pkA₂7 = true ∧
    vesAdjKeyCheckWord primeDecodablePairing d7 pkA₁7
      (P7.G₁.encode d7 ((5 : ZMod 7) • P7.G₁.generator d7)) = false ∧
    vesAdjKeyCheckWord primeDecodablePairing d7 [true, false] pkA₂7 = false ∧
    vesAdjKeyCheckWord primeDecodablePairing d7 (Nat.bits 8) pkA₂7 = false ∧
    isValidVES primeDecodablePairing d7 (vesWord7 2) = true ∧
    isValidVES primeDecodablePairing d7 [] = false ∧
    isValidVES primeDecodablePairing d7 [true] = false ∧
    isValidVES primeDecodablePairing d7 (encWordPair ([true, false], P7.G₀.encode d7 0)) = false ∧
    isValidVES primeDecodablePairing d7 (encWordPair (Nat.bits 8, P7.G₀.encode d7 0)) = false ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 [true] = false := by
  decide

private def ves7BadOmegaWord : List Bool :=
  let v := (toParams P7 d7).createVES 3 ((4 : ZMod 7) • P7.G₀.generator d7) 5 2
  encodeVES P7 d7 ⟨v.omega + 1, v.mu⟩

private def ves7BadMuWord : List Bool :=
  let v := (toParams P7 d7).createVES 3 ((4 : ZMod 7) • P7.G₀.generator d7) 5 2
  encodeVES P7 d7 ⟨v.omega, v.mu + 1⟩

theorem vesWord_zmod7_verify_and_adjudicate :
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (vesWord7 2) = true ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (rerandWord7 2 3) = true ∧
    vesAdjudicateWord P7 d7 skA7 (vesWord7 2) = sig5Word7 ∧
    vesAdjudicateWord P7 d7 skA7 (rerandWord7 2 3) = sig5Word7 ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadOmegaWord = false ∧
    vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadMuWord = false ∧
    vesVerifyWord primeDecodablePairing d7
      (primeDecodablePairing.G₁.encode d7 ((2 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      pkA₂7 h5Word7 (vesWord7 2) = false ∧
    vesVerifyWord primeDecodablePairing d7 pkS7
      (primeDecodablePairing.G₁.encode d7 ((5 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      h5Word7 (vesWord7 2) = false := by
  have h1 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (vesWord7 2) = true := by
    rw [pkS7, pkA₂7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]; decide
  have h2 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (rerandWord7 2 3) = true := by
    rw [pkS7, pkA₂7, h5Word7, rerandWord7, vesVerifyWord_iff_verifyVES]; decide
  have h3 : vesAdjudicateWord P7 d7 skA7 (vesWord7 2) = sig5Word7 := by
    rw [skA7, vesWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]; decide
  have h4 : vesAdjudicateWord P7 d7 skA7 (rerandWord7 2 3) = sig5Word7 := by
    rw [skA7, rerandWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]; decide
  have h5 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadOmegaWord = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, pkA₂7, h5Word7, ves7BadOmegaWord,
      vesVerifyWord_iff_verifyVES]; decide
  have h6 : vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 ves7BadMuWord = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, pkA₂7, h5Word7, ves7BadMuWord,
      vesVerifyWord_iff_verifyVES]; decide
  have h7 : vesVerifyWord primeDecodablePairing d7
      (primeDecodablePairing.G₁.encode d7 ((2 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      pkA₂7 h5Word7 (vesWord7 2) = false := by
    rw [Bool.eq_false_iff, ne_eq, pkA₂7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]; decide
  have h8 : vesVerifyWord primeDecodablePairing d7 pkS7
      (primeDecodablePairing.G₁.encode d7 ((5 : ZMod 7) • primeDecodablePairing.G₁.generator d7))
      h5Word7 (vesWord7 2) = false := by
    rw [Bool.eq_false_iff, ne_eq, pkS7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]; decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem vesWord_zmod7_exhaustive_completeness :
    ∀ r r' : ZMod 7,
      vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (vesWord7 r) = true ∧
      vesVerifyWord primeDecodablePairing d7 pkS7 pkA₂7 h5Word7 (rerandWord7 r r') = true ∧
      vesAdjudicateWord P7 d7 skA7 (vesWord7 r) = sig5Word7 ∧
      vesAdjudicateWord P7 d7 skA7 (rerandWord7 r r') = sig5Word7 := by
  intro r r'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pkS7, pkA₂7, h5Word7, vesWord7, vesVerifyWord_iff_verifyVES]; revert r; decide
  · rw [pkS7, pkA₂7, h5Word7, rerandWord7, vesVerifyWord_iff_verifyVES]; revert r r'; decide
  · rw [skA7, vesWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]; revert r; decide
  · rw [skA7, rerandWord7, sig5Word7, vesAdjudicateWord_encodeVES,
      (primeDecodablePairing.G₀.encode_injective d7).eq_iff]; revert r r'; decide

/-! ### Asymptotic API instantiation with adaptive strict-PPT adversaries -/

private def demoVESForger (P : PairingGroupFamily) : VESForger P :=
  fun _ d _ _ _ => do
    let ves ← List.take 4 <$> ProbOracleComp.query (.createVES, [false])
    let _ ← List.take 4 <$> ProbOracleComp.query (.adjudicate, encWordPair ([false], ves))
    let _ ← List.take 4 <$> ProbOracleComp.query (.hash, [true])
    return ([true], encWordPair (P.G₀.encode d 0, P.G₀.encode d 0))

private theorem demoVESForger_isOraclePPT (P : PairingGroupFamily) :
    (demoVESForger P).IsOraclePPT := by
  unfold VESForger.IsOraclePPT demoVESForger
  let E0 := encVESPublicInput P
  have hq1 : IsOraclePPTOn E0 encBits
      (fun _ => List.take 4 <$> ProbOracleComp.query (VESOracleOp.createVES, [false])) :=
    IsOraclePPTOn.query_take VESOracleOp.createVES (.const [false]) (.const 4)
  apply hq1.bind_with (middle := encBits)
  let E1 := encProd E0 encBits
  have hpay2 : ComputableInPolyTime (fun p : VESPublicInput P × List Bool =>
      encWordPair ([false], p.2)) E1 encBits :=
    ((ComputableInPolyTime.const [false]).prod (ComputableInPolyTime.snd E0 encBits)).of_enc_eq
      fun _ => rfl
  have hq2 : IsOraclePPTOn E1 encBits
      (fun p => List.take 4 <$> ProbOracleComp.query (VESOracleOp.adjudicate,
        encWordPair ([false], p.2))) :=
    IsOraclePPTOn.query_take VESOracleOp.adjudicate hpay2 (.const 4)
  apply hq2.bind_with (middle := encBits)
  let E2 := encProd E1 encBits
  have hq3 : IsOraclePPTOn E2 encBits
      (fun _ => List.take 4 <$> ProbOracleComp.query (VESOracleOp.hash, [true])) :=
    IsOraclePPTOn.query_take VESOracleOp.hash (.const [true]) (.const 4)
  apply hq3.bind_with (middle := encBits)
  let E3 := encProd E2 encBits
  have hd3 : ComputableInPolyTime
      (fun x : ((VESPublicInput P × List Bool) × List Bool) × List Bool =>
        x.1.1.1.groupParameters) E3 P.G₀.encDesc :=
    encVESPublicInput_groupParameters_polyTime P
      ((ComputableInPolyTime.fst E0 encBits).comp
        ((ComputableInPolyTime.fst E1 encBits).comp (ComputableInPolyTime.fst E2 encBits)))
  have hz3 := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd3
  have hout : ComputableInPolyTime
      (fun x : ((VESPublicInput P × List Bool) × List Bool) × List Bool =>
        ([true], encWordPair (P.G₀.encode x.1.1.1.groupParameters 0,
          P.G₀.encode x.1.1.1.groupParameters 0))) E3 encWordPair :=
    (ComputableInPolyTime.const [true]).prod ((hz3.prod hz3).of_enc_eq fun _ => rfl)
  exact hout.isOraclePPTOn

private def demoVESOpacityAdversary (P : PairingGroupFamily) : VESOpacityAdversary P :=
  fun _ d _ _ _ => do
    let _ ← List.take 4 <$> ProbOracleComp.query (false, [true])
    let _ ← List.take 4 <$> ProbOracleComp.query (true, [true])
    return ([true], P.G₀.encode d 0)

private theorem demoVESOpacityAdversary_isOraclePPT (P : PairingGroupFamily) :
    (demoVESOpacityAdversary P).IsOraclePPT := by
  unfold VESOpacityAdversary.IsOraclePPT demoVESOpacityAdversary
  let E0 := encVESPublicInput P
  have hq1 : IsOraclePPTOn E0 encBits
      (fun _ => List.take 4 <$> ProbOracleComp.query (false, [true])) :=
    IsOraclePPTOn.query_take false (.const [true]) (.const 4)
  apply hq1.bind_with (middle := encBits)
  let E1 := encProd E0 encBits
  have hq2 : IsOraclePPTOn E1 encBits
      (fun _ => List.take 4 <$> ProbOracleComp.query (true, [true])) :=
    IsOraclePPTOn.query_take true (.const [true]) (.const 4)
  apply hq2.bind_with (middle := encBits)
  let E2 := encProd E1 encBits
  have hd2 : ComputableInPolyTime
      (fun x : (VESPublicInput P × List Bool) × List Bool => x.1.1.groupParameters)
      E2 P.G₀.encDesc :=
    encVESPublicInput_groupParameters_polyTime P
      ((ComputableInPolyTime.fst E0 encBits).comp (ComputableInPolyTime.fst E1 encBits))
  have hout : ComputableInPolyTime
      (fun x : (VESPublicInput P × List Bool) × List Bool =>
        ([true], P.G₀.encode x.1.1.groupParameters 0)) E2 encWordPair :=
    (ComputableInPolyTime.const [true]).prod
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd2)
  exact hout.isOraclePPTOn

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private def bertrandPrime (n : ℕ) : primeDecodablePairing.G₀.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (primeDecodablePairing.G₀.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

private instance instFintypePrimeCarrier (p : PrimeDesc) :
    Fintype (primeDecodablePairing.G₀.Carrier p) :=
  @ZMod.fintype p.val ⟨p.property.ne_zero⟩

-- Check end-to-end consistency of `CoCDH.vesUnforgeable` and `CoCDH.vesOpaque` (and their
-- application to adaptive strict-PPT adversaries) under Bertrand primes.
example
    (hCoCDH : primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁
      fun n => PMF.pure (bertrandPrime n))
    (hdesc : ComputableInPolyTime bertrandPrime encUnary primeDecodablePairing.G₀.encDesc) :
    Negligible (fun n => Game.succProbability
      (vesUnforgeGame primeDecodablePairing bertrandPrime (demoVESForger P7) n)) ∧
    Negligible (fun n => Game.succProbability
      (vesOpacityGame primeDecodablePairing (fun n => PMF.pure (bertrandPrime n))
        (demoVESOpacityAdversary P7) n)) := by
  have hunf := CoCDH.vesUnforgeable primeDecodablePairing hCoCDH hdesc
  have hopa := CoCDH.vesOpaque primeDecodablePairing hCoCDH (by
    obtain ⟨c, k, hc⟩ := polynomiallyBounded_iff_le.mp polynomiallyBounded_bertrandPrime
    refine ⟨c, k, fun n d hd => ?_⟩
    rw [PMF.mem_support_pure_iff] at hd
    subst hd
    exact hc n)
  exact ⟨hunf (demoVESForger P7) (demoVESForger_isOraclePPT P7),
    hopa (demoVESOpacityAdversary P7) (demoVESOpacityAdversary_isOraclePPT P7)⟩

/-! ### Nonvacuity of `VESUnforgeable` and `VESOpaque` -/

private def zeroVESForger (P : PairingGroupFamily) : VESForger P :=
  fun _ d _ _ _ => pure ([], encWordPair (P.G₀.encode d 0, P.G₀.encode d 0))

private theorem zeroVESForger_isOraclePPT (P : PairingGroupFamily) :
    (zeroVESForger P).IsOraclePPT := by
  unfold VESForger.IsOraclePPT zeroVESForger
  have hd := encVESPublicInput_groupParameters_polyTime P ComputableInPolyTime.id'
  have hz := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hout : ComputableInPolyTime
      (fun x : VESPublicInput P =>
        ([], encWordPair (P.G₀.encode x.groupParameters 0, P.G₀.encode x.groupParameters 0)))
      (encVESPublicInput P) encWordPair :=
    (ComputableInPolyTime.const []).prod ((hz.prod hz).of_enc_eq fun _ => rfl)
  exact hout.isOraclePPTOn

private theorem inv_order_le_vesUnforgeGame_zero (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (n : ℕ) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (vesUnforgeGame P (fun _ => d)
        (zeroVESForger P.toPairingGroupFamily) n) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]; exact P.G₀.card_carrier d
  have hne : ((P.G₀.order d : ℝ≥0)) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  have hge : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (vesUnforgeGame P (fun _ => d) (zeroVESForger P.toPairingGroupFamily) n) true := by
    simp only [vesUnforgeGame, zeroVESForger, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    have hinner (pkS pkA₂ : List Bool) (hpkS : ∃ x : P.G₁.Carrier d, P.G₁.encode d x = pkS)
        (hpkA₂ : ∃ y : P.G₁.Carrier d, P.G₁.encode d y = pkA₂) :
        (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
          ((oracle (P.G₀.Carrier d) ([] : List Bool) []).bind fun ⟨hStar, _⟩ =>
            PMF.pure (vesVerifyWord P d pkS pkA₂ (P.G₀.encode d hStar)
              (encWordPair (P.G₀.encode d 0, P.G₀.encode d 0)) && true)) true := by
      rcases hpkS with ⟨xS, rfl⟩
      rcases hpkA₂ with ⟨xA, rfl⟩
      have h0 : vesVerifyWord P d (P.G₁.encode d xS) (P.G₁.encode d xA)
          (P.G₀.encode d 0)
          (encodeVES P.toPairingGroupFamily d (⟨0, 0⟩ : VES (P.G₀.Carrier d))) = true := by
        rw [vesVerifyWord_iff_verifyVES]
        exact ⟨⟨0, 0⟩, rfl, by simp [Params.verifyVES, toParams]⟩
      simp only [encodeVES] at h0
      simp only [oracle, Cslib.memoize, List.lookup_nil, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, Bool.and_true]
      refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
      simp only [h0, PMF.pure_apply, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, hcard,
        ENNReal.coe_inv hne, ENNReal.coe_natCast, le_rfl]
    rw [PMF.bind_apply]
    have h1 : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
        ∑' k, (ProbComp.eval (vesSignerKeyGenWord P.toPairingGroupFamily n d)) k *
          (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [h1]
    refine tsum_le_tsum (fun k => ?_)
    by_cases hk : (ProbComp.eval (vesSignerKeyGenWord P.toPairingGroupFamily n d)) k = 0
    · simp [hk]
    · refine mul_le_mul_right ?_ _
      have hkMem : k ∈ (ProbComp.eval (vesSignerKeyGenWord P.toPairingGroupFamily n d)).support :=
        (PMF.mem_support_iff _ _).mpr hk
      rw [vesSignerKeyGenWord, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
        PMF.mem_support_map_iff] at hkMem
      obtain ⟨α, -, rfl⟩ := hkMem
      change ZMod (P.G₀.order d) at α
      rw [PMF.bind_apply]
      have h2 : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
          ∑' a, (ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)) a *
            (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [h2]
      refine tsum_le_tsum (fun a => ?_)
      by_cases ha : (ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)) a = 0
      · simp [ha]
      · refine mul_le_mul_right ?_ _
        have haMem : a ∈ (ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)).support :=
          (PMF.mem_support_iff _ _).mpr ha
        rw [eval_vesAdjKeyGenWord, PMF.mem_support_map_iff] at haMem
        obtain ⟨skA, -, rfl⟩ := haMem
        simpa [List.contains_nil] using hinner _ _ ⟨α • P.G₁.generator d, rfl⟩
          ⟨skA • P.G₁.generator d, rfl⟩
  rw [Game.succProbability]
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- **Nonvacuity of `VESUnforgeable`**: adaptive VES unforgeability fails for every fixed group
description `d`, because outputting `(m* = [], ves* = encodeVES ⟨0, 0⟩)` wins whenever `H([]) = 0`
(probability at least `1 / q`). -/
theorem not_vesUnforgeable_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    ¬ VESUnforgeable P (fun _ => d) := by
  intro hunf
  have hneg := hunf (zeroVESForger P.toPairingGroupFamily)
    (zeroVESForger_isOraclePPT P.toPairingGroupFamily)
  exact not_negligible_of_eventually_ge
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    (Filter.Eventually.of_forall fun n => inv_order_le_vesUnforgeGame_zero P d n) hneg

private def zeroVESOpacityAdversary (P : PairingGroupFamily) : VESOpacityAdversary P :=
  fun _ d _ _ _ => pure ([], P.G₀.encode d 0)

private theorem zeroVESOpacityAdversary_isOraclePPT (P : PairingGroupFamily) :
    (zeroVESOpacityAdversary P).IsOraclePPT := by
  unfold VESOpacityAdversary.IsOraclePPT zeroVESOpacityAdversary
  have hd := encVESPublicInput_groupParameters_polyTime P ComputableInPolyTime.id'
  have hout : ComputableInPolyTime
      (fun x : VESPublicInput P => ([], P.G₀.encode x.groupParameters 0))
      (encVESPublicInput P) encWordPair :=
    (ComputableInPolyTime.const []).prod
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)
  exact hout.isOraclePPTOn

private theorem inv_order_le_vesOpacityGame_zero (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [∀ d', Fintype (P.G₀.Carrier d')] (n : ℕ) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (vesOpacityGame P (fun _ => PMF.pure d)
        (zeroVESOpacityAdversary P.toPairingGroupFamily) n) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]; exact P.G₀.card_carrier d
  have hne : ((P.G₀.order d : ℝ≥0)) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  have hge : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (vesOpacityGame P (fun _ => PMF.pure d)
        (zeroVESOpacityAdversary P.toPairingGroupFamily) n) true := by
    simp only [vesOpacityGame, vesOpacityExperiment, zeroVESOpacityAdversary,
      ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    have hinner (xS : P.G₁.Carrier d) :
        (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
          ((oracle (P.G₀.Carrier d) ([] : List Bool) []).bind fun ⟨hStar, _⟩ =>
            PMF.pure (P.isElem₀ (d, P.G₀.encode d 0) &&
              decide (P.pairEncoded (d, P.G₀.encode d hStar, P.G₁.encode d xS) =
                P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (P.G₁.generator d))))) true := by
      have h0 : P.isElem₀ (d, P.G₀.encode d 0) = true :=
        P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
      have hp0 : P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d xS) =
          P.pairEncoded (d, P.G₀.encode d 0, P.G₁.encode d (P.G₁.generator d)) := by
        simp [P.pairEncoded_encode]
      simp only [oracle, Cslib.memoize, List.lookup_nil, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
      refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
      simp only [h0, hp0, decide_true, Bool.and_true, PMF.pure_apply, ↓reduceIte, mul_one,
        PMF.uniformOfFintype_apply, hcard, ENNReal.coe_inv hne, ENNReal.coe_natCast, le_rfl]
    rw [PMF.bind_apply]
    have h1 : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
        ∑' k, (ProbComp.eval (vesSignerKeyGenWord P.toPairingGroupFamily n d)) k *
          (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [h1]
    refine tsum_le_tsum (fun k => ?_)
    by_cases hk : (ProbComp.eval (vesSignerKeyGenWord P.toPairingGroupFamily n d)) k = 0
    · simp [hk]
    · refine mul_le_mul_right ?_ _
      have hkMem : k ∈ (ProbComp.eval (vesSignerKeyGenWord P.toPairingGroupFamily n d)).support :=
        (PMF.mem_support_iff _ _).mpr hk
      rw [vesSignerKeyGenWord, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
        PMF.mem_support_map_iff] at hkMem
      obtain ⟨α, -, rfl⟩ := hkMem
      change ZMod (P.G₀.order d) at α
      rw [PMF.bind_const]
      exact hinner (α • P.G₁.generator d)
  rw [Game.succProbability]
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- **Nonvacuity of `VESOpaque`**: chosen-VES opacity fails for every constant fixed-group setup
law `fun _ => PMF.pure d`, because outputting `(m* = [], σ* = encode 0)` wins whenever `H([]) = 0`
(probability at least `1 / q`). -/
theorem not_vesOpaque_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [∀ d', Fintype (P.G₀.Carrier d')] :
    ¬ VESOpaque P (fun _ => PMF.pure d) := by
  intro hopa
  have hneg := hopa (zeroVESOpacityAdversary P.toPairingGroupFamily)
    (zeroVESOpacityAdversary_isOraclePPT P.toPairingGroupFamily)
  exact not_negligible_of_eventually_ge
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    (Filter.Eventually.of_forall fun n => inv_order_le_vesOpacityGame_zero P d n) hneg

/-! ### Axiom guards -/

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesSignerKeyGenWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesSignerKeyGenWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesAdjKeyGenWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesAdjKeyGenWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesCreateWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesCreateWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isOraclePPTOn_vesWordCreate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isOraclePPTOn_vesWordCreate

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.computableInPolyTime_vesVerifyWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.computableInPolyTime_vesVerifyWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isOraclePPTOn_vesWordVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isOraclePPTOn_vesWordVerify

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesReRandWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isPPTOn_vesReRandWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.computableInPolyTime_vesAdjudicateWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.computableInPolyTime_vesAdjudicateWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.vesVerifyWord_vesCreateWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.vesVerifyWord_vesCreateWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.blsVerify_vesAdjudicateWord_of_vesVerifyWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.blsVerify_vesAdjudicateWord_of_vesVerifyWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.vesAdjudicateWord_eq_blsSign_of_vesVerifyWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.vesAdjudicateWord_eq_blsSign_of_vesVerifyWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.closeTo_vesReRandWord_vesCreateWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.closeTo_vesReRandWord_vesCreateWord

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isOraclePPT_vesToBlsForger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isOraclePPT_vesToBlsForger

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesUnforgeGame_le_bls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesUnforgeGame_le_bls

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.CoCDH.vesUnforgeable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.CoCDH.vesUnforgeable

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.isPPT_vesOpacityToCoCDHAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.isPPT_vesOpacityToCoCDHAdversary

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesOpacityGame_le_coCdh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesOpacityGame_le_coCdh

/-- info: 'Cslib.Crypto.VerifiablyEncryptedSig.CoCDH.vesOpaque' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.VerifiablyEncryptedSig.CoCDH.vesOpaque

end CslibFrontierTests.Crypto.VerifiablyEncryptedSigSecurity
