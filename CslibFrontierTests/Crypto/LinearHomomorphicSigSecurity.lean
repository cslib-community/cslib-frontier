/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Word-Level Linearly Homomorphic Signatures and Adaptive ROM Security

Verifies the executable word-level scheme (`Cslib.Crypto.LinearHomomorphicSig`) and its
security theorem (`Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure`) over a concrete
`DecodablePairingGroupFamily` built on `CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields`:

1. **Concrete word-level correctness (`p = 7`):** basis signing (`lhsWordSignBasis_verifies`)
   and homomorphic combination (`lhsWordCombine_verifies`).
2. **Negative boundaries:** non-canonical group-word encodings (`decode₀ d7 [false] = none`),
   tampered signature rejection (`lhsVerifyPred = false`), cross-identifier mix rejection, and
   malformed vector dimension rejection (`LHSTaggedWord.isValid = false`).
3. **Asymptotic unforgeability & co-CDH nonvacuity:** instantiation of `CoCDH.lhsSecure` and
   `CoCDH.lhsSecure_of_description` with a Bertrand-prime parameter schedule, plus `not_coCdh_const`
   showing that the co-CDH assumption fails on every fixed prime description.
4. **Axiom audit:** `#guard_msgs in #print axioms` verifying standard foundations only
   (`[propext, Classical.choice, Quot.sound]`).
-/

namespace CslibFrontierTests.Crypto.LinearHomomorphicSigSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.LinearHomomorphicSig
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.PrimeOrderGroupFixture
open scoped BigOperators NNReal

/-! ### Decodable prime-field pairing fixture -/

private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

private abbrev primePairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [primePairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

private def primeDecode₀ (p : PrimeDesc) (w : List Bool) : Option (ZMod p.val) :=
  if w = (ofBits w % p.val).bits then some (ofBits w : ZMod p.val) else none

private theorem primeDecode₀_encode (p : PrimeDesc) (x : ZMod p.val) :
    primeDecode₀ p (primeFields.encode p x) = some x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  have hmod : x.val % p.val = x.val := Nat.mod_eq_of_lt (ZMod.val_lt x)
  simp [primeDecode₀, ofBits_bits, hmod]

private theorem primeEncode_eq_of_decode₀_some {p : PrimeDesc} {w : List Bool} {x : ZMod p.val}
    (h : primeDecode₀ p w = some x) : w = primeFields.encode p x := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  dsimp only [primeDecode₀] at h
  split_ifs at h with heq
  injection h with hx
  change w = (ZMod.val x).bits
  rw [← hx, ZMod.val_natCast]
  exact heq

private theorem primeIsElem₀_polyTime :
    ComputableInPolyTime
      (fun p : PrimeDesc × List Bool => (primeDecode₀ p.1 p.2).isSome)
      (encProd encPrime encBits) encBool := by
  let hp := ComputableInPolyTime.id' (encIn := encProd encPrime encBits)
  have hw : ComputableInPolyTime (fun p : PrimeDesc × List Bool => p.2)
      (encProd encPrime encBits) encBits := hp.snd'
  have hmod := ComputableInPolyTime.binary_mod'
    (Decoder.nat.computableInPolyTime.comp hw) (computableInPolyTime_val.comp hp.fst')
  have hbits : ComputableInPolyTime
      (fun p : PrimeDesc × List Bool => (ofBits p.2 % p.1.val).bits)
      (encProd encPrime encBits) encBits := hmod.encoding_comp
  have hdec := ComputableInPolyTime.decide_eq' hw hbits
  have hfun : (fun p : PrimeDesc × List Bool => (primeDecode₀ p.1 p.2).isSome) =
      fun p => decide (p.2 = (ofBits p.2 % p.1.val).bits) := by
    funext p
    dsimp only [primeDecode₀]
    split_ifs with h
    · exact (decide_eq_true h).symm
    · exact (decide_eq_false h).symm
  rw [hfun]
  exact hdec

private abbrev primeDecodablePairing : DecodablePairingGroupFamily where
  toPairingGroupFamily := primePairing
  decode₀ := primeDecode₀
  decode₀_encode := primeDecode₀_encode
  encode_eq_of_decode₀_eq_some := primeEncode_eq_of_decode₀_some
  computableInPolyTime_isElem₀ := primeIsElem₀_polyTime

/-! ### Word-level positive tests and negative boundaries (`p = 7`) -/

private abbrev d7 : PrimeDesc := ⟨7, by decide⟩

private def testBasis7 : List (List ℕ) := [[1, 6, 5], [2, 1, 4]]

private def testGs7 : Fin 3 → ZMod 7 := ![1, 2, 3]

private def testH7 (fid : List Bool) (j : Fin 2) : ZMod 7 :=
  if fid = [true] then (j.val + 1 : ZMod 7) else (j.val + 4 : ZMod 7)

private noncomputable def testPK7 : LHSWordPublicKey primeDecodablePairing.G₀ :=
  ⟨d7, List.ofFn fun i => primeDecodablePairing.G₀.encode d7 (testGs7 i),
    primeDecodablePairing.G₁.encode d7 ((5 : ZMod 7) • (1 : ZMod 7))⟩

private lemma testTaggedVec_eq (j : Fin 2) (w : LHSTaggedWord)
    (hw : w = if j = 0 then ⟨[1, 6, 5], [1, 0]⟩ else ⟨[2, 1, 4], [0, 1]⟩) :
    LHSTaggedWord.toTaggedVec 7 3 2 w = ⟨toBasis 3 2 testBasis7 j, Pi.single j 1⟩ := by
  subst hw
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [LHSTaggedWord.toTaggedVec, toBasis, testBasis7]

/-- Positive word-level test: `lhsWordSignBasis` produces valid signatures under `lhsWordVerify`,
and `lhsWordCombine` preserves `lhsVerifyPred`. -/
theorem wordSignBasis_and_combine_positive :
    (∀ res,
      (res, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler primeDecodablePairing d7
        (fun p (_ : Unit) => pure (if hj : p.2 < 2 then testH7 p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis primeDecodablePairing 2 8 5 testPK7 [true] testBasis7) ()).support →
      ∀ j : Fin 2,
        let vec : LHSTaggedWord :=
          ⟨testBasis7.getD j.val [], List.ofFn fun r : Fin 2 => if r = j then 1 else 0⟩
        (true, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler primeDecodablePairing d7
            (fun p (_ : Unit) => pure (if hj : p.2 < 2 then testH7 p.1 ⟨p.2, hj⟩ else 0, ())))
            (lhsWordVerify primeDecodablePairing 3 2 8 testPK7
              ⟨res.id, vec, res.sigs.getD j.val []⟩) ()).support) ∧
    (let p0 := lhsParams primeDecodablePairing d7 testGs7 testH7
     let s0 := primeDecodablePairing.G₀.encode d7
       (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 0)
     let s1 := primeDecodablePairing.G₀.encode d7
       (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 1)
     let v0 : LHSTaggedWord := ⟨[1, 6, 5], [1, 0]⟩
     let v1 : LHSTaggedWord := ⟨[2, 1, 4], [0, 1]⟩
     let comb := lhsWordCombine primeDecodablePairing d7 3 2 [2, 3] [v0, v1] [s0, s1]
     lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
       ⟨[true], comb.1, comb.2⟩ = true) := by
  have hlim : ∀ h : ZMod 7, (primeDecodablePairing.G₀.encode d7 h).length ≤ 8 := by
    intro h
    change h.val.bits.length ≤ 8
    have hlt : h.val < 2 ^ 8 := (ZMod.val_lt h).trans (by norm_num)
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hlt
  have hbas : isValidBasis 3 2 testBasis7 = true := by decide
  refine ⟨fun res hres => lhsWordSignBasis_verifies primeDecodablePairing d7 3 2 8 5 hlim
      testGs7 testH7 [true] testBasis7 hbas res hres, ?_⟩
  let p0 := lhsParams primeDecodablePairing d7 testGs7 testH7
  let s0 := primeDecodablePairing.G₀.encode d7 (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 0)
  let s1 := primeDecodablePairing.G₀.encode d7 (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 1)
  let v0 : LHSTaggedWord := ⟨[1, 6, 5], [1, 0]⟩
  let v1 : LHSTaggedWord := ⟨[2, 1, 4], [0, 1]⟩
  have hv : ∀ j : Fin 2, lhsVerifyPred primeDecodablePairing d7 3 2
      ⟨d7, List.ofFn fun i => primeDecodablePairing.G₀.encode d7 (testGs7 i),
        primeDecodablePairing.G₁.encode d7 ((5 : ZMod 7) • (1 : ZMod 7))⟩
      testH7 ⟨[true], [v0, v1].getD j.val ⟨[], []⟩, [s0, s1].getD j.val []⟩ = true := by
    intro j
    rw [lhsVerifyPred_eq_true_iff]
    fin_cases j
    · refine ⟨by decide, _, primeDecode₀_encode d7 _, ?_⟩
      change Verify p0 (pkGen p0 5) [true] (LHSTaggedWord.toTaggedVec 7 3 2 ⟨[1, 6, 5], [1, 0]⟩)
        (sign p0 5 [true] ⟨toBasis 3 2 testBasis7 0, Pi.single 0 1⟩)
      rw [testTaggedVec_eq 0 ⟨[1, 6, 5], [1, 0]⟩ rfl]
      exact verify_sign p0 5 [true] ⟨toBasis 3 2 testBasis7 0, Pi.single 0 1⟩
    · refine ⟨by decide, _, primeDecode₀_encode d7 _, ?_⟩
      change Verify p0 (pkGen p0 5) [true] (LHSTaggedWord.toTaggedVec 7 3 2 ⟨[2, 1, 4], [0, 1]⟩)
        (sign p0 5 [true] ⟨toBasis 3 2 testBasis7 1, Pi.single 1 1⟩)
      rw [testTaggedVec_eq 1 ⟨[2, 1, 4], [0, 1]⟩ rfl]
      exact verify_sign p0 5 [true] ⟨toBasis 3 2 testBasis7 1, Pi.single 1 1⟩
  exact lhsWordCombine_verifies primeDecodablePairing d7 3 2 2 testGs7
    ((5 : ZMod 7) • (1 : ZMod 7)) testH7 [true] [2, 3] [v0, v1] [s0, s1] rfl rfl rfl hv

/-- Negative boundary tests: non-canonical `[false]` fails `isElem₀` and `lhsVerifyPred`, wrong
signature `0` is rejected, cross-identifier mixing fails `lhsVerifyPred`, and wrong-dimension
data vectors fail `LHSTaggedWord.isValid` and `lhsVerifyPred`. -/
theorem negative_boundaries_word_level :
    primeDecodablePairing.isElem₀ (d7, [false]) = false ∧
    lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, [false]⟩ = false ∧
    lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, []⟩ = false ∧
    lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[false], ⟨[1, 6, 5], [1, 0]⟩,
        primeDecodablePairing.G₀.encode d7
          (signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
            5 [true] (toBasis 3 2 testBasis7) 0)⟩ = false ∧
    lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6], [1, 0]⟩, []⟩ = false := by
  have hbits0 : (0 : ℕ).bits = [] := by decide
  have hof0 : ofBits [false] = 0 := by decide
  have hofNil : ofBits [] = 0 := by decide
  have helemF : primeDecodablePairing.isElem₀ (d7, [false]) = false := by
    simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
      DecodablePairingGroupFamily.toDecodableG₀, primeDecode₀, hof0, hbits0]
  have hwf1 : lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, [false]⟩ = false := by
    simp [lhsVerifyPred, helemF]
  have hwfDim : lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6], [1, 0]⟩, []⟩ = false := by
    simp [lhsVerifyPred, LHSTaggedWord.isValid]
  have hzero : lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, []⟩ = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨_, σ, hdec, hvsig⟩ := (lhsVerifyPred_eq_true_iff primeDecodablePairing d7 3 2
      testGs7 ((5 : ZMod 7) • (1 : ZMod 7)) testH7 _).mp ht
    have hσ0 : σ = 0 := by
      simpa [primeDecode₀, hofNil, hbits0] using hdec.symm
    have hv : (0 : ZMod 7) =
        (∑ x : Fin 3, (↑([1, 6, 5][↑x] : ℕ) : ZMod 7) * testGs7 x * 5) + testH7 [true] 0 * 5 := by
      simpa [Verify, lhsParams, hσ0, hashVec, LHSTaggedWord.toTaggedVec] using hvsig
    exact absurd hv (by decide)
  have hcross : lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
      ⟨[false], ⟨[1, 6, 5], [1, 0]⟩,
        primeDecodablePairing.G₀.encode d7
          (signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
            5 [true] (toBasis 3 2 testBasis7) 0)⟩ = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨_, σ, hdec, hvsig⟩ := (lhsVerifyPred_eq_true_iff primeDecodablePairing d7 3 2
      testGs7 ((5 : ZMod 7) • (1 : ZMod 7)) testH7 _).mp ht
    have hdec' : primeDecode₀ d7 (primeFields.encode d7
        (signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
          5 [true] (toBasis 3 2 testBasis7) 0)) = some σ := hdec
    have hσ : σ = signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
        5 [true] (toBasis 3 2 testBasis7) 0 :=
      Option.some.inj (hdec'.symm.trans (primeDecode₀_encode d7 _))
    have hneq :
        signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
          5 [true] (toBasis 3 2 testBasis7) 0 ≠
        signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
          5 [false] (toBasis 3 2 testBasis7) 0 := by
      simp only [signBasis, sign, hashVec, lhsParams, testH7, toBasis]
      decide
    have heq := (eq_sign_of_verify (P := lhsParams primeDecodablePairing d7 testGs7 testH7)
      (fun a ha => by simpa [lhsParams] using ha)).mp hvsig
    rw [hσ] at heq
    have hv0 : LHSTaggedWord.toTaggedVec (primeDecodablePairing.G₀.order d7) 3 2
        ⟨[1, 6, 5], [1, 0]⟩ = ⟨toBasis 3 2 testBasis7 0, Pi.single 0 1⟩ :=
      testTaggedVec_eq 0 ⟨[1, 6, 5], [1, 0]⟩ rfl
    rw [hv0] at heq
    exact hneq heq
  exact ⟨helemF, hwf1, hzero, hcross, hwfDim⟩

/-! ### Asymptotic `CoCDH.lhsSecure` instantiation and nonvacuity -/

private theorem exists_bertrandPrime (n : ℕ) :
    ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : PrimeDesc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n =>
      (primeDecodablePairing.G₀.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ 2 * (n + 1) ^ 1
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hlt : (exists_bertrandPrime n).choose < 2 ^ (n + 2) := by
    have hpow : 0 < 2 ^ n := by positivity
    calc (exists_bertrandPrime n).choose ≤ 2 * 2 ^ n := hle
      _ < 2 ^ (n + 2) := by rw [pow_succ, pow_succ]; omega
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := Nat.size_le.mpr hlt
  rw [Nat.size_eq_bits_len]
  nlinarith

private noncomputable def trivialWordForger : LHSAdversary :=
  fun _ _ => pure ⟨[], ⟨[], []⟩, []⟩

private theorem trivialWordForger_isPPT : IsOraclePPT encLHSWordForgery trivialWordForger := by
  have hpoly : ComputableInPolyTime
      (fun _ : ℕ × List Bool => (⟨[], ⟨[], []⟩, []⟩ : LHSWordForgery))
      (encProd encUnary encBits) encLHSWordForgery :=
    ComputableInPolyTime.const _
  exact hpoly.isOraclePPTOn.isOraclePPT

/-- Instantiation of `CoCDH.lhsSecure_of_description` and `CoCDH.lhsSecure` over the
Bertrand-prime family schedule (`dataDim n = n + 2`, `tagDim _ = 2`, `idLen n = n + 1`). -/
theorem bertrandPrime_lhsSecure
    (hcoCDH : primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁
      fun n => PMF.pure (bertrandPrime n)) :
    LHSSecure primeDecodablePairing (fun n => PMF.pure (bertrandPrime n))
        (fun n => n + 2) (fun _ => 2) (fun n => n + 1) ∧
      Negligible fun n =>
        (lhsUnforgeabilityGame primeDecodablePairing (fun n => PMF.pure (bertrandPrime n))
          (fun n => n + 2) (fun _ => 2) (fun n => n + 1) trivialWordForger n).succProbability := by
  have hd : ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by fun_prop
  have hid : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by fun_prop
  have hneg : Negligible fun n => (1 / 2 ^ (n + 1) : ℝ≥0) := by
    refine negligible_of_le negligible_one_div_two_pow fun n => ?_
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have hsec := CoCDH.lhsSecure_of_description primeDecodablePairing bertrandPrime hcoCDH
    polynomiallyBounded_bertrandPrime hd hm hid hneg
  exact ⟨hsec, hsec trivialWordForger trivialWordForger_isPPT⟩

/-- **Nonvacuity witness:** co-CDH fails for every fixed prime-order group description `d`, since it
implies `DiscreteLog` which is broken by `guessZero`. -/
theorem not_coCdh_const (F : PrimeOrderGroupFamily) (C : F.Companion) (d : F.Desc) :
    ¬ F.CoCDH C fun _ => PMF.pure d := by
  intro hCoCDH
  have hneg := hCoCDH.discreteLog (guessZero F) (guessZero_isPPT F)
  simp only [succProbability_discreteLogGame_guessZero] at hneg
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) hneg

/-! ### Axiom cleanliness guards -/

/--
info: 'Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis_verifies' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis_verifies

/--
info: 'Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine_verifies' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine_verifies

/--
info: 'Cslib.Crypto.LinearHomomorphicSig.isPPT_lhsToCoCDHAdversary' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.LinearHomomorphicSig.isPPT_lhsToCoCDHAdversary

/--
info: 'Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsUnforgeabilityGame_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsUnforgeabilityGame_le

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure

/--
info: 'Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure_of_description' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure_of_description

end CslibFrontierTests.Crypto.LinearHomomorphicSigSecurity
