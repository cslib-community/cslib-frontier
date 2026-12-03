/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
import CslibFrontier.Crypto.Computational.Paillier.ModulusGeneration
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for native Paillier balanced-modulus generation

Concrete evaluation checks for `isBalancedModulusPair` and `balancedFallback`, small-`n` fallback
behavior, uniform strict-PPT certificates (`genBalancedModulus`, `nativeKeyGen`), statistical
correctness and homomorphism (`closeTo_decrypt_encrypt_nativeKeyGen`,
`closeTo_decrypt_addCiphertexts_nativeKeyGen`), IND-CPA and left-or-right IND-CPA instantiation
under `DCR balancedModulusSetup`, factoring hardness, and axiom checks.
-/

namespace CslibFrontierTests.Crypto.PaillierModulusGeneration

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Paillier BalancedModulus Encryption
open Turing.MultiTapeTM
open scoped ENNReal NNReal

example : isBalancedModulusPair 5 7 = true := by decide
example : isBalancedModulusPair 5 5 = false := by decide
example : isBalancedModulusPair 2 3 = false := by decide
example : isBalancedModulusPair 5 11 = false := by decide

example : balancedFallback.fst * balancedFallback.snd = 35 := by decide

example : ProbComp.eval (genBalancedModulus 0) = PMF.pure balancedFallback :=
  eval_genBalancedModulus_lt_three (by decide)

example : ProbComp.eval (genBalancedModulus 2) = PMF.pure balancedFallback :=
  eval_genBalancedModulus_lt_three (by decide)

example : IsPPTOn encUnary (encProd encNat encNat) genBalancedModulus :=
  isPPTOn_genBalancedModulus

example : IsPPTOn encUnary (encProd encBits encBits) nativeKeyGen :=
  isPPTOn_nativeKeyGen

example (n m : ℕ) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        if m < ofBits keys.fst then
          let ct ← encrypt n keys.fst m
          return decrypt keys.snd ct
        else
          return encNat m)
      (PMF.pure (encNat m)) (nativeModulusErr n : ℝ≥0∞) :=
  closeTo_decrypt_encrypt_nativeKeyGen n m

example :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen 4
        let ct₁ ← encrypt 4 keys.fst 5
        let ct₂ ← encrypt 4 keys.fst 7
        return decrypt keys.snd (addCiphertexts keys.fst ct₁ ct₂))
      (PMF.pure (encNat 12)) (nativeModulusErr 4 : ℝ≥0∞) :=
  closeTo_decrypt_addCiphertexts_nativeKeyGen_of_lt (n := 4) (m₁ := 5) (m₂ := 7) (by decide)
    (by norm_num)

example (hDCR : DCR balancedModulusSetup) :
    INDCPAOn validMessages encNat nativeKeyGen encrypt :=
  DCR.indcpaOn_nativePaillier hDCR

example {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hDCR : DCR balancedModulusSetup) :
    LoRINDCPAOn validMessages encNat nativeKeyGen encrypt Q := by
  have hvalid : ComputableInPolyTime
      (fun ⟨n, k, m₀, m₁⟩ => validMessages n k m₀ m₁)
      (encChallengePairInput encNat) encBool := by
    let E := encChallengePairInput encNat
    have hk : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => ofBits p.snd.fst) E encNat :=
      ComputableInPolyTime.bitsToNat.comp (by dsimp only [E, encChallengePairInput]; fun_prop)
    have hm0 : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => p.snd.snd.fst) E encNat :=
      by dsimp only [E, encChallengePairInput]; fun_prop
    have hm1 : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ × ℕ => p.snd.snd.snd) E encNat :=
      by dsimp only [E, encChallengePairInput]; fun_prop
    simpa only [validMessages] using
      ComputableInPolyTime.decide_and
        (ComputableInPolyTime.binary_lt' hm0 hk)
        (ComputableInPolyTime.binary_lt' hm1 hk)
  exact (DCR.indcpaOn_nativePaillier hDCR).lorINDCPAOn hvalid isPPTOn_encrypt hQ

example (hDCR : DCR balancedModulusSetup) :
    ModulusFactoringHard (fun n => (ProbComp.eval (genBalancedModulus n)).map
      fun pq => pq.fst * pq.snd) :=
  DCR.modulusFactoringHard_native hDCR

/--
info: 'Cslib.Crypto.Paillier.isPPTOn_genBalancedModulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPTOn_genBalancedModulus

/--
info: 'Cslib.Crypto.Paillier.isPPTOn_nativeKeyGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPTOn_nativeKeyGen

/--
info: 'Cslib.Crypto.Paillier.DCR.indcpaOn_nativePaillier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DCR.indcpaOn_nativePaillier

/--
info: 'Cslib.Crypto.Paillier.DCR.modulusFactoringHard_native' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DCR.modulusFactoringHard_native

end CslibFrontierTests.Crypto.PaillierModulusGeneration
