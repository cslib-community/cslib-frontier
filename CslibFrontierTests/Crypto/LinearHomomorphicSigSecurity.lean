/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontierTests.Crypto.BLSSignature
import CslibFrontierTests.Crypto.Pairing
import Mathlib.NumberTheory.Bertrand

/-!
# Tests for Word-Level Linearly Homomorphic Signatures and Adaptive ROM Security

Verifies the executable word-level scheme (`Cslib.Crypto.LinearHomomorphicSig`) and its
security theorem (`Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure`) over the concrete
`DecodablePairingGroupFamily` fixture `CslibFrontierTests.Crypto.Pairing.primeDecodablePairing`:

1. **Concrete word-level correctness (`p = 7`):** basis signing (`lhsWordSignBasis_verifies`)
   and homomorphic combination (`lhsWordCombine_verifies`).
2. **Negative boundaries:** non-canonical group-word encodings (`decode₀ d7 [false] = none`),
   tampered signature rejection (`lhsVerifyPred = false`), cross-identifier mix rejection, and
   malformed vector dimension rejection (`LHSTaggedWord.isValid = false`).
3. **Type-2 mismatched-tag forgery:** confirms `lhsIsForgery` accepts a verified forgery whose
   payload lies in `span(basis)` with a mismatched coefficient tag (`w ≠ ∑ j, α j • basis j`).
4. **Asymptotic unforgeability & co-CDH nonvacuity:** instantiation of `CoCDH.lhsSecure` and
   `CoCDH.lhsSecure_of_description` with a Bertrand-prime parameter schedule, plus `not_coCdh_const`
   showing that the co-CDH assumption fails on the fixed prime description `d7`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.LinearHomomorphicSigSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.LinearHomomorphicSig
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.BLSSignature
open scoped BigOperators NNReal

/-! ### Word-level positive tests and negative boundaries (`p = 7`) -/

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
private theorem wordSignBasis_and_combine_positive :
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
    · refine ⟨by decide, _, primeDecodablePairing.decode₀_encode d7 _, ?_⟩
      change Verify p0 (pkGen p0 5) [true] (LHSTaggedWord.toTaggedVec 7 3 2 ⟨[1, 6, 5], [1, 0]⟩)
        (sign p0 5 [true] ⟨toBasis 3 2 testBasis7 0, Pi.single 0 1⟩)
      rw [testTaggedVec_eq 0 ⟨[1, 6, 5], [1, 0]⟩ rfl]
      exact verify_sign p0 5 [true] ⟨toBasis 3 2 testBasis7 0, Pi.single 0 1⟩
    · refine ⟨by decide, _, primeDecodablePairing.decode₀_encode d7 _, ?_⟩
      change Verify p0 (pkGen p0 5) [true] (LHSTaggedWord.toTaggedVec 7 3 2 ⟨[2, 1, 4], [0, 1]⟩)
        (sign p0 5 [true] ⟨toBasis 3 2 testBasis7 1, Pi.single 1 1⟩)
      rw [testTaggedVec_eq 1 ⟨[2, 1, 4], [0, 1]⟩ rfl]
      exact verify_sign p0 5 [true] ⟨toBasis 3 2 testBasis7 1, Pi.single 1 1⟩
  exact lhsWordCombine_verifies primeDecodablePairing d7 3 2 2 testGs7
    ((5 : ZMod 7) • (1 : ZMod 7)) testH7 [true] [2, 3] [v0, v1] [s0, s1] rfl rfl rfl hv

/-- Negative boundary tests: non-canonical `[false]` fails `isElem₀` and `lhsVerifyPred`, wrong
signature `0` is rejected, cross-identifier mixing fails `lhsVerifyPred`, and wrong-dimension
data vectors fail `LHSTaggedWord.isValid` and `lhsVerifyPred`. -/
private theorem negative_boundaries_word_level :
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
      DecodablePairingGroupFamily.toDecodableG₀, primeDecode, hof0, hbits0]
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
      simpa [primeDecode, hofNil, hbits0] using hdec.symm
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
    have hdec' : primeDecodablePairing.decode₀ d7 (primeDecodablePairing.G₀.encode d7
        (signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
          5 [true] (toBasis 3 2 testBasis7) 0)) = some σ := hdec
    have hσ : σ = signBasis (lhsParams primeDecodablePairing d7 testGs7 testH7)
        5 [true] (toBasis 3 2 testBasis7) 0 :=
      Option.some.inj (hdec'.symm.trans (primeDecodablePairing.decode₀_encode d7 _))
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

/-- Type-2 mismatched-tag forgery test: `w = [1, 6, 5]` lies in `span(testBasis7)`, yet pairing it
with the mismatched coefficient tag `[0, 1]` yields `lhsIsForgery = true`. -/
private theorem type2_mismatched_tag_forgery :
    let w : LHSTaggedWord := ⟨[1, 6, 5], [0, 1]⟩
    let p0 := lhsParams primeDecodablePairing d7 testGs7 testH7
    let σ := sign p0 5 [true] (w.toTaggedVec 7 3 2)
    (w.toTaggedVec 7 3 2).data ∈
        Submodule.span (ZMod 7) (Set.range (toBasis (q := 7) 3 2 testBasis7)) ∧
      lhsIsForgery primeDecodablePairing d7 3 2 testPK7 testH7 [([true], testBasis7)]
        ⟨[true], w, primeDecodablePairing.G₀.encode d7 σ⟩ = true := by
  intro w p0 σ
  refine ⟨?_, ?_⟩
  · have hrow0 : (w.toTaggedVec 7 3 2).data = toBasis (q := 7) 3 2 testBasis7 0 := by
      ext i; fin_cases i <;> simp [w, LHSTaggedWord.toTaggedVec, toBasis, testBasis7]
    rw [hrow0]
    exact Submodule.subset_span ⟨0, rfl⟩
  · have hver : lhsVerifyPred primeDecodablePairing d7 3 2 testPK7 testH7
        ⟨[true], w, primeDecodablePairing.G₀.encode d7 σ⟩ = true := by
      dsimp only [testPK7]
      rw [lhsVerifyPred_eq_true_iff]
      refine ⟨by decide, σ, primeDecodablePairing.decode₀_encode d7 σ, ?_⟩
      exact verify_sign p0 5 [true] (w.toTaggedVec 7 3 2)
    have hnz : (w.toTaggedVec 7 3 2) ≠ ⟨0, 0⟩ := by
      intro h
      have h0 : (w.toTaggedVec 7 3 2).data 0 = 0 := congrArg (fun x => x.data 0) h
      simp only [w, LHSTaggedWord.toTaggedVec] at h0
      exact absurd h0 (by decide)
    have hmismatch : (w.toTaggedVec 7 3 2).data ≠ fun i =>
        ∑ j : Fin 2, (w.toTaggedVec 7 3 2).coeff j * toBasis (q := 7) 3 2 testBasis7 j i := by
      intro h
      have h0 := congrFun h 0
      simp only [w, LHSTaggedWord.toTaggedVec, toBasis, testBasis7, Fin.sum_univ_two] at h0
      exact absurd h0 (by decide)
    simp only [lhsIsForgery, hver, Bool.true_and, decide_eq_true hnz, List.all_cons, List.all_nil,
      Bool.and_true, beq_self_eq_true, Bool.not_true, Bool.false_or]
    exact decide_eq_true hmismatch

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
private theorem bertrandPrime_lhsSecure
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

/-- **Nonvacuity witness:** co-CDH fails on the fixed prime description `d7` via
`BLSSignature.not_coCdh_const`. -/
private theorem not_coCdh_d7 :
    ¬ primeDecodablePairing.G₀.CoCDH primeDecodablePairing.G₁ fun _ => PMF.pure d7 :=
  not_coCdh_const primeDecodablePairing.G₀ primeDecodablePairing.G₁ d7

end CslibFrontierTests.Crypto.LinearHomomorphicSigSecurity
