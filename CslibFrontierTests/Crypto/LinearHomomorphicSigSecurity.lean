/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontierTests.Crypto.BLSSignature
import CslibFrontierTests.Crypto.Pairing
import Mathlib.NumberTheory.Bertrand

/-!
# Linear Homomorphic Signature Correctness and Security Tests

Consolidated concrete signing/combination checks and unforgeability tests.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.LinearHomomorphicSig

open Cslib.Crypto.LinearHomomorphicSig

/-- Proof that `7` is prime. -/
theorem prime7 : Nat.Prime 7 := by norm_num

/-- Proof that `3 ≠ 0` in `ZMod 7`. -/
private theorem three_ne_zero_zmod7 : (3 : ZMod 7) ≠ 0 := by decide

/-- Proof that `5 ≠ 0` in `ZMod 7`. -/
private theorem five_ne_zero_zmod7 : (5 : ZMod 7) ≠ 0 := by decide

/-- Public parameters over `ZMod 7` (`d = 3, m = 2`). -/
def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 3 2 ℕ where
  g := ![1, 3, 5]
  g₂ := 2
  pair := LinearMap.lsmul (ZMod 7) (ZMod 7)
  H id := if id = 1 then ![2, 6] else ![4, 5]

/-- Two basis vectors in `(ZMod 7)^3`. -/
def basis7 : Fin 2 → Fin 3 → ZMod 7 :=
  ![![1, 2, 0], ![0, 1, 3]]

/-- Secret key over `ZMod 7`. -/
def sk7 : ZMod 7 := 5

/-- Basis signatures for subspace `1` over `ZMod 7`. -/
def sigs7 : Fin 2 → ZMod 7 :=
  fun j => signBasis params7 sk7 1 basis7 j

/-- First router hop packet over `ZMod 7` with weights `[2, 1]`. -/
def hop1A7 : TaggedVec 7 3 2 :=
  combineVec ![2, 1] (fun j => ⟨basis7 j, Pi.single j 1⟩)

/-- Second router hop packet over `ZMod 7` with weights `[1, 4]`. -/
def hop1B7 : TaggedVec 7 3 2 :=
  combineVec ![1, 4] (fun j => ⟨basis7 j, Pi.single j 1⟩)

/-- Combined 2-hop router packet over `ZMod 7` with weights `[3, 2]`. -/
def hop2Vec7 : TaggedVec 7 3 2 :=
  combineVec ![3, 2] ![hop1A7, hop1B7]

/-- Combined 2-hop signature over `ZMod 7`. -/
def hop2Sig7 : ZMod 7 :=
  combine (![3, 2] : Fin 2 → ZMod 7)
    ![combine (![2, 1] : Fin 2 → ZMod 7) sigs7, combine (![1, 4] : Fin 2 → ZMod 7) sigs7]

/-- Out-of-span payload vector over `ZMod 7` sharing tag `[1, 4]`. -/
def outVec7 : TaggedVec 7 3 2 :=
  ⟨![1, 6, 6], ![1, 4]⟩

/-- Tampered-coefficient vector over `ZMod 7`. -/
def badCoeffVec7 : TaggedVec 7 3 2 :=
  ⟨![1, 6, 5], ![1, 5]⟩

/-- Executable `decide` tests over `ZMod 7`: basis signing, 2-hop router re-encoding, exact
history-hiding equality, and negative witnesses (out-of-span `data`, tampered `coeff`, and
cross-`id` mixing). -/
example :
    Verify params7 (pkGen params7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩ (sigs7 0) ∧
      Verify params7 (pkGen params7 sk7) 1 ⟨basis7 1, Pi.single 1 1⟩ (sigs7 1) ∧
      Verify params7 (pkGen params7 sk7) 1 hop2Vec7 hop2Sig7 ∧
      hop2Sig7 = combine (![1, 4] : Fin 2 → ZMod 7) sigs7 ∧
      hop2Sig7 = sign params7 sk7 1 ⟨![1, 6, 5], ![1, 4]⟩ ∧
      ¬ Verify params7 (pkGen params7 sk7) 1 outVec7 hop2Sig7 ∧
      sign params7 sk7 1 outVec7 - hop2Sig7 ≠ 0 ∧
      ¬ Verify params7 (pkGen params7 sk7) 1 badCoeffVec7 hop2Sig7 ∧
      ¬ Verify params7 (pkGen params7 sk7) 2 hop1A7
        (combine (![2, 1] : Fin 2 → ZMod 7) sigs7) := by
  decide

/-- Signature uniqueness over `ZMod 7` via `eq_sign_of_verify`. -/
theorem unique_sig_zmod7 (σ : ZMod 7) :
    Verify params7 (pkGen params7 sk7) 1 ⟨![1, 6, 5], ![1, 4]⟩ σ ↔
      σ = sign params7 sk7 1 ⟨![1, 6, 5], ![1, 4]⟩ := by
  have hnd : ∀ a : ZMod 7, params7.pair a params7.g₂ = 0 → a = 0 := by decide
  exact eq_sign_of_verify hnd

/-- Cross-subspace mixing rejection over `ZMod 7` via `not_verify_cross_id`. -/
theorem cross_id_rejected_zmod7 :
    ¬ Verify params7 (pkGen params7 sk7) 2 hop1A7
        (combine (![2, 1] : Fin 2 → ZMod 7) sigs7) := by
  have h1 : Verify params7 (pkGen params7 sk7) 1 hop1A7
      (combine (![2, 1] : Fin 2 → ZMod 7) sigs7) := by
    decide
  have hsk : sk7 ≠ 0 := by decide
  have hpair : params7.pair (∑ j : Fin 2, hop1A7.coeff j • (params7.H 1 j - params7.H 2 j))
      params7.g₂ ≠ 0 := by decide
  have hf : Fact (Nat.Prime 7) := ⟨prime7⟩
  exact not_verify_cross_id h1 hsk hpair

/-- Vector-valued `G₁ = Fin 3 ⊕ Fin 2 → ZMod 7` parameters with linearly independent `(g, H 1)`
generators. -/
def paramsVec7 :
    Params (Fin 3 ⊕ Fin 2 → ZMod 7) (ZMod 7) (Fin 3 ⊕ Fin 2 → ZMod 7) 7 3 2 ℕ where
  g i := Pi.single (.inl i) 1
  g₂ := 3
  pair := (LinearMap.lsmul (ZMod 7) (Fin 3 ⊕ Fin 2 → ZMod 7)).flip
  H _ j := Pi.single (.inr j) 1

/-- Out-of-span witness `![1, 6, 6] ∉ span basis7`. -/
theorem outVec7_not_mem_span :
    (![1, 6, 6] : Fin 3 → ZMod 7) ∉ Submodule.span (ZMod 7) (Set.range basis7) := by
  intro hmem
  have hinv : ∀ v ∈ Submodule.span (ZMod 7) (Set.range basis7),
      3 * v 1 = 6 * v 0 + v 2 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨j, rfl⟩
        fin_cases j <;> decide
    | zero => decide
    | add x y _ _ hx hy =>
        simp only [Pi.add_apply, mul_add]
        rw [hx, hy]
        ring
    | smul a x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul]
        calc 3 * (a * x 1) = a * (3 * x 1) := by ring
          _ = a * (6 * x 0 + x 2) := by rw [hx]
          _ = 6 * (a * x 0) + a * x 2 := by ring
  have hbad := hinv _ hmem
  revert hbad
  decide

/-- Instantiation of `extract_tag_diff_ne_zero_of_not_mem_span` and `ne_combine_of_not_mem_span`
for `Fin 3 ⊕ Fin 2 → ZMod 7`. -/
theorem out_of_span_separation_vec7 (α' : Fin 2 → ZMod 7) (σStar : Fin 3 ⊕ Fin 2 → ZMod 7)
    (hStar : Verify paramsVec7 (pkGen paramsVec7 5) 1 ⟨![1, 6, 6], α'⟩ σStar)
    (σSame : Fin 3 ⊕ Fin 2 → ZMod 7)
    (hSame : Verify paramsVec7 (pkGen paramsVec7 5) 1 ⟨![1, 6, 6], ![1, 4]⟩ σSame) :
    σSame - combine (![1, 4] : Fin 2 → ZMod 7) (fun j => signBasis paramsVec7 5 1 basis7 j) ≠ 0 ∧
      σStar ≠ combine (![1, 4] : Fin 2 → ZMod 7) (fun j => signBasis paramsVec7 5 1 basis7 j) := by
  have hf : Fact (Nat.Prime 7) := ⟨prime7⟩
  have hnd : ∀ a : Fin 3 ⊕ Fin 2 → ZMod 7, paramsVec7.pair a paramsVec7.g₂ = 0 → a = 0 := by
    intro a ha
    ext x
    have hx : (3 : ZMod 7) * a x = 0 := by
      simpa only [paramsVec7, LinearMap.flip_apply, LinearMap.lsmul_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul] using congrFun ha x
    exact (mul_eq_zero.mp hx).resolve_left three_ne_zero_zmod7
  have hgh : LinearIndependent (ZMod 7) (Sum.elim paramsVec7.g (paramsVec7.H 1)) := by
    have heq : Sum.elim paramsVec7.g (paramsVec7.H 1) =
        (Pi.basisFun (ZMod 7) (Fin 3 ⊕ Fin 2) : (Fin 3 ⊕ Fin 2) → _) := by
      ext x y
      simp only [Pi.basisFun_apply]
      cases x <;> rfl
    rw [heq]
    exact (Pi.basisFun (ZMod 7) (Fin 3 ⊕ Fin 2)).linearIndependent
  have hg : LinearIndependent (ZMod 7) paramsVec7.g :=
    hgh.comp Sum.inl Sum.inl_injective
  have hsigs : ∀ j : Fin 2, Verify paramsVec7 (pkGen paramsVec7 5) 1
      ⟨basis7 j, Pi.single j 1⟩ (signBasis paramsVec7 5 1 basis7 j) :=
    fun j => verify_sign paramsVec7 5 1 _
  exact ⟨extract_tag_diff_ne_zero_of_not_mem_span hnd hg five_ne_zero_zmod7 outVec7_not_mem_span
      hSame hsigs,
    ne_combine_of_not_mem_span hnd hgh five_ne_zero_zmod7 outVec7_not_mem_span hStar hsigs⟩

/-- Zero-pairing parameters over `ZMod 7` demonstrating failure of signature uniqueness. -/
def paramsZeroPair7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 3 2 ℕ where
  g := params7.g
  g₂ := params7.g₂
  pair := 0
  H := params7.H

/-- Degenerate zero-pairing boundary over `ZMod 7`: `0 ≠ sign ...` both verify. -/
example :
    Verify paramsZeroPair7 (pkGen paramsZeroPair7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩ 0 ∧
      Verify paramsZeroPair7 (pkGen paramsZeroPair7 sk7) 1 ⟨basis7 0, Pi.single 0 1⟩
        (sign paramsZeroPair7 sk7 1 ⟨basis7 0, Pi.single 0 1⟩) ∧
      (0 : ZMod 7) ≠ sign paramsZeroPair7 sk7 1 ⟨basis7 0, Pi.single 0 1⟩ := by
  decide

/-- Composite `ZMod 6` parameters (`d = 3, m = 2`) where zero divisor `sk = 2` annihilates
a nontrivial `H 2 - H 1` pairing discrepancy `3`. -/
def params6 : Params (ZMod 6) (ZMod 6) (ZMod 6) 6 3 2 ℕ where
  g := ![1, 2, 3]
  g₂ := 1
  pair := LinearMap.lsmul (ZMod 6) (ZMod 6)
  H id := if id = 1 then ![0, 1] else ![3, 1]

/-- Composite `ZMod 6` boundary: `sk = 2 ≠ 0` and `(H 2 - H 1)` pairs to `3 ≠ 0`, yet
cross-`id` signature verifies under both `id = 1` and `id = 2` since `2 * 3 = 0`. -/
example :
    (2 : ZMod 6) ≠ 0 ∧
      params6.pair (∑ j : Fin 2, (⟨![1, 1, 1], ![1, 0]⟩ : TaggedVec 6 3 2).coeff j •
        (params6.H 2 j - params6.H 1 j)) params6.g₂ ≠ 0 ∧
      Verify params6 (pkGen params6 2) 2 ⟨![1, 1, 1], ![1, 0]⟩
        (sign params6 2 2 ⟨![1, 1, 1], ![1, 0]⟩) ∧
      Verify params6 (pkGen params6 2) 1 ⟨![1, 1, 1], ![1, 0]⟩
        (sign params6 2 2 ⟨![1, 1, 1], ![1, 0]⟩) := by
  decide

end CslibFrontierTests.Crypto.LinearHomomorphicSig

end

section

namespace CslibFrontierTests.Crypto.LinearHomomorphicSigSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.LinearHomomorphicSig
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.BLSSignature
open scoped BigOperators NNReal

/-! ### Word-level positive tests and negative boundaries (`p = 7`)

Note: `biDecodablePrimePairing` is the additive `ZMod p` toy fixture where discrete logarithms
(and hence `CoCDH`) are trivially broken for every setup (proved explicitly below in
`not_coCdh_biDecodablePrimePairing`). It is used here solely for executable algebraic, validation,
stateful-ROM, and parameter-schedule checks; asymptotic security reductions are exercised below
polymorphically over an arbitrary `P : BiDecodablePairingGroupFamily`. -/

private def testBasis7 : List (List ℕ) := [[1, 6, 5], [2, 1, 4]]

private def testGs7 : Fin 3 → ZMod 7 := ![1, 2, 3]

private def testH7 (fid : List Bool) (j : Fin 2) : ZMod 7 :=
  if fid = [true] then (j.val + 1 : ZMod 7) else (j.val + 4 : ZMod 7)

private noncomputable def testPK7 : LHSWordPublicKey biDecodablePrimePairing.G₀ :=
  ⟨d7, List.ofFn fun i => biDecodablePrimePairing.G₀.encode d7 (testGs7 i),
    biDecodablePrimePairing.G₁.encode d7 ((5 : ZMod 7) • (1 : ZMod 7))⟩

private noncomputable def testSig0_7 : List Bool :=
  biDecodablePrimePairing.G₀.encode d7
    (signBasis (lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 testGs7 testH7)
      5 [true] (toBasis 3 2 testBasis7) 0)

private abbrev d5 : PrimeDesc := ⟨5, by norm_num⟩

private abbrev cof7 : Cofactor2OddPrime := ⟨7, by norm_num, by norm_num⟩

private theorem testGs7_ne_zero : ∀ i : Fin 3, testGs7 i ≠ 0 := by
  intro i
  fin_cases i <;> decide

private theorem testLim7 : ∀ h : ZMod 7, (biDecodablePrimePairing.G₀.encode d7 h).length ≤ 8 := by
  intro h
  change h.val.bits.length ≤ 8
  have hlt : h.val < 2 ^ 8 := (ZMod.val_lt h).trans (by norm_num)
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr hlt

private lemma testTaggedVec_eq (j : Fin 2) (w : LHSTaggedWord)
    (hw : w = if j = 0 then ⟨[1, 6, 5], [1, 0]⟩ else ⟨[2, 1, 4], [0, 1]⟩) :
    LHSTaggedWord.toTaggedVec 7 3 2 w = ⟨toBasis 3 2 testBasis7 j, Pi.single j 1⟩ := by
  subst hw
  fin_cases j
  · ext i
    · fin_cases i <;> simp [LHSTaggedWord.toTaggedVec, toBasis, testBasis7]
    · fin_cases i <;> simp [LHSTaggedWord.toTaggedVec]
  · ext i
    · fin_cases i <;> simp [LHSTaggedWord.toTaggedVec, toBasis, testBasis7]
    · fin_cases i <;> simp [LHSTaggedWord.toTaggedVec]

/-- Canonical `< q` tagged-word injectivity regression:
`LHSTaggedWord.toTaggedVec_injective_of_isValid` uniquely pins every canonical `< 7`
representative of `⟨[1, 6, 5], [1, 0]⟩`, whereas the malleated word `⟨[8, 6, 5], [1, 0]⟩` shares
the same `ZMod 7` vector only by violating `isValid`. -/
example :
    (∀ u : LHSTaggedWord, u.isValid 7 3 2 = true →
      u.toTaggedVec 7 3 2 = (⟨[1, 6, 5], [1, 0]⟩ : LHSTaggedWord).toTaggedVec 7 3 2 →
      u = ⟨[1, 6, 5], [1, 0]⟩) ∧
    (⟨[8, 6, 5], [1, 0]⟩ : LHSTaggedWord).toTaggedVec 7 3 2 =
      (⟨[1, 6, 5], [1, 0]⟩ : LHSTaggedWord).toTaggedVec 7 3 2 ∧
    (⟨[8, 6, 5], [1, 0]⟩ : LHSTaggedWord) ≠ ⟨[1, 6, 5], [1, 0]⟩ ∧
    (⟨[8, 6, 5], [1, 0]⟩ : LHSTaggedWord).isValid 7 3 2 = false := by
  refine ⟨fun u hu heq => LHSTaggedWord.toTaggedVec_injective_of_isValid hu (by decide) heq,
    ?_, (fun h => by cases h), by decide⟩
  ext i
  · fin_cases i <;> decide
  · fin_cases i <;> decide

/-- Positive word-level test: `lhsWordSignBasis` produces a witness `some res` whose signatures
verify under `lhsWordVerify`, and `lhsWordCombine` returns `some comb` preserving
`lhsVerifyPred`. -/
private theorem wordSignBasis_and_combine_positive :
    (∃ res,
      (some res, ()) ∈ (ProbOracleComp.runWith
        (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
          (fun p (_ : Unit) => pure (if hj : p.2 < 2 then testH7 p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true] testBasis7) ()).support) ∧
    (∀ res,
      (some res, ()) ∈ (ProbOracleComp.runWith
        (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
          (fun p (_ : Unit) => pure (if hj : p.2 < 2 then testH7 p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true] testBasis7) ()).support →
      ∀ j : Fin 2,
        let vec : LHSTaggedWord :=
          ⟨testBasis7.getD j.val [], List.ofFn fun r : Fin 2 => if r = j then 1 else 0⟩
        (true, ()) ∈ (ProbOracleComp.runWith
            (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
              (fun p (_ : Unit) => pure (if hj : p.2 < 2 then testH7 p.1 ⟨p.2, hj⟩ else 0, ())))
            (lhsWordVerify biDecodablePrimePairing 3 2 8 testPK7
              ⟨res.id, vec, res.sigs.getD j.val []⟩) ()).support) ∧
    (let p0 := lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 testGs7 testH7
     let s0 := biDecodablePrimePairing.G₀.encode d7
       (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 0)
     let s1 := biDecodablePrimePairing.G₀.encode d7
       (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 1)
     let v0 : LHSTaggedWord := ⟨[1, 6, 5], [1, 0]⟩
     let v1 : LHSTaggedWord := ⟨[2, 1, 4], [0, 1]⟩
     ∃ comb, lhsWordCombine biDecodablePrimePairing.toDecodablePairingGroupFamily d7 3 2
         [2, 3] [v0, v1] [s0, s1] = some comb ∧
       lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
         ⟨[true], comb.1, comb.2⟩ = true) := by
  have hbas : isValidBasis 7 3 2 testBasis7 = true := by decide
  have hsk : 0 < 5 ∧ 5 < biDecodablePrimePairing.G₀.order d7 := by decide
  have hsignWit : ∃ res,
      (some res, ()) ∈ (ProbOracleComp.runWith
        (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
          (fun p (_ : Unit) => pure (if hj : p.2 < 2 then testH7 p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true] testBasis7) ()).support := by
    rw [show testPK7 = ⟨d7, List.ofFn fun i => biDecodablePrimePairing.G₀.encode d7 (testGs7 i),
        biDecodablePrimePairing.G₁.encode d7
          (((5 : ℕ) : ZMod (biDecodablePrimePairing.G₀.order d7)) •
            biDecodablePrimePairing.G₁.generator d7)⟩ from rfl,
      runWith_lhsWordSignBasis_det biDecodablePrimePairing d7 5 testLim7 testGs7 testGs7_ne_zero
        hsk testH7 [true] hbas, PMF.support_pure]
    exact ⟨_, Set.mem_singleton_self _⟩
  refine ⟨hsignWit, fun res hres => lhsWordSignBasis_verifies biDecodablePrimePairing d7
      testGs7 testH7 hres, ?_⟩
  let p0 := lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 testGs7 testH7
  let s0 := biDecodablePrimePairing.G₀.encode d7 (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 0)
  let s1 := biDecodablePrimePairing.G₀.encode d7 (signBasis p0 5 [true] (toBasis 3 2 testBasis7) 1)
  let v0 : LHSTaggedWord := ⟨[1, 6, 5], [1, 0]⟩
  let v1 : LHSTaggedWord := ⟨[2, 1, 4], [0, 1]⟩
  have hcomb : lhsWordCombine biDecodablePrimePairing.toDecodablePairingGroupFamily d7 3 2
      [2, 3] [v0, v1] [s0, s1] =
      some (⟨wordVecLinComb 7 3 [2, 3] [[1, 6, 5], [2, 1, 4]],
        wordVecLinComb 7 2 [2, 3] [[1, 0], [0, 1]]⟩,
        wordLinearComb₀ biDecodablePrimePairing.toDecodablePairingGroupFamily d7 [2, 3] [s0, s1]) :=
    lhsWordCombine_eq_some biDecodablePrimePairing.toDecodablePairingGroupFamily d7 3 2
      [2, 3] [v0, v1] [s0, s1] rfl rfl (by decide) (by decide)
      (fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact biDecodablePrimePairing.toDecodableG₀.isElem_encode d7 _
        · rcases List.mem_singleton.mp hs' with rfl
          exact biDecodablePrimePairing.toDecodableG₀.isElem_encode d7 _)
      (by
        have hval : (LHSTaggedWord.mk (wordVecLinComb 7 3 [2, 3] ([v0, v1].map LHSTaggedWord.data))
            (wordVecLinComb 7 2 [2, 3] ([v0, v1].map LHSTaggedWord.coeff))).isValid 7 3 2 = true :=
          LHSTaggedWord.isValid_eq_true_iff.mpr
            ⟨length_wordVecLinComb 7 _ (by decide), length_wordVecLinComb 7 _ (by decide),
              fun _ hx => lt_of_mem_wordVecLinComb (by decide) _ _ _ hx,
              fun _ hx => lt_of_mem_wordVecLinComb (by decide) _ _ _ hx⟩
        rw [LHSTaggedWord.isNonzero_eq_true_iff hval]
        intro h0
        have h := congrFun (congrArg TaggedVec.coeff h0) 0
        simp only [LHSTaggedWord.toTaggedVec] at h
        rw [natCast_getD_wordVecLinComb (q := 7) (k := 2) (by decide) _ rfl rfl (by decide)
          (by decide)] at h
        exact absurd h (by decide))
  have hv : ∀ j : Fin 2, lhsVerifyPred biDecodablePrimePairing d7 3 2
      ⟨d7, List.ofFn fun i => biDecodablePrimePairing.G₀.encode d7 (testGs7 i),
        biDecodablePrimePairing.G₁.encode d7 ((5 : ZMod 7) • (1 : ZMod 7))⟩
      testH7 ⟨[true], [v0, v1].getD j.val ⟨[], []⟩, [s0, s1].getD j.val []⟩ = true := by
    intro j
    rw [lhsVerifyPred_eq_true_iff]
    fin_cases j
    · refine ⟨testGs7_ne_zero, by decide, by decide, by decide, _,
        biDecodablePrimePairing.decode₀_encode d7 _, ?_⟩
      change Verify p0 (pkGen p0 5) [true] (LHSTaggedWord.toTaggedVec 7 3 2 ⟨[1, 6, 5], [1, 0]⟩)
        (sign p0 5 [true] ⟨toBasis 3 2 testBasis7 0, Pi.single 0 1⟩)
      rw [testTaggedVec_eq 0 ⟨[1, 6, 5], [1, 0]⟩ rfl]
      exact verify_sign p0 5 [true] ⟨toBasis 3 2 testBasis7 0, Pi.single 0 1⟩
    · refine ⟨testGs7_ne_zero, by decide, by decide, by decide, _,
        biDecodablePrimePairing.decode₀_encode d7 _, ?_⟩
      change Verify p0 (pkGen p0 5) [true] (LHSTaggedWord.toTaggedVec 7 3 2 ⟨[2, 1, 4], [0, 1]⟩)
        (sign p0 5 [true] ⟨toBasis 3 2 testBasis7 1, Pi.single 1 1⟩)
      rw [testTaggedVec_eq 1 ⟨[2, 1, 4], [0, 1]⟩ rfl]
      exact verify_sign p0 5 [true] ⟨toBasis 3 2 testBasis7 1, Pi.single 1 1⟩
  exact ⟨_, hcomb, lhsWordCombine_verifies biDecodablePrimePairing d7 testGs7
    ((5 : ZMod 7) • (1 : ZMod 7)) [2, 3] [v0, v1] [s0, s1] rfl hv hcomb⟩

/-- Negative word-level validation boundaries: non-canonical encodings, wrong signatures,
cross-identifier mixing, wrong dimensions, `+ q` shifted malleated vectors, parameter-descriptor
mismatch, and over-limit or non-subgroup tag-oracle replies are all rejected. -/
theorem negative_canonical_verify_boundaries :
    biDecodablePrimePairing.isElem₀ (d7, [false]) = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, [false]⟩ = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, []⟩ = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[false], ⟨[1, 6, 5], [1, 0]⟩, testSig0_7⟩ = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6], [1, 0]⟩, testSig0_7⟩ = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[8, 6, 5], [1, 0]⟩, testSig0_7⟩ = false ∧
    lhsWordVerify biDecodablePrimePairing 3 2 8 testPK7
      ⟨[true], ⟨[1, 6, 5], [8, 0]⟩, testSig0_7⟩ = pure false ∧
    ({ testPK7 with groupParameters := d5 }).isValid biDecodablePrimePairing d7 3 = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 { testPK7 with groupParameters := d5 } testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, testSig0_7⟩ = false ∧
    lhsWordVerify biDecodablePrimePairing 3 2 0 testPK7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, testSig0_7⟩ = pure false ∧
    ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (_ : Unit) =>
        pure (if q.1 then List.replicate 9 true else [], ()))
      (lhsWordVerify biDecodablePrimePairing 3 2 8 testPK7
        ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, testSig0_7⟩) () = PMF.pure (false, ()) ∧
    ProbOracleComp.runWith
      (fun (q : Bool × List Bool) (_ : Unit) => pure (if q.1 then [false] else [], ()))
      (lhsWordVerify biDecodablePrimePairing 3 2 8 testPK7
        ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, testSig0_7⟩) () = PMF.pure (false, ()) := by
  have helemF : biDecodablePrimePairing.isElem₀ (d7, [false]) = false := by decide
  have hzero : lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, []⟩ = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨_, _, _, _, σ, hdec, hvsig⟩ := (lhsVerifyPred_eq_true_iff biDecodablePrimePairing d7
      testGs7 ((5 : ZMod 7) • (1 : ZMod 7)) testH7 _).mp ht
    have hσ0 : σ = 0 := by
      have h0 : biDecodablePrimePairing.decode₀ d7 [] = some (0 : ZMod 7) := by decide
      exact Option.some.inj (hdec.symm.trans h0)
    have hv : (0 : ZMod 7) =
        (∑ x : Fin 3, (↑([1, 6, 5][↑x] : ℕ) : ZMod 7) * testGs7 x * 5) + testH7 [true] 0 * 5 := by
      simpa [Verify, lhsParams, hσ0, hashVec, LHSTaggedWord.toTaggedVec] using hvsig
    exact absurd hv (by decide)
  have hcross : lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[false], ⟨[1, 6, 5], [1, 0]⟩, testSig0_7⟩ = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨_, _, _, _, σ, hdec, hvsig⟩ := (lhsVerifyPred_eq_true_iff biDecodablePrimePairing d7
      testGs7 ((5 : ZMod 7) • (1 : ZMod 7)) testH7 _).mp ht
    have hσ : σ = signBasis (lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7
        testGs7 testH7) 5 [true] (toBasis 3 2 testBasis7) 0 := by
      have h1 := biDecodablePrimePairing.decode₀_encode d7
        (signBasis (lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7
          testGs7 testH7) 5 [true] (toBasis 3 2 testBasis7) 0)
      exact Option.some.inj (hdec.symm.trans h1)
    have hneq :
        signBasis (lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 testGs7
            testH7) 5 [true] (toBasis 3 2 testBasis7) 0 ≠
        signBasis (lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 testGs7
            testH7) 5 [false] (toBasis 3 2 testBasis7) 0 := by
      simp only [signBasis, sign, hashVec, lhsParams, testH7, toBasis]
      decide
    have heq := (eq_sign_of_verify
      (P := lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 testGs7 testH7)
      (fun a ha => by simpa [lhsParams] using ha)).mp hvsig
    rw [hσ, testTaggedVec_eq 0 ⟨[1, 6, 5], [1, 0]⟩ rfl] at heq
    exact hneq heq
  have hbadParam : ({ testPK7 with groupParameters := d5 }).isValid
      biDecodablePrimePairing d7 3 = false := by
    simp [LHSWordPublicKey.isValid, testPK7, d5, d7, primeFields]
  have hbadLen : (⟨[1, 6], [1, 0]⟩ : LHSTaggedWord).isValid 7 3 2 = false := by decide
  have hbadMal : (⟨[8, 6, 5], [1, 0]⟩ : LHSTaggedWord).isValid 7 3 2 = false := by decide
  refine ⟨helemF, by simp [lhsVerifyPred, helemF], hzero, hcross,
    by simp [lhsVerifyPred, hbadLen],
    by simp [lhsVerifyPred, hbadMal],
    lhsWordVerify_eq_pure_false_of_invalid _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by decide)))),
    hbadParam,
    by simp [lhsVerifyPred, hbadParam],
    lhsWordVerify_eq_pure_false_of_invalid _ _ _ _ _ _ (Or.inl rfl),
    lhsWordVerify_eq_pure_false_of_bad_tag_reply _ 3 2 8 testPK7 _ (fun _ => List.replicate 9 true)
      (j := 0) (by decide) (Or.inl (by decide)),
    lhsWordVerify_eq_pure_false_of_bad_tag_reply _ 3 2 8 testPK7 _ (fun _ => [false])
      (j := 0) (by decide) (Or.inr helemF)⟩

/-- Cofactor-2 subgroup validation regression: both order-2 torsion and coset-shifted non-subgroup
`G₁` public-key words fail `LHSWordPublicKey.isValid`, `lhsVerifyPred`, and `lhsWordVerify`. -/
theorem negative_cofactor2_subgroup_pk_rejected :
    let gs := List.ofFn fun i : Fin 3 => cofactor2PairingFamily.G₀.encode cof7 (testGs7 i)
    let pkTorsion : LHSWordPublicKey cofactor2PairingFamily.G₀ :=
      ⟨cof7, gs, cofactor2TorsionWord cof7⟩
    let pkShifted : LHSWordPublicKey cofactor2PairingFamily.G₀ :=
      ⟨cof7, gs, cofactor2ShiftedWord cof7 (5 : ZMod 7)⟩
    let fg : LHSWordForgery := ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, []⟩
    pkTorsion.isValid cofactor2PairingFamily cof7 3 = false ∧
    pkShifted.isValid cofactor2PairingFamily cof7 3 = false ∧
    lhsVerifyPred cofactor2PairingFamily cof7 3 2 pkTorsion testH7 fg = false ∧
    lhsVerifyPred cofactor2PairingFamily cof7 3 2 pkShifted testH7 fg = false ∧
    lhsWordVerify cofactor2PairingFamily 3 2 8 pkTorsion fg = pure false ∧
    lhsWordVerify cofactor2PairingFamily 3 2 8 pkShifted fg = pure false := by
  intro gs pkTorsion pkShifted fg
  have htor : pkTorsion.isValid cofactor2PairingFamily cof7 3 = false := by
    simp [LHSWordPublicKey.isValid, pkTorsion, (cofactor2TorsionWord_spec cof7).2]
  have hsh : pkShifted.isValid cofactor2PairingFamily cof7 3 = false := by
    simp [LHSWordPublicKey.isValid, pkShifted, (cofactor2ShiftedWord_spec cof7 (5 : ZMod 7)).2]
  exact ⟨htor, hsh,
    by simp [lhsVerifyPred, htor],
    by simp [lhsVerifyPred, hsh],
    lhsWordVerify_eq_pure_false_of_invalid _ _ _ _ _ _ (Or.inr (Or.inl htor)),
    lhsWordVerify_eq_pure_false_of_invalid _ _ _ _ _ _ (Or.inr (Or.inl hsh))⟩

/-- Nonzero key generation, identity-key / zero-vector rejection, and fail-closed `lhsWordSignBasis`
/ `lhsWordCombine` boundaries (including `sk ≥ q` and mismatched `sk • g₁ ≠ pk.pkElement`). -/
theorem negative_keygen_sign_combine_boundaries :
    let pkZeroGen : LHSWordPublicKey biDecodablePrimePairing.G₀ :=
      { testPK7 with dataGenerators := [biDecodablePrimePairing.G₀.encode d7 0,
          biDecodablePrimePairing.G₀.encode d7 2, biDecodablePrimePairing.G₀.encode d7 3] }
    let sigZeroGen : List Bool :=
      biDecodablePrimePairing.G₀.encode d7
        (sign (lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 ![0, 2, 3] testH7)
          5 [true] ((⟨[1, 6, 5], [1, 0]⟩ : LHSTaggedWord).toTaggedVec 7 3 2))
    (∀ kp : LHSWordKeyPair biDecodablePrimePairing.G₀,
      kp ∈ (ProbComp.eval
        (lhsWordKeyGen biDecodablePrimePairing.toDecodablePairingGroupFamily
          (fun _ => 3) 4 d7)).support →
      kp.publicKey.isValid biDecodablePrimePairing d7 3 = true ∧
        kp.secretKey ≠ 0 ∧
        kp.publicKey.pkElement ≠ biDecodablePrimePairing.G₁.encode d7 0 ∧
        biDecodablePrimePairing.G₀.encode d7 0 ∉ kp.publicKey.dataGenerators) ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2
      { testPK7 with pkElement := biDecodablePrimePairing.G₁.encode d7 0 } testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, []⟩ = false ∧
    pkZeroGen.isValid biDecodablePrimePairing d7 3 = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 pkZeroGen testH7
      ⟨[true], ⟨[1, 6, 5], [1, 0]⟩, sigZeroGen⟩ = false ∧
    lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
      ⟨[true], ⟨[0, 0, 0], [0, 0]⟩, []⟩ = false ∧
    lhsWordVerify biDecodablePrimePairing 3 2 8 testPK7
      ⟨[true], ⟨[0, 0, 0], [0, 0]⟩, []⟩ = pure false ∧
    lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true]
      [[0, 0, 0], [0, 0, 0], [1, 0, 0]] = pure none ∧
    lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true]
      [[1, 6], [2, 1, 4]] = pure none ∧
    lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true]
      [[8, 6, 5], [2, 1, 4]] = pure none ∧
    lhsWordSignBasis biDecodablePrimePairing 2 8 0 testPK7 [true] testBasis7 = pure none ∧
    lhsWordSignBasis biDecodablePrimePairing 2 8 12 testPK7 [true] testBasis7 = pure none ∧
    lhsWordSignBasis biDecodablePrimePairing 2 8 3 testPK7 [true] testBasis7 = pure none ∧
    lhsWordSignBasis biDecodablePrimePairing 2 0 5 testPK7 [true] testBasis7 = pure none ∧
    lhsWordCombine biDecodablePrimePairing.toDecodablePairingGroupFamily d7 3 2 [] [] [] = none ∧
    lhsWordCombine biDecodablePrimePairing.toDecodablePairingGroupFamily d7 3 2
      [7] [⟨[1, 6, 5], [1, 0]⟩] [[]] = none ∧
    lhsWordCombine biDecodablePrimePairing.toDecodablePairingGroupFamily d7 3 2
      [1, 6] [⟨[1, 6, 5], [1, 0]⟩, ⟨[1, 6, 5], [1, 0]⟩] [[], []] = none := by
  intro pkZeroGen sigZeroGen
  have hkg : ∀ kp : LHSWordKeyPair biDecodablePrimePairing.G₀,
      kp ∈ (ProbComp.eval
        (lhsWordKeyGen biDecodablePrimePairing.toDecodablePairingGroupFamily
          (fun _ => 3) 4 d7)).support →
      kp.publicKey.isValid biDecodablePrimePairing d7 3 = true ∧
        kp.secretKey ≠ 0 ∧
        kp.publicKey.pkElement ≠ biDecodablePrimePairing.G₁.encode d7 0 ∧
        biDecodablePrimePairing.G₀.encode d7 0 ∉ kp.publicKey.dataGenerators := fun kp hmem => by
    obtain ⟨_, hsk1, _, _, hpkNe, _, _, _, hne⟩ :=
      mem_support_lhsWordKeyGen _ _ _ _ hmem
    exact ⟨isValid_publicKey_of_mem_lhsWordKeyGen biDecodablePrimePairing (fun _ => 3) 4 d7 hmem,
      by omega, hpkNe, fun h0 => hne _ h0 rfl⟩
  have hzeroPk : ({ testPK7 with pkElement := biDecodablePrimePairing.G₁.encode d7 0 }).isValid
      biDecodablePrimePairing d7 3 = false := by
    simp [LHSWordPublicKey.isValid, testPK7]
  have hzeroGen : pkZeroGen.isValid biDecodablePrimePairing d7 3 = false := by
    simp [LHSWordPublicKey.isValid, pkZeroGen, testPK7]
  have hmismatchSk : biDecodablePrimePairing.G₁.toFamily.smul (testPK7.groupParameters, 3,
      biDecodablePrimePairing.G₁.encode testPK7.groupParameters
        (biDecodablePrimePairing.G₁.generator testPK7.groupParameters)) ≠ testPK7.pkElement := by
    rw [show testPK7.groupParameters = d7 from rfl,
      show testPK7.pkElement = biDecodablePrimePairing.G₁.encode d7
        ((5 : ZMod 7) • biDecodablePrimePairing.G₁.generator d7) from rfl]
    change biDecodablePrimePairing.G₁.smul _ ≠ _
    rw [biDecodablePrimePairing.G₁.smul_encode]
    exact (biDecodablePrimePairing.G₁.encode_injective d7).ne (by decide)
  refine ⟨hkg,
    by simp only [lhsVerifyPred, hzeroPk, Bool.false_and],
    hzeroGen,
    by simp only [lhsVerifyPred, hzeroGen, Bool.false_and],
    by simp [lhsVerifyPred, LHSTaggedWord.isNonzero],
    lhsWordVerify_eq_pure_false_of_invalid _ _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))),
    lhsWordSignBasis_eq_pure_none_of_invalid _ _ _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))),
    lhsWordSignBasis_eq_pure_none_of_invalid _ _ _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))),
    lhsWordSignBasis_eq_pure_none_of_invalid _ _ _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))),
    lhsWordSignBasis_eq_pure_none_of_invalid _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),
    lhsWordSignBasis_eq_pure_none_of_invalid _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by decide)))),
    lhsWordSignBasis_eq_pure_none_of_invalid _ _ _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inl hmismatchSk)))),
    lhsWordSignBasis_eq_pure_none_of_invalid _ _ _ _ _ _ _ (Or.inl rfl),
    lhsWordCombine_eq_none_of_invalid _ _ _ _ _ _ _ (Or.inl rfl),
    lhsWordCombine_eq_none_of_invalid _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))),
    lhsWordCombine_eq_none_of_invalid _ _ _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        have hval : (LHSTaggedWord.mk
              (wordVecLinComb 7 3 [1, 6]
                ([⟨[1, 6, 5], [1, 0]⟩, ⟨[1, 6, 5], [1, 0]⟩].map LHSTaggedWord.data))
              (wordVecLinComb 7 2 [1, 6]
                ([⟨[1, 6, 5], [1, 0]⟩, ⟨[1, 6, 5], [1, 0]⟩].map LHSTaggedWord.coeff))).isValid
              7 3 2 = true :=
          LHSTaggedWord.isValid_eq_true_iff.mpr
            ⟨length_wordVecLinComb 7 _ (by decide), length_wordVecLinComb 7 _ (by decide),
              fun _ hx => lt_of_mem_wordVecLinComb (by decide) _ _ _ hx,
              fun _ hx => lt_of_mem_wordVecLinComb (by decide) _ _ _ hx⟩
        rw [Bool.eq_false_iff, ne_eq, LHSTaggedWord.isNonzero_eq_true_iff hval, not_not]
        refine TaggedVec.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp only [LHSTaggedWord.toTaggedVec]
          rw [natCast_getD_wordVecLinComb (q := 7) (k := 2) (by decide) _ rfl rfl (by decide)
            i.isLt]
          fin_cases i <;> decide
        · simp only [LHSTaggedWord.toTaggedVec]
          rw [natCast_getD_wordVecLinComb (q := 7) (k := 2) (by decide) _ rfl rfl (by decide)
            j.isLt]
          fin_cases j <;> decide)))))))⟩

/-- Stateful lazy-ROM sign-then-verify test using `runWith_lhsWordSignBasis_realHash` and
`runWith_lhsWordVerify_realHash`: signing from empty `lhsRealInit` produces a supported witness
`(some res, st1)`, populates the stateful hash table, and yields signatures that verify with
probability `1` against the updated lazy ROM state, while replacing the signature with a
non-canonical word `[false]` causes stateful verification to return `(false, st1)`. -/
theorem stateful_realHash_sign_verify_roundtrip :
    (∃ res st1,
      (some res, st1) ∈ (ProbOracleComp.runWith
        (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
          (fun p => lhsRealHashStep biDecodablePrimePairing.toDecodablePairingGroupFamily d7
            false p.1 p.2))
        (lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true] testBasis7)
        (lhsRealInit biDecodablePrimePairing.toDecodablePairingGroupFamily d7)).support) ∧
    (∀ res st1,
      (some res, st1) ∈ (ProbOracleComp.runWith
        (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
          (fun p => lhsRealHashStep biDecodablePrimePairing.toDecodablePairingGroupFamily d7
            false p.1 p.2))
        (lhsWordSignBasis biDecodablePrimePairing 2 8 5 testPK7 [true] testBasis7)
        (lhsRealInit biDecodablePrimePairing.toDecodablePairingGroupFamily d7)).support →
      LHSRealHashInv biDecodablePrimePairing.toDecodablePairingGroupFamily d7 2 st1 ∧
      ∀ j : Fin 2,
        let vec : LHSTaggedWord :=
          ⟨testBasis7.getD j.val [], List.ofFn fun r : Fin 2 => if r = j then 1 else 0⟩
        (true, st1) ∈ (ProbOracleComp.runWith
          (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
            (fun p => lhsRealHashStep biDecodablePrimePairing.toDecodablePairingGroupFamily d7
              true p.1 p.2))
          (lhsWordVerify biDecodablePrimePairing 3 2 8 testPK7
            ⟨res.id, vec, res.sigs.getD j.val []⟩) st1).support ∧
        (false, st1) ∈ (ProbOracleComp.runWith
          (lhsTagOracleWordHandler biDecodablePrimePairing.toDecodablePairingGroupFamily d7
            (fun p => lhsRealHashStep biDecodablePrimePairing.toDecodablePairingGroupFamily d7
              true p.1 p.2))
          (lhsWordVerify biDecodablePrimePairing 3 2 8 testPK7
            ⟨res.id, vec, [false]⟩) st1).support) := by
  let P := biDecodablePrimePairing
  let P0 := P.toDecodablePairingGroupFamily
  let st0 := lhsRealInit P0 d7
  have hbas : isValidBasis 7 3 2 testBasis7 = true := by decide
  have hsk : 0 < 5 ∧ 5 < P.G₀.order d7 := by decide
  have hsign := runWith_lhsWordSignBasis_realHash P d7 5 testLim7 testGs7
    testGs7_ne_zero hsk [true] hbas st0
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨hs, st1⟩, hfill⟩ :=
      PMF.support_nonempty (lhsRealFillTags P0 d7 false [true] (List.range 2) st0)
    change ∃ res st1, (some res, st1) ∈ (ProbOracleComp.runWith _
      (lhsWordSignBasis P 2 8 5 (lhsUniformPK P0 d7 3 testGs7 ((5 : ℕ) : ZMod 7))
        [true] testBasis7) st0).support
    rw [hsign]
    exact ⟨_, st1, (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨hs, st1⟩, hfill, rfl⟩⟩
  · intro res st1 hmem
    change (some res, st1) ∈ (ProbOracleComp.runWith _
      (lhsWordSignBasis P 2 8 5 (lhsUniformPK P0 d7 3 testGs7 ((5 : ℕ) : ZMod 7))
        [true] testBasis7) st0).support at hmem
    rw [hsign] at hmem
    supp_cases hmem with ⟨⟨hs, st1'⟩, hfill, heq⟩
    obtain ⟨hres, rfl⟩ := heq
    cases hres
    have hres1 := lhsRealFillTags_preserves_hashInv (List.range 2)
      (lhsRealInv_init P0 d7 3 2).hashInv (fun j hj => by simpa using hj) hfill
    rw [lhsRealFillTags_fresh_eq false _ List.nodup_range (fun _ _ => rfl)] at hfill
    supp_cases hfill with ⟨yVec, hyEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hyEq
    let out := lhsFreshFillOutcome P0 d7 false [true] (List.range 2) st0 yVec
    have hluHit : ∀ k : Fin 2, lhsLookupRealHash out.2.hashTable [true] k.val =
        some ⟨[true], k.val, yVec (k.cast (by decide)) • P0.G₀.generator d7, false⟩ := fun k => by
      fin_cases k <;> simp [out, lhsFreshFillOutcome, lhsLookupRealHash, st0, lhsRealInit]
    have hfillId : lhsRealFillTags P0 d7 true [true] (List.range 2) out.2 =
        PMF.pure ([yVec (Fin.cast (by decide) (0 : Fin 2)) • P0.G₀.generator d7,
          yVec (Fin.cast (by decide) (1 : Fin 2)) • P0.G₀.generator d7], out.2) := by
      simp [List.range_succ, lhsRealFillTags, lhsRealHashStep, hluHit ⟨0, by decide⟩,
        hluHit ⟨1, by decide⟩, pmf_norm]
    have hbadSig : P.isElem₀ (d7, [false]) = false := by decide
    refine ⟨hres1.hashInv, fun j => ⟨?_, ?_⟩⟩
    · let vec : LHSTaggedWord :=
        ⟨testBasis7.getD j.val [], List.ofFn fun r : Fin 2 => if r = j then 1 else 0⟩
      let sigWord := P.G₀.encode d7 (((5 : ℕ) : ZMod (P.G₀.order d7)) •
        (∑ i : Fin 3, toBasis (q := 7) 3 2 testBasis7 j i • testGs7 i + out.1.getD j.val 0))
      have hpkVal : testPK7.isValid P d7 3 = true :=
        (LHSWordPublicKey.isValid_ofFn P d7 testGs7 _).mpr ⟨testGs7_ne_zero, by decide⟩
      have hvecVal : vec.isValid (P.G₀.order d7) 3 2 = true ∧ vec.isNonzero = true := by
        fin_cases j <;> decide
      have hsigElem : P.isElem₀ (d7, sigWord) = true := P.toDecodableG₀.isElem_encode d7 _
      have hwf : (testPK7.isValid P d7 3 && vec.isValid (P.G₀.order d7) 3 2 && vec.isNonzero &&
          P.isElem₀ (d7, sigWord)) = true := by
        simp [hpkVal, hvecVal.1, hvecVal.2, hsigElem]
      have hver := runWith_lhsWordVerify_realHash P d7 3 testLim7 testPK7
        ⟨[true], vec, sigWord⟩ hwf out.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
        Option.getD_some]
      change (true, out.2) ∈ (ProbOracleComp.runWith
        (lhsTagOracleWordHandler P0 d7 fun p => lhsRealHashStep P0 d7 true p.1 p.2)
        (lhsWordVerify P 3 2 8 testPK7 ⟨[true], vec, sigWord⟩) out.2).support
      rw [hver, hfillId, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨Eq.symm ?_, rfl⟩
      dsimp only [testPK7]
      rw [lhsVerifyPred_eq_true_iff]
      refine ⟨testGs7_ne_zero, by decide, hvecVal.1, hvecVal.2, _, P.decode₀_encode d7 _, ?_⟩
      have htagJ : lhsRealTagMap 2 out.2.hashTable [true] j = out.1.getD j.val 0 := by
        rw [lhsRealTagMap, hluHit j]
        fin_cases j <;> simp [out, lhsFreshFillOutcome]
      have htv : vec.toTaggedVec 7 3 2 = ⟨toBasis 3 2 testBasis7 j, Pi.single j 1⟩ := by
        fin_cases j <;> exact testTaggedVec_eq _ vec rfl
      have hgen1 : P0.G₁.generator d7 = (1 : ZMod 7) := rfl
      rw [htv, ← htagJ]
      simpa [pkGen, hgen1, sign, hashVec, lhsParams, Pi.single_apply] using
        verify_sign (lhsParams P0 d7 testGs7 (lhsRealTagMap 2 out.2.hashTable))
          (5 : ZMod 7) [true] ⟨toBasis 3 2 testBasis7 j, Pi.single j 1⟩
    · let vec : LHSTaggedWord :=
        ⟨testBasis7.getD j.val [], List.ofFn fun r : Fin 2 => if r = j then 1 else 0⟩
      rw [lhsWordVerify_eq_pure_false_of_invalid P 3 2 8 testPK7 ⟨[true], vec, [false]⟩
        (Or.inr (Or.inr (Or.inr (Or.inr hbadSig)))),
        ProbOracleComp.runWith_pure, PMF.support_pure]
      exact Set.mem_singleton_self _

/-- Type-2 mismatched-tag forgery test: `w = [1, 6, 5]` lies in `span(testBasis7)`, yet pairing it
with the mismatched coefficient tag `[0, 1]` yields `lhsIsForgery = true`. -/
private theorem type2_mismatched_tag_forgery :
    let w : LHSTaggedWord := ⟨[1, 6, 5], [0, 1]⟩
    let p0 := lhsParams biDecodablePrimePairing.toDecodablePairingGroupFamily d7 testGs7 testH7
    let σ := sign p0 5 [true] (w.toTaggedVec 7 3 2)
    (w.toTaggedVec 7 3 2).data ∈
        Submodule.span (ZMod 7) (Set.range (toBasis (q := 7) 3 2 testBasis7)) ∧
      lhsIsForgery biDecodablePrimePairing d7 3 2 testPK7 testH7 [([true], testBasis7)]
        ⟨[true], w, biDecodablePrimePairing.G₀.encode d7 σ⟩ = true := by
  intro w p0 σ
  refine ⟨?_, ?_⟩
  · have hrow0 : (w.toTaggedVec 7 3 2).data = toBasis (q := 7) 3 2 testBasis7 0 := by
      ext i
      fin_cases i <;> simp [w, LHSTaggedWord.toTaggedVec, toBasis, testBasis7]
    rw [hrow0]
    exact Submodule.subset_span ⟨0, rfl⟩
  · have hver : lhsVerifyPred biDecodablePrimePairing d7 3 2 testPK7 testH7
        ⟨[true], w, biDecodablePrimePairing.G₀.encode d7 σ⟩ = true := by
      dsimp only [testPK7]
      rw [lhsVerifyPred_eq_true_iff]
      refine ⟨testGs7_ne_zero, by decide, by decide, by decide, σ,
        biDecodablePrimePairing.decode₀_encode d7 σ, verify_sign p0 5 [true] (w.toTaggedVec 7 3 2)⟩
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

/-! ### Asymptotic `CoCDH.lhsSecure` instantiation, parameter schedules, and nonvacuity -/

private theorem exists_bertrandPrime (n : ℕ) :
    ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : PrimeDesc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n =>
      (biDecodablePrimePairing.G₀.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ 2 * (n + 1) ^ 1
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hlt : (exists_bertrandPrime n).choose < 2 ^ (n + 2) := by
    have hpow : 0 < 2 ^ n := by positivity
    calc (exists_bertrandPrime n).choose ≤ 2 * 2 ^ n := hle
      _ < 2 ^ (n + 2) := by
        rw [pow_succ, pow_succ]
        omega
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := Nat.size_le.mpr hlt
  rw [Nat.size_eq_bits_len]
  nlinarith

/-- Non-constant input-reading, oracle-querying `LHSAdversary`: queries the random oracle on
`(pkWord, 0)` (up to 8 bits) and returns the reply as its candidate signature on `pkWord`. -/
private noncomputable def echoQueryWordForger : LHSAdversary :=
  fun _ pkWord =>
    (fun reply => ⟨pkWord, ⟨[1], [1]⟩, reply⟩) <$>
      (List.take 8 <$> ProbOracleComp.query (true, encProd encBits encUnary (pkWord, 0)))

private theorem echoQueryWordForger_isPPT :
    IsOraclePPT encLHSWordForgery echoQueryWordForger := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take 8 <$> ProbOracleComp.query (true, encProd encBits encUnary (p.2, 0))) :=
    IsOraclePPTOn.query_take true (by realize_ppt) (ComputableInPolyTime.const 8)
  have hpost : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool => (⟨x.1.2, ⟨[1], [1]⟩, x.2⟩ : LHSWordForgery))
      (encProd (encProd encUnary encBits) encBits) encLHSWordForgery := by
    realize_ppt
  exact (hq.map_with hpost).isOraclePPT

/-- `CoCDH` is unconditionally false on the additive `ZMod p` fixture `biDecodablePrimePairing`
for every setup distribution (via `PrimeFieldGroups.not_discreteLog`). -/
private theorem not_coCdh_biDecodablePrimePairing (setup : ℕ → PMF PrimeDesc) :
    ¬ biDecodablePrimePairing.G₀.CoCDH biDecodablePrimePairing.G₁ setup :=
  fun h => PrimeFieldGroups.not_discreteLog setup h.discreteLog

/-- Unguarded parameter-schedule and nonvacuity witness on the additive `ZMod p` toy fixture:
`bertrandPrime` satisfies polynomial description length and exponential order growth, the
parameter schedules `(n + 2, 2, n + 1)` are computable in polynomial time with negligible
`1 / 2 ^ (n + 1)`, and `CoCDH` fails both on `bertrandPrime` and on the fixed prime `d7`. -/
theorem bertrandPrime_schedule_and_not_coCdh :
    (PolynomiallyBounded fun n =>
        (biDecodablePrimePairing.G₀.encDesc (bertrandPrime n)).length) ∧
      (∀ n, 2 ^ n < biDecodablePrimePairing.G₀.order (bertrandPrime n)) ∧
      ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary ∧
      ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary ∧
      ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary ∧
      Negligible (fun n => (1 / 2 ^ (n + 1) : ℝ≥0)) ∧
      ¬ biDecodablePrimePairing.G₀.CoCDH biDecodablePrimePairing.G₁
        (fun n => PMF.pure (bertrandPrime n)) ∧
      ¬ biDecodablePrimePairing.G₀.CoCDH biDecodablePrimePairing.G₁ (fun _ => PMF.pure d7) := by
  have hneg : Negligible fun n => (1 / 2 ^ (n + 1) : ℝ≥0) := by
    refine negligible_of_le negligible_one_div_two_pow fun n => ?_
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  exact ⟨polynomiallyBounded_bertrandPrime,
    fun n => (exists_bertrandPrime n).choose_spec.2.1,
    by fun_prop, by fun_prop, by fun_prop, hneg,
    not_coCdh_biDecodablePrimePairing _,
    not_coCdh_const biDecodablePrimePairing.G₀ biDecodablePrimePairing.G₁ d7⟩

/-- Family-polymorphic asymptotic security client (independent of the insecure additive `ZMod p`
fixture): instantiates BOTH `CoCDH.lhsSecure` (arbitrary poly-bounded `setup`) and
`CoCDH.lhsSecure_of_description` (deterministic `description`) over any
`P : BiDecodablePairingGroupFamily`, exercising the input-reading oracle adversary
`echoQueryWordForger`. -/
theorem abstract_biDecodable_lhsSecure_client (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (description : ℕ → P.G₀.Desc)
    (hcoSetup : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ n, ∀ desc ∈ (setup n).support, (P.G₀.encDesc desc).length ≤ p n)
    (hcoDesc : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    LHSSecure P setup (fun n => n + 2) (fun _ => 2) (fun n => n + 1) ∧
      Negligible (fun n =>
        (lhsUnforgeabilityGame P setup (fun n => n + 2) (fun _ => 2) (fun n => n + 1)
          echoQueryWordForger n).succProbability) ∧
      LHSSecure P (fun n => PMF.pure (description n))
        (fun n => n + 2) (fun _ => 2) (fun n => n + 1) ∧
      Negligible (fun n =>
        (lhsUnforgeabilityGame P (fun n => PMF.pure (description n)) (fun n => n + 2) (fun _ => 2)
          (fun n => n + 1) echoQueryWordForger n).succProbability) := by
  have hd : ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by fun_prop
  have hid : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by fun_prop
  have hneg : Negligible fun n => (1 / 2 ^ (n + 1) : ℝ≥0) := by
    refine negligible_of_le negligible_one_div_two_pow fun n => ?_
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have hsec1 := CoCDH.lhsSecure P setup hcoSetup hsetup hd hm hid hneg
  have hsec2 := CoCDH.lhsSecure_of_description P description hcoDesc hdesc hd hm hid hneg
  exact ⟨hsec1, hsec1 echoQueryWordForger echoQueryWordForger_isPPT,
    hsec2, hsec2 echoQueryWordForger echoQueryWordForger_isPPT⟩

end CslibFrontierTests.Crypto.LinearHomomorphicSigSecurity

end
