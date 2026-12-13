/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme
import CslibFrontier.Crypto.Computational.BulletproofIPA.Security
import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.BulletproofIPA
import CslibFrontier.Crypto.Protocols.BulletproofIPA.Concrete
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Cslib.Probability.PMF -- shake: keep
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Bulletproofs IPA and Chaum–Pedersen concrete protocol tests

Consolidated concrete `decide` checks, security witnesses, and `d23` Chaum–Pedersen
word-verifier and simulator evaluations.
-/

set_option linter.privateModule false

/-! ## BulletproofIPA -/

section BulletproofIPASection

namespace CslibFrontierTests.Crypto.BulletproofIPA

open Cslib.Crypto.Protocols.BulletproofIPA

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Helper constructing a nonzero `ZMod 11` unit from a literal and its inverse. -/
def u11 (n invN : ℕ) (h : (n : ZMod 11) * (invN : ZMod 11) = 1 := by decide) : (ZMod 11)ˣ :=
  ⟨n, invN, h, by rw [mul_comm, h]⟩

/-- Concrete length-4 `ZMod 11` generator vector. -/
def gens4 : IPAGens (ZMod 11) (ZMod 11) 4 where
  g := ![2, 3, 5, 7]
  h := ![1, 4, 6, 8]
  u := 9

/-- Concrete length-4 `ZMod 11` IPA witness vector pair. -/
def w4 : IPAWitness (ZMod 11) 4 where
  a := ![2, 5, 1, 4]
  b := ![3, 1, 6, 2]

/-- Two concrete nonzero challenges for 2-round `ipaProve` / `ipaVerify` checks. -/
def xs2 : Fin 2 → (ZMod 11)ˣ := ![u11 2 6, u11 3 4]

/-- Concrete 2-round IPA completeness check in `ZMod 11`. -/
theorem ipaProve_zmod11_decide :
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 (ipaProve gens4 w4 xs2) = true := by
  decide

/-- Four nonzero `ZMod 11` challenges with pairwise distinct squares. -/
def xsExtract4 : Fin 4 → (ZMod 11)ˣ := ![u11 1 1, u11 2 6, u11 3 4, u11 4 3]

theorem xsExtract4_sq_pairwise :
    Pairwise (fun i j : Fin 4 => (xsExtract4 i).val ^ 2 ≠ (xsExtract4 j).val ^ 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

theorem ipaExtractStep_zmod11_witness :
    let P := ipaCommit gens4 w4
    let round := ipaCrossTerms (k := 1) gens4 w4
    let w' := fun j : Fin 4 => ipaFoldWitness (k := 1) w4 (xsExtract4 j)
    have hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators (k := 1) gens4 (xsExtract4 j)) (w' j) =
        ipaFoldTarget P round (xsExtract4 j) :=
      fun j => ipaCommit_fold (k := 1) gens4 w4 (xsExtract4 j)
    match ipaExtractStep (k := 1) gens4 P round xsExtract4 xsExtract4_sq_pairwise w' hw with
    | .witness w _ => w = w4 ∧ ipaCommit gens4 w = P
    | .relation _ => False := by
  dsimp only
  obtain ⟨hP, heq⟩ := ipaExtractStep_of_foldWitness (k := 1) gens4 (ipaCommit gens4 w4)
    (ipaCrossTerms (k := 1) gens4 w4) xsExtract4 xsExtract4_sq_pairwise w4
    (fun j => ipaFoldWitness (k := 1) w4 (xsExtract4 j)) (fun _ => rfl)
    (fun j => ipaCommit_fold (k := 1) gens4 w4 (xsExtract4 j))
  rw [heq]
  exact ⟨rfl, hP⟩

/-- Linearly dependent length-2 `ZMod 11` generators for relation-extraction tests. -/
def gensColl : IPAGens (ZMod 11) (ZMod 11) 2 where
  g := ![1, 1]
  h := ![1, 1]
  u := 1

/-- Honest witness committed under `gensColl`. -/
def wColl : IPAWitness (ZMod 11) 2 where
  a := ![1, 0]
  b := ![0, 0]

/-- Colliding folded transcripts for `xsExtract4` that violate consistency at index `3`. -/
def cheatW4 : Fin 4 → IPAWitness (ZMod 11) 1
  | 0 => ipaFoldWitness (k := 0) wColl (xsExtract4 0)
  | 1 => ipaFoldWitness (k := 0) wColl (xsExtract4 1)
  | 2 => ipaFoldWitness (k := 0) wColl (xsExtract4 2)
  | 3 => ⟨![0], ![4]⟩

theorem cheatW4_valid :
    ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators (k := 0) gensColl (xsExtract4 j)) (cheatW4 j) =
        ipaFoldTarget (ipaCommit gensColl wColl)
          (ipaCrossTerms (k := 0) gensColl wColl) (xsExtract4 j) := by
  intro j
  fin_cases j <;> decide

theorem ipaExtractStep_zmod11_relation :
    match ipaExtractStep (k := 0) gensColl (ipaCommit gensColl wColl)
        (ipaCrossTerms (k := 0) gensColl wColl)
        xsExtract4 xsExtract4_sq_pairwise cheatW4 cheatW4_valid with
    | .witness _ _ => False
    | .relation rel => ipaBasisCommit gensColl rel.coeffs = 0 ∧
        ((∃ i, rel.coeffs.a i ≠ 0) ∨ (∃ i, rel.coeffs.b i ≠ 0) ∨ rel.coeffs.z ≠ 0) := by
  split
  · rename_i w _ heq
    have hw := foldWitness_of_ipaExtractStep_eq_witness heq
    have h0 : (0 : ZMod 11) = 1 * w.b 0 + 1 * w.b 1 := by
      simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx,
        show (cheatW4 0).b 0 = 0 by decide,
        show ((xsExtract4 0)⁻¹ : (ZMod 11)ˣ).val = 1 by decide,
        show (xsExtract4 0).val = 1 by decide] using congrArg (fun x => x.b 0) (hw 0)
    have h1 : (0 : ZMod 11) = 6 * w.b 0 + 2 * w.b 1 := by
      simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx,
        show (cheatW4 1).b 0 = 0 by decide,
        show ((xsExtract4 1)⁻¹ : (ZMod 11)ˣ).val = 6 by decide,
        show (xsExtract4 1).val = 2 by decide] using congrArg (fun x => x.b 0) (hw 1)
    have h3 : (4 : ZMod 11) = 3 * w.b 0 + 4 * w.b 1 := by
      simpa [ipaFoldWitness, leftHalf, rightHalf, leftIdx, rightIdx,
        show (cheatW4 3).b 0 = 4 by decide,
        show ((xsExtract4 3)⁻¹ : (ZMod 11)ˣ).val = 3 by decide,
        show (xsExtract4 3).val = 4 by decide] using congrArg (fun x => x.b 0) (hw 3)
    have hcomb : (4 : ZMod 11) = 10 * 0 + 8 * 0 := by
      have h58 : (3 : ZMod 11) = 10 * 1 + 8 * 6 := by decide
      have h26 : (4 : ZMod 11) = 10 * 1 + 8 * 2 := by decide
      calc (4 : ZMod 11) = 3 * w.b 0 + 4 * w.b 1 := h3
        _ = 10 * (1 * w.b 0 + 1 * w.b 1) + 8 * (6 * w.b 0 + 2 * w.b 1) := by
          rw [h58, h26]; ring
        _ = 10 * 0 + 8 * 0 := by rw [← h0, ← h1]
    exact absurd hcomb (by decide)
  · rename_i rel _
    exact ⟨rel.sum_eq_zero, rel.nontrivial⟩

theorem tamper_L_breaks_verify :
    let pf := ipaProve gens4 w4 xs2
    let badRounds : Fin 2 → IPARound (ZMod 11) := fun i =>
      if i = 0 then ⟨(pf.rounds 0).L + 1, (pf.rounds 0).R⟩ else pf.rounds i
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 ⟨badRounds, pf.finalA, pf.finalB⟩ = false := by
  decide

theorem tamper_finalA_breaks_verify :
    let pf := ipaProve gens4 w4 xs2
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 ⟨pf.rounds, pf.finalA + 1, pf.finalB⟩ = false := by
  decide

theorem three_challenges_insufficient_zmod11 :
    let x3 : Fin 3 → (ZMod 11)ˣ := ![u11 1 1, u11 2 6, u11 3 4]
    let decL : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 4], ![0, 4], 3⟩
    let decP : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 1], ![1, 10], 7⟩
    let decR : IPABasisDecomp (ZMod 11) 2 := ⟨![6, 3], ![1, 10], 6⟩
    let w' : Fin 3 → IPAWitness (ZMod 11) 1 :=
      ![⟨![8], ![2]⟩, ⟨![2], ![2]⟩, ⟨![10], ![2]⟩]
    (∀ {G : Type*} [AddCommGroup G] [Module (ZMod 11) G] (gens : IPAGens (ZMod 11) G 2)
        (j : Fin 3),
      ipaCommit (ipaFoldGenerators (k := 0) gens (x3 j)) (w' j) =
        ipaFoldTarget (ipaBasisCommit gens decP)
          ⟨ipaBasisCommit gens decL, ipaBasisCommit gens decR⟩ (x3 j)) ∧
      decP.z ≠ dotProduct decP.a decP.b := by
  refine ⟨fun {G} _ _ gens j => ?_, by decide⟩
  let x3 : Fin 3 → (ZMod 11)ˣ := ![u11 1 1, u11 2 6, u11 3 4]
  let decL : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 4], ![0, 4], 3⟩
  let decP : IPABasisDecomp (ZMod 11) 2 := ⟨![1, 1], ![1, 10], 7⟩
  let decR : IPABasisDecomp (ZMod 11) 2 := ⟨![6, 3], ![1, 10], 6⟩
  let w' : Fin 3 → IPAWitness (ZMod 11) 1 :=
    ![⟨![8], ![2]⟩, ⟨![2], ![2]⟩, ⟨![10], ![2]⟩]
  have hlhs (j : Fin 3) :
      ipaCommit (ipaFoldGenerators (k := 0) gens (x3 j)) (w' j) =
        (((x3 j)⁻¹ : (ZMod 11)ˣ).val * (w' j).a 0) • gens.g 0 +
          ((x3 j).val * (w' j).a 0) • gens.g 1 +
          ((x3 j).val * (w' j).b 0) • gens.h 0 +
          (((x3 j)⁻¹ : (ZMod 11)ˣ).val * (w' j).b 0) • gens.h 1 +
          ((w' j).a 0 * (w' j).b 0) • gens.u := by
    simp only [ipaCommit, ipaFoldGenerators, dotProduct, leftHalf, rightHalf, Nat.pow_zero,
      Fin.sum_univ_one, show leftIdx (k := 0) 0 = 0 from rfl,
      show rightIdx (k := 0) 0 = 1 from rfl, smul_add, smul_smul]
    module
  have hrhs (j : Fin 3) :
      ipaFoldTarget (ipaBasisCommit gens decP)
          ⟨ipaBasisCommit gens decL, ipaBasisCommit gens decR⟩ (x3 j) =
        ((x3 j).val ^ 2 * decL.a 0 + decP.a 0 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.a 0) • gens.g 0 +
          ((x3 j).val ^ 2 * decL.a 1 + decP.a 1 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.a 1) • gens.g 1 +
          ((x3 j).val ^ 2 * decL.b 0 + decP.b 0 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.b 0) • gens.h 0 +
          ((x3 j).val ^ 2 * decL.b 1 + decP.b 1 +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.b 1) • gens.h 1 +
          ((x3 j).val ^ 2 * decL.z + decP.z +
            ((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2 * decR.z) • gens.u := by
    simp only [ipaFoldTarget, ipaBasisCommit, Fin.sum_univ_two, Fin.isValue]
    module
  rw [hlhs j, hrhs j]
  congr <;> fin_cases j <;> decide

end CslibFrontierTests.Crypto.BulletproofIPA

end BulletproofIPASection

/-! ## BulletproofIPASecurity -/

section BulletproofIPASecuritySection

namespace CslibFrontierTests.Crypto.BulletproofIPASecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.BulletproofIPA CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM
open scoped NNReal

/-- The Schnorr group of order `11` in `(ZMod 23)ˣ`, generated by `2`. -/
private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem smul_gen_inj {a b : ZMod (schnorrGroups.order d23)} :
    a • schnorrGroups.generator d23 = b • schnorrGroups.generator d23 ↔ a = b :=
  (schnorrGroups.smul_generator_injective d23).eq_iff

private theorem order_d23_eq : schnorrGroups.order d23 = 11 := rfl

private theorem mod_d23_eq (n : ℕ) : (n : ZMod (schnorrGroups.order d23)).val = n % 11 := by
  rw [ZMod.val_natCast, order_d23_eq]

private def u23 (n invN : ℕ)
    (h : (n : ZMod 11) * (invN : ZMod 11) = 1 := by decide) :
    (ZMod (schnorrGroups.order d23))ˣ :=
  ⟨n, invN, h, by rw [mul_comm]; exact h⟩

private theorem u23_val (n invN : ℕ)
    (h : (n : ZMod 11) * (invN : ZMod 11) = 1) :
    ((u23 n invN h : (ZMod (schnorrGroups.order d23))ˣ) : ZMod (schnorrGroups.order d23)) = n :=
  rfl

private theorem u23_inv_val (n invN : ℕ)
    (h : (n : ZMod 11) * (invN : ZMod 11) = 1) :
    (((u23 n invN h)⁻¹ : (ZMod (schnorrGroups.order d23))ˣ) :
      ZMod (schnorrGroups.order d23)) = invN :=
  rfl

private theorem sq_ne_d23 (a b : ℕ) (h : a ^ 2 % 11 ≠ b ^ 2 % 11) :
    (a : ZMod (schnorrGroups.order d23)) ^ 2 ≠ (b : ZMod (schnorrGroups.order d23)) ^ 2 := by
  intro heq
  have hval := congrArg ZMod.val heq
  rw [← Nat.cast_pow, ← Nat.cast_pow, mod_d23_eq, mod_d23_eq] at hval
  exact h hval

private theorem sum_pow_zero {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 0) → M) :
    (∑ i, f i) = f 0 :=
  Fin.sum_univ_one f

private theorem sum_pow_one {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 1) → M) :
    (∑ i, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Length-`2` generators in `d23`: `g = [2, 4]`, `h = [8, 16]`, `u = 3 = 2^8 mod 23`. -/
private def d23GensWord : IPAGensWord :=
  ⟨[Nat.bits 2, Nat.bits 4], [Nat.bits 8, Nat.bits 16], Nat.bits 3⟩

private def testWitnessWord : IPAWitnessWord :=
  ⟨[1, 1], [1, 1]⟩

private def d23GensTyped :
    IPAGens (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) (2 ^ 1) :=
  schnorrGroups.ipaGensOfExps d23 (2 ^ 1) ![1, 2, 3, 4, 8]

private def testWitnessTyped : IPAWitness (ZMod (schnorrGroups.order d23)) (2 ^ 1) :=
  ⟨![1, 1], ![1, 1]⟩

private theorem d23GensTyped_toWord :
    d23GensTyped.toWord schnorrGroups d23 = d23GensWord := by
  have henc (a : ZMod (schnorrGroups.order d23)) :
      schnorrGroups.encode d23 (a • schnorrGroups.generator d23) =
        schnorrGroups.smul
          (d23, a.val, schnorrGroups.encode d23 (schnorrGroups.generator d23)) := by
    rw [schnorrGroups.smul_encode, ZMod.natCast_zmod_val]
  apply IPAGensWord.ext
  · simp only [d23GensTyped, ipaGensOfExps, IPAGens.toWord, d23GensWord, List.ofFn_succ,
      List.ofFn_zero, Fin.isValue, henc]
    decide
  · simp only [d23GensTyped, ipaGensOfExps, IPAGens.toWord, d23GensWord, List.ofFn_succ,
      List.ofFn_zero, Fin.isValue, henc]
    decide
  · simp only [d23GensTyped, ipaGensOfExps, IPAGens.toWord, d23GensWord, henc]
    decide

private theorem testWitnessTyped_toWord : testWitnessTyped.toWord = testWitnessWord := by
  have h1 : (1 : ZMod (schnorrGroups.order d23)).val = 1 := by
    rw [← Nat.cast_one (R := ZMod (schnorrGroups.order d23)), mod_d23_eq]
  apply IPAWitnessWord.ext <;>
    refine List.ext_getElem
      (by simp [testWitnessWord, testWitnessTyped, IPAWitness.toWord]) fun i hi _ => ?_
  · have hi2 : i < 2 := by
      simpa only [testWitnessTyped, IPAWitness.toWord, List.length_ofFn, pow_one] using hi
    interval_cases i <;> simp [testWitnessTyped, testWitnessWord, IPAWitness.toWord, h1]
  · have hi2 : i < 2 := by
      simpa only [testWitnessTyped, IPAWitness.toWord, List.length_ofFn, pow_one] using hi
    interval_cases i <;> simp [testWitnessTyped, testWitnessWord, IPAWitness.toWord, h1]

/-! ### Concrete `d23` / `ZMod 11` API checks -/

/-- Honest 1-round word-level IPA proving/verification roundtrip on `d23` (`k = 1`, `len = 2`),
matching `ipaCommitWord`, `ipaProveWord_toWord`, and `ipaVerifyWord_ipaProveWord_eq_true`. -/
example :
    let P := schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord
    let pf := schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2]
    pf.rounds.length = 1 ∧ schnorrGroups.ipaVerifyWord d23 d23GensWord P [2] pf = true := by
  let x2 := u23 2 6
  have hxs : (List.ofFn fun i : Fin 1 => ((![x2] i).val.val)) = [2] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, x2, u23,
      mod_d23_eq]
  have hpf : schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2] =
      (ipaProve d23GensTyped testWitnessTyped ![x2]).toWord schnorrGroups d23 := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord, ← hxs,
      schnorrGroups.ipaProveWord_toWord d23 d23GensTyped testWitnessTyped ![x2]]
  have hP : schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord =
      schnorrGroups.encode d23 (ipaCommit d23GensTyped testWitnessTyped) := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord,
      schnorrGroups.ipaCommitWord_toWord d23 d23GensTyped testWitnessTyped]
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [hpf, IPARound.toWord, IPAProof.toWord]
  · rw [hP, ← d23GensTyped_toWord, ← testWitnessTyped_toWord, ← hxs]
    exact schnorrGroups.ipaVerifyWord_ipaProveWord_eq_true d23 d23GensTyped testWitnessTyped ![x2]

/-- Negative boundary checks: tampering `finalA` modulo `11` or substituting a different verifier
challenge causes `ipaVerifyWord` on `d23` to reject. -/
example :
    let P := schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord
    let pf := schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2]
    schnorrGroups.ipaVerifyWord d23 d23GensWord P [2]
        { pf with finalA := (pf.finalA + 1) % 11 } = false ∧
      schnorrGroups.ipaVerifyWord d23 d23GensWord P [3] pf = false := by
  let x2 := u23 2 6
  let x3 := u23 3 4
  let pfT := ipaProve d23GensTyped testWitnessTyped ![x2]
  have hxs2 : (List.ofFn fun i : Fin 1 => ((![x2] i).val.val)) = [2] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, x2, u23,
      mod_d23_eq]
  have hxs3 : (List.ofFn fun i : Fin 1 => ((![x3] i).val.val)) = [3] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero, x3, u23,
      mod_d23_eq]
  have hP : schnorrGroups.ipaCommitWord d23 d23GensWord testWitnessWord =
      schnorrGroups.encode d23 (ipaCommit d23GensTyped testWitnessTyped) := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord,
      schnorrGroups.ipaCommitWord_toWord d23 d23GensTyped testWitnessTyped]
  have hpf : schnorrGroups.ipaProveWord d23 d23GensWord testWitnessWord [2] =
      pfT.toWord schnorrGroups d23 := by
    rw [← d23GensTyped_toWord, ← testWitnessTyped_toWord, ← hxs2,
      schnorrGroups.ipaProveWord_toWord d23 d23GensTyped testWitnessTyped ![x2]]
  have htamper : { pfT.toWord schnorrGroups d23 with
        finalA := ((pfT.toWord schnorrGroups d23).finalA + 1) % 11 } =
      ({ pfT with finalA := pfT.finalA + 1 }).toWord schnorrGroups d23 := by
    have h1 : (1 : ZMod (schnorrGroups.order d23)).val = 1 := by
      rw [← Nat.cast_one (R := ZMod (schnorrGroups.order d23)), mod_d23_eq]
    simp only [IPAProof.toWord, ZMod.val_add, h1]
    rfl
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hP, hpf, htamper, ← d23GensTyped_toWord, ← hxs2, schnorrGroups.ipaVerifyWord_toWord]
    simp only [ipaVerify, decide_eq_false_iff_not, ipaCommit, ipaFinalGens, ipaFinalTarget,
      ipaFoldGenerators, ipaFoldWitness, ipaFoldTarget, ipaCrossTerms, ipaProve, pfT,
      d23GensTyped, testWitnessTyped, ipaGensOfExps, leftHalf, rightHalf, leftIdx, rightIdx,
      dotProduct, sum_pow_zero, sum_pow_one, Fin.sum_univ_one, Fin.cons_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, x2, u23_val, u23_inv_val]
    simp only [← add_smul, smul_gen_inj]
    intro heq
    have hval : ZMod.val _ = ZMod.val _ := congrArg ZMod.val heq
    exact absurd hval (by decide)
  · rw [hP, hpf, ← d23GensTyped_toWord, ← hxs3, schnorrGroups.ipaVerifyWord_toWord]
    simp only [ipaVerify, decide_eq_false_iff_not, ipaCommit, ipaFinalGens, ipaFinalTarget,
      ipaFoldGenerators, ipaFoldWitness, ipaFoldTarget, ipaCrossTerms, ipaProve, pfT,
      d23GensTyped, testWitnessTyped, ipaGensOfExps, leftHalf, rightHalf, leftIdx, rightIdx,
      dotProduct, sum_pow_zero, sum_pow_one, Fin.sum_univ_one, Fin.cons_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, x2, x3, u23_val, u23_inv_val]
    simp only [← add_smul, smul_gen_inj]
    intro heq
    have hval : ZMod.val _ = ZMod.val _ := congrArg ZMod.val heq
    exact absurd hval (by decide)

private def d23Challenges : Fin 4 → (ZMod (schnorrGroups.order d23))ˣ :=
  ![u23 1 1, u23 2 6, u23 3 4, u23 4 3]

private theorem d23Challenges_pairwise :
    Pairwise (fun i j => (d23Challenges i).val ^ 2 ≠ (d23Challenges j).val ^ 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (apply sq_ne_d23; decide)

private theorem d23Fold_toWord (j : Fin 4) {c : ℕ} (hc : (d23Challenges j).val.val = c) :
    ipaFoldWitnessWord 11 testWitnessWord c =
      (ipaFoldWitness testWitnessTyped (d23Challenges j)).toWord := by
  have : Fact (Nat.Prime (schnorrGroups.order d23)) := ⟨by decide⟩
  rw [← order_d23_eq, ← hc, ← testWitnessTyped_toWord]
  exact ipaFoldWitnessWord_toWord testWitnessTyped (d23Challenges j)

private theorem d23_alt3_no_common_witness {w : IPAWitness (ZMod (schnorrGroups.order d23)) (2 ^ 1)}
    (h0 : ipaFoldWitness testWitnessTyped (d23Challenges 0) = ipaFoldWitness w (d23Challenges 0))
    (h1 : ipaFoldWitness testWitnessTyped (d23Challenges 1) = ipaFoldWitness w (d23Challenges 1))
    (h3 : (⟨![0], ![5]⟩ : IPAWitness (ZMod (schnorrGroups.order d23)) 1) =
      ipaFoldWitness w (d23Challenges 3)) :
    False := by
  have ha0 := congrArg (fun z => z.a 0) h0
  have ha1 := congrArg (fun z => z.a 0) h1
  have ha3 := congrArg (fun z => z.a 0) h3
  have hL1 :
      (![1, 1] : Fin (2 ^ 1) → ZMod (schnorrGroups.order d23)) (leftIdx (k := 0) 0) = 1 := by
    change (![1, 1] : Fin 2 → ZMod (schnorrGroups.order d23)) 0 = 1
    rfl
  have hR1 :
      (![1, 1] : Fin (2 ^ 1) → ZMod (schnorrGroups.order d23)) (rightIdx (k := 0) 0) = 1 := by
    change (![1, 1] : Fin 2 → ZMod (schnorrGroups.order d23)) 1 = 1
    rfl
  simp only [ipaFoldWitness, testWitnessTyped, leftHalf, rightHalf, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, d23Challenges, u23_val, u23_inv_val,
    hL1, hR1, Nat.cast_ofNat, Nat.cast_one] at ha0 ha1 ha3
  have h11 : (11 : ZMod (schnorrGroups.order d23)) = 0 := by
    change ((schnorrGroups.order d23 : ℕ) : ZMod (schnorrGroups.order d23)) = 0
    exact ZMod.natCast_self _
  have h7 : (7 : ZMod (schnorrGroups.order d23)) = 0 := by
    have h7eq : (7 : ZMod (schnorrGroups.order d23)) =
        -(12 * (1 * 1 + 1 * 1) - 8 * (2 * 1 + 6 * 1) + 0) - 3 * 11 := by ring
    rw [h7eq, ha0, ha1]
    nth_rw 1 [ha3]
    calc -(12 * (1 * w.a (leftIdx 0) + 1 * w.a (rightIdx 0)) -
            8 * (2 * w.a (leftIdx 0) + 6 * w.a (rightIdx 0)) +
            (4 * w.a (leftIdx 0) + 3 * w.a (rightIdx 0))) - 3 * 11
        = 11 * (3 * w.a (rightIdx 0) - 3) := by ring
      _ = 0 := by rw [h11, zero_mul]
  have hval : (7 : ZMod 11).val = (0 : ZMod 11).val := congrArg ZMod.val h7
  exact absurd hval (by decide)

/-- `ipaExtractStepWord` `.witness` branch on `ZMod 11` with challenges `1, 2, 3, 4` (squares
`1, 4, 9, 5` pairwise distinct mod `11`) recovers `testWitnessWord` from folded witnesses. -/
example :
    let w0 := ipaFoldWitnessWord 11 testWitnessWord 1
    let w1 := ipaFoldWitnessWord 11 testWitnessWord 2
    let w2 := ipaFoldWitnessWord 11 testWitnessWord 3
    let w3 := ipaFoldWitnessWord 11 testWitnessWord 4
    (schnorrGroups.ipaExtractStepWord d23 1 2 3 4 w0 w1 w2 w3).witness? =
      some testWitnessWord := by
  let w' : Fin 4 → IPAWitness (ZMod (schnorrGroups.order d23)) 1 :=
    fun j => ipaFoldWitness testWitnessTyped (d23Challenges j)
  have h0 : ipaFoldWitnessWord 11 testWitnessWord 1 = (w' 0).toWord :=
    d23Fold_toWord 0 (by simp only [d23Challenges, u23, Matrix.cons_val_zero, mod_d23_eq])
  have h1 : ipaFoldWitnessWord 11 testWitnessWord 2 = (w' 1).toWord :=
    d23Fold_toWord 1
      (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        mod_d23_eq])
  have h2 : ipaFoldWitnessWord 11 testWitnessWord 3 = (w' 2).toWord :=
    d23Fold_toWord 2 (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val, mod_d23_eq])
  have h3 : ipaFoldWitnessWord 11 testWitnessWord 4 = (w' 3).toWord :=
    d23Fold_toWord 3 (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val, mod_d23_eq])
  dsimp only
  rw [h0, h1, h2, h3]
  change (schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val
      (d23Challenges 1).val.val (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord).witness? = some testWitnessWord
  rw [schnorrGroups.ipaExtractStepWord_of_foldWitness d23 d23Challenges d23Challenges_pairwise
      testWitnessTyped w' (fun _ => rfl), testWitnessTyped_toWord]
  rfl

/-- `ipaExtractStepWord` `.relation` branch: replacing the 4th folded opening on `x 3 = 4` by an
inequal valid opening `⟨![0], ![5]⟩` emits a nontrivial `DLRelation` instead of a witness. -/
example :
    let w0 := ipaFoldWitnessWord 11 testWitnessWord 1
    let w1 := ipaFoldWitnessWord 11 testWitnessWord 2
    let w2 := ipaFoldWitnessWord 11 testWitnessWord 3
    let res := schnorrGroups.ipaExtractStepWord d23 1 2 3 4 w0 w1 w2 ⟨[0], [5]⟩
    res.witness? = none ∧ res.relation?.isSome = true := by
  let alt3 : IPAWitness (ZMod (schnorrGroups.order d23)) 1 := ⟨![0], ![5]⟩
  let w' : Fin 4 → IPAWitness (ZMod (schnorrGroups.order d23)) 1 :=
    ![ipaFoldWitness testWitnessTyped (d23Challenges 0),
      ipaFoldWitness testWitnessTyped (d23Challenges 1),
      ipaFoldWitness testWitnessTyped (d23Challenges 2), alt3]
  have hw (j : Fin 4) :
      ipaCommit (ipaFoldGenerators d23GensTyped (d23Challenges j)) (w' j) =
        ipaFoldTarget (ipaCommit d23GensTyped testWitnessTyped)
          (ipaCrossTerms d23GensTyped testWitnessTyped) (d23Challenges j) := by
    fin_cases j
    · exact ipaCommit_fold d23GensTyped testWitnessTyped (d23Challenges 0)
    · exact ipaCommit_fold d23GensTyped testWitnessTyped (d23Challenges 1)
    · exact ipaCommit_fold d23GensTyped testWitnessTyped (d23Challenges 2)
    · simp only [w', Matrix.cons_val, Fin.isValue, alt3, ipaCommit, ipaFoldGenerators,
        ipaFoldTarget, ipaCrossTerms, d23GensTyped, testWitnessTyped, ipaGensOfExps, leftHalf,
        rightHalf, leftIdx, rightIdx, dotProduct, sum_pow_zero, sum_pow_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, d23Challenges]
      simp only [← add_smul, smul_gen_inj]
      apply ZMod.val_injective
      decide
  have h0 : ipaFoldWitnessWord 11 testWitnessWord 1 = (w' 0).toWord :=
    d23Fold_toWord 0 (by simp only [d23Challenges, u23, Matrix.cons_val_zero, mod_d23_eq])
  have h1 : ipaFoldWitnessWord 11 testWitnessWord 2 = (w' 1).toWord :=
    d23Fold_toWord 1
      (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        mod_d23_eq])
  have h2 : ipaFoldWitnessWord 11 testWitnessWord 3 = (w' 2).toWord :=
    d23Fold_toWord 2 (by simp only [d23Challenges, u23, Fin.isValue, Matrix.cons_val, mod_d23_eq])
  have halt : (⟨[0], [5]⟩ : IPAWitnessWord) = (w' 3).toWord := by
    have h0v : (0 : ZMod (schnorrGroups.order d23)).val = 0 := ZMod.val_zero
    have h5v : (5 : ZMod (schnorrGroups.order d23)).val = 5 := by
      rw [← Nat.cast_ofNat (n := 5) (R := ZMod (schnorrGroups.order d23)), mod_d23_eq]
    simp only [w', alt3, IPAWitness.toWord, Fin.isValue, Matrix.cons_val, List.ofFn_succ,
      List.ofFn_zero, Matrix.cons_val_zero, h0v, h5v]
  dsimp only
  rw [h0, h1, h2, halt]
  change (schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val
      (d23Challenges 1).val.val (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord).witness? = none ∧
    (schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val (d23Challenges 1).val.val
      (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord).relation?.isSome = true
  cases hres : schnorrGroups.ipaExtractStepWord d23 (d23Challenges 0).val.val
      (d23Challenges 1).val.val (d23Challenges 2).val.val (d23Challenges 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord with
  | relation rel => simp [IPAExtractResultWord.witness?, IPAExtractResultWord.relation?]
  | witness wWord =>
    exfalso
    obtain ⟨w, _, _, hfold⟩ := schnorrGroups.ipaExtractStepWord_witness_spec d23 d23GensTyped
      (ipaCommit d23GensTyped testWitnessTyped) (ipaCrossTerms d23GensTyped testWitnessTyped)
      d23Challenges d23Challenges_pairwise w' hw hres
    exact d23_alt3_no_common_witness (hfold 0) (hfold 1) (hfold 3)

/-! ### Uniform strict PPT certificates and asymptotic `DiscreteLog` soundness -/

private def constStepAdv (F : PrimeOrderGroupFamily) : F.IPAStepAdversary :=
  fun _ _ => pure ⟨[], ⟨[], []⟩, [], []⟩

private theorem isPPT_constStepAdv (F : PrimeOrderGroupFamily) : (constStepAdv F).IsPPT :=
  ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const _)

private noncomputable def honestP (F : PrimeOrderGroupFamily) : F.IPARound1Prover :=
  F.honestRound1Prover (fun _ _ => testWitnessWord)

private theorem isPPT_honestP (F : PrimeOrderGroupFamily) : (honestP F).IsPPT :=
  F.isPPT_honestRound1Prover (ComputableInPolyTime.const _)

/-- PPT certificate propagation and asymptotic soundness over `schnorrGroups` for `constStepAdv`
and `honestP schnorrGroups`, including `encSilentOption`-typed `ipaTreeExtract` PPT check. -/
example (setup : ℕ → PMF schnorrGroups.Desc) (hDL : schnorrGroups.DiscreteLog setup) :
    IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc encBits)) encBits
        (fun input =>
          schnorrGroups.ipaStepToDLAdversary (fun _ => 1) (constStepAdv schnorrGroups)
            input.1 input.2) ∧
      IsPPTOn (encProd encUnary (encProd schnorrGroups.encDesc encIPAGensWord))
        (encSilentOption (encProd encBits encIPAWitnessWord))
        (fun input => schnorrGroups.ipaTreeExtract (honestP schnorrGroups) input.1 input.2) ∧
      (schnorrGroups.proverToStepAdversary (honestP schnorrGroups)).IsPPT ∧
      Negligible (fun n =>
        Game.succProbability
          (schnorrGroups.ipaStepSoundGame setup (fun _ => 1) (constStepAdv schnorrGroups) n)) ∧
      Negligible (fun n => Game.succProbability
        (schnorrGroups.ipaTreeExtractFailGame setup (honestP schnorrGroups) n)) ∧
      ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
        (Game.succProbability
          (schnorrGroups.ipaRound1AcceptGame setup (honestP schnorrGroups) n) : ℝ) ^ 4 ≤
          Game.succProbability
            (schnorrGroups.ipaTreeExtractSuccGame setup (honestP schnorrGroups) n) + ν n :=
  ⟨schnorrGroups.isPPTOn_ipaStepToDLAdversary (.const 2) (isPPT_constStepAdv schnorrGroups),
    schnorrGroups.isPPTOn_ipaTreeExtract (isPPT_honestP schnorrGroups),
    schnorrGroups.isPPTOn_proverToStepAdversary (isPPT_honestP schnorrGroups),
    hDL.negligible_ipaStepSoundGame (.const 2) (isPPT_constStepAdv schnorrGroups),
    hDL.negligible_ipaTreeExtractFailGame (isPPT_honestP schnorrGroups),
    hDL.succProbability_ipaRound1AcceptGame_pow_four_le (isPPT_honestP schnorrGroups)⟩

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : primeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem bertrandPrime_bound (n : ℕ) :
    ∀ d ∈ (PMF.pure (bertrandPrime n)).support, 2 ^ n + 1 ≤ primeFields.order d := by
  intro d hd
  rw [PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_bertrandPrime n).choose_spec.2.1

/-! ### Unconditional completeness and positive-probability extraction witness -/

private theorem testWitnessWord_valid (q : ℕ) [Fact q.Prime] :
    ∃ w : IPAWitness (ZMod q) 2, testWitnessWord = w.toWord := by
  refine ⟨⟨![1, 1], ![1, 1]⟩, ?_⟩
  have h1 : (1 : ZMod q).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt]
  apply IPAWitnessWord.ext <;>
    refine List.ext_getElem (by simp [testWitnessWord, IPAWitness.toWord]) fun i hi _ => ?_
  · have hi2 : i < 2 := by simpa [testWitnessWord] using hi
    interval_cases i <;> simp [testWitnessWord, IPAWitness.toWord, h1]
  · have hi2 : i < 2 := by simpa [testWitnessWord] using hi
    interval_cases i <;> simp [testWitnessWord, IPAWitness.toWord, h1]

/-- Unconditional fixed-group completeness on `d23`: `honestP schnorrGroups` accepts with
probability `1` and never causes extraction failure (`0`). -/
example (n : ℕ) :
    Game.succProbability
        (schnorrGroups.ipaRound1AcceptGame (fun _ => PMF.pure d23) (honestP schnorrGroups) n) =
        1 ∧
      Game.succProbability
        (schnorrGroups.ipaTreeExtractFailGame (fun _ => PMF.pure d23) (honestP schnorrGroups) n) =
        0 := by
  have hw : ∀ d ∈ (PMF.pure d23).support,
      ∀ gw ∈ (ProbComp.eval (schnorrGroups.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (schnorrGroups.order d)) 2, testWitnessWord = w.toWord := by
    intro d hd _ _
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact @testWitnessWord_valid (schnorrGroups.order d23) ⟨schnorrGroups.prime_order d23⟩
  have hcomp := schnorrGroups.honestRound1Prover_completeness (fun _ => PMF.pure d23)
    (fun _ _ => testWitnessWord) n 11 hw (by norm_num) fun d hd => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide
  exact ⟨hcomp.1, hcomp.2.1⟩

/-- Unconditional positive extraction probability witness: on `bertrandPrime 6` (`q ≥ 65`),
`honestP primeFields` causes `ipaTreeExtractSuccGame` to succeed with probability `≥ 2 / 3`. -/
example :
    (2 / 3 : ℝ) ≤ Game.succProbability
      (primeFields.ipaTreeExtractSuccGame (fun n => PMF.pure (bertrandPrime n))
        (honestP primeFields) 6) := by
  have hw : ∀ d ∈ (PMF.pure (bertrandPrime 6)).support,
      ∀ gw ∈ (ProbComp.eval (primeFields.ipaSampleGensWord 6 d 2)).support,
      ∃ w : IPAWitness (ZMod (primeFields.order d)) 2, testWitnessWord = w.toWord := by
    intro d hd _ _
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact @testWitnessWord_valid (primeFields.order (bertrandPrime 6))
      ⟨primeFields.prime_order (bertrandPrime 6)⟩
  have hcomp := primeFields.honestRound1Prover_completeness
    (fun n => PMF.pure (bertrandPrime n)) (fun _ _ => testWitnessWord) 6 65 hw (by norm_num)
    (bertrandPrime_bound 6)
  have hnum : (2 / 3 : ℝ) ≤ 1 - (12 / ((65 : ℝ) - 1) + 4 / 2 ^ 6) := by norm_num
  exact hnum.trans hcomp.2.2

end CslibFrontierTests.Crypto.BulletproofIPASecurity

end BulletproofIPASecuritySection

/-! ## BulletproofIPA Concrete Bounds and Tree Extraction -/

section BulletproofIPAConcreteSection

namespace CslibFrontierTests.Crypto.BulletproofIPAConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open Cslib.Crypto.Protocols.BulletproofIPA
open NNReal

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete non-vacuity of challenge-square collisions over `ZMod 3`: `(ZMod 3)ˣ` has only `±1`,
so any pair of unit challenges collides on squares with probability `1`. -/
private theorem ipa_challengeCollision_zmod3_bound (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame (fun _ => ZMod 3) (fun _ => 2) n) = 1 := by
  classical
  have hsq : ∀ x : Fin 2 → (ZMod 3)ˣ, (x 0).val ^ 2 = (x 1).val ^ 2 := by decide
  have hall : ipaChallengeCollisionGame (fun _ => ZMod 3) (fun _ => 2) n = PMF.pure true := by
    simp only [ipaChallengeCollisionGame, Bind.bind, Pure.pure]
    conv_lhs =>
      arg 2; ext x
      rw [decide_eq_true (⟨0, 1, by decide, hsq x⟩ :
        ∃ i j : Fin 2, i ≠ j ∧ (x i).val ^ 2 = (x j).val ^ 2)]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hall, Game.succProbability]
  simp

/-- Concrete `ZMod 7` square-collision check at `m = 2`: `ipaChallengeCollisionGame` wins with
probability at most `2.choose 2 * 2 / (7 - 1) = 1 / 3`. -/
private theorem ipa_challengeCollision_zmod7_bound (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame (fun _ => ZMod 7) (fun _ => 2) n) ≤
      (1 : ℝ≥0) / 3 := by
  have hbound := succProbability_ipaChallengeCollisionGame_le (fun _ => ZMod 7) (fun _ => 2) n
  refine hbound.trans_eq ?_
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  rw [hcard]
  norm_num

/-- Concrete `128`-bit (`|F n| ≥ 2^128 + 1`) challenge-collision bound for `m = 4`:
`4.choose 2 * 2 / 2^128 = 12 / 2^128`. -/
private theorem ipa_challengeCollision_128bit_bound (F : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hCard : ∀ n, 2 ^ 128 + 1 ≤ Fintype.card (F n)) (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame F (fun _ => 4) n) ≤
      (12 : ℝ≥0) / (2 ^ 128 : ℕ) := by
  have hbound := succProbability_ipaChallengeCollisionGame_le F (fun _ => 4) n
  refine hbound.trans ?_
  have hnum : ((Nat.choose 4 2 * 2 : ℕ) : ℝ≥0) = 12 := by
    exact_mod_cast (by decide : Nat.choose 4 2 * 2 = 12)
  have hden : ((2 ^ 128 : ℕ) : ℝ≥0) ≤ ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hCard n))
  rw [hnum]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Standard-basis IPA generators in `(Fin m → F) × (Fin m → F) × F`, satisfying
`IsEmpty (DLRelation ...)` and non-surjectivity (`¬ HasIpaWitness ... (0, 0, 1)`). -/
private def stdIpaGens (F : Type) [CommSemiring F] (m : ℕ) :
    IPAGens F ((Fin m → F) × (Fin m → F) × F) m where
  g i := (Pi.single i 1, 0, 0)
  h i := (0, Pi.single i 1, 0)
  u := (0, 0, 1)

private theorem isEmpty_dlRelation_stdIpaGens (F : Type) [Field F] (m : ℕ) :
    IsEmpty (DLRelation (stdIpaGens F m)) := by
  refine ⟨fun rel => ?_⟩
  have hsum := rel.sum_eq_zero
  have ha0 : ∀ i, rel.coeffs.a i = 0 := fun i => by
    have hi := congrFun (congrArg Prod.fst hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using hi
  have hb0 : ∀ i, rel.coeffs.b i = 0 := fun i => by
    have hi := congrFun (congrArg (fun p => p.2.1) hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply, Finset.sum_ite_eq'] using hi
  have hz0 : rel.coeffs.z = 0 := by
    have hz := congrArg (fun p => p.2.2) hsum
    simpa [ipaBasisCommit, stdIpaGens, Prod.snd_sum] using hz
  rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hz'
  · exact hi (ha0 i)
  · exact hi (hb0 i)
  · exact hz' hz0

/-- Non-surjectivity witness for `stdIpaGens`: target `(0, 0, 1)` has no IPA witness whenever
`m` is positive or zero, confirming `ipaNoWitnessSoundnessGame` is satisfiable on `stdIpaGens`. -/
private theorem not_hasIpaWitness_stdIpaGens (F : Type) [Field F] (m : ℕ) :
    ¬ HasIpaWitness (stdIpaGens F m) ((0, 0, 1) : (Fin m → F) × (Fin m → F) × F) := by
  rintro ⟨w, hw⟩
  have ha0 : ∀ i, w.a i = 0 := fun i => by
    have hi := congrFun (congrArg Prod.fst hw) i
    simpa [ipaCommit, stdIpaGens, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using hi
  have hdot : dotProduct w.a w.b = 0 := by
    simp [dotProduct, ha0]
  have hz : dotProduct w.a w.b = (1 : F) := by
    have hp := congrArg (fun p => p.2.2) hw
    simpa [ipaCommit, stdIpaGens, Prod.snd_sum] using hp
  exact one_ne_zero (hz.symm.trans hdot)

/-- Concrete `4`-round information-theoretic IPA soundness in `stdIpaGens F (2 ^ 4)`, paired with
zero `DLRelation` probability on `ipaDLRelationGame`. -/
private theorem ipa_stdBasis_concrete (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)]
    (prover : IpaProver F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4))
    (adv : IpaDLAdversary F (fun _ => 4)) (n : ℕ) :
    Game.succProbability (ipaNoWitnessSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)) prover n) ≤
      (24 : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) ∧
    Game.succProbability (ipaDLRelationGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)) adv n) = 0 := by
  refine ⟨?_, ?_⟩
  · simpa using succProbability_ipaNoWitnessSoundnessGame_le_of_noRelation F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4))
      (fun n => isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)) prover n
  · rw [ipaDLRelationGame_eq_pure_false_of_isEmpty _ _ _ _ _
      (isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)), Game.succProbability]
    simp

/-- Asymptotic IPA soundness in `4`-round relation-free growing fields (`hGrow`). -/
private theorem ipa_asymptotic_recovery (F G : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (gens : ∀ n, IPAGens (F n) (G n) (2 ^ 4))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n)))
    (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F G (fun _ => 4) gens)
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine ipaInteractive_indistinguishable_of_noRelation F G (fun _ => 4) gens hNo ?_
  have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
  have h24 : Negligible (fun n => (24 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      hgeom.polynomiallyBounded_mul (PolynomiallyBounded.const 24)
  refine negligible_of_le h24 fun n => ?_
  have hden : ((2 ^ n : ℕ) : ℝ≥0) ≤ ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hGrow n))
  have hle : ((6 * 4 : ℕ) : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) ≤
      (24 : ℝ≥0) / ((2 ^ n : ℕ) : ℝ≥0) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  refine hle.trans_eq ?_
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← one_div, ← one_div_pow]

/-- Asymptotic IPA soundness in relation-free standard-basis modules `stdIpaGens (F n) (2 ^ 4)`. -/
private theorem ipa_stdBasis_asymptotic (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaNoWitnessSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  ipa_asymptotic_recovery F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
    (fun n => stdIpaGens (F n) (2 ^ 4))
    (fun n => isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)) hGrow

private def gens11_0 : IPAGens (ZMod 11) (ZMod 11) 1 where
  g _ := 1
  h _ := 2
  u := 3

private def gens11_1 : IPAGens (ZMod 11) (ZMod 11) 2 where
  g := ![1, 2]
  h := ![3, 4]
  u := 1

private def w11_0 : IPAWitness (ZMod 11) 1 where
  a _ := 2
  b _ := 5

private def w11_1 : IPAWitness (ZMod 11) 2 where
  a := ![1, 3]
  b := ![2, 4]

private noncomputable def honestProver11_0 :
    IpaProver (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0) where
  State := fun _ => Unit
  init := fun _ => PMF.pure ((), ipaCommit gens11_0 w11_0)
  roundStep := fun _ _ _ => PMF.pure (⟨0, 0⟩, fun _ => ())
  final := fun _ _ => PMF.pure (w11_0.a 0, w11_0.b 0)

private noncomputable def honestProver11_1 :
    IpaProver (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 1) where
  State := fun _ => Option (ZMod 11)ˣ
  init := fun _ => PMF.pure (none, ipaCommit gens11_1 w11_1)
  roundStep := fun _ _ _ => PMF.pure (ipaCrossTerms (k := 0) gens11_1 w11_1, fun x => some x)
  final := fun _ s =>
    let x := s.getD 1
    let wf := ipaFoldWitness (k := 0) w11_1 x
    PMF.pure (wf.a 0, wf.b 0)

/-- Prime-order `ZMod 11` knowledge-extraction test at `k = 0`: `ipaWitnessExtractGame` equals
`ipaAcceptGame` (`1`), while `ipaDLRelationGame` equals `0` despite nonempty `DLRelation`. -/
private theorem ipa_primeOrder_zmod11_zero_rounds :
    Game.succProbability (ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0)
        (fun _ => gens11_0) honestProver11_0 0) = 1 ∧
      Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
        (fun _ => 0) (fun _ => gens11_0) honestProver11_0 0) = 1 ∧
      Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0)
        (fun _ => gens11_0) (ipaTreeExtractor (fun _ => gens11_0) honestProver11_0) 0) = 0 := by
  have hacc : ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 0)
      (fun _ => gens11_0) honestProver11_0 0 = PMF.pure true := by
    have heq : (⟨fun _ : Fin 1 => w11_0.a 0, fun _ : Fin 1 => w11_0.b 0⟩ : IPAWitness (ZMod 11) 1) =
        w11_0 := by
      ext i <;> fin_cases i <;> rfl
    simp [ipaAcceptGame, honestProver11_0, runIpaRounds, heq]
  have hwit := ipaWitnessExtractGame_zero_rounds (fun _ => ZMod 11) (fun _ => ZMod 11)
    (fun _ => 0) (fun _ => gens11_0) honestProver11_0 (n := 0) rfl
  have hdl := ipaDLRelationGame_treeExtractor_zero_rounds (fun _ => ZMod 11) (fun _ => ZMod 11)
    (fun _ => 0) (fun _ => gens11_0) honestProver11_0 (n := 0) rfl
  rw [hwit, hdl, hacc]
  simp [Game.succProbability]

/-- Prime-order `ZMod 11` knowledge-extraction test at `k = 1`: `honestProver11_1` accepts with
probability `1` while `DLRelation` is nonempty, forcing the tree extractor's witness-or-relation
sum into `[16 / 625, 1]` via `succProbability_ipaAcceptGame_le_treeErrorBound`. -/
private theorem ipa_primeOrder_zmod11_one_round_accept_and_extract :
    Game.succProbability (ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 1)
        (fun _ => gens11_1) honestProver11_1 0) = 1 ∧
      (16 : ℝ≥0) / 625 ≤
        Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
            (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) +
          Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11)
            (fun _ => 1) (fun _ => gens11_1) (ipaTreeExtractor (fun _ => gens11_1) honestProver11_1)
            0) ∧
      Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) +
        Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11)
          (fun _ => 1) (fun _ => gens11_1) (ipaTreeExtractor (fun _ => gens11_1) honestProver11_1)
          0) ≤ 1 := by
  have hacc : ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11) (fun _ => 1)
      (fun _ => gens11_1) honestProver11_1 0 = PMF.pure true := by
    dsimp only [ipaAcceptGame, honestProver11_1, runIpaRounds, Bind.bind, Pure.pure]
    rw [PMF.pure_bind]
    dsimp only
    rw [PMF.pure_bind]
    refine (congrArg (PMF.uniformOfFintype (ZMod 11)ˣ).bind (funext fun x => ?_)).trans
      (PMF.bind_const _ (PMF.pure true))
    dsimp only [Option.getD_some]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_)
    convert ipaCommit_fold (k := 0) gens11_1 w11_1 x using 2
    ext i <;> fin_cases i <;> rfl
  have hprob : Game.succProbability (ipaAcceptGame (fun _ => ZMod 11) (fun _ => ZMod 11)
      (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) = 1 := by
    rw [hacc, Game.succProbability]; simp
  have htree := succProbability_ipaAcceptGame_le_treeErrorBound (fun _ => ZMod 11)
    (fun _ => ZMod 11) (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0
  have hcard : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  rw [hprob, hcard] at htree
  simp only [ipaTreeErrorBound, Function.iterate_one, ipaStepError] at htree
  set s : ℝ≥0 :=
    Game.succProbability (ipaWitnessExtractGame (fun _ => ZMod 11) (fun _ => ZMod 11)
        (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0) +
      Game.succProbability (ipaDLRelationGame (fun _ => ZMod 11) (fun _ => ZMod 11)
        (fun _ => 1) (fun _ => gens11_1) (ipaTreeExtractor (fun _ => gens11_1) honestProver11_1)
        0)
  have hs_lower : (16 : ℝ≥0) / 625 ≤ s := by
    rw [show ((11 - 1 : ℕ) : ℝ≥0) = 10 by norm_num,
      show (6 : ℝ≥0) / 10 = (3 : ℝ≥0) / 5 by norm_num] at htree
    have h1 : (2 : ℝ≥0) / 5 ≤ NNReal.sqrt (NNReal.sqrt s) := by
      rw [show (1 : ℝ≥0) = (3 : ℝ≥0) / 5 + (2 : ℝ≥0) / 5 by norm_num] at htree
      exact le_of_add_le_add_left htree
    have h2 : (4 : ℝ≥0) / 25 ≤ NNReal.sqrt s := by
      have hm := mul_self_le_mul_self (by positivity) h1
      rw [NNReal.mul_self_sqrt] at hm
      exact (by norm_num : ((4 : ℝ≥0) / 25) = ((2 : ℝ≥0) / 5) * ((2 : ℝ≥0) / 5)) ▸ hm
    have hm2 := mul_self_le_mul_self (by positivity) h2
    rw [NNReal.mul_self_sqrt] at hm2
    exact (by norm_num : ((16 : ℝ≥0) / 625) = ((4 : ℝ≥0) / 25) * ((4 : ℝ≥0) / 25)) ▸ hm2
  exact ⟨hprob, hs_lower,
    succProbability_ipaWitnessExtractGame_add_dl_le_one (fun _ => ZMod 11) (fun _ => ZMod 11)
      (fun _ => 1) (fun _ => gens11_1) honestProver11_1 0⟩

/-- Cheating constant-leaf IPA prover on prime-order `ZMod 11` (`gens.g = ![0, 0], gens.u = 1`):
`ipaExtractStep` MUST extract a `DLRelation` (never a `.witness`) on `x = ![1, 2, 3, 4]`. -/
private theorem ipa_primeOrder_zmod11_extracts_dlRelation :
    let gens : IPAGens (ZMod 11) (ZMod 11) (2 ^ 1) := ⟨![0, 0], ![0, 0], 1⟩
    let u1 : (ZMod 11)ˣ := 1
    let u2 : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩
    let u3 : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩
    let u4 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
    let x : Fin 4 → (ZMod 11)ˣ := ![u1, u2, u3, u4]
    let w' : Fin 4 → IPAWitness (ZMod 11) (2 ^ 0) := fun _ => ⟨![1], ![0]⟩
    ∃ rel : DLRelation gens,
      ipaExtractStep (k := 0) gens (0 : ZMod 11) ⟨0, 0⟩ x
          (fun i j => by revert i j; decide) w' (fun j => by
            have h00 : ∀ k : Fin 2, (![0, 0] : Fin 2 → ZMod 11) k = 0 := fun k => by
              fin_cases k <;> rfl
            have hdot : dotProduct (![1] : Fin (2 ^ 0) → ZMod 11) ![0] = 0 := by decide
            simp only [gens, w', ipaCommit, ipaFoldGenerators, ipaFoldTarget, hdot, leftHalf,
              rightHalf, h00, smul_eq_mul, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]) =
        .relation rel := by
  intro gens u1 u2 u3 u4 x w'
  have hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := fun i j => by
    revert i j; decide
  have h00 : ∀ k : Fin 2, (![0, 0] : Fin 2 → ZMod 11) k = 0 := fun k => by fin_cases k <;> rfl
  have hdot : dotProduct (![1] : Fin (2 ^ 0) → ZMod 11) ![0] = 0 := by decide
  have hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget (0 : ZMod 11) ⟨0, 0⟩ (x j) := fun j => by
    simp only [gens, w', ipaCommit, ipaFoldGenerators, ipaFoldTarget, hdot, leftHalf,
      rightHalf, h00, smul_eq_mul, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  cases hres : ipaExtractStep (k := 0) gens (0 : ZMod 11) ⟨0, 0⟩ x hx w' hw with
  | relation rel => exact ⟨rel, rfl⟩
  | witness w _ =>
    exfalso
    have hfold := foldWitness_of_ipaExtractStep_eq_witness hres
    set c0 : ZMod 11 := w.a (leftIdx (0 : Fin 1))
    set c1 : ZMod 11 := w.a (rightIdx (0 : Fin 1))
    have ha : ∀ j : Fin 4, ((x j).val) * c0 + ((x j).val)⁻¹ * c1 = 1 := by
      intro j
      have hj := congrArg (fun u : IPAWitness (ZMod 11) 1 => u.a 0) (hfold j)
      dsimp only [w', ipaFoldWitness, leftHalf, rightHalf, Matrix.cons_val_zero] at hj
      simpa only [Units.val_inv_eq_inv_val] using hj.symm
    have e0 := ha 0
    have e1 := ha 1
    have e2 := ha 2
    simp only [x, u1, u2, u3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Units.val_one] at e0 e1 e2
    have hinv2 : (2 : ZMod 11)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
    have hinv3 : (3 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    have h0 : c0 + c1 = 1 := by simpa using e0
    have h1 : (2 : ZMod 11) * c0 + (6 : ZMod 11) * c1 = 1 := by simpa [hinv2] using e1
    have h2 : (3 : ZMod 11) * c0 + (4 : ZMod 11) * c1 = 1 := by simpa [hinv3] using e2
    have hc1 : (4 : ZMod 11) * c0 = 5 := by
      calc (4 : ZMod 11) * c0 = 6 * (c0 + c1) - (2 * c0 + 6 * c1) := by ring
        _ = 5 := by rw [h0, h1]; decide
    have hc2 : c0 = 3 := by
      calc c0 = 4 * (c0 + c1) - (3 * c0 + 4 * c1) := by ring
        _ = 3 := by rw [h0, h2]; decide
    rw [hc2] at hc1
    exact (by decide : (4 : ZMod 11) * 3 ≠ 5) hc1

end CslibFrontierTests.Crypto.BulletproofIPAConcrete

end BulletproofIPAConcreteSection

/-! ## ChaumPedersenProtocol -/

section ChaumPedersenProtocolSection

namespace CslibFrontierTests.Crypto.ChaumPedersenProtocol

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
  Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete evaluations -/

/-- The Schnorr group of prime order `11` inside `(ZMod 23)ˣ`, generated by `2`. -/
def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem smul_bits_d23 (a : ℕ) :
    schnorrGroups.encode d23 ((a : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
      (2 ^ a % 23).bits := by
  have hg : schnorrGroups.encode d23 (schnorrGroups.generator d23) =
      (d23 : SchnorrGroup.Desc).generatorResidue.bits :=
    SchnorrGroup.encode_generator (d23 : SchnorrGroup.Desc)
  rw [← schnorrGroups.smul_encode, hg]
  rfl

private theorem d23_chaumPedersenVerifyWord_eq (au av aw at1 at2 : ℕ)
    (c z : ZMod (schnorrGroups.order d23)) :
    schnorrGroups.chaumPedersenVerifyWord
      ((0, d23), delimit (2 ^ au % 23).bits ++ (delimit (2 ^ av % 23).bits ++ (2 ^ aw % 23).bits),
        delimit (2 ^ at1 % 23).bits ++ (2 ^ at2 % 23).bits, c.val.bits, z.val.bits) =
      decide ((schnorrGroups.chaumPedersenFamily (0, d23)).Accepts
        ((au : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
         (av : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
         (aw : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
        ((at1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
         (at2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
        c z) := by
  have hs : schnorrGroups.chaumPedersenEncoding.statement (0, d23)
      ((au : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
       (av : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
       (aw : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
      delimit (2 ^ au % 23).bits ++ (delimit (2 ^ av % 23).bits ++ (2 ^ aw % 23).bits) := by
    change delimit (schnorrGroups.encode d23 _) ++
        (delimit (schnorrGroups.encode d23 _) ++ schnorrGroups.encode d23 _) = _
    rw [smul_bits_d23 au, smul_bits_d23 av, smul_bits_d23 aw]
  have ht : schnorrGroups.chaumPedersenEncoding.commitment (0, d23)
      ((at1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
       (at2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
      delimit (2 ^ at1 % 23).bits ++ (2 ^ at2 % 23).bits := by
    change delimit (schnorrGroups.encode d23 _) ++ schnorrGroups.encode d23 _ = _
    rw [smul_bits_d23 at1, smul_bits_d23 at2]
  have hc : schnorrGroups.chaumPedersenEncoding.challenge (0, d23) c = c.val.bits := rfl
  have hz : schnorrGroups.chaumPedersenEncoding.response (0, d23) z = z.val.bits := rfl
  rw [← hs, ← ht, ← hc, ← hz, schnorrGroups.verifierRealizedBy_chaumPedersenVerifyWord]
  rfl

/-- Concrete accepting Chaum–Pedersen transcript in `d23`: encoded statement
`(4, 8, 18) = (2^2, 2^3, 2^6)`, commitment `(4, 16) = (2^2, 2^4)`, challenge `1`, response
`5 = 2 + 1 * 3` (`2^5 = 9 = 4 * 8`, `4^5 = 12 = 16 * 18` mod `23`). -/
example : schnorrGroups.chaumPedersenVerifyWord
    ((0, d23), delimit (Nat.bits 4) ++ (delimit (Nat.bits 8) ++ Nat.bits 18),
      delimit (Nat.bits 4) ++ Nat.bits 16, Nat.bits 1, Nat.bits 5) = true := by
  change schnorrGroups.chaumPedersenVerifyWord
    ((0, d23), delimit (2 ^ 2 % 23).bits ++ (delimit (2 ^ 3 % 23).bits ++ (2 ^ 6 % 23).bits),
      delimit (2 ^ 2 % 23).bits ++ (2 ^ 4 % 23).bits,
      ((1 : ZMod (schnorrGroups.order d23)).val).bits,
      ((5 : ZMod (schnorrGroups.order d23)).val).bits) = true
  rw [d23_chaumPedersenVerifyWord_eq 2 3 6 2 4 1 5, decide_eq_true_iff,
    PrimeOrderGroupFamily.chaumPedersenFamily, chaumPedersen_accepts_iff]
  simp only [Function.Embedding.refl_apply, one_smul]
  refine ⟨?_, ?_⟩ <;> module

/-- Changing the statement to the non-Diffie–Hellman triple `(4, 8, 2)` rejects the same
conversation words. -/
example : schnorrGroups.chaumPedersenVerifyWord
    ((0, d23), delimit (Nat.bits 4) ++ (delimit (Nat.bits 8) ++ Nat.bits 2),
      delimit (Nat.bits 4) ++ Nat.bits 16, Nat.bits 1, Nat.bits 5) = false := by
  change schnorrGroups.chaumPedersenVerifyWord
    ((0, d23), delimit (2 ^ 2 % 23).bits ++ (delimit (2 ^ 3 % 23).bits ++ (2 ^ 1 % 23).bits),
      delimit (2 ^ 2 % 23).bits ++ (2 ^ 4 % 23).bits,
      ((1 : ZMod (schnorrGroups.order d23)).val).bits,
      ((5 : ZMod (schnorrGroups.order d23)).val).bits) = false
  rw [d23_chaumPedersenVerifyWord_eq 2 3 1 2 4 1 5, decide_eq_false_iff_not,
    PrimeOrderGroupFamily.chaumPedersenFamily, chaumPedersen_accepts_iff]
  rintro ⟨-, h2⟩
  simp only [Function.Embedding.refl_apply, one_smul] at h2
  have hzero : (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    calc
      (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 =
          (5 : ZMod (schnorrGroups.order d23)) •
            (((2 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) -
          (((4 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 +
            ((1 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) := by
        module
      _ = 0 := sub_eq_zero.mpr h2
  refine schnorrGroups.generator_ne_zero d23 ((smul_eq_zero.mp hzero).resolve_left ?_)
  change (5 : ZMod 11) ≠ 0
  decide

/-- Changing the response to `6` rejects the valid Diffie–Hellman statement `(4, 8, 18)`. -/
example : schnorrGroups.chaumPedersenVerifyWord
    ((0, d23), delimit (Nat.bits 4) ++ (delimit (Nat.bits 8) ++ Nat.bits 18),
      delimit (Nat.bits 4) ++ Nat.bits 16, Nat.bits 1, Nat.bits 6) = false := by
  change schnorrGroups.chaumPedersenVerifyWord
    ((0, d23), delimit (2 ^ 2 % 23).bits ++ (delimit (2 ^ 3 % 23).bits ++ (2 ^ 6 % 23).bits),
      delimit (2 ^ 2 % 23).bits ++ (2 ^ 4 % 23).bits,
      ((1 : ZMod (schnorrGroups.order d23)).val).bits,
      ((6 : ZMod (schnorrGroups.order d23)).val).bits) = false
  rw [d23_chaumPedersenVerifyWord_eq 2 3 6 2 4 1 6, decide_eq_false_iff_not,
    PrimeOrderGroupFamily.chaumPedersenFamily, chaumPedersen_accepts_iff]
  rintro ⟨h1, -⟩
  simp only [Function.Embedding.refl_apply, one_smul] at h1
  have hzero : (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    calc
      (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 =
          (6 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 -
          (((2 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 +
            ((3 : ℕ) : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) := by
        module
      _ = 0 := sub_eq_zero.mpr h1
  exact schnorrGroups.generator_ne_zero d23 ((smul_eq_zero.mp hzero).resolve_left one_ne_zero)

/-- Concrete `chaumPedersenExtract` in `d23`: `(1 - 2)⁻¹ * (5 - 8) = (-1)⁻¹ * (-3) = 3` in
`ZMod 11`. -/
example :
    let g := schnorrGroups.generator d23
    schnorrGroups.chaumPedersenExtract (0, d23) (g, g, g) (g, g) 1 5 2 8 = 3 := by
  decide

/-- A concrete non-Diffie–Hellman triple in `d23` has no witness, yet `chaumPedersenSimulator`
accepts on it with probability `1`. -/
example (c : ZMod (schnorrGroups.order d23)) :
    let g := schnorrGroups.generator d23
    let y := ((2 : ZMod (schnorrGroups.order d23)) • g,
      (3 : ZMod (schnorrGroups.order d23)) • g, (1 : ZMod (schnorrGroups.order d23)) • g)
    (¬ ∃ β : ZMod (schnorrGroups.order d23), β • g = y.2.1 ∧ β • y.1 = y.2.2) ∧
      (ProbComp.eval (schnorrGroups.chaumPedersenSimulator (0, d23) y c)).toOuterMeasure
        {tz | (schnorrGroups.chaumPedersenFamily (0, d23)).Accepts y tz.1 c tz.2} = 1 := by
  refine ⟨?_, schnorrGroups.accepts_chaumPedersenSimulator (0, d23) _ c⟩
  rintro ⟨β, h1, h2⟩
  have hβ3 : β - 3 = 0 := (smul_eq_zero.mp (by
    rw [sub_smul, sub_eq_zero]
    exact h1)).resolve_right (schnorrGroups.generator_ne_zero d23)
  have h5g : (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    calc
      (5 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 =
          β • ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) -
          (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 -
          (2 : ZMod (schnorrGroups.order d23)) •
            ((β - 3) • schnorrGroups.generator d23) := by
        module
      _ = 0 := by rw [h2, sub_self, zero_sub, hβ3, zero_smul, smul_zero, neg_zero]
  refine schnorrGroups.generator_ne_zero d23 ((smul_eq_zero.mp h5g).resolve_left ?_)
  change (5 : ZMod 11) ≠ 0
  decide

/-- External-module transparency witness for exposed `chaumPedersenCommitWord`,
`chaumPedersenSimulator`, and `chaumPedersenSimulateWord`. -/
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) (c : ZMod (F.order d)) (y cb : List Bool) :
    F.chaumPedersenCommitWord ((n, d), y) = (do
        let s ← F.sampleExp n d
        return (encProd encBits encBits
            (F.smul (d, s, F.encode d (F.generator d)),
              F.smul (d, s, undelimit y)),
          (s % F.order d).bits)) ∧
      F.chaumPedersenSimulator (n, d) (u, v, w) c =
        ((fun z => ((z • F.generator d - c • v, z • u - c • w), z)) <$>
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)) ∧
      F.chaumPedersenSimulateWord ((n, d), y, cb) = (do
        let s ← F.sampleExp n d
        return (encProd encBits encBits
            (F.add (d, F.smul (d, s, F.encode d (F.generator d)),
              F.smul (d, F.order d - ofBits cb % F.order d, undelimit (dropDelimited y))),
            F.add (d, F.smul (d, s, undelimit y),
              F.smul (d, F.order d - ofBits cb % F.order d, dropDelimited (dropDelimited y)))),
          (s % F.order d).bits)) :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.ChaumPedersenProtocol

end ChaumPedersenProtocolSection
