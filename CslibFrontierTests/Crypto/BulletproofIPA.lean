/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.BulletproofIPA
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete and Boundary Tests for Bulletproofs IPA

Concrete `ZMod 11` checks exercising `CslibFrontier.Crypto.Protocols.BulletproofIPA`:
1. Single-round folding identity (`k = 1`, length `4 → 2`) and full 2-round `ipaProve` /
   `ipaVerify` verification.
2. Concrete `3 × 3` Vandermonde inversion at challenges `x = ![1, 2, 3] : (ZMod 11)ˣ`.
3. Four-challenge `ipaExtractStep` recovering the exact opening witness at `x = ![1, 2, 3, 4]` and
   recovering an explicit nontrivial `DLRelation` when generators have a linear dependency.
4. Negative boundary witnesses: tampering with `L` or `finalA` breaks `ipaVerify`, and three
   challenges `![1, 2, 3]` admit a vanishing-discrepancy tuple with `P.z ≠ ipaInner P.a P.b`.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.BulletproofIPA

open Cslib.Crypto.Protocols.BulletproofIPA

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def u11 (n invN : ℕ) (h : (n : ZMod 11) * (invN : ZMod 11) = 1 := by decide) : (ZMod 11)ˣ :=
  ⟨n, invN, h, by rw [mul_comm, h]⟩

def gens4 : IPAGens (ZMod 11) (ZMod 11) 4 where
  g := ![2, 3, 5, 7]
  h := ![1, 4, 6, 8]
  u := 9

def w4 : IPAWitness (ZMod 11) 4 where
  a := ![2, 5, 1, 4]
  b := ![3, 1, 6, 2]

def xs2 : Fin 2 → (ZMod 11)ˣ := ![u11 2 6, u11 3 4]

theorem ipaCommit_fold_zmod11 :
    ipaCommit (ipaFoldGenerators (k := 1) gens4 (u11 2 6)) (ipaFoldWitness (k := 1) w4 (u11 2 6)) =
      ipaFoldTarget (ipaCommit gens4 w4) (ipaCrossTerms (k := 1) gens4 w4) (u11 2 6) :=
  ipaCommit_fold (k := 1) gens4 w4 (u11 2 6)

theorem ipaProve_zmod11_verifies :
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 (ipaProve gens4 w4 xs2) = true :=
  ipaVerify_ipaProve_eq_true (k := 2) gens4 w4 xs2

theorem ipaProve_zmod11_decide :
    ipaVerify gens4 (ipaCommit gens4 w4) xs2 (ipaProve gens4 w4 xs2) = true := by
  decide

theorem ipaVandermonde3_zmod11_inv :
    ∀ k m : Fin 3,
      (∑ j : Fin 3,
        ipaVandermonde3Inv (![1, 4, 9] : Fin 3 → ZMod 11) k j *
          ipaVandermonde3 (![1, 4, 9] : Fin 3 → ZMod 11) j m) =
        if k = m then 1 else 0 :=
  ipaVandermonde3Inv_mul (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide)

theorem ipaVandermonde3Inv_zmod11_entry :
    ipaVandermonde3Inv (![1, 4, 9] : Fin 3 → ZMod 11) 0 0 = 7 := by
  have hden : lagrangeDenom (![1, 4, 9] : Fin 3 → ZMod 11) 0 = 2 := by decide
  have hinv2 : (2 : ZMod 11)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [ipaVandermonde3Inv, ipaLagrangeR, hden, div_eq_mul_inv, hinv2,
    Matrix.cons_val_one, Matrix.cons_val_two]
  decide

def xsExtract4 : Fin 4 → (ZMod 11)ˣ := ![u11 1 1, u11 2 6, u11 3 4, u11 4 3]

theorem xsExtract4_sq_pairwise :
    Pairwise (fun i j : Fin 4 => (xsExtract4 i).val ^ 2 ≠ (xsExtract4 j).val ^ 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem inv_2_zmod11 : (2 : ZMod 11)⁻¹ = 6 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem inv_7_zmod11 : (7 : ZMod 11)⁻¹ = 8 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem denom_x3_0 :
    ((xsExtract4 (Fin.castSucc 0)).val ^ 2 - (xsExtract4 (Fin.castSucc 1)).val ^ 2) *
      ((xsExtract4 (Fin.castSucc 0)).val ^ 2 - (xsExtract4 (Fin.castSucc 2)).val ^ 2) =
      (2 : ZMod 11) := by
  decide

private theorem denom_x3_1 :
    ((xsExtract4 (Fin.castSucc 1)).val ^ 2 - (xsExtract4 (Fin.castSucc 0)).val ^ 2) *
      ((xsExtract4 (Fin.castSucc 1)).val ^ 2 - (xsExtract4 (Fin.castSucc 2)).val ^ 2) =
      (7 : ZMod 11) := by
  decide

private theorem denom_x3_2 :
    ((xsExtract4 (Fin.castSucc 2)).val ^ 2 - (xsExtract4 (Fin.castSucc 0)).val ^ 2) *
      ((xsExtract4 (Fin.castSucc 2)).val ^ 2 - (xsExtract4 (Fin.castSucc 1)).val ^ 2) =
      (7 : ZMod 11) := by
  decide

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
  let P := ipaCommit gens4 w4
  let round := ipaCrossTerms (k := 1) gens4 w4
  let w' := fun j : Fin 4 => ipaFoldWitness (k := 1) w4 (xsExtract4 j)
  let hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators (k := 1) gens4 (xsExtract4 j)) (w' j) =
      ipaFoldTarget P round (xsExtract4 j) :=
    fun j => ipaCommit_fold (k := 1) gens4 w4 (xsExtract4 j)
  let x3 : Fin 3 → (ZMod 11)ˣ := fun j => xsExtract4 j.castSucc
  have hfind : findNonzeroDiscrepancy (ipaExtract3 x3 (fun j => w' j.castSucc)) xsExtract4 w' =
      none := by
    simp only [findNonzeroDiscrepancy, stepDiscrepancy, ipaExtract3, weightedDecomp,
      ipaLagrangeL, ipaLagrangeP, ipaLagrangeR, lagrangeDenom, div_eq_mul_inv]
    rw [denom_x3_0, denom_x3_1, denom_x3_2, inv_2_zmod11, inv_7_zmod11]
    decide
  match h : ipaExtractStep (k := 1) gens4 P round xsExtract4 xsExtract4_sq_pairwise w' hw with
  | .witness w hP =>
    have hweq : w = ⟨(ipaExtract3 x3 (fun j => w' j.castSucc)).P.a,
        (ipaExtract3 x3 (fun j => w' j.castSucc)).P.b⟩ := by
      unfold ipaExtractStep at h
      dsimp only at h
      split at h
      · cases h
      · cases h
        rfl
    have hdec : (⟨(ipaExtract3 x3 (fun j => w' j.castSucc)).P.a,
        (ipaExtract3 x3 (fun j => w' j.castSucc)).P.b⟩ : IPAWitness (ZMod 11) 4) = w4 := by
      ext i
      · fin_cases i <;>
          (simp only [ipaExtract3, weightedDecomp, ipaLagrangeP, lagrangeDenom, div_eq_mul_inv]
           rw [denom_x3_0, denom_x3_1, denom_x3_2, inv_2_zmod11, inv_7_zmod11]
           decide)
      · fin_cases i <;>
          (simp only [ipaExtract3, weightedDecomp, ipaLagrangeP, lagrangeDenom, div_eq_mul_inv]
           rw [denom_x3_0, denom_x3_1, denom_x3_2, inv_2_zmod11, inv_7_zmod11]
           decide)
    exact ⟨hweq.trans hdec, hP⟩
  | .relation _ =>
    unfold ipaExtractStep at h
    dsimp only at h
    split at h
    · rename_i j heq
      rw [hfind] at heq
      cases heq
    · cases h

def gensColl : IPAGens (ZMod 11) (ZMod 11) 2 where
  g := ![1, 1]
  h := ![1, 1]
  u := 1

def wColl : IPAWitness (ZMod 11) 2 where
  a := ![1, 0]
  b := ![0, 0]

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
  let x3 : Fin 3 → (ZMod 11)ˣ := fun j => xsExtract4 j.castSucc
  have hfind : findNonzeroDiscrepancy (ipaExtract3 (k := 0) x3 (fun j => cheatW4 j.castSucc))
      xsExtract4 cheatW4 = some 3 := by
    simp only [findNonzeroDiscrepancy, stepDiscrepancy, ipaExtract3, weightedDecomp,
      ipaLagrangeL, ipaLagrangeP, ipaLagrangeR, lagrangeDenom, div_eq_mul_inv]
    rw [denom_x3_0, denom_x3_1, denom_x3_2, inv_2_zmod11, inv_7_zmod11]
    decide
  match h : ipaExtractStep (k := 0) gensColl (ipaCommit gensColl wColl)
      (ipaCrossTerms (k := 0) gensColl wColl)
      xsExtract4 xsExtract4_sq_pairwise cheatW4 cheatW4_valid with
  | .witness _ _ =>
    unfold ipaExtractStep at h
    dsimp only at h
    split at h
    · cases h
    · rename_i heq
      rw [hfind] at heq
      cases heq
  | .relation rel =>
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
    let dec : IPATripleDecomp (ZMod 11) 2 := ⟨decL, decP, decR⟩
    let w' : Fin 3 → IPAWitness (ZMod 11) 1 :=
      ![⟨![8], ![2]⟩, ⟨![2], ![2]⟩, ⟨![10], ![2]⟩]
    (∀ j : Fin 3,
      basisSub
        (basisAdd (basisSMul ((x3 j).val ^ 2) dec.L)
          (basisAdd dec.P (basisSMul (((x3 j)⁻¹ : (ZMod 11)ˣ).val ^ 2) dec.R)))
        (foldDecomp (k := 0) (x3 j) (w' j)) = ⟨0, 0, 0⟩) ∧
      decP.z ≠ ipaInner decP.a decP.b := by
  refine ⟨fun j => ?_, by decide⟩
  fin_cases j <;> ext i <;> (try fin_cases i) <;> decide

end CslibFrontierTests.Crypto.BulletproofIPA
