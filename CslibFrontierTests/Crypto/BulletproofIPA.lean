/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.BulletproofIPA
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Concrete and Boundary Tests for Bulletproofs IPA

Concrete `ZMod 11` checks exercising `CslibFrontier.Crypto.Protocols.BulletproofIPA`:
1. Full 2-round `ipaProve` / `ipaVerify` execution check (`decide`).
2. Four-challenge `ipaExtractStep` recovering the exact opening witness at `x = ![1, 2, 3, 4]` and
   recovering an explicit nontrivial `DLRelation` when generators have a linear dependency.
3. Negative boundary witnesses: tampering with `L` or `finalA` breaks `ipaVerify`, and three
   challenges `![1, 2, 3]` admit consistent folded transcripts whose target decomposition has
   `decP.z ≠ dotProduct decP.a decP.b`.
-/

@[expose] public section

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
