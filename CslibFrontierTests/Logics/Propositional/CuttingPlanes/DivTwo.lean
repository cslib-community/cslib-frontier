/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.CuttingPlanes.DivTwo

/-!
# Concrete tests for `CuttingPlanes.DivTwo`

Exercises:
* explicit `CP₂` refutation of the unit contradiction `[[((), true)], [((), false)]]` (`x ≥ 1`,
  `-x ≥ 0` ⇒ `0 ≥ 1`), and its embedding into full `CP`
  (`CuttingPlanesDiv2.IsProof.toCuttingPlanes`);
* Buss–Clote `toDivTwo` simulation of a concrete `CP` derivation using division by `3`
  (`3 x ≥ 4` ⇒ `x ≥ 2`);
* concrete `PHP^2_1` `CP₂` bit-size refutation witness (`refutableInBitSize_pigeonhole`).
-/

public section

namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.DivTwo

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-- Direct 3-line `CP₂` refutation of `{x ≥ 1, -x ≥ 0}` and its embedding into full `CP`. -/
theorem test_cp2_unit_refutation :
    let I₁ : Ineq Unit := ⟨Finsupp.single () 1, 1⟩
    let I₂ : Ineq Unit := ⟨Finsupp.single () (-1), 0⟩
    let ls : List (Ineq Unit) := [Ineq.contra, I₂, I₁]
    CuttingPlanesDiv2.IsProof {I₁, I₂} ls ∧
    CuttingPlanes.IsProof {I₁, I₂} ls ∧
    Ineq.contra ∈ ls := by
  intro I₁ I₂ ls
  have hsum : I₁ + I₂ = Ineq.contra := by
    ext
    · simp [I₁, I₂]
    · simp [I₁, I₂]
  have hp1 : CuttingPlanesDiv2.IsProof {I₁, I₂} [I₁] :=
    CuttingPlanesDiv2.IsProof.nil.hyp (Set.mem_insert _ _)
  have hp2 : CuttingPlanesDiv2.IsProof {I₁, I₂} [I₂, I₁] :=
    hp1.hyp (Set.mem_insert_of_mem _ rfl)
  have hp3 : CuttingPlanesDiv2.IsProof {I₁, I₂} ls := by
    simpa [ls, hsum] using hp2.add (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  exact ⟨hp3, hp3.toCuttingPlanes, List.mem_cons_self⟩

/-- Buss–Clote `toDivTwo` simulates a `CP` division-by-3 step (`3 x ≥ 4 ⊢ x ≥ 2`) in `CP₂`. -/
example :
    let I : Ineq Unit := ⟨Finsupp.single () 3, 4⟩
    ∃ ls', CuttingPlanesDiv2.IsProof {I} ls' ∧ I.div 3 ∈ ls' := by
  intro I
  have h1 : CuttingPlanes.IsProof {I} [I] := CuttingPlanes.IsProof.nil.hyp rfl
  have hdvd : ∀ v : Unit, ((3 : ℕ) : ℤ) ∣ I.coeff v := fun () => by simp [I]
  have h2 : CuttingPlanes.IsProof {I} [I.div 3, I] := h1.div 3 (by decide) hdvd List.mem_cons_self
  obtain ⟨ls', hp', hmem', -, -, -⟩ := h2.toDivTwo
  exact ⟨ls', hp', hmem' _ List.mem_cons_self⟩

/-- Concrete `CP₂` refutation of `PHP^2_1` with explicit polynomial bit-size bound. -/
example :
    CuttingPlanesDiv2.RefutableInBitSize (CNF.pigeonhole 2 1).toIneqs
      (3840 * ((1 + 1) * (2 + 1) ^ 2 * ((2 * 1 + 1) * (Nat.log 2 (2 * 2 + 1) + 2)) + 1) ^ 5) :=
  CuttingPlanesDiv2.refutableInBitSize_pigeonhole (by decide : 1 < 2)

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.DivTwo
