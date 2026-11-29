/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
public import CslibFrontier.Logics.RealArithmetic.FormulaEquation

/-!
# Counterexample equations for two-block real sentences

Place the universal coordinates and the equation witnesses before the existential
coordinates, as required by the controlled two-block zero test. For each fixed
existential assignment, the equation has a zero exactly when the matrix fails on
some universal assignment. The padding in the decoded matrix may include unused
existential coordinates, so witnesses are placed by their role, independently of
the length of the original matrix word.
-/

public section

namespace Cslib.Complexity.RealAlgebraic

open Cslib.Logic.RealArithmetic

private def matrixEquationCoordinate (r : ℕ) (word : List Bool) :
    Fin (formulaEquationArity word) → Fin (formulaEquationArity word + r) :=
  Fin.addCases
    (Fin.addCases (Fin.natAdd (formulaEquationArity word)) (Fin.castAdd r ∘ Fin.castAdd _) ∘
      Fin.castLE (Nat.le_add_left word.length r))
    (Fin.castAdd r ∘ Fin.natAdd word.length)

/-- The equation for a false matrix, with its universal and witness coordinates first
and its `r` existential coordinates last. -/
noncomputable def twoBlockMatrixEquation (r : ℕ) (word : List Bool) :
    Term (formulaEquationArity word + r) :=
  (formulaWordEquation false word).rename (matrixEquationCoordinate r word)

private theorem matrixEquationPoint_input {r : ℕ} {word : List Bool} (x : Fin r → ℝ)
    (z : Fin (formulaEquationArity word) → ℝ) :
    (Fin.addCases z x ∘ matrixEquationCoordinate r word) ∘ Fin.castAdd _ =
      Fin.addCases x (z ∘ Fin.castAdd _) ∘ Fin.castLE (Nat.le_add_left word.length r) := by
  funext i
  simp only [Function.comp_apply, matrixEquationCoordinate, Fin.addCases_left]
  generalize Fin.castLE (Nat.le_add_left word.length r) i = j
  refine Fin.addCases ?_ ?_ j <;> intro index
  · simp
  · simp [Function.comp_def]

/-- A fixed existential assignment makes the matrix true for all universal assignments
exactly when the equation has no zero over the universal and witness coordinates. -/
theorem mem_existsForallWordMatrix_iff_forall_ne_zero {r : ℕ} {word : List Bool}
    (x : Fin r → ℝ) :
    x ∈ (existsForallWordMatrix r word).existsForallSolutionSet ↔
      ∀ z : Fin (formulaEquationArity word) → ℝ,
        (twoBlockMatrixEquation r word).eval (Fin.addCases z x) ≠ 0 := by
  simp only [existsForallWordMatrix, Formula.existsForallSolutionSet, Set.mem_ofPred_eq,
    Formula.solutionSet_rename, Set.mem_preimage, twoBlockMatrixEquation, Term.eval_rename]
  constructor
  · intro hx z hzero
    have h := (formulaWordEquation_eval_zero_iff false word _).mp ⟨_, rfl, hzero⟩
    exact h (matrixEquationPoint_input x z ▸ hx (z ∘ Fin.castAdd _))
  · intro hz u
    by_contra hu
    obtain ⟨y, hy, hzero⟩ := (formulaWordEquation_eval_zero_iff false word _).mpr hu
    let z : Fin (formulaEquationArity word) → ℝ := Fin.addCases u (y ∘ Fin.natAdd word.length)
    have hrestrict : z ∘ Fin.castAdd _ = u := by
      funext i
      simp [z]
    have hpoint : Fin.addCases z x ∘ matrixEquationCoordinate r word = y := by
      funext i
      refine Fin.addCases ?_ ?_ i <;> intro j
      · have hleft := matrixEquationPoint_input x z
        rw [hrestrict] at hleft
        exact congrFun (hleft.trans hy.symm) j
      · simp [matrixEquationCoordinate, Function.comp_def, z]
    exact hz z (hpoint.symm ▸ hzero)

end Cslib.Complexity.RealAlgebraic
