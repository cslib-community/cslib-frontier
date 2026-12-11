/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Concrete tests for `CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap`

Exercises:
1. Kernel evaluation (`decide +kernel`) of Murty's smallest-index rule (`bardRule`),
   most-negative rule (`mostNegativeRule`, including Murty's original unscaled `α = 1` instance),
   and Kostreva's all-switches block rule (`upperKostrevaBlockRun`) on `murtyLCP` over `ℚ` for
   `n = 0, 1, 2, 3, 4`, confirming exact pivot counts `0, 1, 3, 7` versus `4` at `n = 4`, plus
   `.stuck` reporting when a rule returns `none` at an infeasible basis.
2. Kernel evaluation (`decide +kernel`) of Lemke's complementary pivot algorithm (`lemkeRun`,
   directly invoking `Dictionary.pivot` and `Dictionary.blandLeaving`) on `(murtyLCP 2 n, 1)` over
   `ℚ` for `n = 3, 4`, confirming exact pivot counts `8, 16`, exact intermediate
   covering variable values `z₀ = 4 / k` for `k = 1, …, 7` at `n = 3` and `z₀ = 8 / 15`
   at `f = 15` for `n = 4`, and recovery of the full solution vectors `z = (0, 0, 1)`,
   `w = (4, 2, 0)` at `n = 3` and `z = (0, 0, 0, 1)`, `w = (8, 4, 2, 0)` (with auxiliary
   covering variable `z₀ = 0`) at `n = 4`.
3. External-module unfolding check for `@[expose] def lemkeBasis`.
-/

namespace CslibFrontierTests.Algorithms.Lean.LCP.MurtyLemkeTrap

open Cslib.Algorithms.Lean.LCP Cslib.Algorithms.Lean.Simplex

/-! ### 1. Kernel execution of principal pivoting and Kostreva block pivoting -/

-- Kernel check: Bard and most-negative rules take exact `2 ^ n - 1` pivots (`1, 3, 7`),
-- Kostreva block pivoting takes exact `n` steps (`1, 2, 3, 4`), and an abstaining rule returns
-- `.stuck` at an infeasible basis on `murtyLCP (2 : ℚ) n`.
example :
    let isSolved {n : ℕ} : PrincipalOutcome n → Bool
      | .solved _ => true
      | .stuck _ => false
      | .outOfFuel _ => false
    let isStuck {n : ℕ} : PrincipalOutcome n → Bool
      | .stuck _ => true
      | _ => false
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 0)
        (murtyScaledRhs (2 : ℚ) 0) (fun _ => false) 0) = true ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 1)
        (murtyScaledRhs (2 : ℚ) 1) (fun _ => false) 0) = false ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 1)
        (murtyScaledRhs (2 : ℚ) 1) (fun _ => false) 1) = true ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 2)
        (murtyScaledRhs (2 : ℚ) 2) (fun _ => false) 2) = false ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 2)
        (murtyScaledRhs (2 : ℚ) 2) (fun _ => false) 3) = true ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 6) = false ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 7) = true ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 6) = false ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 7) = true ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (1 : ℚ) 3)
        (murtyScaledRhs (1 : ℚ) 3) (fun _ => false) 6) = false ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (1 : ℚ) 3)
        (murtyScaledRhs (1 : ℚ) 3) (fun _ => false) 7) = true ∧
    isSolved (upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 4)
        (murtyScaledRhs (2 : ℚ) 4) (fun _ => false) 3) = false ∧
    isSolved (upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 4)
        (murtyScaledRhs (2 : ℚ) 4) (fun _ => false) 4) = true ∧
    isStuck (upperPrincipalRun (fun _ => none) (murtyUpperMatrix (2 : ℚ) 2)
        (murtyScaledRhs (2 : ℚ) 2) (fun _ => false) 1) = true := by
  decide +kernel

/-! ### 2. Kernel execution of Lemke's algorithm via `Dictionary.pivot` -/

-- Kernel check: Lemke's algorithm on `(murtyLCP (2 : ℚ) 3, 1)` executes exact `8 = 2 ^ 3`
-- pivots with intermediate values `z₀ = 4 / k` for `k = 1, …, 7` and solves at `f = 8` with
-- `z = (0, 0, 1)`, `w = (4, 2, 0)`.
example :
    let tag (o : LemkeOutcome 3 ℚ) : Bool × ℚ :=
      match o with
      | .solved D => (true, D.basicSolution (lemkeZ0Var 3))
      | .outOfFuel D _ => (false, D.rhs (lemkeZ0Var 3))
      | .rayTermination _ _ => (false, -1)
    let L := murtyLCP (2 : ℚ) 3
    let d : Fin 3 → ℚ := fun _ => 1
    let getZW (o : LemkeOutcome 3 ℚ) : Option (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :=
      match o with
      | .solved D => some
          (D.basicSolution (lemkeZVar ⟨0, by decide⟩),
           D.basicSolution (lemkeZVar ⟨1, by decide⟩),
           D.basicSolution (lemkeZVar ⟨2, by decide⟩),
           D.basicSolution (lemkeWVar ⟨0, by decide⟩),
           D.basicSolution (lemkeWVar ⟨1, by decide⟩),
           D.basicSolution (lemkeWVar ⟨2, by decide⟩))
      | _ => none
    (List.range 9).map (fun f => tag (lemkeRun L d f)) =
      [(false, 0), (false, 4), (false, 2), (false, 4 / 3), (false, 1),
        (false, 4 / 5), (false, 2 / 3), (false, 4 / 7), (true, 0)] ∧
    getZW (lemkeRun L d 8) = some (0, 0, 1, 4, 2, 0) := by
  decide +kernel

-- Kernel check: Lemke's algorithm on `(murtyLCP (2 : ℚ) 4, 1)` exhausts fuel at `f = 15` with
-- intermediate covering variable `z₀ = 8 / 15` (`lemkeZ0Var 4`) and solves at `f = 16` with
-- auxiliary covering variable `z₀ = 0` and solution vectors `z = (0, 0, 0, 1)`, `w = (8, 4, 2, 0)`.
example :
    let L := murtyLCP (2 : ℚ) 4
    let d : Fin 4 → ℚ := fun _ => 1
    let z0At (o : LemkeOutcome 4 ℚ) : Bool × ℚ :=
      match o with
      | .solved D => (true, D.basicSolution (lemkeZ0Var 4))
      | .outOfFuel D _ => (false, D.rhs (lemkeZ0Var 4))
      | .rayTermination _ _ => (false, -1)
    let getZW (o : LemkeOutcome 4 ℚ) : Option ((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) :=
      match o with
      | .solved D => some
          ((D.basicSolution (lemkeZVar ⟨0, by decide⟩),
            D.basicSolution (lemkeZVar ⟨1, by decide⟩),
            D.basicSolution (lemkeZVar ⟨2, by decide⟩),
            D.basicSolution (lemkeZVar ⟨3, by decide⟩)),
           (D.basicSolution (lemkeWVar ⟨0, by decide⟩),
            D.basicSolution (lemkeWVar ⟨1, by decide⟩),
            D.basicSolution (lemkeWVar ⟨2, by decide⟩),
            D.basicSolution (lemkeWVar ⟨3, by decide⟩)))
      | _ => none
    let o15 := lemkeRun L d 15
    let o16 := lemkeRun L d 16
    z0At o15 = (false, 8 / 15) ∧
    z0At o16 = (true, 0) ∧
    getZW o16 = some ((0, 0, 0, 1), (8, 4, 2, 0)) := by
  decide +kernel

/-! ### 3. External-module unfolding check -/

-- Concrete external-module unfolding check for `@[expose] def lemkeBasis` at `n = 2`.
example :
    lemkeBasis 2 1 = {lemkeZ0Var 2, lemkeWVar 1} ∧
      lemkeBasis 2 2 = {lemkeZ0Var 2, lemkeZVar 0} := by
  decide

end CslibFrontierTests.Algorithms.Lean.LCP.MurtyLemkeTrap
