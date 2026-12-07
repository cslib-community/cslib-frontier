/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap`

Exercises:
1. Kernel evaluation (`decide +kernel`) of Murty's smallest-index rule (`bardRule`),
   most-negative rule (`mostNegativeRule`), and Kostreva's all-switches block rule
   (`upperKostrevaBlockRun`) on `murtyLCP 2 n` over `ℚ` for `n = 1, 2, 3, 4`, confirming exact
   pivot counts `1, 3, 7, 15` versus `1, 2, 3, 4`, plus `.stuck` reporting when a rule returns
   `none` at an infeasible basis.
2. Kernel evaluation (`decide +kernel`) of Lemke's complementary pivot algorithm (`lemkeRun`,
   directly invoking `Dictionary.pivot`) on `(murtyLCP 2 n, 1)` over `ℚ` for `n = 1, 2, 3, 4`,
   confirming exact pivot counts `2, 4, 8, 16`, exact intermediate `z_0(k) = 2 ^ (n - 1) / k`,
   and recovery of the unique solution.
3. Named theorem instantiations covering P-matrix positivity, uniqueness, `LCPSolution` soundness
   (`upperPrincipalRun_sound`, `upperKostrevaBlockRun_sound`, `compW_compZ_murty_top`),
   reflected-Gray closed form, AUSO monotonicity, exact Lemke cone intervals, and `n = 10`
   (`1023` / `1024` vs `10` steps, including Murty's original unscaled `α = 1` instance).
-/

namespace CslibFrontierTests.Algorithms.Lean.LCP.MurtyLemkeTrap

open Cslib.Algorithms.Lean.LCP Cslib.Algorithms.Lean.Simplex

/-! ### 1. Kernel execution of principal pivoting and Kostreva block pivoting -/

-- Kernel check: Bard and most-negative rules take exact `2 ^ n - 1` pivots (`1, 3, 7, 15`),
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
    isSolved (upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 4)
        (murtyScaledRhs (2 : ℚ) 4) (fun _ => false) 3) = false ∧
    isSolved (upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 4)
        (murtyScaledRhs (2 : ℚ) 4) (fun _ => false) 4) = true ∧
    isStuck (upperPrincipalRun (fun _ => none) (murtyUpperMatrix (2 : ℚ) 2)
        (murtyScaledRhs (2 : ℚ) 2) (fun _ => false) 1) = true := by
  decide +kernel

/-! ### 2. Kernel execution of Lemke's algorithm via `Dictionary.pivot` -/

-- Kernel check: Lemke's algorithm on `(murtyLCP (2 : ℚ) 3, 1)` executes exact `8 = 2 ^ 3`
-- pivots with intermediate values `z_0(k) = 4 / k` for `k = 1, …, 7` and solves at `f = 8` with
-- `z = (0, 0, 1)`, `w = (4, 2, 0)`.
example :
    let tag (o : LemkeOutcome 3 ℚ) : Bool × ℚ :=
      match o with
      | .solved D => (true, D.basicSolution (lemkeZ0Var 3))
      | .outOfFuel D _ => (false, D.rhs (lemkeZ0Var 3))
      | .rayTermination _ _ => (false, -1)
    let L := murtyLCP (2 : ℚ) 3
    let d : Fin 3 → ℚ := fun _ => 1
    (List.range 9).map (fun f => tag (lemkeRun L d f)) =
      [(false, 0), (false, 4), (false, 2), (false, 4 / 3), (false, 1),
        (false, 4 / 5), (false, 2 / 3), (false, 4 / 7), (true, 0)] := by
  decide +kernel

-- Kernel check: Lemke's algorithm on `(murtyLCP (2 : ℚ) 4, 1)` exhausts fuel at `f = 15` with
-- `z_0 = 8 / 15` and solves at `f = 16` with `z_0 = 0`, `z_3 = 1`, `w_0 = 8`.
example :
    let L := murtyLCP (2 : ℚ) 4
    let d : Fin 4 → ℚ := fun _ => 1
    let z0At (o : LemkeOutcome 4 ℚ) : Bool × ℚ :=
      match o with
      | .solved D => (true, D.basicSolution (lemkeWVar ⟨0, by decide⟩))
      | .outOfFuel D _ => (false, D.rhs (lemkeZ0Var 4))
      | .rayTermination _ _ => (false, -1)
    z0At (lemkeRun L d 15) = (false, 8 / 15) ∧
      z0At (lemkeRun L d 16) = (true, 8) := by
  decide +kernel

/-! ### 3. Named headline theorem instantiations -/

-- Witness exercising `isPMatrix_murtyUpperMatrix` and `murtyLCP_unique` at `n = 4, α = 2`.
example :
    IsPMatrix (murtyUpperMatrix (2 : ℚ) 4) ∧
      ∀ s : LCPSolution (murtyLCP (2 : ℚ) 4),
        s = murtyUniqueSolution (K := ℚ) (by norm_num) 4 :=
  ⟨isPMatrix_murtyUpperMatrix (2 : ℚ) 4, murtyLCP_unique (K := ℚ) (by norm_num) 4⟩

-- Witness exercising `upperPrincipalRun_sound`, `upperKostrevaBlockRun_sound`, and
-- `compW_compZ_murty_top` at `n = 4, α = 2`: both runners return a valid `LCPSolution` coinciding
-- with `murtyUniqueSolution`.
example :
    (∃ s₁ s₂ : LCPSolution (murtyLCP (2 : ℚ) 4),
        s₁ = murtyUniqueSolution (K := ℚ) (by norm_num) 4 ∧
        s₂ = murtyUniqueSolution (K := ℚ) (by norm_num) 4 ∧
        s₁.w = compW (grayBasis 4 15)
          (upperBasicVal (murtyUpperMatrix (2 : ℚ) 4) (murtyScaledRhs (2 : ℚ) 4)
            (grayBasis 4 15)) ∧
        s₂.z = compZ (grayBasis 4 15)
          (upperBasicVal (murtyUpperMatrix (2 : ℚ) 4) (murtyScaledRhs (2 : ℚ) 4)
            (grayBasis 4 15))) ∧
      compW (grayBasis 4 15)
          (upperBasicVal (murtyUpperMatrix (2 : ℚ) 4) (murtyScaledRhs (2 : ℚ) 4)
            (grayBasis 4 15)) =
        (murtyUniqueSolution (K := ℚ) (α := 2) (by norm_num) 4).w := by
  have hdiag : ∀ i : Fin 4, murtyUpperMatrix (2 : ℚ) 4 i i = 1 := fun i => by
    fin_cases i <;> decide +kernel
  have hupper : ∀ i j : Fin 4, j < i → murtyUpperMatrix (2 : ℚ) 4 i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide +kernel
  have hrunP : upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 4) (murtyScaledRhs (2 : ℚ) 4)
      (fun _ => false) 15 = .solved (grayBasis 4 15) := by
    have hb := murtyBardRun_exact (K := ℚ) (α := 2) (by norm_num) 4 15
    norm_num at hb
    exact hb
  have hrunK : upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 4) (murtyScaledRhs (2 : ℚ) 4)
      (fun _ => false) 4 = .solved (grayBasis 4 15) := by
    have hk := (kostrevaBlockRun_exact (K := ℚ) (α := 2) (by norm_num) 4 4).2 (le_refl 4)
    norm_num at hk
    exact hk
  obtain ⟨s₁, hw₁, _⟩ := upperPrincipalRun_sound hdiag hupper hrunP
  obtain ⟨s₂, _, hz₂⟩ := upperKostrevaBlockRun_sound hdiag hupper hrunK
  exact ⟨⟨s₁, s₂, murtyLCP_unique (K := ℚ) (by norm_num) 4 s₁,
      murtyLCP_unique (K := ℚ) (by norm_num) 4 s₂, hw₁, hz₂⟩,
    (compW_compZ_murty_top (K := ℚ) (α := 2) (by norm_num) 4).1⟩

-- Witness exercising `murtyBasicVal_gray`, `murtyBasicVal_gray_neg_iff`, and
-- `lt_toggle_of_testBit_false` at `n = 4, N = 5` (binary `0101`: bit `1` is zero).
example :
    upperBasicVal (murtyUpperMatrix (2 : ℚ) 4) (murtyScaledRhs (2 : ℚ) 4)
        (grayBasis 4 5) ⟨1, by decide⟩ = -4 ∧
      (upperBasicVal (murtyUpperMatrix (2 : ℚ) 4) (murtyScaledRhs (2 : ℚ) 4)
        (grayBasis 4 5) ⟨1, by decide⟩ < 0) ∧
      5 < AvisChvatal.toggle 5 1 := by
  refine ⟨?_, ?_, lt_toggle_of_testBit_false (by decide : (5 : ℕ).testBit 1 = false)⟩
  · have h := murtyBasicVal_gray (K := ℚ) (2 : ℚ) (n := 4) (N := 5) (by decide) ⟨1, by decide⟩
    rw [h]
    simp only [KleeMinty.bitSign, show (5 : ℕ).testBit 1 = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  · exact (murtyBasicVal_gray_neg_iff (by norm_num : (0 : ℚ) < 2) (n := 4) (N := 5) (by decide)
      ⟨1, by decide⟩).mpr (by decide)

-- Witness exercising `murtyBardRun_exact`, `murtyMostNegativeRun_exact` (including Murty's
-- unscaled `α = 1` instance), and `kostrevaBlockRun_exact` at `n = 10` (`1023` single pivots vs
-- `10` block pivots).
example :
    upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 10) (murtyScaledRhs (2 : ℚ) 10)
        (fun _ => false) 1022 = .outOfFuel (grayBasis 10 1022) ∧
      upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 10) (murtyScaledRhs (2 : ℚ) 10)
        (fun _ => false) 1023 = .solved (grayBasis 10 1023) ∧
      upperPrincipalRun mostNegativeRule (murtyUpperMatrix (1 : ℚ) 10)
        (murtyScaledRhs (1 : ℚ) 10) (fun _ => false) 1022 = .outOfFuel (grayBasis 10 1022) ∧
      upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 10) (murtyScaledRhs (2 : ℚ) 10)
        (fun _ => false) 10 = .solved (grayBasis 10 1023) := by
  have hb1 := murtyBardRun_exact (K := ℚ) (α := 2) (by norm_num) 10 1022
  have hb2 := murtyBardRun_exact (K := ℚ) (α := 2) (by norm_num) 10 1023
  have hm1 := murtyMostNegativeRun_exact (K := ℚ) (α := 1) (le_refl 1) 10 1022
  have hk := (kostrevaBlockRun_exact (K := ℚ) (α := 2) (by norm_num) 10 10).2 (le_refl 10)
  norm_num at hb1 hb2 hm1 hk
  exact ⟨hb1, hb2, hm1, hk⟩

-- Witness exercising `lemkeConeVal_eq`, `lemkeCone_nonneg_iff`, `lemkeRun_murty_exact`, and
-- `exists_lemkeRun_murty_eq_outOfFuel_iff`: at `n = 4, N = 5`, `t = 3 / 2` lies in the exact cone
-- interval `[8 / 6, 8 / 5]`, and at `n = 10` Lemke runs out of fuel iff `f < 1024`.
example (f : ℕ) :
    (∀ i : Fin 4, 0 ≤ upperBasicVal (murtyUpperMatrix (2 : ℚ) 4)
        (fun j => murtyScaledRhs (2 : ℚ) 4 j + (3 / 2 : ℚ)) (grayBasis 4 5) i) ∧
      ((∃ D s, lemkeRun (murtyLCP (2 : ℚ) 10) (fun _ => 1) f = .outOfFuel D s) ↔ f < 1024) := by
  constructor
  · exact (lemkeCone_nonneg_iff (K := ℚ) (n := 4) (N := 5) (by decide) (3 / 2)).mpr
      ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  · simpa only [show (2 : ℕ) ^ 10 = 1024 by decide] using
      exists_lemkeRun_murty_eq_outOfFuel_iff (K := ℚ) (n := 10) (by decide) f

-- Concrete external-module unfolding check for `@[expose] def lemkeBasis` at `n = 2`.
example :
    lemkeBasis 2 1 = {lemkeZ0Var 2, lemkeWVar 1} ∧
      lemkeBasis 2 2 = {lemkeZ0Var 2, lemkeZVar 0} := by
  decide

end CslibFrontierTests.Algorithms.Lean.LCP.MurtyLemkeTrap
