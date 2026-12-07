/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.Simplex.AvisChvatal

/-!
# Concrete tests for the Avis–Chvátal lower bound

Exercises `CslibFrontier.Algorithms.Lean.Simplex.AvisChvatal`:
1. Unit-RHS Avis–Chvátal instances (`α = 1 / 3`, `β = 1`, `n = 1, 2, 3, 4, 5`) over `ℚ`: kernel
   evaluation of `Dictionary.run` verifies the exact pivot counts
   `2 * Nat.fib (n + 1) - 1 = 1, 3, 5, 9, 15` (`3`-dimensional full vertex trace, `4`- and
   `5`-dimensional boundary fuel checks), optimum `1`, and `Dictionary.simplex`.
2. Klee–Minty instances (`α = 10`, `β = 100`, `n = 1, 2, 5`) over `ℚ`: kernel evaluation confirms
   `1, 3, 15` pivots under Bland's rule.
3. Instantiations of `exists_run_avisChvatal_eq_outOfFuel_iff`,
   `exists_run_kleeMinty_eq_outOfFuel_iff`, `isGreatest_avisChvatalGen`, `isGreatest_avisChvatal`,
   `AvisChvatal.objConst_dict_lt_of_run`, `AvisChvatal.pairwise_distinct_bases_run`,
   `two_pow_half_le_two_mul_fib_sub_one`, and `goldenRatio_pow_le_two_mul_fib_sub_one`.
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.Simplex.AvisChvatal

open Cslib.Algorithms.Lean.Simplex Dictionary Matrix

/-- Whether a run stopped at an optimal dictionary, with the basis and objective value returned. -/
@[expose] def endpoint {ι K : Type*} : Outcome ι K → Bool × Finset ι × K
  | .optimal D => (true, D.basis, D.objConst)
  | .unbounded D _ => (false, D.basis, D.objConst)
  | .outOfFuel D => (false, D.basis, D.objConst)

/-- Whether a simplex run outcome is `.optimal`. -/
@[expose] def isOpt {ι K : Type*} : Outcome ι K → Bool
  | .optimal _ => true
  | _ => false

/-! ### 1. Unit-RHS Avis–Chvátal concrete runs (`ε = 1 / 3`, `β = 1`, `n = 1..5`) -/

/-- Exact pivot count `1` for `n = 1` unit-RHS Avis–Chvátal program over `ℚ`. -/
theorem witness_avisChvatal_n1 :
    let d := slackDictionary (avisChvatalMatrix (1 / 3 : ℚ) 1) (fun _ => 1)
      (avisChvatalObj (1 / 3 : ℚ) 1)
    endpoint (d.run 0) = (false, {1}, 0) ∧ endpoint (d.run 1) = (true, {0}, 1) := by
  decide +kernel

/-- Exact pivot count `3` for `n = 2` unit-RHS Avis–Chvátal program over `ℚ`. -/
theorem witness_avisChvatal_n2 :
    let d := slackDictionary (avisChvatalMatrix (1 / 3 : ℚ) 2) (fun _ => 1)
      (avisChvatalObj (1 / 3 : ℚ) 2)
    endpoint (d.run 2) = (false, {0, 1}, 2 / 3) ∧ endpoint (d.run 3) = (true, {1, 2}, 1) := by
  decide +kernel

/-- Full 6-stage vertex trace for `n = 3` unit-RHS Avis–Chvátal program over `ℚ` (`5` pivots). -/
theorem witness_avisChvatal_n3_trace :
    let d := slackDictionary (avisChvatalMatrix (1 / 3 : ℚ) 3) (fun _ => 1)
      (avisChvatalObj (1 / 3 : ℚ) 3)
    (List.range 6).map (fun f => endpoint (d.run f)) =
      [(false, {3, 4, 5}, 0), (false, {0, 4, 5}, 1 / 9), (false, {0, 1, 5}, 2 / 9),
        (false, {0, 1, 2}, 7 / 9), (false, {0, 2, 4}, 8 / 9), (true, {2, 3, 4}, 1)] := by
  decide +kernel

/-- Exact pivot count `9` and `simplex` termination for `n = 4` unit-RHS Avis–Chvátal over `ℚ`. -/
theorem witness_avisChvatal_n4 :
    let d := slackDictionary (avisChvatalMatrix (1 / 3 : ℚ) 4) (fun _ => 1)
      (avisChvatalObj (1 / 3 : ℚ) 4)
    endpoint (d.run 8) = (false, {0, 3, 5, 6}, 26 / 27) ∧
      endpoint (d.run 9) = (true, {3, 4, 5, 6}, 1) ∧
      endpoint d.simplex = (true, {3, 4, 5, 6}, 1) := by
  decide +kernel

/-- Exact pivot count `15` for `n = 5` unit-RHS Avis–Chvátal program over `ℚ`. -/
theorem witness_avisChvatal_n5 :
    let d := slackDictionary (avisChvatalMatrix (1 / 3 : ℚ) 5) (fun _ => 1)
      (avisChvatalObj (1 / 3 : ℚ) 5)
    endpoint (d.run 14) = (false, {0, 4, 6, 7, 8}, 80 / 81) ∧
      endpoint (d.run 15) = (true, {4, 5, 6, 7, 8}, 1) := by
  decide +kernel

/-! ### 2. Klee–Minty instances under Bland's rule (`n = 1, 2, 5`) -/

/-- Exact Bland pivot counts `1, 3, 15` on Klee–Minty programs for `n = 1, 2, 5` over `ℚ`. -/
theorem witness_kleeMinty_bland_runs :
    let d1 := slackDictionary (kleeMintyMatrix (K := ℚ) 1) (kleeMintyRhs 1) (kleeMintyObj 1)
    let d2 := slackDictionary (kleeMintyMatrix (K := ℚ) 2) (kleeMintyRhs 2) (kleeMintyObj 2)
    let d5 := slackDictionary (kleeMintyMatrix (K := ℚ) 5) (kleeMintyRhs 5) (kleeMintyObj 5)
    isOpt (d1.run 0) = false ∧ isOpt (d1.run 1) = true ∧
      isOpt (d2.run 2) = false ∧ isOpt (d2.run 3) = true ∧
      isOpt (d5.run 14) = false ∧ isOpt (d5.run 15) = true := by
  decide +kernel

/-! ### 3. General theorem instantiations and exponential bounds -/

/-- Instantiation at `n = 10`: Bland's rule takes exactly `177` pivots on unit-RHS Avis–Chvátal. -/
theorem witness_outOfFuel_avisChvatal_n10 (f : ℕ) :
    (∃ D, (slackDictionary (avisChvatalMatrix (1 / 3 : ℚ) 10)
        (avisChvatalRhs (1 : ℚ) 10) (avisChvatalObj (1 / 3 : ℚ) 10) :
        Dictionary (Fin 20) ℚ).run f = .outOfFuel D) ↔ f < 177 := by
  have hfib11 : 2 * Nat.fib 11 - 1 = 177 := by decide
  have h := exists_run_avisChvatal_eq_outOfFuel_iff (K := ℚ) (ε := 1 / 3)
    (by norm_num) (by norm_num) (n := 10) (by norm_num) f
  rwa [hfib11] at h

/-- Instantiation at `n = 10`: Bland's rule takes exactly `177` pivots on Klee–Minty. -/
theorem witness_outOfFuel_kleeMinty_n10 (f : ℕ) :
    (∃ D, (slackDictionary (kleeMintyMatrix (K := ℚ) 10)
        (kleeMintyRhs 10) (kleeMintyObj 10) :
        Dictionary (Fin 20) ℚ).run f = .outOfFuel D) ↔ f < 177 := by
  have hfib11 : 2 * Nat.fib 11 - 1 = 177 := by decide
  have h := exists_run_kleeMinty_eq_outOfFuel_iff (K := ℚ) (n := 10) (by norm_num) f
  rwa [hfib11] at h

/-- Exact optimum `1` (unit-RHS) and `8` (`β = 2`) for `n = 4` Avis–Chvátal programs over `ℚ`. -/
theorem witness_isGreatest_avisChvatal :
    IsGreatest ((avisChvatalObj (1 / 3 : ℚ) 4 ⬝ᵥ ·) ''
      {x | 0 ≤ x ∧ avisChvatalMatrix (1 / 3 : ℚ) 4 *ᵥ x ≤ (fun _ => 1)}) (1 : ℚ) ∧
    IsGreatest ((avisChvatalObj (1 / 3 : ℚ) 4 ⬝ᵥ ·) ''
      {x | 0 ≤ x ∧ avisChvatalMatrix (1 / 3 : ℚ) 4 *ᵥ x ≤ avisChvatalRhs (2 : ℚ) 4}) (8 : ℚ) := by
  refine ⟨isGreatest_avisChvatal (K := ℚ) (ε := 1 / 3) (by norm_num) (by norm_num) 3, ?_⟩
  have h := isGreatest_avisChvatalGen (K := ℚ) (α := 1 / 3) (β := 2) (by norm_num) (by norm_num) 3
  rwa [show (2 : ℚ) ^ 3 = 8 by norm_num] at h

/-- Strict objective increase and pairwise distinct bases along the `n = 4` Bland run. -/
theorem witness_strict_increase_and_distinct_bases :
    (Cslib.Algorithms.Lean.Simplex.AvisChvatal.dict (1 / 3 : ℚ) (1 : ℚ) 4
      ((Cslib.Algorithms.Lean.Simplex.AvisChvatal.nextBit 4 false)^[2] 0) :
        Dictionary (Fin 8) ℚ).objConst <
      (Cslib.Algorithms.Lean.Simplex.AvisChvatal.dict (1 / 3 : ℚ) (1 : ℚ) 4
        ((Cslib.Algorithms.Lean.Simplex.AvisChvatal.nextBit 4 false)^[7] 0)).objConst ∧
    (Cslib.Algorithms.Lean.Simplex.AvisChvatal.dict (1 / 3 : ℚ) (1 : ℚ) 4
      ((Cslib.Algorithms.Lean.Simplex.AvisChvatal.nextBit 4 false)^[2] 0) :
        Dictionary (Fin 8) ℚ).basis ≠
      (Cslib.Algorithms.Lean.Simplex.AvisChvatal.dict (1 / 3 : ℚ) (1 : ℚ) 4
        ((Cslib.Algorithms.Lean.Simplex.AvisChvatal.nextBit 4 false)^[7] 0)).basis :=
  ⟨Cslib.Algorithms.Lean.Simplex.AvisChvatal.objConst_dict_lt_of_run
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide),
    Cslib.Algorithms.Lean.Simplex.AvisChvatal.pairwise_distinct_bases_run
      (by decide) (by decide) (by decide)⟩

/-- Exponential `2 ^ (n / 2)` and golden-ratio `φ ^ n` lower bounds at `n = 10`. -/
theorem witness_exponential_bounds_n10 :
    2 ^ (10 / 2) ≤ 2 * Nat.fib 11 - 1 ∧
      Real.goldenRatio ^ 10 ≤ ((2 * Nat.fib 11 - 1 : ℕ) : ℝ) :=
  ⟨two_pow_half_le_two_mul_fib_sub_one 10, goldenRatio_pow_le_two_mul_fib_sub_one (by norm_num)⟩

end CslibFrontierTests.Algorithms.Lean.Simplex.AvisChvatal
