/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init

import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for `ContinuedFractionsLegendreLagrangeAndNegativePell`

Strict zero-`Real` and zero-`Complex` verification (`assert_not_exists Real`,
`assert_not_exists Complex`), `@[expose]` definitional transparency checks, concrete non-vacuous
witnesses exercising canonical `ratCF`, Lamé's Fibonacci step bound, Lagrange best approximation,
Legendre's `1 / (2 q²)` criterion, Borel's and Hurwitz's sharp constants (`2` and `5`), Lagrange's
periodic `√D` palindrome across `D = 2, 3, 5, 7, 13, 34`, fundamental positive Pell, negative Pell
solvability for `D = 2` (`(1, 1)`) and primes `p = 5, 13, 17`, `q ≡ 3 (mod 4)` obstruction, and the
`D = 34` Hasse counterexample, plus `#guard_msgs` axiom checks on every public theorem.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.ContinuedFractionsLegendreLagrangeAndNegativePell

open Cslib.NumberTheory.ContinuedFractionsAndNegPell

/-- Public test-module witness confirming test compilation. -/
theorem continuedFractionsAndNegPell_tests_compiled : 0 = 0 := rfl

/-! ### 1. `@[expose]` Definitional Transparency & Canonical `ratCF` / Lamé Witnesses -/

private theorem can_7_16 : IsCanonicalCFTail [7, 16] := by
  refine ⟨fun a ha => ?_, by decide⟩
  rcases List.mem_cons.mp ha with rfl | ha'
  · decide
  · rw [List.mem_singleton.mp ha']; decide

private theorem can_2 : IsCanonicalCFTail [2] :=
  ⟨fun a ha => by rw [List.mem_singleton.mp ha]; decide, by decide⟩

private theorem ratCF_355_113 : ratCF (355 / 113) = (3, [7, 16]) := by
  have h1 : IsCanonicalCFTail [7, 16] ∧ evalCF 3 [7, 16] = (355 / 113 : ℚ) :=
    ⟨can_7_16, by simp only [evalCF, evalCFTail]; norm_num⟩
  exact ((existsUnique_canonical_ratCF (355 / 113)).right.right.unique h1
    ⟨(existsUnique_canonical_ratCF _).left,
     (existsUnique_canonical_ratCF _).right.left⟩).symm

/-- Definitional `@[expose]` evaluation of `evalCF` and `IsCanonicalCFTail` on `355 / 113` and
`-1 / 2`. -/
example :
    evalCFTail [7, 16] = (16 : ℚ) / 113 ∧
    evalCF 3 [7, 16] = (355 : ℚ) / 113 ∧
    evalCF (-1) [2] = (-1 / 2 : ℚ) ∧
    IsCanonicalCFTail [7, 16] ∧
    IsCanonicalCFTail [2] :=
  ⟨by simp only [evalCFTail]; norm_num,
   by simp only [evalCF, evalCFTail]; norm_num,
   by simp only [evalCF, evalCFTail]; norm_num, can_7_16, can_2⟩

/-- Canonical `ratCF` uniqueness witness on `355 / 113 = [3; 7, 16]` and `-1 / 2 = [-1; 2]`. -/
example :
    ratCF (355 / 113) = (3, [7, 16]) ∧ ratCF (-1 / 2) = (-1, [2]) ∧ ratCF 0 = (0, []) := by
  have h2 : IsCanonicalCFTail [2] ∧ evalCF (-1) [2] = (-1 / 2 : ℚ) :=
    ⟨can_2, by simp only [evalCF, evalCFTail]; norm_num⟩
  have h3 : IsCanonicalCFTail [] ∧ evalCF 0 [] = (0 : ℚ) :=
    ⟨⟨fun _ ha => False.elim (List.not_mem_nil ha), fun h => False.elim (h rfl)⟩,
     by simp only [evalCF, evalCFTail]; norm_num⟩
  have u2 := (existsUnique_canonical_ratCF (-1 / 2)).right.right
  have u3 := (existsUnique_canonical_ratCF 0).right.right
  exact ⟨ratCF_355_113,
    (u2.unique h2 ⟨(existsUnique_canonical_ratCF _).left,
      (existsUnique_canonical_ratCF _).right.left⟩).symm,
    (u3.unique h3 ⟨(existsUnique_canonical_ratCF _).left,
      (existsUnique_canonical_ratCF _).right.left⟩).symm⟩

/-- Continuant state, determinant, sandwich, and Fibonacci bound on `355 / 113`. -/
example :
    cfConvState 3 [7, 16] 1 = ((3, 1), (22, 7)) ∧
    cfConvNum 3 [7, 16] 2 = 355 ∧
    cfConvDen 3 [7, 16] 2 = 113 ∧
    (355 / 113 : ℚ).num = 355 ∧
    (355 / 113 : ℚ).den = 113 := by
  obtain ⟨hnum, hden, _, _, _⟩ := cfConv_det_coprime_sandwich_and_fib (355 / 113)
  simp only [ratCF_355_113, List.length_cons, List.length_nil] at hnum hden
  exact ⟨rfl, rfl, rfl, hnum.symm, hden.symm⟩

/-- Lamé's Fibonacci step bound and exact sharpness on `(Nat.fib 7, Nat.fib 6) = (13, 8)`. -/
example :
    Nat.fib (euclidSteps 13 8 + 1) ≤ 8 ∧
    Nat.fib (euclidSteps 13 8 + 2) ≤ 13 ∧
    euclidSteps (Nat.fib 7) (Nat.fib 6) = 5 ∧
    (ratCF ((Nat.fib 6 : ℚ) / (Nat.fib 7 : ℚ))).snd.length = 5 ∧
    ((Nat.fib 6 : ℚ) / (Nat.fib 7 : ℚ)).den = 13 := by
  obtain ⟨hbnd, hsharp⟩ := lame_euclidSteps_fib_bound_and_sharp
  obtain ⟨hb1, hb2⟩ := hbnd 13 8 (by decide)
  obtain ⟨hs1, hs2, hs3⟩ := hsharp 4
  exact ⟨hb1, hb2 (by decide), hs1, hs2, hs3.trans (by decide)⟩

/-! ### 2. Lagrange, Legendre `1 / (2 q²)`, Borel, and Hurwitz `5 (r - p / q)² q⁴ < 1` Witnesses -/

/-- Lagrange first and second laws of best approximation instantiated on `r = 355 / 113` at `k = 1`
against `311 / 99` (`hlag1`), `333 / 106` (`hlag2.left`), and `19 / 6` (`hlag2.right`). -/
example :
    let a₀ := (ratCF (355 / 113)).fst
    let as := (ratCF (355 / 113)).snd
    |(cfConvDen a₀ as 1 : ℚ) * (355 / 113 : ℚ) - (cfConvNum a₀ as 1 : ℚ)| ≤
      |(99 : ℚ) * (355 / 113 : ℚ) - (311 : ℚ)| ∧
    cfConvDen a₀ as 1 < 106 ∧
    |(cfConvDen a₀ as 1 : ℚ) * (355 / 113 : ℚ) - (cfConvNum a₀ as 1 : ℚ)| <
      |(6 : ℚ) * (355 / 113 : ℚ) - (19 : ℚ)| := by
  obtain ⟨hlag1, hlag2⟩ := lagrange_best_approximation_rat (355 / 113)
  dsimp only
  refine ⟨hlag1 1 311 99
    (by simp only [ratCF_355_113, List.length_cons, List.length_nil]; decide)
    (by decide)
    (by simp only [ratCF_355_113, cfConvDen, cfConvState, List.drop_succ_cons, List.drop_zero];
        decide),
    (hlag2 1 333 106 le_rfl
      (by simp only [ratCF_355_113, List.length_cons, List.length_nil]; decide)
      (by decide)).left
      (by simp only [ratCF_355_113, cfConvNum, cfConvDen, cfConvState, List.drop_zero]; norm_num),
    (hlag2 1 19 6 le_rfl
      (by simp only [ratCF_355_113, List.length_cons, List.length_nil]; decide)
      (by decide)).right ?_ ?_⟩
  · simp only [ratCF_355_113, cfConvDen, cfConvState, List.drop_zero]; decide
  · simp only [ratCF_355_113, cfConvNum, cfConvDen, cfConvState, List.drop_zero]; norm_num

/-- Legendre's `1 / (2 q²)` criterion recovering convergent `22 / 7` of `355 / 113` and equality
sharpness at `1 / 2`. -/
example :
    (∃ k : ℕ, k ≤ (ratCF (355 / 113)).snd.length ∧
      cfConvNum (ratCF (355 / 113)).fst (ratCF (355 / 113)).snd k = 22 ∧
      cfConvDen (ratCF (355 / 113)).fst (ratCF (355 / 113)).snd k = 7) ∧
    ¬ ∃ k : ℕ, k ≤ (ratCF (1 / 2)).snd.length ∧
      cfConvNum (ratCF (1 / 2)).fst (ratCF (1 / 2)).snd k = 1 ∧
      cfConvDen (ratCF (1 / 2)).fst (ratCF (1 / 2)).snd k = 1 := by
  obtain ⟨hleg, _, hsharp⟩ := legendre_convergent_of_lt_inv_two_sq_and_sharp
  refine ⟨hleg (355 / 113) 22 7 (by decide) (by decide) (by norm_num), hsharp⟩

/-- Borel's two-convergent bound on `8 / 13` and sharpness witness for `C = 5 / 2 > 2`. -/
example :
    (∃ j ∈ ({0, 1} : Finset ℕ),
      |(8 / 13 : ℚ) - (cfConvNum (ratCF (8 / 13)).fst (ratCF (8 / 13)).snd j : ℚ) /
        (cfConvDen (ratCF (8 / 13)).fst (ratCF (8 / 13)).snd j : ℚ)| <
        (2 * (cfConvDen (ratCF (8 / 13)).fst (ratCF (8 / 13)).snd j : ℚ) ^ 2)⁻¹) ∧
    ∃ (r : ℚ) (k : ℕ),
      k + 1 < (ratCF r).snd.length ∧
      ∀ j ∈ ({k, k + 1} : Finset ℕ),
        ((5 / 2 : ℚ) * (cfConvDen (ratCF r).fst (ratCF r).snd j : ℚ) ^ 2)⁻¹ <
          |r - (cfConvNum (ratCF r).fst (ratCF r).snd j : ℚ) /
            (cfConvDen (ratCF r).fst (ratCF r).snd j : ℚ)| := by
  obtain ⟨hb1, hb2⟩ := borel_two_convergent_and_sharp
  obtain ⟨_, hlen8, _⟩ := lame_euclidSteps_fib_bound_and_sharp.right 4
  have h8_eq : ((Nat.fib 6 : ℚ) / (Nat.fib 7 : ℚ)) = (8 / 13 : ℚ) := by
    have hf6 : Nat.fib 6 = 8 := by decide
    have hf7 : Nat.fib 7 = 13 := by decide
    rw [hf6, hf7]; norm_num
  rw [h8_eq] at hlen8
  exact ⟨hb1 (8 / 13) 0 (by omega), hb2 (5 / 2) (by norm_num)⟩

/-- Hurwitz's three-convergent `5 (r - p / q)² q⁴ < 1` bound on `8 / 13` and sharpness witness for
`C = 6 > 5`. -/
example :
    (∃ j ∈ ({0, 1, 2} : Finset ℕ),
      5 * ((8 / 13 : ℚ) - (cfConvNum (ratCF (8 / 13)).fst (ratCF (8 / 13)).snd j : ℚ) /
        (cfConvDen (ratCF (8 / 13)).fst (ratCF (8 / 13)).snd j : ℚ)) ^ 2 *
        (cfConvDen (ratCF (8 / 13)).fst (ratCF (8 / 13)).snd j : ℚ) ^ 4 < 1) ∧
    ∃ (r : ℚ) (k : ℕ),
      k + 2 < (ratCF r).snd.length ∧
      ∀ j ∈ ({k, k + 1, k + 2} : Finset ℕ),
        1 < 6 * (r - (cfConvNum (ratCF r).fst (ratCF r).snd j : ℚ) /
          (cfConvDen (ratCF r).fst (ratCF r).snd j : ℚ)) ^ 2 *
          (cfConvDen (ratCF r).fst (ratCF r).snd j : ℚ) ^ 4 := by
  obtain ⟨hh1, hh2⟩ := hurwitz_three_convergent_five_and_sharp
  obtain ⟨_, hlen8, _⟩ := lame_euclidSteps_fib_bound_and_sharp.right 4
  have h8_eq : ((Nat.fib 6 : ℚ) / (Nat.fib 7 : ℚ)) = (8 / 13 : ℚ) := by
    have hf6 : Nat.fib 6 = 8 := by decide
    have hf7 : Nat.fib 7 = 13 := by decide
    rw [hf6, hf7]; norm_num
  rw [h8_eq] at hlen8
  exact ⟨hh1 (8 / 13) 0 (by omega), hh2 6 (by norm_num)⟩

/-! ### 3. Periodic `√D` (`D = 2, 3, 5, 7, 13, 34`) & Negative Pell (`p = 5, 13, 17`, `D = 34`) -/

private theorem sqrt_eq_helper (D s : ℕ) (h1 : s * s ≤ D) (h2 : D < (s + 1) * (s + 1)) :
    Nat.sqrt D = s :=
  le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)

private theorem not_isSquare_of_between (D s : ℕ) (h1 : s * s < D) (h2 : D < (s + 1) * (s + 1)) :
    ¬ IsSquare D := by
  rintro ⟨m, rfl⟩
  by_cases hms : m ≤ s
  · have hm2 : m * m ≤ s * s := Nat.mul_le_mul hms hms
    omega
  · have hsm : s + 1 ≤ m := by omega
    have hm2 : (s + 1) * (s + 1) ≤ m * m := Nat.mul_le_mul hsm hsm
    omega

/-- Exact `sqrtCFPeriod` and central palindrome checks across `D = 2, 3, 5, 7, 13, 34`. -/
example :
    sqrtCFPeriod 2 = 1 ∧
    sqrtCFPeriod 3 = 2 ∧
    sqrtCFPeriod 5 = 1 ∧
    sqrtCFPeriod 7 = 4 ∧
    sqrtCFPeriod 13 = 5 ∧
    sqrtCFPeriod 34 = 4 ∧
    sqrtCFQuot 34 1 = 1 ∧
    sqrtCFQuot 34 2 = 4 ∧
    sqrtCFQuot 34 3 = 1 ∧
    sqrtCFQuot 34 4 = 10 := by
  have hs2 : Nat.sqrt 2 = 1 := sqrt_eq_helper 2 1 (by decide) (by decide)
  have hs3 : Nat.sqrt 3 = 1 := sqrt_eq_helper 3 1 (by decide) (by decide)
  have hs5 : Nat.sqrt 5 = 2 := sqrt_eq_helper 5 2 (by decide) (by decide)
  have hs7 : Nat.sqrt 7 = 2 := sqrt_eq_helper 7 2 (by decide) (by decide)
  have hs13 : Nat.sqrt 13 = 3 := sqrt_eq_helper 13 3 (by decide) (by decide)
  have hs34 : Nat.sqrt 34 = 5 := sqrt_eq_helper 34 5 (by decide) (by decide)
  have hp2 : sqrtCFPeriod 2 = 1 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 2 : ℕ) = 3 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs2]; decide
  have hp3 : sqrtCFPeriod 3 = 2 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 3 : ℕ) = 4 + 1 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs3]; decide
  have hp5 : sqrtCFPeriod 5 = 1 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 5 : ℕ) = 9 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs5]; decide
  have hp7 : sqrtCFPeriod 7 = 4 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 7 : ℕ) = 10 + 1 + 1 + 1 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs7]; decide
  have hp13 : sqrtCFPeriod 13 = 5 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 13 : ℕ) = 21 + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs13]; decide
  have hp34 := negative_pell_prime_one_mod_four_and_hasse_thirty_four.right.right.left
  refine ⟨hp2, hp3, hp5, hp7, hp13, hp34, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [sqrtCFQuot, sqrtCFState, quadCFStep, hs34]; decide)

/-- Non-vacuous instantiation of `lagrange_sqrtCF_periodic_palindrome_and_norm` and
`lagrange_sqrtCF_fundamental_pell` across `D = 2, 3, 5, 7, 13, 34` (confirming fundamental Pell
`(35, 6)` for `D = 34`). -/
example :
    sqrtCFQuot 7 1 = sqrtCFQuot 7 3 ∧
    sqrtCFQuot 13 1 = sqrtCFQuot 13 4 ∧
    sqrtCFQuot 13 2 = sqrtCFQuot 13 3 ∧
    sqrtCFQuot 34 1 = sqrtCFQuot 34 3 ∧
    (sqrtCFConvNum 34 3).natAbs = 35 ∧
    sqrtCFConvDen 34 3 = 6 ∧
    ∀ x y : ℕ, 1 ≤ y → (x : ℤ) ^ 2 - 34 * (y : ℤ) ^ 2 = 1 → 35 ≤ x ∧ 6 ≤ y := by
  have hns7 : ¬ IsSquare 7 := not_isSquare_of_between 7 2 (by decide) (by decide)
  have hns13 : ¬ IsSquare 13 := not_isSquare_of_between 13 3 (by decide) (by decide)
  have hns34 : ¬ IsSquare 34 := not_isSquare_of_between 34 5 (by decide) (by decide)
  have hs7 : Nat.sqrt 7 = 2 := sqrt_eq_helper 7 2 (by decide) (by decide)
  have hs13 : Nat.sqrt 13 = 3 := sqrt_eq_helper 13 3 (by decide) (by decide)
  have hs34 : Nat.sqrt 34 = 5 := sqrt_eq_helper 34 5 (by decide) (by decide)
  have hp7 : sqrtCFPeriod 7 = 4 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 7 : ℕ) = 10 + 1 + 1 + 1 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs7]; decide
  have hp13 : sqrtCFPeriod 13 = 5 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 13 : ℕ) = 21 + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs13]; decide
  have hp34 := negative_pell_prime_one_mod_four_and_hasse_thirty_four.right.right.left
  have hl7 := lagrange_sqrtCF_periodic_palindrome_and_norm hns7
  have hl13 := lagrange_sqrtCF_periodic_palindrome_and_norm hns13
  have hl34 := lagrange_sqrtCF_periodic_palindrome_and_norm hns34
  have hpal7 := hl7.right.right.right.right.right.right.right.left
  have hpal13 := hl13.right.right.right.right.right.right.right.left
  have hpal34 := hl34.right.right.right.right.right.right.right.left
  have hf34 := lagrange_sqrtCF_fundamental_pell hns34
  dsimp only at hf34
  have hev4 : Even 4 := ⟨2, rfl⟩
  rw [hp34] at hf34
  simp only [hev4, ↓reduceIte] at hf34
  have hx34 : (sqrtCFConvNum 34 3).natAbs = 35 := by
    simp only [sqrtCFConvNum, sqrtCFConvState, sqrtCFQuot, sqrtCFState, quadCFStep, hs34]; decide
  have hy34 : sqrtCFConvDen 34 3 = 6 := by
    simp only [sqrtCFConvDen, sqrtCFConvState, sqrtCFQuot, sqrtCFState, quadCFStep, hs34]; decide
  refine ⟨?_, ?_, ?_, ?_, hx34, hy34, ?_⟩
  · have h := hpal7 1 le_rfl (by rw [hp7]; decide); rwa [hp7] at h
  · have h := hpal13 1 le_rfl (by rw [hp13]; decide); rwa [hp13] at h
  · have h := hpal13 2 (by decide) (by rw [hp13]; decide); rwa [hp13] at h
  · have h := hpal34 1 le_rfl (by rw [hp34]; decide); rwa [hp34] at h
  · intro x y hy hsol
    have hm := hf34.right.right.right x y hy hsol
    rwa [show 4 - 1 = 3 from rfl, hx34, hy34] at hm

/-- Negative Pell witnesses across primes `p = 5, 13, 17` (`p ≡ 1 (mod 4)`), `D = 2` (`(1, 1)`),
`q ≡ 3 (mod 4)` obstruction (`D = 3, 7`), and the `D = 34` Hasse counterexample. -/
example :
    (Odd (sqrtCFPeriod 5) ∧ ∃ x y : ℕ, (x : ℤ) ^ 2 - 5 * (y : ℤ) ^ 2 = -1) ∧
    (Odd (sqrtCFPeriod 13) ∧ ∃ x y : ℕ, (x : ℤ) ^ 2 - 13 * (y : ℤ) ^ 2 = -1) ∧
    (Odd (sqrtCFPeriod 17) ∧ ∃ x y : ℕ, (x : ℤ) ^ 2 - 17 * (y : ℤ) ^ 2 = -1) ∧
    ((sqrtCFConvNum 2 0).natAbs = 1 ∧ sqrtCFConvDen 2 0 = 1 ∧
      (1 : ℤ) ^ 2 - 2 * (1 : ℤ) ^ 2 = -1 ∧
      ∀ x y : ℕ, (x : ℤ) ^ 2 - 2 * (y : ℤ) ^ 2 = -1 → 1 ≤ x ∧ 1 ≤ y) ∧
    ((sqrtCFConvNum 13 4).natAbs = 18 ∧ sqrtCFConvDen 13 4 = 5 ∧
      ∀ x y : ℕ, (x : ℤ) ^ 2 - 13 * (y : ℤ) ^ 2 = -1 → 18 ≤ x ∧ 5 ≤ y) ∧
    (Even (sqrtCFPeriod 3) ∧ ¬ ∃ x y : ℕ, (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = -1) ∧
    (Even (sqrtCFPeriod 7) ∧ ¬ ∃ x y : ℕ, (x : ℤ) ^ 2 - 7 * (y : ℤ) ^ 2 = -1) ∧
    (¬ ∃ x y : ℤ, x ^ 2 - 34 * y ^ 2 = -1) ∧
    ((3 / 5 : ℚ) ^ 2 - 34 * (1 / 5 : ℚ) ^ 2 = -1) ∧
    (∃ x y : ℤ, (170 : ℤ) ∣ x ^ 2 - 34 * y ^ 2 + 1) := by
  obtain ⟨hp1, hq3, _, hno34, hrat34, hmod34⟩ :=
    negative_pell_prime_one_mod_four_and_hasse_thirty_four
  have hns2 : ¬ IsSquare 2 := not_isSquare_of_between 2 1 (by decide) (by decide)
  have hns3 : ¬ IsSquare 3 := not_isSquare_of_between 3 1 (by decide) (by decide)
  have hns7 : ¬ IsSquare 7 := not_isSquare_of_between 7 2 (by decide) (by decide)
  have hns13 : ¬ IsSquare 13 := not_isSquare_of_between 13 3 (by decide) (by decide)
  have hs2 : Nat.sqrt 2 = 1 := sqrt_eq_helper 2 1 (by decide) (by decide)
  have hs13 : Nat.sqrt 13 = 3 := sqrt_eq_helper 13 3 (by decide) (by decide)
  have hp2_1 : sqrtCFPeriod 2 = 1 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 2 : ℕ) = 3 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs2]; decide
  have hodd2 : Odd (sqrtCFPeriod 2) := by rw [hp2_1]; exact ⟨0, rfl⟩
  have hmin2 := (negative_pell_solvable_iff_odd_period hns2).right hodd2
  dsimp only at hmin2
  rw [hp2_1] at hmin2
  have hx2 : (sqrtCFConvNum 2 0).natAbs = 1 := by
    simp only [sqrtCFConvNum, sqrtCFConvState, hs2]; decide
  have hy2 : sqrtCFConvDen 2 0 = 1 := rfl
  have hp13_5 : sqrtCFPeriod 13 = 5 := by
    dsimp only [sqrtCFPeriod]
    rw [show (2 * 13 : ℕ) = 21 + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [sqrtCFPeriodLoop, quadCFStep, hs13]; decide
  have hodd13 : Odd (sqrtCFPeriod 13) := (hp1 13 (by norm_num) (by decide)).left
  have hmin13 := (negative_pell_solvable_iff_odd_period hns13).right hodd13
  dsimp only at hmin13
  rw [hp13_5] at hmin13
  have hx13 : (sqrtCFConvNum 13 4).natAbs = 18 := by
    simp only [sqrtCFConvNum, sqrtCFConvState, sqrtCFQuot, sqrtCFState, quadCFStep, hs13]; decide
  have hy13 : sqrtCFConvDen 13 4 = 5 := by
    simp only [sqrtCFConvDen, sqrtCFConvState, sqrtCFQuot, sqrtCFState, quadCFStep, hs13]; decide
  refine ⟨hp1 5 (by norm_num) (by decide),
    hp1 13 (by norm_num) (by decide),
    hp1 17 (by norm_num) (by decide),
    ⟨hx2, hy2, by decide, fun x y hs => by
      have hm := hmin2.right.right.right x y hs
      rwa [show 1 - 1 = 0 from rfl, hx2, hy2] at hm⟩,
    ⟨hx13, hy13, fun x y hs => by
      have hm := hmin13.right.right.right x y hs
      rwa [show 5 - 1 = 4 from rfl, hx13, hy13] at hm⟩,
    hq3 3 3 hns3 (by norm_num) (by decide) dvd_rfl,
    hq3 7 7 hns7 (by norm_num) (by decide) dvd_rfl,
    hno34, hrat34, hmod34 170 (by decide)⟩

/-! ### 4. Standard-Axiom Verification on Every Public Theorem (`11 / 11`) -/

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.existsUnique_canonical_ratCF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_canonical_ratCF

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.cfConv_det_coprime_sandwich_and_fib'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cfConv_det_coprime_sandwich_and_fib

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.lame_euclidSteps_fib_bound_and_sharp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lame_euclidSteps_fib_bound_and_sharp

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_best_approximation_rat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagrange_best_approximation_rat

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.legendre_convergent_of_lt_inv_two_sq_and_sharp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms legendre_convergent_of_lt_inv_two_sq_and_sharp

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.borel_two_convergent_and_sharp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borel_two_convergent_and_sharp

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.hurwitz_three_convergent_five_and_sharp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hurwitz_three_convergent_five_and_sharp

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_sqrtCF_periodic_palindrome_and_norm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagrange_sqrtCF_periodic_palindrome_and_norm

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_sqrtCF_fundamental_pell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagrange_sqrtCF_fundamental_pell

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.negative_pell_solvable_iff_odd_period'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negative_pell_solvable_iff_odd_period

/--
info: 'Cslib.NumberTheory.ContinuedFractionsAndNegPell.negative_pell_prime_one_mod_four_and_hasse_thirty_four'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms negative_pell_prime_one_mod_four_and_hasse_thirty_four

end CslibFrontierTests.ContinuedFractionsLegendreLagrangeAndNegativePell
