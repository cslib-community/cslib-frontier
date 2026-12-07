/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Automata.SeparatingWords.HornerUpperBound
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Tests for Sublinear Upper Bound on Horner and Universal-Start DFA Word Separation

Concrete non-vacuous witnesses and model-boundary checks exercising `VanishesMod`,
`vanishesMod_prime_iff_X_pow_sub_X_dvd`, `sum_totient_le_natDegree_of_vanishesMod` (including
[Tran2023], §3.3, Example 5, p. 250), `hornerSepDist_isBigO`, and `maxForallSepDist_isBigO`.
-/

open Asymptotics Cslib.Automata Filter Polynomial

namespace CslibFrontierTests.Computability.Automata.SeparatingWords.HornerUpperBound

-- Concrete positive witness for `vanishesMod_prime_iff_X_pow_sub_X_dvd` using the opaque
-- `binaryPoly` interface: `binaryPoly [true, false, false, false] - binaryPoly [false, false,
-- true, false] = X ^ 3 - X` vanishes modulo `p = 3 ≥ 1 + √4`.
example :
    VanishesMod (binaryPoly [true, false, false, false] -
      binaryPoly [false, false, true, false]) 3 := by
  have h1 : binaryPoly [true, false, false, false] = (X : ℤ[X]) ^ 3 := by
    change binaryPoly ((([true] ++ [false]) ++ [false]) ++ [false]) = _
    simp only [binaryPoly_append_singleton, binaryPoly_singleton, ↓reduceIte, Bool.false_eq_true]
    ring
  have h2 : binaryPoly [false, false, true, false] = (X : ℤ[X]) := by
    change binaryPoly ((([false] ++ [false]) ++ [true]) ++ [false]) = _
    simp only [binaryPoly_append_singleton, binaryPoly_singleton, ↓reduceIte, Bool.false_eq_true]
    ring
  refine (vanishesMod_prime_iff_X_pow_sub_X_dvd (n := 4) (p := 3) (by decide) ?_
    (abs_coeff_sub_binaryPoly_le_one _ _) ?_).mpr ⟨1, by rw [h1, h2]; ring⟩
  · exact (natDegree_sub_le _ _).trans
      (max_le ((natDegree_binaryPoly_le _).trans (by decide))
        ((natDegree_binaryPoly_le _).trans (by decide)))
  · have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num

-- Tran (2023), §3.3, Example 5 (p. 250): `P(X) = X^11 + X^9 - X^5 - X^3` has `natDegree = 11` and
-- `{-1, 0, 1}` coefficients; primes `5, 7 ≥ 1 + √11` satisfy `(X^p - X) ∣ P`, so `VanishesMod P 5`,
-- `VanishesMod P 7`, `∑ p ∈ {5, 7}, φ(p - 1) ≤ P.natDegree`, while `¬ VanishesMod P 11` (`x = 2`).
example :
    let P : ℤ[X] := X ^ 11 + X ^ 9 - X ^ 5 - X ^ 3
    VanishesMod P 5 ∧ VanishesMod P 7 ∧ ¬ VanishesMod P 11 ∧
      ∑ p ∈ ({5, 7} : Finset ℕ), Nat.totient (p - 1) ≤ P.natDegree := by
  intro P
  have hdeg : P.natDegree ≤ 11 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le 11)
        ((natDegree_X_pow_le 9).trans (by decide))))
      ((natDegree_X_pow_le 5).trans (by decide))))
      ((natDegree_X_pow_le 3).trans (by decide)))
  have hcoeff : ∀ j : ℕ, |P.coeff j| ≤ 1 := fun j ↦ by
    simp only [P, coeff_sub, coeff_add, coeff_X_pow]
    split_ifs <;> first | omega | norm_num
  have hsqrt11 : Real.sqrt (11 : ℝ) ≤ 4 := by
    calc Real.sqrt (11 : ℝ) ≤ Real.sqrt ((4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 4 := Real.sqrt_sq (by norm_num)
  have h5 : VanishesMod P 5 :=
    (vanishesMod_prime_iff_X_pow_sub_X_dvd (n := 11) (p := 5) (by decide) hdeg hcoeff
      (by norm_num; linarith)).mpr ⟨X ^ 6 + X ^ 4 + X ^ 2, by simp only [P]; ring⟩
  have h7 : VanishesMod P 7 :=
    (vanishesMod_prime_iff_X_pow_sub_X_dvd (n := 11) (p := 7) (by decide) hdeg hcoeff
      (by norm_num; linarith)).mpr ⟨X ^ 4 + X ^ 2, by simp only [P]; ring⟩
  have h11 : ¬ VanishesMod P 11 := fun h ↦ by
    have h2 := h 2
    simp only [P, eval_sub, eval_add, eval_pow, eval_X] at h2
    norm_num at h2
  have hPne : P ≠ 0 := fun h0 ↦ h11 fun x ↦ by simp [h0]
  have hsum := sum_totient_le_natDegree_of_vanishesMod hPne hcoeff ({5, 7} : Finset ℕ)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)
    (fun p hp ↦ by
      have hsq : Real.sqrt (P.natDegree : ℝ) ≤ Real.sqrt (11 : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hdeg)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> norm_num <;> linarith)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h5
      · exact h7)
  exact ⟨h5, h7, h11, hsum⟩

-- Model-boundary witness for `1 + √n ≤ p` in `vanishesMod_prime_iff_X_pow_sub_X_dvd`: for
-- `P = X ^ 2 + X` (`natDegree = 2`, `|coeff| ≤ 1`) and `p = 2 < 1 + √2`, `VanishesMod P 2` holds
-- yet `(X ^ 2 - X) ∤ P` in `ℤ[X]`.
example :
    VanishesMod (X ^ 2 + X : ℤ[X]) 2 ∧ ¬ ((X ^ 2 - X : ℤ[X]) ∣ (X ^ 2 + X : ℤ[X])) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [eval_add, eval_pow, eval_X]
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
  · rintro ⟨Q, hQ⟩
    have h1 := congrArg (eval (1 : ℤ)) hQ
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X] at h1
    norm_num at h1

-- End-to-end asymptotic check pairing the `Ω(√(n / log₂ n))` lower bound and the
-- `O(√n log n log log n)` upper bounds on `hornerSepDist` and `maxForallSepDist ℕ`.
example :
    ((fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.logb 2 (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (hornerSepDist n : ℝ))) ∧
    ((fun n : ℕ ↦ (hornerSepDist n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
    ((fun n : ℕ ↦ (maxForallSepDist ℕ n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
  ⟨hornerSepDist_isBigOmega, hornerSepDist_isBigO, maxForallSepDist_isBigO ℕ⟩

end CslibFrontierTests.Computability.Automata.SeparatingWords.HornerUpperBound
