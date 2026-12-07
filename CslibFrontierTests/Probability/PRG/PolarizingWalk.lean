/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.PRG.PolarizingWalk
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Tests for polarizing random walk PRG

Concrete evaluations of `multilinearExt`, `polarizingStep`, `roundSign`, `fourierLevelL1`, a
non-vacuous instantiation of `fools_polarizingWalk_of_isSmallBias` with `ε = 1 / 2 < 1`, and a
negative witness where `Fools` fails at `ε = 1 / 2`.
-/

namespace Cslib.Probability.PolarizingWalkTests

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PolarizingWalk
open scoped BigOperators

example (x : BitString 1) :
    multilinearExt (fun y : BitString 1 => signVal (y 0)) (fun i => signVal (x i)) =
      signVal (x 0) :=
  multilinearExt_signVal (fun y : BitString 1 => signVal (y 0)) x

example :
    multilinearExt (fun y : BitString 1 => signVal (y 0)) 0 =
      𝔼 x : BitString 1, signVal (x 0) :=
  multilinearExt_zero (fun y : BitString 1 => signVal (y 0))

example (y : Fin 1 → ℝ) :
    multilinearExt (fun x : BitString 1 => signVal (x 0)) y =
      MvPolynomial.eval (fun i => (1 - y i) / 2)
        (multilinearExtension (fun x : BitString 1 => signVal (x 0))) :=
  multilinearExt_eq_eval_multilinearExtension _ y

example :
    polarizingStep (1 / 2 : ℝ) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => false) 0 = 1 / 2 := by
  simp [polarizingStep]

example : roundSign (fun _ : Fin 1 => (-1 / 4 : ℝ)) 0 = true := by
  norm_num [roundSign]

/-- Non-vacuous instantiation of `fools_polarizingWalk_of_isSmallBias` at `ε = 1 / 2 < 1` on a
1-bit dictator function. -/
example :
    Fools ((PMF.uniformOfFintype (Fin 100 → BitString 1)).map
      (polarizingWalk (1 / (2 * (1 : ℝ))) (fun _ x => x))) (1 / 2)
      (fun x : BitString 1 => signVal (x 0)) := by
  apply fools_polarizingWalk_of_isSmallBias (n := 1) (m := 100) (σ := BitString 1) (B := 1)
    (t := 1) (ε := 1 / 2) (γ := 0) (fun x => by simp) (by norm_num) le_rfl (by norm_num)
    (by norm_num)
  · norm_num
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    linarith [Real.log_two_lt_d9]
  · norm_num
  · norm_num
  · norm_num
  · intro _ S hS
    rw [show (fun x : BitString 1 => x) = id from rfl, PMF.map_id, bias_uniformOfFintype]
    simp [hS.ne_empty]
  · intro ρ k hk
    have hcoeff (S : Finset (Fin 1)) :
        |fourierCoeff ((fun x : BitString 1 => signVal (x 0)) ∘ ρ.fill) S| ≤ 1 := by
      refine (abs_fourierCoeff_le_expect_abs _ _).trans_eq ?_
      simp
    have hcard : ∀ S : Finset (Fin 1), #S = k → S = {0} := by
      intro S hS
      have hle : #S ≤ 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 1)
      have hk1 : k = 1 := by omega
      subst hk1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      fin_cases i
      rfl
    calc fourierLevelL1 ((fun x : BitString 1 => signVal (x 0)) ∘ ρ.fill) k
        ≤ ∑ _ ∈ Finset.univ.filter (fun S : Finset (Fin 1) => #S = k), (1 : ℝ) :=
          Finset.sum_le_sum fun S _ => hcoeff S
      _ ≤ 1 * 1 ^ k := by
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : (Finset.univ.filter fun S : Finset (Fin 1) => #S = k) ⊆ {{0}} := by
            intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            simp [hcard S hS]
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)

/-- Negative witness: the constant-false point mass does not `(1 / 2)`-fool the 1-bit dictator
function (expectation `1` vs uniform expectation `0`). -/
example :
    ¬ Fools (PMF.pure (fun _ : Fin 1 => false)) (1 / 2)
      (fun x : BitString 1 => signVal (x 0)) := by
  intro hf
  rw [Fools] at hf
  have h1 :
      ∑ x : BitString 1, ((PMF.pure (fun _ : Fin 1 => false)) x).toReal * signVal (x 0) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
    · simp
    · intro x _ hx
      simp [PMF.pure_apply, hx]
    · intro h
      exact absurd (mem_univ _) h
  have h2 : 𝔼 x : BitString 1, signVal (x 0) = 0 := by
    have h : (fun x : BitString 1 => signVal (x 0)) = chi ℝ ({0} : Finset (Fin 1)) :=
      funext fun x => (chi_singleton (0 : Fin 1) x).symm
    rw [h, expect_chi]
    simp
  rw [h1, h2] at hf
  norm_num at hf

end Cslib.Probability.PolarizingWalkTests
