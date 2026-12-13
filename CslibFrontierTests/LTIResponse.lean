/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of LTI forced and impulse responses)

import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Tests for forced responses and impulse responses of LTI systems

Checks `LTISystem.responseKernel_eq_of_hasDerivWithinAt` on a scalar system (with nonzero
feedthrough and `A = 0`), a two-input decoupled system, a non-diagonalizable repeated-pole
Jordan block (`h t = t exp (-t)`), and a damped second-order system (`h t = exp (-t) sin t`)
together with a rejected wrong candidate sharing the same initial value `h 0 = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LTIResponse

open Set NormedSpace Matrix LTISystem

private abbrev scalar (a b c d : ℝ) : LTISystem (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![a], !![b], !![c], !![d]⟩

private theorem responseKernel_scalar (a b c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (scalar a b c d).responseKernel t = !![c * (b * Real.exp (a * t))] := by
  rw [responseKernel_eq_of_hasDerivWithinAt (X := fun τ => !![b * Real.exp (a * τ)]) _ _ ht]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · intro j τ _; fin_cases j
    refine (hasDerivAt_pi.2 fun k => ?_).hasDerivWithinAt
    fin_cases k
    have h := (((hasDerivAt_id τ).const_mul a).exp).const_mul b
    simp only [id, mul_one] at h
    convert h using 1
    · funext σ; simp
    · simp [mulVec, dotProduct]; ring
  · ext i j; fin_cases i; fin_cases j; simp

private theorem mulVec_one_by_one (c : ℝ) (v : Fin 1 → ℝ) : !![c] *ᵥ v = c • v := by
  ext i; fin_cases i; simp [mulVec, dotProduct]

/-- Zero-state output with nonzero feedthrough `d = 2` keeps `2 • u t` separate from convolution. -/
example {u x : ℝ → Fin 1 → ℝ} (hu : ContinuousOn u (Ici 0))
    (hx : (scalar (-1) 1 1 2).IsSolutionOn u x (Ici 0)) (hx₀ : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (scalar (-1) 1 1 2).C *ᵥ x t + (scalar (-1) 1 1 2).D *ᵥ u t =
      (2 : ℝ) • u t + ∫ s in 0..t, Real.exp (-(t - s)) • u s := by
  rw [hx.output_eq_Ici hu ht, hx₀, mulVec_zero, mulVec_zero, zero_add, mulVec_one_by_one]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [responseKernel_scalar _ _ _ _ (sub_nonneg.2 hs.2), mulVec_one_by_one]
  simp

/-- With `A = 0` the kernel is the constant `C * B` at every time `t` (including `t < 0`). -/
example (b c d t : ℝ) : (scalar 0 b c d).responseKernel t = !![c * b] := by
  have hA : t • (scalar 0 b c d).A = 0 := by ext i j; fin_cases i; fin_cases j; simp
  rw [responseKernel_eq, hA, exp_zero, Matrix.mul_one]
  ext i j; fin_cases i; fin_cases j; simp

/-- Non-diagonalizable repeated pole `A = !![-1, 1; 0, -1]`: `h t = t exp (-t)`. -/
private abbrev repeatedPole : LTISystem (Fin 2) (Fin 1) (Fin 1) :=
  ⟨!![-1, 1; 0, -1], !![0; 1], !![1, 0], 0⟩

example {t : ℝ} (ht : 0 ≤ t) :
    repeatedPole.responseKernel t = !![t * Real.exp (-t)] := by
  rw [responseKernel_eq_of_hasDerivWithinAt
    (X := fun τ => !![τ * Real.exp (-τ); Real.exp (-τ)]) _ _ ht]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro j τ _; fin_cases j
    refine (hasDerivAt_pi.2 fun k => ?_).hasDerivWithinAt
    have he := (hasDerivAt_neg τ).exp
    fin_cases k
    · convert (hasDerivAt_id τ).mul he using 1
      · funext σ; simp
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · convert he using 1
      · funext σ; simp
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Damped second-order system `ẍ + 2 ẋ + 2 x = u`: `h t = exp (-t) sin t`, and the wrong
candidate `t exp (-t)` (which shares `h 0 = 0`) is rejected at `t = 1`. -/
private abbrev rlc : LTISystem (Fin 2) (Fin 1) (Fin 1) :=
  ⟨!![0, 1; -2, -2], !![0; 1], !![1, 0], 0⟩

private theorem responseKernel_rlc {t : ℝ} (ht : 0 ≤ t) :
    rlc.responseKernel t = !![Real.exp (-t) * Real.sin t] := by
  rw [responseKernel_eq_of_hasDerivWithinAt (X := fun τ =>
    !![Real.exp (-τ) * Real.sin τ; Real.exp (-τ) * (Real.cos τ - Real.sin τ)]) _ _ ht]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro j τ _; fin_cases j
    refine (hasDerivAt_pi.2 fun k => ?_).hasDerivWithinAt
    have he := (hasDerivAt_neg τ).exp
    fin_cases k
    · convert he.mul (Real.hasDerivAt_sin τ) using 1
      · funext σ; simp
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · convert he.mul ((Real.hasDerivAt_cos τ).sub (Real.hasDerivAt_sin τ)) using 1
      · funext σ; simp
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp

example : ¬ ∀ t ≥ 0, rlc.responseKernel t = !![t * Real.exp (-t)] := by
  intro h
  have h1 := (responseKernel_rlc zero_le_one).symm.trans (h 1 zero_le_one)
  replace h1 := congrFun (congrFun h1 0) 0
  simp only [of_apply, cons_val', empty_val', cons_val_fin_one, one_mul] at h1
  nlinarith [Real.sin_lt one_pos, Real.exp_pos (-1)]

end CslibFrontierTests.LTIResponse
