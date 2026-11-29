/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of Lerch's theorem)

import CslibFrontier.Foundations.Analysis.LaplaceTransform.Uniqueness
import CslibFrontier.Foundations.Analysis.ODE.LaplaceTransferFunction

/-! # Tests for Lerch's uniqueness theorem

A `module` client using the public statements only.

* Two concrete functions: the causal convolution `exp (-t) ∗ exp (-t)` equals `t exp (-t)` almost
  everywhere on `(0, ∞)`, because both have transform `1 / (s + 1) ^ 2` on `s > -1`; and the
  continuous form identifies `exp (-t)` with any continuous function of exponential order with
  transform `1 / (s + 1)`.
* Lerch's theorem needs only an arithmetic progression: a function whose transform converges
  at `1` and vanishes at `1, 3, 5, …` is `0` a.e.
* The RC circuit with time constant `τ`, in two realizations: `A = -1/τ`, `B = 1/τ`, `C = 1`
  (as in `CslibFrontierTests.LaplaceTransform`) and `A = -1/τ`, `B = 1`, `C = 1/τ`. They have
  the same transfer function `1 / (τ s + 1)`, hence the same impulse response and the same
  zero-state output for every continuous input.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LaplaceUniqueness

open Set Matrix MeasureTheory

/-! ### Two concrete functions -/

/-- `exp (-t)` has a convergent transform on `re s > -1`. -/
theorem laplaceConvergent_exp_neg' {s : ℂ} (hs : -1 < s.re) :
    LaplaceConvergent (fun t : ℝ => Complex.exp (-1 * t)) s :=
  laplaceConvergent_cexp (by simpa using hs)

/-- `laplace (exp (-t)) s = 1 / (s + 1)` on `re s > -1`. -/
theorem laplace_exp_neg' {s : ℂ} (hs : -1 < s.re) :
    laplace (fun t : ℝ => Complex.exp (-1 * t)) s = 1 / (s + 1) := by
  rw [laplace_cexp (by simpa using hs), sub_neg_eq_add]

/-- **The convolution `exp (-t) ∗ exp (-t)` is `t exp (-t)`**, a.e. on `(0, ∞)`, recovered from
the two transforms by Lerch's theorem. -/
example : causalConvolution (ContinuousLinearMap.mul ℂ ℂ) (fun t : ℝ => Complex.exp (-1 * t))
      (fun t : ℝ => Complex.exp (-1 * t)) =ᵐ[volume.restrict (Ioi 0)]
    fun t : ℝ => (t : ℂ) * Complex.exp (-1 * t) := by
  have hc : ∀ {s : ℂ}, -1 < s.re → LaplaceConvergent (causalConvolution
      (ContinuousLinearMap.mul ℂ ℂ) (fun t : ℝ => Complex.exp (-1 * t))
      (fun t : ℝ => Complex.exp (-1 * t))) s := fun hs =>
    laplaceConvergent_causalConvolution _ (laplaceConvergent_exp_neg' hs)
      (laplaceConvergent_exp_neg' hs)
  have hm : ∀ {s : ℂ}, -1 < s.re →
      LaplaceConvergent (fun t : ℝ => (t : ℂ) * Complex.exp (-1 * t)) s := fun hs => by
    exact laplaceConvergent_mul_cexp (by simpa using hs)
  refine ae_eq_of_laplace_eq (σ := -1 / 2) (hc (by simp; norm_num)) (hm (by simp; norm_num))
    fun s hs => ?_
  have hs' : -1 < (s : ℂ).re := by simp; linarith
  rw [laplace_causalConvolution _ (laplaceConvergent_exp_neg' hs')
      (laplaceConvergent_exp_neg' hs'), ContinuousLinearMap.mul_apply', laplace_exp_neg' hs',
    laplace_mul_cexp (by simpa using hs'), sub_neg_eq_add, div_mul_div_comm, one_mul, sq]

/-- **Identification by the continuous form.** A function continuous on `[0, ∞)`, bounded by
`M exp (-t)`, with transform `1 / (s + 1)` at every real `s > -1`, is `exp (-t)` on `[0, ∞)`. -/
example {f : ℝ → ℂ} {M : ℝ} (hf : ContinuousOn f (Ici 0))
    (hM : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ M * Real.exp (-1 * t))
    (hL : ∀ s : ℝ, -1 < s → laplace f s = 1 / (s + 1)) :
    EqOn f (fun t : ℝ => Complex.exp (-1 * t)) (Ici 0) :=
  eqOn_of_laplace_eq_of_norm_le_exp hf (Continuous.continuousOn (by fun_prop)) hM
    (fun t _ => by rw [one_mul, Complex.norm_exp]; simp) fun s hs => by
      rw [hL s hs, laplace_exp_neg' (by simpa using hs)]

/-! ### Arithmetic progressions -/

/-- A function whose transform converges at `1` and vanishes at `1 + 2 n` is `0` a.e. -/
example {f : ℝ → ℂ} (hf : LaplaceConvergent f 1) (h : ∀ n : ℕ, laplace f (1 + n * 2) = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 :=
  ae_eq_zero_of_laplace_add_nat_mul_eq_zero (l := 2) two_pos hf fun n => by
    simpa using h n

/-! ### The RC circuit -/

/-- The RC circuit with time constant `τ`, gain `1/τ` in `B`. -/
noncomputable abbrev rc (τ : ℝ) : LTISystem (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![-τ⁻¹], !![τ⁻¹], !![1], !![0]⟩

/-- A second realization of the RC transfer function, with the gain `1/τ` moved from `B` to
`C`. -/
noncomputable abbrev rc' (τ : ℝ) : LTISystem (Fin 1) (Fin 1) (Fin 1) :=
  ⟨!![-τ⁻¹], !![1], !![τ⁻¹], !![0]⟩

/-- The two RC realizations have the same transfer function. -/
theorem transferFunction_rc' (τ : ℝ) (s : ℂ) :
    (rc' τ).transferFunction s = (rc τ).transferFunction s := by
  unfold LTISystem.transferFunction
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]
  ring

/-- **The RC circuit, impulse response.** The two realizations have the same response kernel on
`[0, ∞)`, recovered from their transfer functions by Lerch's theorem. -/
example (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) : (rc τ).responseKernel t = (rc' τ).responseKernel t :=
  LTISystem.responseKernel_eq_of_transferFunction_eq (ω := 0)
    (fun s _ => (transferFunction_rc' τ s).symm) ht

/-- **The RC circuit, zero-state response.** For every continuous input, the two realizations
started at rest have the same output on `[0, ∞)`. -/
example (τ : ℝ) {u : ℝ → Fin 1 → ℝ} {x x' : ℝ → Fin 1 → ℝ}
    (hx : (rc τ).IsSolutionOn u x (Ici 0)) (hx₀ : x 0 = 0)
    (hx' : (rc' τ).IsSolutionOn u x' (Ici 0)) (hx'₀ : x' 0 = 0) (hu : ContinuousOn u (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (rc τ).C *ᵥ x t + (rc τ).D *ᵥ u t = (rc' τ).C *ᵥ x' t + (rc' τ).D *ᵥ u t :=
  hx.output_eq_of_transferFunction_eq (ω := 0) (fun s _ => (transferFunction_rc' τ s).symm)
    hx₀ hx' hx'₀ hu ht

end CslibFrontierTests.LaplaceUniqueness
