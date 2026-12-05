/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `CslibFrontier/Foundations/Analysis/ODE/PeakGain.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.PeakGain

/-!
# The gain from one input entry to one output entry

Let two solutions of an LTI system `ẋ = A x + B u`, `y = C x + D u` start from the same state,
driven by inputs `u₀`, `u₁` that agree in every entry but `j` and differ there by at most `I`:
`|u₀ s j - u₁ s j| ≤ I` for `s ≥ 0`. If the kernel entries `h τ i j'` are integrable on `(0, ∞)`
and the `(i, j)` gain is at most `ε`,

  `|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`,

with `h` the response kernel, then the outputs at `i` differ by at most `ε I` at every `t ≥ 0`
(`LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`). This is the peak gain bound
`LTISystem.IsSolutionOn.abs_output_sub_apply_le` with the input bound `I` at `j` and `0`
elsewhere.

The same bound holds for zero-state outputs `D u t + ∫₀ᵗ h (t - s) u s ds`
(`LTISystem.abs_zeroStateOutput_sub_apply_le_of_single`), the form in which a checked circuit
realization states its response.

## Main results

* `LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`: the output difference bound.
* `LTISystem.abs_zeroStateOutput_sub_apply_le_of_single`: the same for zero-state outputs.
-/

public section

open Set Matrix MeasureTheory

namespace LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {S : LTISystem n m p} {u₀ u₁ : ℝ → m → ℝ} {x₀ x₁ : ℝ → n → ℝ} {j : m}

/-- **Gain from one input entry.** Let `x₀`, `x₁` solve the state equation on `[0, ∞)` for inputs
`u₀`, `u₁` continuous there, from the same state. If the inputs agree in every entry but `j`,
`|u₀ s j - u₁ s j| ≤ I` for `s ≥ 0`, the kernel entries `h τ i j'` are integrable on `(0, ∞)` and
`|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`, then the outputs at `i` differ by at most `ε I` at every
`t ≥ 0`. -/
theorem IsSolutionOn.abs_output_sub_apply_le_of_single [Finite p]
    (hx₀ : S.IsSolutionOn u₀ x₀ (Ici 0)) (hx₁ : S.IsSolutionOn u₁ x₁ (Ici 0))
    (hu₀ : ContinuousOn u₀ (Ici 0)) (hu₁ : ContinuousOn u₁ (Ici 0)) (h₀ : x₀ 0 = x₁ 0)
    (hj : ∀ s, 0 ≤ s → ∀ j', j' ≠ j → u₀ s j' = u₁ s j') {I : ℝ}
    (hI : ∀ s, 0 ≤ s → |u₀ s j - u₁ s j| ≤ I) (i : p)
    (hi : ∀ j', IntegrableOn (fun τ => S.responseKernel τ i j') (Ioi 0)) {ε : ℝ}
    (hε : |S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j| ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    |(S.C *ᵥ x₀ t + S.D *ᵥ u₀ t) i - (S.C *ᵥ x₁ t + S.D *ᵥ u₁ t) i| ≤ ε * I := by
  classical
  have hI0 : 0 ≤ I := (abs_nonneg _).trans (hI 0 le_rfl)
  refine (hx₀.abs_output_sub_apply_le hx₁ hu₀ hu₁ h₀ (U := fun j' => if j' = j then I else 0)
    (fun s hs j' => ?_) i hi ht).trans ?_
  · split_ifs with h
    · subst h
      exact hI s hs
    · simp [hj s hs j' h]
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_le_mul_of_nonneg_right hε hI0

/-- The zero-state output of an input continuous on `[0, ∞)` is the output at `t ≥ 0` of the
solution started at rest. -/
private theorem exists_zeroStateOutput_eq [Fintype p] {u : ℝ → m → ℝ}
    (hu : ContinuousOn u (Ici 0)) :
    ∃ x, S.IsSolutionOn u x (Ici 0) ∧ x 0 = 0 ∧ ∀ t, 0 ≤ t →
      S.D *ᵥ u t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u s = S.C *ᵥ x t + S.D *ᵥ u t := by
  have hx := S.isSolutionOn_Ici 0 hu
  have h0 : (fun t => NormedSpace.exp (t • S.A) *ᵥ (0 : n → ℝ) +
      ∫ s in 0..t, NormedSpace.exp ((t - s) • S.A) *ᵥ (S.B *ᵥ u s)) 0 = 0 := by simp
  refine ⟨_, hx, h0, fun t ht => ?_⟩
  rw [hx.output_eq_Ici hu ht]
  simp

/-- **Gain from one input entry, for zero-state outputs.** For inputs `u₀`, `u₁` continuous on
`[0, ∞)` that agree in every entry but `j`, with `|u₀ s j - u₁ s j| ≤ I` for `s ≥ 0`, the
zero-state outputs `D u t + ∫₀ᵗ h (t - s) u s ds` at `i` differ by at most `ε I` at every
`t ≥ 0`, when the kernel entries `h τ i j'` are integrable on `(0, ∞)` and
`|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`. -/
theorem abs_zeroStateOutput_sub_apply_le_of_single [Fintype p] (hu₀ : ContinuousOn u₀ (Ici 0))
    (hu₁ : ContinuousOn u₁ (Ici 0)) (hj : ∀ s, 0 ≤ s → ∀ j', j' ≠ j → u₀ s j' = u₁ s j')
    {I : ℝ} (hI : ∀ s, 0 ≤ s → |u₀ s j - u₁ s j| ≤ I) (i : p)
    (hi : ∀ j', IntegrableOn (fun τ => S.responseKernel τ i j') (Ioi 0)) {ε : ℝ}
    (hε : |S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j| ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    |(S.D *ᵥ u₀ t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₀ s) i -
        (S.D *ᵥ u₁ t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₁ s) i| ≤ ε * I := by
  obtain ⟨x₀, hx₀, h₀, e₀⟩ := exists_zeroStateOutput_eq (S := S) hu₀
  obtain ⟨x₁, hx₁, h₁, e₁⟩ := exists_zeroStateOutput_eq (S := S) hu₁
  rw [e₀ t ht, e₁ t ht]
  exact hx₀.abs_output_sub_apply_le_of_single hx₁ hu₀ hu₁ (h₀.trans h₁.symm) hj hI i hi hε ht

end LTISystem
