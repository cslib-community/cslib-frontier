/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `CslibFrontier/Foundations/Analysis/ODE/PeakGain.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import CslibFrontier.Foundations.Analysis.ODE.PeakGain

/-!
# The gain from one input entry to one output entry

Let two solutions of an LTI system `ẋ = A x + B u`, `y = C x + D u` start from the same state,
driven by inputs `u₀`, `u₁` that agree in every entry but `j` and differ there by at most `I`:
`|u₀ s j - u₁ s j| ≤ I` for `s ≥ 0`. If the kernel entry `h τ i j` is integrable on `(0, ∞)` and
the `(i, j)` gain is at most `ε`,

  `|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`,

with `h` the response kernel, then the outputs at `i` differ by at most `ε I` at every `t ≥ 0`
(`LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`). Only column `j` of `D` and of the
kernel matter, since the other entries of the inputs agree; the other kernel entries need not be
integrable.

The bound is first proved for zero-state outputs `D u t + ∫₀ᵗ h (t - s) u s ds`, for inputs
continuous on `[0, t]` that satisfy the hypotheses on `[0, t]`
(`LTISystem.abs_zeroStateOutput_sub_apply_le_of_single`), the form in which a checked circuit
realization states its response. The convolution bound is `abs_intervalIntegral_mul_le`.

## Main results

* `LTISystem.abs_zeroStateOutput_sub_apply_le_of_single`: the bound for zero-state outputs.
* `LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`: the bound for solutions from the
  same state.
-/

public section

open Set Matrix MeasureTheory

namespace LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  {S : LTISystem n m p} {u₀ u₁ : ℝ → m → ℝ} {x₀ x₁ : ℝ → n → ℝ} {j : m}

/-- **Gain from one input entry, for zero-state outputs.** For inputs `u₀`, `u₁` continuous on
`[0, t]` that agree there in every entry but `j`, with `|u₀ s j - u₁ s j| ≤ I` on `[0, t]`, the
zero-state outputs `D u t + ∫₀ᵗ h (t - s) u s ds` at `i` differ by at most `ε I`, when the kernel
entry `h τ i j` is integrable on `(0, ∞)` and `|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`. -/
theorem abs_zeroStateOutput_sub_apply_le_of_single [Fintype p] {t : ℝ} (ht : 0 ≤ t)
    (hu₀ : ContinuousOn u₀ (Icc 0 t)) (hu₁ : ContinuousOn u₁ (Icc 0 t))
    (hj : ∀ s ∈ Icc 0 t, ∀ j', j' ≠ j → u₀ s j' = u₁ s j') {I : ℝ}
    (hI : ∀ s ∈ Icc 0 t, |u₀ s j - u₁ s j| ≤ I) (i : p)
    (hi : IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0)) {ε : ℝ}
    (hε : |S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j| ≤ ε) :
    |(S.D *ᵥ u₀ t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₀ s) i -
        (S.D *ᵥ u₁ t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₁ s) i| ≤ ε * I := by
  set w : ℝ → ℝ := fun s => u₀ s j - u₁ s j
  have hI0 : 0 ≤ I := (abs_nonneg _).trans (hI 0 ⟨le_rfl, ht⟩)
  have hw : ContinuousOn w (Icc 0 t) :=
    ((continuous_apply j).comp_continuousOn hu₀).sub ((continuous_apply j).comp_continuousOn hu₁)
  -- only column `j` of a matrix sees the difference of the inputs
  have hcol : ∀ (M : Matrix p m ℝ) s, s ∈ Icc 0 t →
      (M *ᵥ u₀ s) i - (M *ᵥ u₁ s) i = M i j * w s := by
    intro M s hs
    rw [← Pi.sub_apply, ← mulVec_sub]
    simp only [mulVec, dotProduct, Pi.sub_apply]
    rw [Finset.sum_eq_single j (fun j' _ hj' => by rw [hj s hs j' hj', sub_self, mul_zero])
      (by simp)]
  have hK : Continuous fun s => S.responseKernel (t - s) := continuous_pi fun a =>
    continuous_pi fun b =>
      (S.continuous_responseKernel_apply a b).comp (continuous_const.sub continuous_id)
  have hvec : ∀ {u : ℝ → m → ℝ}, ContinuousOn u (Icc 0 t) →
      IntervalIntegrable (fun s => S.responseKernel (t - s) *ᵥ u s) volume 0 t := fun hu =>
    ContinuousOn.intervalIntegrable_of_Icc ht (continuousOn_iff_continuous_domRestrict.mpr
      (hK.continuousOn.domRestrict.matrix_mulVec hu.domRestrict))
  have hconv : (∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₀ s) i -
      (∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₁ s) i =
        ∫ s in 0..t, S.responseKernel (t - s) i j * w s := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p => ℝ) i).intervalIntegral_comp_comm
      ((hvec hu₀).sub (hvec hu₁))
    simp only [ContinuousLinearMap.proj_apply] at h
    rw [← Pi.sub_apply, ← intervalIntegral.integral_sub (hvec hu₀) (hvec hu₁), ← h]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    exact hcol _ s hs
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, hcol S.D t ⟨ht, le_rfl⟩, hconv]
  refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hε hI0))
  rw [add_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hI t ⟨ht, le_rfl⟩) (abs_nonneg _))
    (abs_intervalIntegral_mul_le ht (S.continuous_responseKernel_apply i j).continuousOn
      (hw.intervalIntegrable_of_Icc ht) hI hi.abs)

/-- **Gain from one input entry.** Let `x₀`, `x₁` solve the state equation on `[0, ∞)` for inputs
`u₀`, `u₁` continuous there, from the same state. If the inputs agree in every entry but `j`,
`|u₀ s j - u₁ s j| ≤ I` for `s ≥ 0`, the kernel entry `h τ i j` is integrable on `(0, ∞)` and
`|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`, then the outputs at `i` differ by at most `ε I` at every
`t ≥ 0`. -/
theorem IsSolutionOn.abs_output_sub_apply_le_of_single [Finite p]
    (hx₀ : S.IsSolutionOn u₀ x₀ (Ici 0)) (hx₁ : S.IsSolutionOn u₁ x₁ (Ici 0))
    (hu₀ : ContinuousOn u₀ (Ici 0)) (hu₁ : ContinuousOn u₁ (Ici 0)) (h₀ : x₀ 0 = x₁ 0)
    (hj : ∀ s, 0 ≤ s → ∀ j', j' ≠ j → u₀ s j' = u₁ s j') {I : ℝ}
    (hI : ∀ s, 0 ≤ s → |u₀ s j - u₁ s j| ≤ I) (i : p)
    (hi : IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0)) {ε : ℝ}
    (hε : |S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j| ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    |(S.C *ᵥ x₀ t + S.D *ᵥ u₀ t) i - (S.C *ᵥ x₁ t + S.D *ᵥ u₁ t) i| ≤ ε * I := by
  have := Fintype.ofFinite p
  rw [hx₀.output_eq_Ici hu₀ ht, hx₁.output_eq_Ici hu₁ ht, h₀, add_assoc, add_assoc]
  simp only [Pi.add_apply]
  rw [add_sub_add_left_eq_sub]
  exact abs_zeroStateOutput_sub_apply_le_of_single ht (hu₀.mono Icc_subset_Ici_self)
    (hu₁.mono Icc_subset_Ici_self) (fun s hs => hj s hs.1) (fun s hs => hI s hs.1) i hi hε

end LTISystem
