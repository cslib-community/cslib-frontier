/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `CslibFrontier/Foundations/Analysis/ODE/PeakGain.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.PeakGain
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The gain from one input entry to one output entry

Let two solutions of an LTI system `ẋ = A x + B u`, `y = C x + D u` start from the same state,
driven by inputs `u₀`, `u₁` that agree in every entry but `j` and differ there by at most `I`:
`|u₀ s j - u₁ s j| ≤ I` for `s ≥ 0`. If the `(i, j)` gain is at most `ε`,

  `|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`,

with `h` the response kernel, then the outputs at `i` differ by at most `ε I` at every `t ≥ 0`
(`LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`). Only the `(i, j)` entry of the
kernel needs to be integrable: the other inputs do not enter the difference. This is the peak gain
bound of `LTISystem.IsSolutionOn.abs_output_sub_apply_le` for the system in which only input `j`
is connected.

The same bound holds for zero-state outputs `D u t + ∫₀ᵗ h (t - s) u s ds`
(`LTISystem.abs_zeroStateOutput_sub_apply_le_of_single`), the form in which a checked circuit
realization states its response, and for the outputs sampled at `d` times: their squared
differences sum to at most `d (ε I)²` (`LTISystem.IsSolutionOn.sum_sq_output_sub_le_of_single`).

## Main results

* `LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`: the output difference bound.
* `LTISystem.abs_zeroStateOutput_sub_apply_le_of_single`: the same for zero-state outputs.
* `LTISystem.IsSolutionOn.sum_sq_output_sub_le_of_single`: the sampled form.
-/

public section

open Set Matrix MeasureTheory

namespace LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- `S` with only input `j` connected: the input and feedthrough matrices keep column `j`. -/
private noncomputable def onlyInput [DecidableEq m] (S : LTISystem n m p) (j : m) :
    LTISystem n m p :=
  { S with B := S.B * diagonal (Pi.single j (1 : ℝ))
           D := S.D * diagonal (Pi.single j (1 : ℝ)) }

omit [DecidableEq n] in
private theorem diagonal_single_mulVec [DecidableEq m] {j : m} {w : m → ℝ}
    (hw : ∀ j', j' ≠ j → w j' = 0) :
    diagonal (Pi.single j (1 : ℝ)) *ᵥ w = w := by
  funext j'
  by_cases h : j' = j
  · subst h
    simp [mulVec_diagonal]
  · simp [mulVec_diagonal, h, hw j' h]

variable {S : LTISystem n m p} {u₀ u₁ : ℝ → m → ℝ} {x₀ x₁ : ℝ → n → ℝ} {j : m}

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
  classical
  have hI0 : 0 ≤ I := (abs_nonneg _).trans (hI 0 le_rfl)
  have hw : ∀ s, 0 ≤ s → diagonal (Pi.single j (1 : ℝ)) *ᵥ (u₀ s - u₁ s) = u₀ s - u₁ s :=
    fun s hs => diagonal_single_mulVec fun j' h => by simp [hj s hs j' h]
  have hk : ∀ τ, (S.onlyInput j).responseKernel τ =
      S.responseKernel τ * diagonal (Pi.single j (1 : ℝ)) := fun τ => by
    simp only [responseKernel_eq, onlyInput, Matrix.mul_assoc]
  have hB : ∀ s, 0 ≤ s → (S.onlyInput j).B *ᵥ (u₀ - u₁) s = S.B *ᵥ (u₀ s - u₁ s) :=
    fun s hs => by simp only [onlyInput, Pi.sub_apply, ← mulVec_mulVec, hw s hs]
  have hD : ∀ s, 0 ≤ s → (S.onlyInput j).D *ᵥ (u₀ - u₁) s = S.D *ᵥ (u₀ s - u₁ s) :=
    fun s hs => by simp only [onlyInput, Pi.sub_apply, ← mulVec_mulVec, hw s hs]
  have hsol : (S.onlyInput j).IsSolutionOn (u₀ - u₁) (x₀ - x₁) (Ici 0) := fun s hs => by
    have h := HasDerivWithinAt.sub (hx₀ s hs) (hx₁ s hs)
    rwa [show S.A *ᵥ x₀ s + S.B *ᵥ u₀ s - (S.A *ᵥ x₁ s + S.B *ᵥ u₁ s) =
        S.A *ᵥ (x₀ - x₁) s + (S.onlyInput j).B *ᵥ (u₀ - u₁) s by
      rw [hB s hs]; simp only [Pi.sub_apply, mulVec_sub]; abel] at h
  have hb := hsol.abs_output_apply_le (hu₀.sub hu₁) (by simp [h₀]) (U := fun _ => I)
    (fun s hs j' => by
      by_cases h : j' = j
      · subst h; exact hI s hs
      · simpa [hj s hs j' h] using hI0) i
    (fun j' => by
      simp only [hk, mul_diagonal]
      by_cases h : j' = j
      · subst h; simpa using hi
      · simp [h])
    ht
  have hsum : ∑ j', (|(S.onlyInput j).D i j'| +
      ∫ τ in Ioi 0, |(S.onlyInput j).responseKernel τ i j'|) * I =
      (|S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j|) * I := by
    rw [Finset.sum_eq_single j (fun j' _ h => by
      simp only [hk, mul_diagonal]
      simp [onlyInput, h]) (by simp)]
    simp only [hk, mul_diagonal]
    simp [onlyInput]
  have hy : ((S.onlyInput j).C *ᵥ (x₀ - x₁) t + (S.onlyInput j).D *ᵥ (u₀ - u₁) t) i =
      (S.C *ᵥ x₀ t + S.D *ᵥ u₀ t) i - (S.C *ᵥ x₁ t + S.D *ᵥ u₁ t) i := by
    rw [hD t ht]
    simp only [onlyInput, Pi.sub_apply, mulVec_sub, Pi.add_apply]
    ring
  rw [← hy]
  exact (hb.trans_eq hsum).trans (mul_le_mul_of_nonneg_right hε hI0)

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
`t ≥ 0`, when `h τ i j` is integrable on `(0, ∞)` and `|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`. -/
theorem abs_zeroStateOutput_sub_apply_le_of_single [Fintype p] (hu₀ : ContinuousOn u₀ (Ici 0))
    (hu₁ : ContinuousOn u₁ (Ici 0)) (hj : ∀ s, 0 ≤ s → ∀ j', j' ≠ j → u₀ s j' = u₁ s j')
    {I : ℝ} (hI : ∀ s, 0 ≤ s → |u₀ s j - u₁ s j| ≤ I) (i : p)
    (hi : IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0)) {ε : ℝ}
    (hε : |S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j| ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    |(S.D *ᵥ u₀ t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₀ s) i -
        (S.D *ᵥ u₁ t + ∫ s in 0..t, S.responseKernel (t - s) *ᵥ u₁ s) i| ≤ ε * I := by
  obtain ⟨x₀, hx₀, h₀, e₀⟩ := exists_zeroStateOutput_eq (S := S) hu₀
  obtain ⟨x₁, hx₁, h₁, e₁⟩ := exists_zeroStateOutput_eq (S := S) hu₁
  rw [e₀ t ht, e₁ t ht]
  exact hx₀.abs_output_sub_apply_le_of_single hx₁ hu₀ hu₁ (h₀.trans h₁.symm) hj hI i hi hε ht

/-- **Sampled outputs.** In the setting of `abs_output_sub_apply_le_of_single`, the outputs at
`i` sampled at times `τ k ≥ 0`, `k < d`, have squared differences summing to at most
`d (ε I)²`. -/
theorem IsSolutionOn.sum_sq_output_sub_le_of_single [Finite p]
    (hx₀ : S.IsSolutionOn u₀ x₀ (Ici 0)) (hx₁ : S.IsSolutionOn u₁ x₁ (Ici 0))
    (hu₀ : ContinuousOn u₀ (Ici 0)) (hu₁ : ContinuousOn u₁ (Ici 0)) (h₀ : x₀ 0 = x₁ 0)
    (hj : ∀ s, 0 ≤ s → ∀ j', j' ≠ j → u₀ s j' = u₁ s j') {I : ℝ}
    (hI : ∀ s, 0 ≤ s → |u₀ s j - u₁ s j| ≤ I) (i : p)
    (hi : IntegrableOn (fun τ => S.responseKernel τ i j) (Ioi 0)) {ε : ℝ}
    (hε : |S.D i j| + ∫ τ in Ioi 0, |S.responseKernel τ i j| ≤ ε) {d : ℕ} {τ : Fin d → ℝ}
    (hτ : ∀ k, 0 ≤ τ k) :
    ∑ k, ((S.C *ᵥ x₀ (τ k) + S.D *ᵥ u₀ (τ k)) i - (S.C *ᵥ x₁ (τ k) + S.D *ᵥ u₁ (τ k)) i) ^ 2 ≤
      d * (ε * I) ^ 2 := by
  calc _ ≤ ∑ _k : Fin d, (ε * I) ^ 2 := Finset.sum_le_sum fun k _ =>
        sq_le_sq' (abs_le.1 (hx₀.abs_output_sub_apply_le_of_single hx₁ hu₀ hu₁ h₀ hj hI i hi hε
          (hτ k))).1 (abs_le.1 (hx₀.abs_output_sub_apply_le_of_single hx₁ hu₀ hu₁ h₀ hj hI i hi
          hε (hτ k))).2
    _ = d * (ε * I) ^ 2 := by simp

end LTISystem
