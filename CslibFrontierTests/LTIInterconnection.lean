/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the series and parallel connections of LTI models)

import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection

/-! # Tests for series and parallel connections of LTI models

Two buffered first-order RC low-pass sections in normalized time, `rc₁ : ẋ = -x + u` and
`rc₂ : ẋ = -2 x + 2 u`, both with output `y = x` and unit DC gain. Each section drives the next
through a buffer, so neither loads the other and the cascade is the series connection.

* The cascade `rc₁ ⟶ rc₂` has `A = [[-1, 0], [2, -2]]`: the coupling `B₂ C₁ = 2` is below the
  diagonal, from the first state into the second. Its impulse response is
  `h t = 2 (exp (-t) - exp (-2 t))`, with energy `∫₀^∞ h² = 1/3`, certified by the existing exact
  energy checker `EnergyCert` on the composite model, with Gramian `[[1/3, 1/6], [1/6, 1/4]]` and
  the Lyapunov matrix `[[5/6, 1/6], [1/6, 1/4]]` (`-(Aᵀ P + P A) = 1`). Through
  `RatLTI.toSystem_series` the energy is that of the real cascade of the real sections. The claim
  `1/4` is rejected, and so is the same certificate for the cascade in the other order.
* The parallel connection `rc₁ ∥ rc₂` has impulse response `exp (-t) + 2 exp (-2 t)` and energy
  `17/6`, certified with the diagonal Lyapunov matrix `P = diag (1/2, 1/4)` (`-(Aᵀ P + P A) = 1`)
  and the Gramian `W = [[1/2, 1/3], [1/3, 1/4]]`, which is not diagonal.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LTIInterconnection

open Set Matrix MeasureTheory Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-- The first section, `τ = 1`. -/
def rc₁ : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1]], [[0]]⟩

/-- The second section, `τ = 1/2`. -/
def rc₂ : RatLTI 1 1 1 := ⟨[[-2]], [[2]], [[1]], [[0]]⟩

/-! ### The cascade -/

/-- The cascade `rc₁ ⟶ rc₂`, computed on rows. -/
def cascade : RatLTI 2 1 1 := rc₁.series rc₂

/-- The coupling `B₂ C₁` sits below the diagonal: the first state drives the second. -/
example : cascade.A = [[-1, 0], [2, -2]] ∧ cascade.B = [[1], [0]] ∧ cascade.C = [[0, 1]] ∧
    cascade.D = [[0]] := by
  decide +kernel

/-- The exact energy certificate of the cascade: `P` with `-(Aᵀ P + P A) = 1`, the Gramian `W`
with `Aᵀ W + W A + Cᵀ C = 0`, and the energy `tr (Bᵀ W B) = 1/3`. -/
def cascadeEnergy : EnergyCert :=
  ⟨[[5/6, 1/6], [1/6, 1/4]], ⟨⟨[[1], [1/5, 1]], [5/6, 13/60]⟩, ⟨[[1], [0, 1]], [1, 1]⟩⟩,
    [[1/3, 1/6], [1/6, 1/4]], 1/3⟩

theorem cascadeEnergy_ok : cascadeEnergy.check cascade = true := by decide +kernel

/-- An overclaimed energy is rejected. -/
example : ({ cascadeEnergy with energy := 1/4 } : EnergyCert).check cascade = false := by
  decide +kernel

/-- The same certificate is rejected for the cascade in the other order, `rc₂ ⟶ rc₁`: it has
the same transfer function and energy, but another realization and so another Gramian. -/
example : cascadeEnergy.check (rc₂.series rc₁) = false := by decide +kernel

/-- **The energy of the real cascade.** For the series connection of the real RC sections,
`∫₀^∞ h(t)² dt = 1/3`, with integrability, from the certificate checked on the rational
composite. -/
example : IntegrableOn
      (fun t => (rc₁.toSystem.series rc₂.toSystem).responseKernel t 0 0 ^ 2) (Ioi 0) ∧
    ∫ t in Ioi 0, (rc₁.toSystem.series rc₂.toSystem).responseKernel t 0 0 ^ 2 = 1/3 := by
  have h := EnergyCert.integrableOn_Ioi_and_integral_eq cascadeEnergy_ok
  simp only [cascade, RatLTI.toSystem_series, LTISystem.responseKernel_reindexState] at h
  simpa [cascadeEnergy] using h

/-- `s I - A` is invertible on `re s ≥ 0` for a one-state model with `A = -a`, `a > 0`. -/
private theorem isUnit_of_A_eq {G : RatLTI 1 1 1} {a : ℚ} (ha : 0 < a) (hA : G.A = [[-a]])
    {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - G.toSystem.A.map (algebraMap ℝ ℂ)) := by
  rw [isUnit_iff_isUnit_det, det_unique, isUnit_iff_ne_zero]
  intro h
  have h' := congrArg Complex.re h
  simp [RatLTI.toSystem, hA, ofLists_apply, ofList_apply] at h'
  have : (0 : ℝ) < a := by exact_mod_cast ha
  linarith

/-- **The transfer function of the real cascade** is the product of those of the sections, at
every `s` in the closed right half-plane. -/
example {s : ℂ} (hs : 0 ≤ s.re) :
    (rc₁.toSystem.series rc₂.toSystem).transferFunction s =
      rc₂.toSystem.transferFunction s * rc₁.toSystem.transferFunction s :=
  LTISystem.transferFunction_series _ _ (isUnit_of_A_eq (a := 1) (by norm_num) rfl hs)
    (isUnit_of_A_eq (a := 2) (by norm_num) rfl hs)

/-! ### The parallel connection -/

/-- The parallel connection `rc₁ ∥ rc₂`, computed on rows. -/
def both : RatLTI 2 1 1 := rc₁.parallel rc₂

example : both.A = [[-1, 0], [0, -2]] ∧ both.B = [[1], [2]] ∧ both.C = [[1, 1]] ∧
    both.D = [[0]] := by
  decide +kernel

/-- The energy `∫₀^∞ (exp (-t) + 2 exp (-2 t))² dt = 17/6`. The witness is the diagonal Lyapunov
matrix `P = diag (1/2, 1/4)` with `-(Aᵀ P + P A) = 1` (with `LDLᵀ` witnesses for `P ≻ 0` and
`-(Aᵀ P + P A) ≻ 0`), the Gramian `W = [[1/2, 1/3], [1/3, 1/4]]` with `Aᵀ W + W A + Cᵀ C = 0`, and
`tr (Bᵀ W B) = 17/6`. -/
theorem bothEnergy_ok : (⟨[[1/2, 0], [0, 1/4]], ⟨⟨[[1], [0, 1]], [1/2, 1/4]⟩,
    ⟨[[1], [0, 1]], [1, 1]⟩⟩, [[1/2, 1/3], [1/3, 1/4]], 17/6⟩ : EnergyCert).check both = true := by
  decide +kernel

end CslibFrontierTests.LTIInterconnection
