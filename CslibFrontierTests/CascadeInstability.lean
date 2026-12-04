/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.CascadeInstability

/-! # Tests for instability certificates of cascades

The stages are a stable lag `ẋ = -x + u`, `y = x`, and a negative-resistance oscillator
`A = !![0, 1; -1, 1]` (eigenvalues `1/2 ± i √3/2`) driven in its second state, `y = x₁`. The
oscillator's certificate has rate `ε = 1/4`, the negative definite
`P = !![-38/13, 16/13; 16/13, -30/13]` (the solution of `(A - ε • 1)ᵀ P + P (A - ε • 1) = -1`),
`x₀ = (1, 0)` and the residual `1`.

* **Unstable upstream stage** (the oscillator drives the lag): the zero-padded certificate is
  accepted for the cascade, by `InstabilityCert.check_padUpstream` (no kernel work) and, as a
  check of that theorem, by `decide +kernel`. The existing consequences of an accepted
  certificate then hold for the cascade's rational model: an unbounded trajectory.
* **Unstable downstream stage** (the lag drives the oscillator): the cascade is not Lyapunov
  stable and has the oscillator's growth bound from `(0, x₀)`
  (`InstabilityCert.sqrt_mul_exp_le_norm_series_right`). The padded `diag(0, P)` is rejected for
  every certificate of rate `1/4`: the coupling `K = (0, 1)ᵀ` puts `-P K` next to the zero block,
  and the residual form at `v = (1, 0, -1)` is `-47/13 < 0`
  (`InstabilityCert.not_exists_check_of_quadForm_neg`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CascadeInstability

open Filter Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-- The stable lag `ẋ = -x + u`, `y = x`. -/
def lag : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1]], [[0]]⟩

/-- The negative-resistance oscillator `A = !![0, 1; -1, 1]`, driven in its second state, with
output `x₁`. -/
def osc : RatLTI 2 1 1 := ⟨[[0, 1], [-1, 1]], [[0], [1]], [[1, 0]], [[0]]⟩

/-- The oscillator's `P`, negative definite. -/
def Posc : List (List ℚ) := [[-38/13, 16/13], [16/13, -30/13]]

/-- Rate `1/4`, `x₀ = (1, 0)` of energy `-38/13`, residual `1`. -/
def certOsc : InstabilityCert := ⟨1/4, [1, 0], ⟨[[1], [0, 1]], [1, 1]⟩⟩

theorem certOsc_ok : certOsc.check 2 osc.A Posc = true := by decide +kernel

/-! ### The oscillator upstream -/

/-- **The padded certificate is accepted for the cascade**, by the padding theorem. -/
theorem padded_ok :
    (certOsc.padUpstream 2 1).check 3 (osc.series lag).A
      (InstabilityCert.padUpstreamRows 2 1 Posc) = true :=
  InstabilityCert.check_padUpstream lag certOsc_ok

/-- The same acceptance, recomputed by the kernel. -/
example : (certOsc.padUpstream 2 1).check 3 (osc.series lag).A
    (InstabilityCert.padUpstreamRows 2 1 Posc) = true := by decide +kernel

/-- **The cascade's model has an unbounded trajectory**, from the padded certificate. -/
theorem upstream_unbounded :
    Tendsto (fun t : ℝ => ‖WithLp.toLp 2 (NormedSpace.exp
      (t • (ofLists 3 3 (osc.series lag).A).map ((↑) : ℚ → ℝ)) *ᵥ
        (fun i => ((ofList 3 (certOsc.padUpstream 2 1).x₀ i : ℚ) : ℝ)))‖) atTop atTop :=
  InstabilityCert.tendsto_norm_of_check padded_ok
    (by norm_num [certOsc, InstabilityCert.padUpstream])

/-! ### The oscillator downstream -/

/-- **The cascade is not Lyapunov stable**, from the oscillator's certificate alone. -/
theorem downstream_not_isLyapunovStable :
    ¬(toEuclideanCLM (𝕜 := ℝ) (lag.toSystem.series osc.toSystem).A).IsLyapunovStable := fun hs =>
  InstabilityCert.not_isLyapunovStable_of_check certOsc_ok (by norm_num [certOsc])
    (LTISystem.isLyapunovStable_of_series hs).2

/-- **The oscillator's growth bound holds for the cascade** from `(0, x₀)`. -/
theorem downstream_growth {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (-((fun i => ((ofList 2 certOsc.x₀ i : ℚ) : ℝ)) ⬝ᵥ
        (ofLists 2 2 Posc).map ((↑) : ℚ → ℝ) *ᵥ (fun i => ((ofList 2 certOsc.x₀ i : ℚ) : ℝ))) /
        ‖toEuclideanCLM (𝕜 := ℝ) ((ofLists 2 2 Posc).map ((↑) : ℚ → ℝ))‖) *
        Real.exp (certOsc.rate * t) ≤
      ‖WithLp.toLp 2 (NormedSpace.exp (t • (lag.toSystem.series osc.toSystem).A) *ᵥ
        Sum.elim 0 (fun i => ((ofList 2 certOsc.x₀ i : ℚ) : ℝ)))‖ :=
  InstabilityCert.sqrt_mul_exp_le_norm_series_right lag certOsc_ok ht

/-- The rows of `diag(0, P)` for the cascade with the oscillator downstream. -/
def PdiagDown : List (List ℚ) := [[0, 0, 0], [0, -38/13, 16/13], [0, 16/13, -30/13]]

/-- The cascade's state matrix is `[[-1, 0, 0], [0, 0, 1], [1, -1, 1]]`: the coupling is
`K = (0, 1)ᵀ`. -/
example : (lag.series osc).A = [[-1, 0, 0], [0, 0, 1], [1, -1, 1]] := by
  decide +kernel

/-- **Padding the downstream certificate fails**: no certificate of rate `1/4` is accepted for
the cascade with `diag(0, P)`, because the residual form is `-47/13` at `(1, 0, -1)`. -/
theorem downstream_padding_rejected :
    ¬∃ c : InstabilityCert, c.rate = 1/4 ∧ c.check 3 (lag.series osc).A PdiagDown = true :=
  InstabilityCert.not_exists_check_of_quadForm_neg (v := [1, 0, -1]) (by decide +kernel)

/-- The residual form at the rejection witness is exactly `-47/13`. -/
example : quadForm 3 (lyapunovResidual 3 (shiftRows 3 (1/4) (lag.series osc).A) PdiagDown)
    [1, 0, -1] = -47/13 := by decide +kernel

end CslibFrontierTests.CascadeInstability
