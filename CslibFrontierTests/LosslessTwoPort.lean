/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.LosslessTwoPort

/-! # A matched attenuator is not lossless

The `6 dB` matched attenuator has, at `z₀ = 50 Ω`, the scattering matrix `S = [[0, 1/2], [1/2, 0]]`:
no reflection and half the incident wave transmitted. Its incident wave `e₀` comes out with norm
`1/2 ≠ 1`, so by `Cslib.Electrical.Netlist.norm_mulVec_eq_of_isLC` no lossless netlist has this
scattering matrix at any frequency (`attenuator_not_lc`).
-/

open Complex Matrix Cslib.Electrical

set_option linter.privateModule false

namespace CslibFrontierTests.LosslessTwoPort

/-- The scattering matrix of a matched `6 dB` attenuator. -/
noncomputable def attenuator : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]

/-- **No lossless netlist is a matched attenuator**, at any frequency and any reference
impedance. -/
theorem attenuator_not_lc {c : Netlist} (hc : c.isLC = true) {ports : Fin 2 → Port} {ω z0 : ℝ}
    (hz0 : z0 ≠ 0) :
    ¬ ∀ V J, SatisfiesScattering (z0 : ℂ) attenuator V J →
      c.PhasorPortBehavior ports (ω * I) V J := by
  intro hS
  have h := Netlist.norm_mulVec_eq_of_isLC hc hz0 hS ![1, 0]
  have h1 : ‖WithLp.toLp 2 (attenuator *ᵥ ![1, 0])‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [attenuator, Fin.sum_univ_two, mulVec, dotProduct]
    norm_num
  have h2 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  rw [h] at h1
  linarith

end CslibFrontierTests.LosslessTwoPort
