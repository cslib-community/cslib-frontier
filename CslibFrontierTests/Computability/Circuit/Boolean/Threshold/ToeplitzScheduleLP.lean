/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP
import Mathlib.Tactic.NormNum

/-!
# Tests for `ToeplitzScheduleLP`

Concrete numerical checks for the IPS97 Fibonacci schedule (`optVal`, `optSchedule`,
`dualMultiplier`, `toeplitzOp`) and geometric-weight characteristic root bounds.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP

open Cslib.Circuits.Boolean.Threshold.ToeplitzLP

/-! ### IPS97 Fibonacci schedule and geometric characteristic root bounds -/

example :
    optVal 1 ipsAlpha 2 = 1 / 2 ∧
    optVal 1 ipsAlpha 3 = 1 / 4 ∧
    optSchedule ipsAlpha 3 ⟨0, by decide⟩ = 1 / 4 ∧
    optSchedule ipsAlpha 3 ⟨1, by decide⟩ = 1 / 2 ∧
    dualMultiplier ipsAlpha 3 ⟨0, by decide⟩ = 1 / 2 ∧
    dualMultiplier ipsAlpha 3 ⟨1, by decide⟩ = 1 / 4 ∧
    (∀ ℓ : Fin 3, toeplitzOp 1 ipsAlpha (optSchedule ipsAlpha 3) ℓ = 1 / 4) ∧
    (17 / 8 : ℝ) < abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg
      one_lt_geomWeight_zero 2 (by decide) ∧
    abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg
      one_lt_geomWeight_zero 2 (by decide) < 35 / 16 := by
  have hfib2 : Nat.fib 2 = 1 := by decide
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib4 : Nat.fib 4 = 3 := by decide
  have hfib5 : Nat.fib 5 = 5 := by decide
  have hval2 : optVal 1 ipsAlpha 2 = 1 / 2 := by
    have h := optVal_ipsAlpha (d := 3) (by decide); rw [hfib4] at h; norm_num at h; exact h
  have hval3 : optVal 1 ipsAlpha 3 = 1 / 4 := by
    have h := optVal_ipsAlpha (d := 4) (by decide); rw [hfib5] at h; norm_num at h; exact h
  have hgeom := abelCharRoot_geom_bounds (k := 2) (by decide)
  refine ⟨hval2, hval3, ?_, ?_, ?_, ?_, fun ℓ => by rw [toeplitzOp_optSchedule, hval3],
    by linarith [hgeom.1], by linarith [hgeom.2]⟩
  · have h := optSchedule_ipsAlpha (d := 4) (by decide) ⟨0, by decide⟩
    simp only [hfib3, hfib5] at h; norm_num at h; exact h
  · have h := optSchedule_ipsAlpha (d := 4) (by decide) ⟨1, by decide⟩
    simp only [hfib4, hfib5] at h; norm_num at h; exact h
  · have h := dualMultiplier_ipsAlpha (d := 4) (by decide) ⟨0, by decide⟩
    simp only [hfib3, hfib5] at h; norm_num at h; exact h
  · have h := dualMultiplier_ipsAlpha (d := 4) (by decide) ⟨1, by decide⟩
    simp only [hfib2, hfib5] at h; norm_num at h; exact h

end CslibFrontierTests.Computability.Circuit.Boolean.Threshold.ToeplitzScheduleLP
