/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DeviceModels.Discharge

/-! A nonconstant solution witnesses the discharge premises and a too-early sample. -/

open Cslib.Electrical.Device

-- A nonconstant saturation trajectory reaches the triode boundary at t = 1.
example : (fun t : ℝ => 2 - t) 1 ≤ 1 := by
  apply mos1_discharge_le (fun t => 2 - t) (beta := 2) (lambda := 0) (vth := 0) (gate := 1)
    (capacitance := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  · fun_prop
  · intro t ht
    have hchannel : mos1Channel 2 0 0 1 (2 - t) = 1 := by
      rw [mos1Channel_of_sat (by norm_num) (by linarith [ht.2])]
      norm_num
    simpa [hchannel] using (hasDerivAt_id t).const_sub 2

example : ¬ (fun t : ℝ => 2 - t) (1 / 2) ≤ 1 := by norm_num
