/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.DeviceModels

/-!
# Capacitor discharge through a level-1 MOS channel

Hold an NMOS gate fixed and discharge one ideal capacitor through the channel current
`mos1Channel`. As long as the output voltage is above a positive target no greater than the
gate overdrive, the channel draws at least `beta * target² / 2`. This bound covers both
saturation and triode operation, including their boundary.

`mos1_discharge_le` proves that every continuous solution of the capacitor equation is below
the target at a sample time whose charge budget is sufficient. Its premises specify the
solution's differential equation, not a precomputed voltage or timing bound. The proof first
bounds the crossing time, then excludes an upward crossing of the target.

This is an original bound for the existing level-1 channel law documented in
`CslibFrontier.Languages.Electrical.DeviceModels`. It omits bulk-junction current, a pull-up
channel, gate transitions, and parasitic capacitances. It does not establish existence of a
solution for every parameter choice. Connecting this discharge model to a two-transistor
inverter and sampled digital gates is tracked in
[issue #11899](https://github.com/cslib-community/cslib-frontier/issues/11899).

## Main results

* `mos1Channel_lower_bound`: a current floor valid across saturation and triode regions.
* `mos1_discharge_le`: an output-voltage bound at the sampling time.
-/

public section

namespace Cslib.Electrical.Device

/-- A lower bound on channel current above a voltage floor no greater than the gate overdrive.
Nonnegative channel-length modulation can only increase this lower bound. -/
theorem mos1Channel_lower_bound {beta lambda vth gate floor voltage : ℝ}
    (hb : 0 ≤ beta) (hl : 0 ≤ lambda) (hf : 0 ≤ floor)
    (hgate : floor ≤ gate - vth) (hv : floor ≤ voltage) :
    beta * floor ^ 2 / 2 ≤ mos1Channel beta lambda vth gate voltage := by
  have hv0 : 0 ≤ voltage := hf.trans hv
  by_cases hs : gate - vth ≤ voltage
  · rw [mos1Channel_of_sat (by linarith) (by linarith)]
    have hsquare : floor ^ 2 ≤ (gate - vth) ^ 2 :=
      (sq_le_sq₀ hf (hf.trans hgate)).2 hgate
    calc
      beta * floor ^ 2 / 2 ≤ beta / 2 * (gate - vth) ^ 2 := by nlinarith
      _ ≤ beta / 2 * (1 + lambda * voltage) * (gate - vth) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hb (mul_nonneg hl hv0))
          (sq_nonneg (gate - vth))]
  · rw [mos1Channel_of_triode hv0 (by linarith)]
    have hshape : floor ^ 2 / 2 ≤ voltage * (gate - vth - voltage / 2) := by
      nlinarith
    have hshape0 : 0 ≤ voltage * (gate - vth - voltage / 2) := by
      nlinarith [sq_nonneg floor]
    calc
      beta * floor ^ 2 / 2 ≤ beta * (voltage * (gate - vth - voltage / 2)) := by
        nlinarith
      _ ≤ beta * (1 + lambda * voltage) * voltage * (gate - vth - voltage / 2) := by
        nlinarith [mul_nonneg (mul_nonneg hb (mul_nonneg hl hv0)) hshape0]

/-- A capacitor discharged by the level-1 channel reaches the target by the given duration.
The budget bounds the initial charge above the target using the current lower bound.
The gate voltage is held fixed. Bulk junction currents and a pull-up path are absent. -/
private theorem exists_crossing {beta lambda vth gate floor capacitance initial duration : ℝ}
    (hb : 0 ≤ beta) (hl : 0 ≤ lambda) (hf : 0 ≤ floor)
    (hgate : floor ≤ gate - vth) (hC : 0 < capacitance) (hT : 0 ≤ duration)
    (hbudget : 2 * capacitance * (initial - floor) ≤ beta * floor ^ 2 * duration)
    (voltage : ℝ → ℝ) (hinit : voltage 0 = initial)
    (hcont : ContinuousOn voltage (Set.Icc 0 duration))
    (hode : ∀ t ∈ Set.Ioo 0 duration,
      HasDerivAt voltage (-(mos1Channel beta lambda vth gate (voltage t)) / capacitance) t) :
    ∃ t ∈ Set.Icc 0 duration, voltage t ≤ floor := by
  by_contra h
  push Not at h
  have hbound : ∀ t ∈ interior (Set.Icc 0 duration),
      deriv voltage t ≤ -(beta * floor ^ 2 / 2) / capacitance := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hode t ht).deriv]
    apply div_le_div_of_nonneg_right _ hC.le
    exact neg_le_neg (mos1Channel_lower_bound hb hl hf hgate (h t ⟨ht.1.le, ht.2.le⟩).le)
  have hdifferentiable : DifferentiableOn ℝ voltage (interior (Set.Icc 0 duration)) := by
    rw [interior_Icc]
    intro t ht
    exact (hode t ht).differentiableAt.differentiableWithinAt
  have hend := (convex_Icc (0 : ℝ) duration).image_sub_le_mul_sub_of_deriv_le
    hcont hdifferentiable hbound 0 ⟨le_rfl, hT⟩ duration ⟨hT, le_rfl⟩ hT
  rw [hinit, sub_zero] at hend
  have hmul := (mul_le_mul_of_nonneg_right hend hC.le)
  have hcancel : (-(beta * floor ^ 2 / 2) / capacitance * duration) * capacitance =
      -(beta * floor ^ 2 / 2) * duration := by field_simp
  rw [hcancel] at hmul
  have habove := h duration ⟨hT, le_rfl⟩
  nlinarith

/-- The level-1 discharge is below the target at the sample time. For positive `beta`,
the current at the target prevents an upward crossing after the first downward crossing.
A zero-strength channel leaves the voltage unchanged. -/
theorem mos1_discharge_le {beta lambda vth gate target capacitance duration : ℝ}
    (voltage : ℝ → ℝ)
    (hb : 0 ≤ beta) (hl : 0 ≤ lambda) (hf : 0 < target)
    (hgate : target ≤ gate - vth) (hC : 0 < capacitance) (hT : 0 ≤ duration)
    (hbudget : 2 * capacitance * (voltage 0 - target) ≤ beta * target ^ 2 * duration)
    (hcont : ContinuousOn voltage (Set.Icc 0 duration))
    (hode : ∀ t ∈ Set.Ico 0 duration,
      HasDerivAt voltage (-(mos1Channel beta lambda vth gate (voltage t)) / capacitance) t) :
    voltage duration ≤ target := by
  rcases hb.eq_or_lt with rfl | hb
  · have hzero : ∀ t ∈ Set.Ioo 0 duration, HasDerivAt voltage 0 t := by
      intro t ht
      simpa [mos1Channel, mos1Ids] using hode t ⟨ht.1.le, ht.2⟩
    have hdifferentiable : DifferentiableOn ℝ voltage (interior (Set.Icc 0 duration)) := by
      rw [interior_Icc]
      exact fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt
    have hbound : ∀ t ∈ interior (Set.Icc 0 duration), deriv voltage t ≤ 0 := by
      rw [interior_Icc]
      exact fun t ht => (hzero t ht).deriv.le
    have hfinal := (convex_Icc (0 : ℝ) duration).image_sub_le_mul_sub_of_deriv_le
      hcont hdifferentiable hbound 0 ⟨le_rfl, hT⟩ duration ⟨hT, le_rfl⟩ hT
    nlinarith
  obtain ⟨crossing, hc, hcross⟩ := exists_crossing hb.le hl hf.le hgate hC hT hbudget
    voltage rfl hcont (fun t ht => hode t ⟨ht.1.le, ht.2⟩)
  apply image_le_of_deriv_right_lt_deriv_boundary
    (hcont.mono (Set.Icc_subset_Icc_left hc.1))
    (fun t ht => (hode t ⟨hc.1.trans ht.1, ht.2⟩).hasDerivWithinAt)
    hcross (fun t => hasDerivAt_const t target) _ ⟨hc.2, le_rfl⟩
  intro t _ ht
  rw [ht]
  have hlower := mos1Channel_lower_bound hb.le hl hf.le hgate (le_refl target)
  have hpositive : 0 < mos1Channel beta lambda vth gate target :=
    lt_of_lt_of_le (by positivity) hlower
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hpositive) hC

end Cslib.Electrical.Device
