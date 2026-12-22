/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Peak current-mode control: Ridley's sampled-data model of a boost converter

The averaged model of a peak current-mode converter treats the current loop as an ideal current
source and is trusted only well below the switching frequency `f_s = 1 / T_s`. Ridley's model
(R. B. Ridley, *A new, continuous-time model for current-mode control*, IEEE Trans. Power
Electron. 6 (2), 1991, pp. 271–280) keeps the sampling of the inductor current: the current
feedback carries the **sampling gain**

  `H_e (s) = 1 + s / (ω_n Q_z) + s² / ω_n²`,  `ω_n = π / T_s`,  `Q_z = -2 / π`

(`Cslib.Electrical.CurrentMode.samplingGain`, i.e. `1 - s T_s / 2 + s² T_s² / π²`), the modulator
gain is `F_m = 1 / (m_c S_n T_s)` with the on-slope `S_n = R_i V_in / L` of the sensed current and
`m_c = 1 + S_e / S_n` for an external ramp of slope `S_e`, and the output voltage feeds forward with
`k_r = R_i T_s D'² / (2 L)` for the boost (`D' = 1 - D = V_in / V_out`). The model is meant up to
`f_s / 2`.

## The boost's output admittance

For the continuous-conduction boost with the input voltage held, the small-signal equations are

  `s L i_L = -D' v + V_out d`,  `d = F_m (v_c - R_i H_e i_L - k_r v)`,

and the current the converter delivers into its output node is `D' i_L - I_L d` with
`I_L = I_out / D'`. Closing the voltage loop as `v_c = -G_c v` (`G_c` the error amplifier and its
compensation times the feedback divider), Ridley's model gives

  `(D' i_L - I_L d) F_d (s) = -(G_i (s) + G_c (s) (D' / R_i) (1 - s L I_out V_out / V_in²)) v`

(`Cslib.Electrical.CurrentMode.boost_current`), with the **current-loop denominator**

  `F_d (s) = 1 + s T_s (m_c D' - 1/2) + s² T_s² / π²`  (`currentLoopDen`)

and the current-programmed output conductance
`G_i (s) = (I_out / V_out) (1 - s T_s (1 + D') / 2 + s² T_s² / π²) + (T_s / L) D'³ (m_c + 1/2)`.
So the converter is a source admittance `Y = F_h (G_i + G_c (D' / R_i) (1 - s / ω_z))` with the
sampling double pole `F_h = 1 / F_d` at `ω_n = π f_s` of quality factor
`Q = 1 / (π (m_c D' - 1/2))`, on top of the averaged model's right-half-plane zero
`ω_z = V_in² / (V_out L I_out)`. The identity is exact algebra on the stated equations; the
equations themselves are the model (an assumption about the converter).

## Subharmonic stability

The current loop is stable iff `m_c D' > 1/2`: then `F_d` has no zero with `re s ≥ 0`
(`currentLoopDen_ne_zero`); if `m_c D' < 1/2` it has one with `re s > 0`
(`exists_currentLoopDen_eq_zero`), the subharmonic instability; and at `m_c D' = 1/2` it vanishes
at `s = i π / T_s`, i.e. at `f_s / 2` (`currentLoopDen_half`). In particular a boost with duty
cycle `D < 1/2` (`D' > 1/2`) has a stable current loop for every ramp `S_e ≥ 0` (`m_c ≥ 1`)
(`currentLoopDen_ne_zero_of_duty`).

## Main definitions

* `Cslib.Electrical.CurrentMode.samplingGain`, `Cslib.Electrical.CurrentMode.currentLoopDen`,
  `Cslib.Electrical.CurrentMode.outputConductance`

## Main results

* `Cslib.Electrical.CurrentMode.boost_current`: Ridley's boost output admittance.
* `Cslib.Electrical.CurrentMode.currentLoopDen_ne_zero`,
  `Cslib.Electrical.CurrentMode.exists_currentLoopDen_eq_zero`,
  `Cslib.Electrical.CurrentMode.currentLoopDen_half`,
  `Cslib.Electrical.CurrentMode.currentLoopDen_ne_zero_of_duty`.
-/

@[expose] public section

open Complex

namespace Cslib.Electrical.CurrentMode

/-- Ridley's sampling gain `H_e (s) = 1 - s T_s / 2 + s² T_s² / π²`. -/
noncomputable def samplingGain (Ts : ℝ) (s : ℂ) : ℂ :=
  1 - s * Ts / 2 + s ^ 2 * Ts ^ 2 / (Real.pi : ℂ) ^ 2

/-- The current-loop denominator `F_d (s) = 1 + s T_s (m - 1/2) + s² T_s² / π²` with
`m = m_c D'`. -/
noncomputable def currentLoopDen (Ts m : ℝ) (s : ℂ) : ℂ :=
  1 + s * Ts * (m - 1 / 2) + s ^ 2 * Ts ^ 2 / (Real.pi : ℂ) ^ 2

/-- The current-programmed output conductance `G_i (s)` of the boost. -/
noncomputable def outputConductance (L Vin Vo Io Ts mc : ℝ) (s : ℂ) : ℂ :=
  Io / Vo * (1 - s * Ts * (1 + Vin / Vo) / 2 + s ^ 2 * Ts ^ 2 / (Real.pi : ℂ) ^ 2) +
    Ts / L * (Vin / Vo) ^ 3 * (mc + 1 / 2)

/-- **Ridley's boost output admittance**: from the power stage and the sampled current loop,
`(D' i_L - I_L d) F_d = -(G_i + G_c (D' / R_i) (1 - s L I_out V_out / V_in²)) v`. -/
theorem boost_current {L Vin Vo Io Ts mc Ri : ℝ} (hL : L ≠ 0) (hVin : Vin ≠ 0) (hVo : Vo ≠ 0)
    (hTs : Ts ≠ 0) (hmc : mc ≠ 0) (hRi : Ri ≠ 0) {s Gc iL v d : ℂ}
    (h₁ : s * L * iL = -(Vin / Vo) * v + Vo * d)
    (h₂ : d = L / (mc * Ri * Vin * Ts) *
      (-Gc * v - Ri * samplingGain Ts s * iL - Ri * Ts * (Vin / Vo) ^ 2 / (2 * L) * v)) :
    ((Vin / Vo) * iL - Io / (Vin / Vo) * d) * currentLoopDen Ts (mc * (Vin / Vo)) s =
      -(outputConductance L Vin Vo Io Ts mc s +
        Gc * ((Vin / Vo) / Ri) * (1 - s * L * Io * Vo / Vin ^ 2)) * v := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  unfold currentLoopDen outputConductance
  unfold samplingGain at h₂
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL
  have hVin' : (Vin : ℂ) ≠ 0 := ofReal_ne_zero.2 hVin
  have hVo' : (Vo : ℂ) ≠ 0 := ofReal_ne_zero.2 hVo
  have hTs' : (Ts : ℂ) ≠ 0 := ofReal_ne_zero.2 hTs
  have hmc' : (mc : ℂ) ≠ 0 := ofReal_ne_zero.2 hmc
  have hRi' : (Ri : ℂ) ≠ 0 := ofReal_ne_zero.2 hRi
  linear_combination (norm := skip)
    ((2 * Io * L * Ts ^ 2 * Vo ^ 2 * s ^ 2 - Io * L * Ts * Vo ^ 2 * Real.pi ^ 2 * s +
        2 * Io * L * Vo ^ 2 * Real.pi ^ 2 + 2 * Ts * Vin ^ 3 * mc * Real.pi ^ 2) /
      (2 * L * Vin * Vo ^ 2 * Real.pi ^ 2) : ℂ) * h₁ +
    (-(Ts * mc * (Io * L * Vo * s - Vin ^ 2)) / (L * Vo) : ℂ) * h₂
  push_cast
  field_simp
  ring

/-- **Stable current loop**: if `m_c D' > 1/2`, `F_d` has no zero with `re s ≥ 0`. -/
theorem currentLoopDen_ne_zero {Ts m : ℝ} (hTs : 0 < Ts) (hm : 1 / 2 < m) {s : ℂ}
    (hs : 0 ≤ s.re) : currentLoopDen Ts m s ≠ 0 := by
  intro h0
  have hπ : 0 < Real.pi ^ 2 := by positivity
  have e : (currentLoopDen Ts m s) * (Real.pi : ℂ) ^ 2 =
      (Real.pi : ℂ) ^ 2 + s * Ts * (m - 1 / 2) * (Real.pi : ℂ) ^ 2 + s ^ 2 * Ts ^ 2 := by
    unfold currentLoopDen; field_simp
  rw [h0, zero_mul] at e
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  simp only [zero_re, zero_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, pow_two,
    one_re, one_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im] at hre him
  set x := s.re
  set y := s.im
  have hy : y = 0 := by
    have : y * (Ts * (m - 1 / 2) * (Real.pi * Real.pi) + 2 * x * (Ts * Ts)) = 0 := by
      nlinarith [him]
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · nlinarith [mul_pos (mul_pos hTs (sub_pos.2 hm)) (mul_pos Real.pi_pos Real.pi_pos),
        mul_nonneg hs (mul_pos hTs hTs).le]
  rw [hy] at hre
  nlinarith [mul_pos Real.pi_pos Real.pi_pos, mul_nonneg (mul_nonneg hs hTs.le) (sub_pos.2 hm).le,
    mul_nonneg (mul_nonneg hs hs) (mul_pos hTs hTs).le, mul_pos Real.pi_pos Real.pi_pos]

/-- **Subharmonic instability**: if `m_c D' < 1/2`, `F_d` has a zero with `re s > 0`. -/
theorem exists_currentLoopDen_eq_zero {Ts m : ℝ} (hTs : 0 < Ts) (hm : m < 1 / 2) :
    ∃ s : ℂ, 0 < s.re ∧ currentLoopDen Ts m s = 0 := by
  set A : ℂ := ((Ts ^ 2 / Real.pi ^ 2 : ℝ) : ℂ)
  set B : ℂ := ((Ts * (m - 1 / 2) : ℝ) : ℂ)
  have hA0 : (0 : ℝ) < Ts ^ 2 / Real.pi ^ 2 := by positivity
  have hA : A ≠ 0 := ofReal_ne_zero.2 hA0.ne'
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (discrim A B 1)
  have hq (x : ℂ) : currentLoopDen Ts m x = A * (x * x) + B * x + 1 := by
    unfold currentLoopDen; simp only [A, B]; push_cast; ring
  have hroot (σ : ℂ) (hσ : σ * σ = discrim A B 1) (x : ℂ) (hx : x = (-B + σ) / (2 * A)) :
      currentLoopDen Ts m x = 0 := by
    rw [hq]; exact (quadratic_eq_zero_iff hA hσ.symm x).2 (Or.inl hx)
  have hBre : B.re = Ts * (m - 1 / 2) := by simp [B]
  have hBneg : Ts * (m - 1 / 2) < 0 := mul_neg_of_pos_of_neg hTs (by linarith)
  have hre (σ : ℂ) (hσ : 0 ≤ σ.re) : 0 < ((-B + σ) / (2 * A)).re := by
    rw [show (2 * A : ℂ) = ((2 * (Ts ^ 2 / Real.pi ^ 2) : ℝ) : ℂ) by simp [A], div_ofReal_re]
    apply div_pos _ (by positivity)
    simp only [add_re, neg_re, hBre]; linarith
  rcases le_total 0 δ.re with h | h
  · exact ⟨_, hre δ h, hroot δ hδ.symm _ rfl⟩
  · refine ⟨_, hre (-δ) (by simpa using h), hroot (-δ) (by rw [neg_mul_neg]; exact hδ.symm) _ rfl⟩

/-- At `m_c D' = 1/2` the current loop rings at half the switching frequency:
`F_d (i π / T_s) = 0`. -/
theorem currentLoopDen_half {Ts : ℝ} (hTs : Ts ≠ 0) :
    currentLoopDen Ts (1 / 2) ((Real.pi / Ts : ℝ) * I) = 0 := by
  unfold currentLoopDen
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hT : (Ts : ℂ) ≠ 0 := ofReal_ne_zero.2 hTs
  push_cast
  field_simp
  rw [I_sq]
  ring

/-- **Duty below one half**: a boost with `D' = V_in / V_out > 1/2` has a stable current loop for
every external ramp `S_e ≥ 0` (`m_c ≥ 1`). -/
theorem currentLoopDen_ne_zero_of_duty {Ts mc Dp : ℝ} (hTs : 0 < Ts) (hmc : 1 ≤ mc)
    (hDp : 1 / 2 < Dp) {s : ℂ} (hs : 0 ≤ s.re) : currentLoopDen Ts (mc * Dp) s ≠ 0 :=
  currentLoopDen_ne_zero hTs (by nlinarith) hs

/-! Synthetic clients: a 4 V → 12 V boost (`D' = 1/3`) at `T_s = 1 µs` is subharmonically unstable
without a ramp (`m_c = 1`) and stable with `m_c = 2`; a 5 V → 6 V boost (`D' = 5/6`) is stable with
no ramp at all. -/

private example : ∃ s : ℂ, 0 < s.re ∧ currentLoopDen (1 / 10 ^ 6) (1 * (4 / 12)) s = 0 :=
  exists_currentLoopDen_eq_zero (by norm_num) (by norm_num)

private example (s : ℂ) (hs : 0 ≤ s.re) : currentLoopDen (1 / 10 ^ 6) (2 * (4 / 12)) s ≠ 0 :=
  currentLoopDen_ne_zero (by norm_num) (by norm_num) hs

private example (s : ℂ) (hs : 0 ≤ s.re) : currentLoopDen (1 / 10 ^ 6) (1 * (5 / 6)) s ≠ 0 :=
  currentLoopDen_ne_zero_of_duty (by norm_num) le_rfl (by norm_num) hs

private example : currentLoopDen (1 / 10 ^ 6) (1 / 2) ((Real.pi / (1 / 10 ^ 6) : ℝ) * I) = 0 :=
  currentLoopDen_half (by norm_num)

/-- The synthetic boost's current, for every compensator `G_c`: 5 V → 6 V, `I_out = 1 A`,
`L = 2.2 µH`, `T_s = 1 µs`, `m_c = 3/2`, `R_i = 1/10 Ω`. -/
private example {s Gc iL v d : ℂ}
    (h₁ : s * (22 / 10 ^ 7 : ℝ) * iL = -((5 : ℝ) / (6 : ℝ)) * v + (6 : ℝ) * d)
    (h₂ : d = (22 / 10 ^ 7 : ℝ) / ((3 / 2 : ℝ) * (1 / 10 : ℝ) * (5 : ℝ) * (1 / 10 ^ 6 : ℝ)) *
      (-Gc * v - (1 / 10 : ℝ) * samplingGain (1 / 10 ^ 6) s * iL -
        (1 / 10 : ℝ) * (1 / 10 ^ 6 : ℝ) * ((5 : ℝ) / (6 : ℝ)) ^ 2 / (2 * (22 / 10 ^ 7 : ℝ)) * v)) :
    (((5 : ℝ) / (6 : ℝ)) * iL - (1 : ℝ) / ((5 : ℝ) / (6 : ℝ)) * d) *
        currentLoopDen (1 / 10 ^ 6) ((3 / 2) * (5 / 6)) s =
      -(outputConductance (22 / 10 ^ 7) 5 6 1 (1 / 10 ^ 6) (3 / 2) s +
        Gc * (((5 : ℝ) / (6 : ℝ)) / (1 / 10 : ℝ)) *
          (1 - s * (22 / 10 ^ 7 : ℝ) * (1 : ℝ) * (6 : ℝ) / (5 : ℝ) ^ 2)) * v :=
  boost_current (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h₁ h₂

end Cslib.Electrical.CurrentMode
