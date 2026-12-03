/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `AM62PxPDN` has no public section: this reads its private models and lemmas (`lumpParsed`,
-- `lumpCert`, `lumpLTI`, `lump_realization`, `pdnParsed`, `pdnCert`, `pdnLTI`, `pdn_realization`,
-- `pdn_transferFunction_eq`, `pdnLTI_isExponentiallyStable`, `band₁`, `lt_inv_of_sq_eq`).
import all CslibFrontierTests.AM62PxPDN
import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
import CslibFrontier.Foundations.Analysis.ODE.LaplaceTransferFunction

/-! # The rail droop of the AM62Px PDN after a load-current step

Part of the pilot #9376 (milestone 6, first item), after `CslibFrontierTests.AM62PxPDN`: the
`VDD_CORE` power-delivery network of TI's AM62Px with the baseline decoupling of SPRAC76H
Table 7-9 (p. 37) and the branch models of that file, at the nominal (maximum) loop inductance
`1.5 nH`. For a load-current step `ΔI` at the processor port, the rail voltage changes by
`ΔV = -Z * i`, the response of the port impedance `Z (s)` to the load current `i (t)`. This
file certifies a band for that response on `[0, ∞)`.

## The load current: a step with a rise time

The port impedance of the model is improper: every branch is inductive at high frequency, so `Z (s)
≈ L_par s` as `s → ∞`, with `L_par = 483/5693900000000 H ≈ 0.085 nH` the parallel inductance of the
five branches. For an ideal current step the response `Z (s) ΔI / s` is therefore not a function: it
contains the impulse `L_par ΔI δ (t)`, an unbounded droop for zero time. A droop with a finite peak
needs a load current with a finite slope. Here the load current is the step `ΔI` through a
first-order lag, `i (t) = ΔI (1 - e^{-t/τ})` with `τ = 100 ns` (`loadTau`; a `10–90 %` rise time of
about `220 ns`). This stands for the filtering of the processor's current edge by its package and
on-die decoupling, which the board model does not contain. The value of `τ` is an **assumption**:
SPRAC76H gives no load-current waveform, and no `ΔI` either (its Eq. 3, p. 11, defines `Z_TARGET`
from a maximum current that Table 7-9 does not list). The results below are for every `ΔI ≥ 0`, in
amperes, and are linear in it.

The droop `-ΔV` is thus the step response of `W (s) = Z (s) / (1 + τ s)` to the constant input
`ΔI`, and `W` is proper with `W (∞) = L_par / τ`.

## The realization and its tie to the netlist

`droopLTI` is a 9-state rational realization of `W`: the load current behind its lag, the
currents of the four capacitor branches into the load node and the four capacitor voltages, with
the regulator current eliminated by Kirchhoff's current law at the load node. It is written down
by an untrusted generator; the kernel checks that its transfer function is `W`:

* `droop_transferFunction`: for every real `s > 0`, the transfer function of `droopLTI` at `s`
  is `(1 + τ s)⁻¹ Z (s)`, with `Z` the driving-point impedance of the checked realization of
  `lumpText` (`AM62PxPDN.lumpText_check`). The check compares the Faddeev–LeVerrier numerators
  and characteristic polynomials of both realizations as polynomials (`droop_checks`), and
  Sturm checks that the denominators have no root on `[0, ∞)`.
* `droop_transferFunction_pdn`: the same for the flattened 49-state netlist `pdnText`, one
  branch per capacitor, through the parallel sum of `AM62PxPDN.pdn_transferFunction_eq`.
* `stepResponse_eq_of_transferFunction_eq`, `droop_unique`: any linear system, of any state
  dimension, with transfer function `(1 + τ s)⁻¹ Z (s)` at real `s > ω` has the same step
  response as `droopLTI` (Lerch's theorem, `LTISystem.responseKernel_eq_of_transferFunction_eq`).
  So the droop below is a property of the impedance of the netlist, not of the realization.

## Frequency and time domain, kept apart

The banded target of `AM62PxPDN` is a statement about `Z (iω)` on the imaginary axis. The droop
is a time-domain statement, and it needs a stability fact of its own: the poles of `Z`, the
zeros of the admittance, must lie in the open left half plane. This is stability of the network
driven by a current at the port (port open), not the stability with the port shorted that
`AM62PxPDN.pdn_guarantee` certifies. Here the decay certificate of the step band proves it for
the realization `droopLTI` (`droop_stable`), and the time-domain theorems use it through
`StepBandCert.encloses`. No frequency-domain bound is used to prove a time-domain one.

## What is certified

For every `ΔI ≥ 0` (amperes), with `droop ΔI t = -ΔV (t)` (volts):

* `droop_zero`: `droop ΔI 0 = ΔI · L_par / τ ≈ 0.85 mV/A`, exactly; the jump `L_par di/dt` at the
  start of the edge.
* `droop_le`, `droop_ge`: `0.5 mV/A · ΔI ≤ droop ΔI t ≤ 8 mV/A · ΔI` for every `t ≥ 0`. In
  particular the rail never rises above its value before the step.
* `droop_peak`: at some `t ≤ 1 µs`, `droop ΔI t ≥ 7.2 mV/A · ΔI`. The **maximum droop** is
  thus between `7.2` and `8 mV/A`.
* `droop_settles`: `|droop ΔI t - ΔI · 5 mΩ| ≤ ΔI · 1 mV/A` for `t ≥ 1.3 µs`, and
  `≤ ΔI · 0.5 mV/A` for `t ≥ 2.2 µs`.
* `droop_tendsto`: the final value is `ΔI · R_DC` with `R_DC = 5 mΩ = 2 mΩ + 3 mΩ`, the
  regulator resistance and the static path `R_eff`: the capacitors block DC.
* `droop_lt_heuristic`: the **frequency-domain heuristic** `|ΔV| ≤ ΔI · max |Z|` (SPRAC76H
  Eq. 2, p. 11) overstates this droop: `|Z| > 10.6 mΩ` at `ω = 3 · 10⁶ rad/s` (about `477 kHz`,
  in the `12 mΩ` band), so `droop ΔI t < ΔI · |Z (3 · 10⁶ i)| ≤ ΔI · max |Z|` for `ΔI > 0`. On the
  `12 mΩ` band the certified bound of `AM62PxPDN.lump_impedance_le` is `10.7 mΩ`, and on the
  whole Table 7-9 range up to `50 MHz` the model reaches about `26.2 mΩ` at `50 MHz` (untrusted
  scan), so the heuristic reads `10.6–10.7 mV/A` on the first band and `26.2 mV/A` over all
  three, against a certified peak below `8 mV/A`.

An untrusted simulation of the same model gives the peak droop `7.52 mV/A` at `0.81 µs`. The rise
time matters near `t = 0` only through `droop ΔI 0 = ΔI L_par / τ`: for `τ` up to about `10 ns` this
initial `L_par di/dt` spike is the peak (untrusted: `8.5 mV/A` at `τ = 10 ns`, `85 mV/A` at `τ = 1
ns`), and the heuristic `ΔI · max |Z|` over `[0, 50 MHz]` stops being an upper bound at about `τ =
L_par / 26.2 mΩ ≈ 3.2 ns`.

## The band

`droopBand` has 70 rows: an adaptive grid of dyadic times from `0` to `2.5 µs` (steps from
`2⁻²⁶ s ≈ 15 ns` to `2⁻²⁴ s ≈ 60 ns`, finer where the certified slope bound is larger), and the
tail after `2.5 µs`. The certificate `droopCert` uses Taylor order 10, `expLower` with 30 terms,
and a decay certificate with rate `α = 10⁶ /s` (the slowest pole of `Z` decays at about
`1.26 · 10⁶ /s`) whose Lyapunov matrix was chosen by an untrusted semidefinite program to make the
certified slope bound, which sets the widths of the rows, small. The band is for the strictly
proper part `droopLTI₀` of the realization (the step-band checker requires no feedthrough), and
`droop_eq` adds the feedthrough `L_par / τ` back.

## Not covered

* The loop-inductance box of #9822: the step-band checker of #9372 is for one rational model,
  so it gives no band over a box of models. Time-domain bands over parameter boxes are a client
  of #10449 (milestone 2 and its time-domain comment), not done here.
* The worst case over all load waveforms with `|i (t)| ≤ I` (the `L¹` bound, milestone 6, second
  item).
* The composed route (#9019 milestone 5): the realization here is of the whole network.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AM62PxPDNDroop

open Set Filter Topology Matrix Polynomial Real Mathlib.Tactic.Matrix Cslib.LinearAlgebra
  Cslib.RealRoot Cslib.Electrical Cslib.Electrical.Text
open CslibFrontierTests.AM62PxPDN

/-! ### The droop realization -/

/-- The time constant `τ = 100 ns` of the load current's rise, `i (t) = ΔI (1 - e^{-t/τ})`. An
assumption: SPRAC76H gives no load-current waveform. -/
def loadTau : ℚ := 1 / 10000000

/-- A realization of the droop transfer function `W (s) = Z (s) / (1 + τ s)` of the lumped
baseline `lumpText`, from the load current to `-ΔV`. The state is the load current `i_L` behind
its lag, the currents `i_1, ..., i_4` of the `0.1`, `1`, `2.2` and `10 µF` branches into the load
node, and their capacitor voltages `v_1, ..., v_4`; the regulator current is `i_L - Σ i_k`. The
feedthrough is `L_par / τ` with `L_par = 483/5693900000000 H` the parallel inductance of the five
branches. -/
def droopLTI : RatLTI 9 1 1 where
  A := [[(-10000000), 0, 0, 0, 0, 0, 0, 0, 0],
    [(-94500000000/56939 : ℚ), (-923530000000/56939 : ℚ), (88750000000/56939 : ℚ),
        (52500000000/56939 : ℚ), (22050000000/56939 : ℚ), (112160000000000/56939 : ℚ),
        (-92000000000000/56939 : ℚ), (-5250000000000/56939 : ℚ), (-9660000000000/56939 : ℚ)],
    [(-288000000000/56939 : ℚ), (656000000000/56939 : ℚ), (-271800000000/56939 : ℚ),
        (160000000000/56939 : ℚ), (67200000000/56939 : ℚ), (-92000000000000/56939 : ℚ),
        (153440000000000/56939 : ℚ), (-16000000000000/56939 : ℚ), (-29440000000000/56939 : ℚ)],
    [(-378000000000/1309597 : ℚ), (861000000000/1309597 : ℚ), (355000000000/1309597 : ℚ),
        (-8330850000000/1309597 : ℚ), (88200000000/1309597 : ℚ), (-5250000000000/56939 : ℚ),
        (-16000000000000/56939 : ℚ), (548390000000000/1309597 : ℚ), (-1680000000000/56939 : ℚ)],
    [(-30240000000/56939 : ℚ), (68880000000/56939 : ℚ), (28400000000/56939 : ℚ),
        (16800000000/56939 : ℚ), (-220700000000/56939 : ℚ), (-9660000000000/56939 : ℚ),
        (-29440000000000/56939 : ℚ), (-1680000000000/56939 : ℚ), (42460000000000/56939 : ℚ)],
    [0, (-20000000/9 : ℚ), 0, 0, 0, 0, 0, 0, 0],
    [0, 0, (-625000/9 : ℚ), 0, 0, 0, 0, 0, 0],
    [0, 0, 0, (-50000000/99 : ℚ), 0, 0, 0, 0, 0],
    [0, 0, 0, 0, (-500000/9 : ℚ), 0, 0, 0, 0]]
  B := [[10000000],
    [(120750000000/56939 : ℚ)],
    [(368000000000/56939 : ℚ)],
    [(21000000000/56939 : ℚ)],
    [(38640000000/56939 : ℚ)],
    [0],
    [0],
    [0],
    [0]]
  C := [[(-189/284695 : ℚ), (861/569390 : ℚ), (71/113878 : ℚ), (21/56939 : ℚ), (441/2846950 : ℚ),
      (-12075/56939 : ℚ), (-36800/56939 : ℚ), (-2100/56939 : ℚ), (-3864/56939 : ℚ)]]

  D := [[(483/569390 : ℚ)]]

/-- The strictly proper part of `droopLTI`: the same `A`, `B` and `C`, without feedthrough. -/
def droopLTI₀ : RatLTI 9 1 1 := { droopLTI with D := [[0]] }

/-- The droop transfer function `Z (s) / (1 + τ s)` of `lumpText` as an immittance: the
impedance `χ / (-num)` of the checked realization `lumpLTI`, with `1 + τ s` multiplied into its
denominator. -/
def droopImm : Immittance :=
  ⟨lumpLTI.charCoeffs, CoeffList.mul (CoeffList.neg (lumpLTI.numCoeffs 0 0)) [1, loadTau]⟩

/-- **The transfer function of `droopLTI` is `Z / (1 + τ s)` as rational functions**: both
resolvent checks accept, the cross products of `num / χ` of `droopLTI` and of `droopImm` have
the same coefficients, and the three denominators `χ` of `droopLTI`, `χ` of `lumpLTI` and
`-num` of `lumpLTI` are positive on `[0, ∞)` (Sturm checks). -/
theorem droop_checks : droopLTI.resolventOk = true ∧ lumpLTI.resolventOk = true ∧
    (⟨droopLTI.numCoeffs 0 0, droopLTI.charCoeffs⟩ : Immittance).sameAs droopImm = true ∧
    posOn droopLTI.charCoeffs 0 none = true ∧ posOn lumpLTI.charCoeffs 0 none = true ∧
    posOn (CoeffList.neg (lumpLTI.numCoeffs 0 0)) 0 none = true := by
  decide +kernel

/-- A coefficient list accepted by `posOn cs 0 none` has no root at a real `s ≥ 0`, read in `ℂ`. -/
theorem aeval_ofReal_ne_zero {cs : List ℚ} (h : posOn cs 0 none = true) {s : ℝ} (hs : 0 ≤ s) :
    aeval (s : ℂ) (ofCoeffList cs) ≠ 0 := by
  have hp := eval_pos_of_posOn h (x := s) ⟨by simpa using hs, by simp⟩
  have e := Polynomial.aeval_algebraMap_apply (R := ℚ) (A := ℝ) (B := ℂ) s (ofCoeffList cs)
  rw [Complex.coe_algebraMap] at e
  rw [e]
  exact_mod_cast hp.ne'

/-- At a real `s ≥ 0`, `1 + τ s ≠ 0`. -/
theorem one_add_tau_ne_zero {s : ℝ} (hs : 0 ≤ s) : (1 + ((loadTau : ℚ) : ℂ) * s) ≠ 0 := by
  have h : (0 : ℝ) < 1 + (loadTau : ℝ) * s := by
    have : (0 : ℝ) ≤ (loadTau : ℝ) := by norm_num [loadTau]
    positivity
  intro h0
  have := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ratCast_re,
    Complex.ofReal_re, Complex.ratCast_im, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.zero_re] at this
  linarith

/-- The droop realization has transfer function `Z (s) / (1 + τ s)` at every real `s > 0`, with
`Z` the driving-point impedance of the rational model `lumpLTI`. -/
theorem droop_transferFunction_lump {s : ℝ} (hs : 0 < s) :
    droopLTI.toSystem.transferFunction (s : ℂ) 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance lumpLTI.toSystem s := by
  obtain ⟨hD, hL, hsame, hpD, hpL, hpN⟩ := droop_checks
  have h₁ := aeval_ofReal_ne_zero hpD hs.le
  have h₂ := aeval_ofReal_ne_zero hpL hs.le
  have h₃ := aeval_ofReal_ne_zero hpN hs.le
  have h₄ := one_add_tau_ne_zero hs.le
  have hτ : aeval (s : ℂ) (ofCoeffList [1, loadTau]) = 1 + ((loadTau : ℚ) : ℂ) * s := by
    simp only [Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil, mul_zero, add_zero,
      map_add, map_mul, aeval_C, aeval_X, map_one, eq_ratCast]
    ring
  have e := congrArg (fun l => aeval (s : ℂ) (ofCoeffList l)) (of_decide_eq_true hsame)
  simp only [droopImm, CoeffList.ofCoeffList_mul, map_mul, hτ] at e
  simp only [CoeffList.ofCoeffList_neg, map_neg] at h₃ e
  rw [droopLTI.transferFunction_apply_eq hD h₁]
  unfold drivingPointImpedance
  rw [lumpLTI.transferFunction_apply_eq hL h₂]
  have h0 : ((0 : Fin 1) : ℕ) = 0 := rfl
  simp only [h0]
  have hne : -aeval (s : ℂ) (ofCoeffList (lumpLTI.numCoeffs 0 0)) * (1 + ((loadTau : ℚ) : ℂ) * s)
      ≠ 0 := mul_ne_zero h₃ h₄
  have hn : aeval (s : ℂ) (ofCoeffList (droopLTI.numCoeffs 0 0)) =
      aeval (s : ℂ) (ofCoeffList lumpLTI.charCoeffs) *
        aeval (s : ℂ) (ofCoeffList droopLTI.charCoeffs) /
        (-aeval (s : ℂ) (ofCoeffList (lumpLTI.numCoeffs 0 0)) *
          (1 + ((loadTau : ℚ) : ℂ) * s)) := by
    rw [eq_div_iff hne]
    exact e
  have h₃' : aeval (s : ℂ) (ofCoeffList (lumpLTI.numCoeffs 0 0)) ≠ 0 := fun h => h₃ (by simp [h])
  rw [hn]
  field_simp

/-- **The droop realization has transfer function `Z (s) / (1 + τ s)`**, at every real `s > 0`,
where `Z` is the driving-point impedance of the checked realization of `lumpText`
(`AM62PxPDN.lumpText_check`). -/
theorem droop_transferFunction {s : ℝ} (hs : 0 < s) :
    droopLTI.toSystem.transferFunction (s : ℂ) 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance
        (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes) s := by
  rw [lump_realization]
  exact droop_transferFunction_lump hs

/-- At a real `s ≥ 0`, `s I - A` is invertible for an exponentially stable `A`. -/
theorem isUnit_of_isExponentiallyStable_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : (toEuclideanCLM (𝕜 := ℝ) A).IsExponentiallyStable) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)) := by
  obtain ⟨_, α, hα, h⟩ := hA
  by_contra hu
  have hmem : (s : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have := re_le_of_forall_norm_le h hmem
  simp only [Complex.ofReal_re] at this
  linarith

/-- At a real `s` with `χ (s) ≠ 0`, `s I - A` is invertible, for an accepted resolvent. -/
theorem isUnit_of_charCoeffs {n : ℕ} {G : RatLTI n 1 1} (hc : G.resolventOk = true) {s : ℂ}
    (hs : aeval s (ofCoeffList G.charCoeffs) ≠ 0) :
    IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - G.toSystem.A.map (algebraMap ℝ ℂ)) := by
  have hA : G.toSystem.A.map (algebraMap ℝ ℂ) = (ofLists n n G.A).map (algebraMap ℚ ℂ) := by
    ext i j
    simp [RatLTI.toSystem]
  rw [hA, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, smul_one_eq_diagonal,
    ← Matrix.scalar_apply, ← Matrix.eval_charpoly, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap, ← G.ofCoeffList_charCoeffs hc]
  exact hs

/-- **The same for the flattened netlist**: at every real `s > 0`, the transfer function of
`droopLTI` is `(1 + τ s)⁻¹ Z (s)` with `Z` the driving-point impedance of the checked realization
of `pdnText` (49 states, one branch per capacitor; `AM62PxPDN.pdnText_guarantee`). -/
theorem droop_transferFunction_pdn {s : ℝ} (hs : 0 < s) :
    droopLTI.toSystem.transferFunction (s : ℂ) 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance
        (pdnParsed.netlist.sparseRealization pdnCert.dec pdnCert.real pdnParsed.probes) s := by
  obtain ⟨-, hL, -, -, hpL, -⟩ := droop_checks
  have e : drivingPointImpedance pdnLTI.toSystem s = drivingPointImpedance lumpLTI.toSystem s := by
    unfold drivingPointImpedance
    rw [pdn_transferFunction_eq (isUnit_of_isExponentiallyStable_real pdnLTI_isExponentiallyStable
      hs.le) (isUnit_of_charCoeffs hL (aeval_ofReal_ne_zero hpL hs.le))]
  rw [droop_transferFunction_lump hs, pdn_realization]
  exact congrArg _ e.symm

/-! ### The droop is determined by the impedance -/

/-- **The transfer function determines the step response.** Two systems with the same input and
output spaces, possibly different state spaces, and equal transfer functions at every real
`s > ω` have the same step response at every `t ≥ 0`. -/
theorem stepResponse_eq_of_transferFunction_eq {n n' m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Fintype m] [Fintype p] {S : LTISystem n m p}
    {S' : LTISystem n' m p}
    {ω : ℝ} (h : ∀ s : ℝ, ω < s → S.transferFunction (s : ℂ) = S'.transferFunction (s : ℂ))
    (v : m → ℝ) {t : ℝ} (ht : 0 ≤ t) : S.stepResponse v t = S'.stepResponse v t := by
  rw [LTISystem.stepResponse_def, LTISystem.stepResponse_def,
    LTISystem.D_eq_of_transferFunction_eq h]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le ht] at hτ
  rw [LTISystem.responseKernel_eq_of_transferFunction_eq h (sub_nonneg.2 hτ.2)]

/-- **The droop is a property of the netlist's impedance.** Every single-input single-output
system whose transfer function is `(1 + τ s)⁻¹ Z (s)` at every real `s > ω`, with `Z` the
driving-point impedance of `lumpText`, has the step response of `droopLTI`. -/
theorem droop_unique {n : Type*} [Fintype n] [DecidableEq n] {S : LTISystem n (Fin 1) (Fin 1)}
    {ω : ℝ} (h : ∀ s : ℝ, ω < s → S.transferFunction s 0 0 =
      (1 + ((loadTau : ℚ) : ℂ) * s)⁻¹ * drivingPointImpedance
        (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes) s)
    (v : Fin 1 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    S.stepResponse v t = droopLTI.toSystem.stepResponse v t := by
  refine stepResponse_eq_of_transferFunction_eq (ω := max ω 0) (fun s hs => ?_) v ht
  ext i j
  fin_cases i
  fin_cases j
  exact (h s (lt_of_le_of_lt (le_max_left _ _) hs)).trans
    (droop_transferFunction (lt_of_le_of_lt (le_max_right _ _) hs)).symm

/-! ### The step band -/

/-- The band of `droop`: 70 rows. -/
def droopBand : StepBand where
  rows := [⟨0, (-2815/8388608 : ℚ), (1961/4194304 : ℚ)⟩,
    ⟨(1/67108864 : ℚ), (-3333/16777216 : ℚ), (12193/16777216 : ℚ)⟩,
    ⟨(1/33554432 : ℚ), (591/8388608 : ℚ), (4093/4194304 : ℚ)⟩,
    ⟨(3/67108864 : ℚ), (5523/16777216 : ℚ), (2453/2097152 : ℚ)⟩,
    ⟨(1/16777216 : ℚ), (1117/2097152 : ℚ), (11431/8388608 : ℚ)⟩,
    ⟨(5/67108864 : ℚ), (3083/4194304 : ℚ), (27361/16777216 : ℚ)⟩,
    ⟨(3/33554432 : ℚ), (16987/16777216 : ℚ), (8373/4194304 : ℚ)⟩,
    ⟨(7/67108864 : ℚ), (23271/16777216 : ℚ), (1265/524288 : ℚ)⟩,
    ⟨(1/8388608 : ℚ), (15205/8388608 : ℚ), (47169/16777216 : ℚ)⟩,
    ⟨(9/67108864 : ℚ), (291/131072 : ℚ), (13231/4194304 : ℚ)⟩,
    ⟨(5/33554432 : ℚ), (21575/8388608 : ℚ), (57931/16777216 : ℚ)⟩,
    ⟨(11/67108864 : ℚ), (48301/16777216 : ℚ), (62779/16777216 : ℚ)⟩,
    ⟨(3/16777216 : ℚ), (13323/4194304 : ℚ), (67833/16777216 : ℚ)⟩,
    ⟨(13/67108864 : ℚ), (29243/8388608 : ℚ), (72947/16777216 : ℚ)⟩,
    ⟨(7/33554432 : ℚ), (31869/8388608 : ℚ), (77663/16777216 : ℚ)⟩,
    ⟨(15/67108864 : ℚ), (34295/8388608 : ℚ), (81633/16777216 : ℚ)⟩,
    ⟨(1/4194304 : ℚ), (72695/16777216 : ℚ), (84861/16777216 : ℚ)⟩,
    ⟨(17/67108864 : ℚ), (76055/16777216 : ℚ), (21905/4194304 : ℚ)⟩,
    ⟨(9/33554432 : ℚ), (2467/524288 : ℚ), (45087/8388608 : ℚ)⟩,
    ⟨(19/67108864 : ℚ), (81627/16777216 : ℚ), (92585/16777216 : ℚ)⟩,
    ⟨(5/16777216 : ℚ), (39993/8388608 : ℚ), (50347/8388608 : ℚ)⟩,
    ⟨(11/33554432 : ℚ), (84223/16777216 : ℚ), (102839/16777216 : ℚ)⟩,
    ⟨(3/8388608 : ℚ), (21713/4194304 : ℚ), (52153/8388608 : ℚ)⟩,
    ⟨(13/33554432 : ℚ), (22197/4194304 : ℚ), (105439/16777216 : ℚ)⟩,
    ⟨(7/16777216 : ℚ), (90377/16777216 : ℚ), (53031/8388608 : ℚ)⟩,
    ⟨(15/33554432 : ℚ), (45721/8388608 : ℚ), (53291/8388608 : ℚ)⟩,
    ⟨(1/2097152 : ℚ), (92391/16777216 : ℚ), (419/65536 : ℚ)⟩,
    ⟨(17/33554432 : ℚ), (93489/16777216 : ℚ), (54003/8388608 : ℚ)⟩,
    ⟨(9/16777216 : ℚ), (23659/4194304 : ℚ), (13613/2097152 : ℚ)⟩,
    ⟨(19/33554432 : ℚ), (47963/8388608 : ℚ), (3439/524288 : ℚ)⟩,
    ⟨(5/8388608 : ℚ), (97451/16777216 : ℚ), (13915/2097152 : ℚ)⟩,
    ⟨(21/33554432 : ℚ), (99093/16777216 : ℚ), (112653/16777216 : ℚ)⟩,
    ⟨(11/16777216 : ℚ), (100785/16777216 : ℚ), (57003/8388608 : ℚ)⟩,
    ⟨(23/33554432 : ℚ), (51243/8388608 : ℚ), (28811/4194304 : ℚ)⟩,
    ⟨(3/4194304 : ℚ), (52031/8388608 : ℚ), (58121/8388608 : ℚ)⟩,
    ⟨(25/33554432 : ℚ), (105389/16777216 : ℚ), (58459/8388608 : ℚ)⟩,
    ⟨(13/16777216 : ℚ), (106383/16777216 : ℚ), (117165/16777216 : ℚ)⟩,
    ⟨(27/33554432 : ℚ), (106827/16777216 : ℚ), (117013/16777216 : ℚ)⟩,
    ⟨(7/8388608 : ℚ), (106307/16777216 : ℚ), (116753/16777216 : ℚ)⟩,
    ⟨(29/33554432 : ℚ), (13151/2097152 : ℚ), (115941/16777216 : ℚ)⟩,
    ⟨(15/16777216 : ℚ), (103541/16777216 : ℚ), (114559/16777216 : ℚ)⟩,
    ⟨(31/33554432 : ℚ), (50677/8388608 : ℚ), (112617/16777216 : ℚ)⟩,
    ⟨(1/1048576 : ℚ), (49361/8388608 : ℚ), (27541/4194304 : ℚ)⟩,
    ⟨(33/33554432 : ℚ), (95735/16777216 : ℚ), (53637/8388608 : ℚ)⟩,
    ⟨(17/16777216 : ℚ), (84919/16777216 : ℚ), (108123/16777216 : ℚ)⟩,
    ⟨(9/8388608 : ℚ), (78421/16777216 : ℚ), (50399/8388608 : ℚ)⟩,
    ⟨(19/16777216 : ℚ), (72481/16777216 : ℚ), (93381/16777216 : ℚ)⟩,
    ⟨(5/4194304 : ℚ), (67521/16777216 : ℚ), (5411/1048576 : ℚ)⟩,
    ⟨(21/16777216 : ℚ), (31831/8388608 : ℚ), (40401/8388608 : ℚ)⟩,
    ⟨(11/8388608 : ℚ), (60791/16777216 : ℚ), (38087/8388608 : ℚ)⟩,
    ⟨(23/16777216 : ℚ), (58681/16777216 : ℚ), (72579/16777216 : ℚ)⟩,
    ⟨(3/2097152 : ℚ), (7137/2097152 : ℚ), (69787/16777216 : ℚ)⟩,
    ⟨(25/16777216 : ℚ), (55863/16777216 : ℚ), (8445/2097152 : ℚ)⟩,
    ⟨(13/8388608 : ℚ), (27451/8388608 : ℚ), (32861/8388608 : ℚ)⟩,
    ⟨(27/16777216 : ℚ), (54215/16777216 : ℚ), (64191/16777216 : ℚ)⟩,
    ⟨(7/4194304 : ℚ), (1683/524288 : ℚ), (31483/8388608 : ℚ)⟩,
    ⟨(29/16777216 : ℚ), (26947/8388608 : ℚ), (62101/16777216 : ℚ)⟩,
    ⟨(15/8388608 : ℚ), (27063/8388608 : ℚ), (61911/16777216 : ℚ)⟩,
    ⟨(31/16777216 : ℚ), (853/262144 : ℚ), (15599/4194304 : ℚ)⟩,
    ⟨(1/524288 : ℚ), (13875/4194304 : ℚ), (31645/8388608 : ℚ)⟩,
    ⟨(33/16777216 : ℚ), (56793/16777216 : ℚ), (64491/16777216 : ℚ)⟩,
    ⟨(17/8388608 : ℚ), (29185/8388608 : ℚ), (65871/16777216 : ℚ)⟩,
    ⟨(35/16777216 : ℚ), (60103/16777216 : ℚ), (33651/8388608 : ℚ)⟩,
    ⟨(9/4194304 : ℚ), (15467/4194304 : ℚ), (68677/16777216 : ℚ)⟩,
    ⟨(37/16777216 : ℚ), (31779/8388608 : ℚ), (69925/16777216 : ℚ)⟩,
    ⟨(19/8388608 : ℚ), (65101/16777216 : ℚ), (71007/16777216 : ℚ)⟩,
    ⟨(39/16777216 : ℚ), (66463/16777216 : ℚ), (71917/16777216 : ℚ)⟩,
    ⟨(5/2097152 : ℚ), (67635/16777216 : ℚ), (72663/16777216 : ℚ)⟩,
    ⟨(41/16777216 : ℚ), (68629/16777216 : ℚ), (73261/16777216 : ℚ)⟩,
    ⟨(21/8388608 : ℚ), (31189/8388608 : ℚ), (76931/16777216 : ℚ)⟩]

set_option maxRecDepth 100000 in
/-- The certificate of `droopBand`. -/
def droopCert : StepBandCert where
  decay := {
    α := 1000000, lo := (3342143/549755813888 : ℚ), hi := (1217066779097/549755813888 : ℚ)
    γ := (275152786647/274877906944 : ℚ), β := 2026168338
    P := [[(5830283/68719476736 : ℚ), (-52990149/549755813888 : ℚ), (-25234293/274877906944 : ℚ),
        (-52825097/549755813888 : ℚ), (-51414885/549755813888 : ℚ), (104164177/549755813888 : ℚ),
        (676011185/549755813888 : ℚ), (17530069/274877906944 : ℚ), (1154623019/549755813888 : ℚ)],
        [(-52990149/549755813888 : ℚ), (33584487/137438953472 : ℚ), (30418635/274877906944 : ℚ),
        (65759447/549755813888 : ℚ), (57874449/549755813888 : ℚ), (-375852355/549755813888 : ℚ),
        (-1946074973/549755813888 : ℚ), (-242905977/549755813888 : ℚ),
        (-26194197/8589934592 : ℚ)], [(-25234293/274877906944 : ℚ), (30418635/274877906944 : ℚ),
        (34123469/274877906944 : ℚ), (33636459/274877906944 : ℚ), (29041309/274877906944 : ℚ),
        (113530973/549755813888 : ℚ), (-1475676649/549755813888 : ℚ), (-40830245/68719476736 : ℚ),
        (-2107843229/549755813888 : ℚ)], [(-52825097/549755813888 : ℚ),
        (65759447/549755813888 : ℚ), (33636459/274877906944 : ℚ), (94595833/549755813888 : ℚ),
        (7463089/68719476736 : ℚ), (-34647545/549755813888 : ℚ), (-453550733/549755813888 : ℚ),
        (-195297175/274877906944 : ℚ), (-2674945715/549755813888 : ℚ)],
        [(-51414885/549755813888 : ℚ), (57874449/549755813888 : ℚ), (29041309/274877906944 : ℚ),
        (7463089/68719476736 : ℚ), (46989785/274877906944 : ℚ), (1566801/137438953472 : ℚ),
        (22983585/274877906944 : ℚ), (2607321/34359738368 : ℚ), (-1509638097/274877906944 : ℚ)],
        [(104164177/549755813888 : ℚ), (-375852355/549755813888 : ℚ),
        (113530973/549755813888 : ℚ), (-34647545/549755813888 : ℚ), (1566801/137438953472 : ℚ),
        (86708498251/549755813888 : ℚ), (-17829227953/274877906944 : ℚ),
        (-1214774031/274877906944 : ℚ), (-16719193497/549755813888 : ℚ)],
        [(676011185/549755813888 : ℚ), (-1946074973/549755813888 : ℚ),
        (-1475676649/549755813888 : ℚ), (-453550733/549755813888 : ℚ),
        (22983585/274877906944 : ℚ), (-17829227953/274877906944 : ℚ),
        (561988446895/549755813888 : ℚ), (27044850713/549755813888 : ℚ),
        (-87241312997/549755813888 : ℚ)], [(17530069/274877906944 : ℚ),
        (-242905977/549755813888 : ℚ), (-40830245/68719476736 : ℚ), (-195297175/274877906944 : ℚ),
        (2607321/34359738368 : ℚ), (-1214774031/274877906944 : ℚ), (27044850713/549755813888 : ℚ),
        (25495922247/549755813888 : ℚ), (27637023/274877906944 : ℚ)],
        [(1154623019/549755813888 : ℚ), (-26194197/8589934592 : ℚ),
        (-2107843229/549755813888 : ℚ), (-2674945715/549755813888 : ℚ),
        (-1509638097/274877906944 : ℚ), (-16719193497/549755813888 : ℚ),
        (-87241312997/549755813888 : ℚ), (27637023/274877906944 : ℚ),
        (542436109151/549755813888 : ℚ)]]
    decayW := ⟨[[1], [(1218986683244947/400834359645948 : ℚ), 1],
        [(2005883628398353/6413349754335168 : ℚ),
        (1930927495210748492039721025649/6097588522580009583595669864304 : ℚ), 1],
        [(-1728625329375709/4409177956105428 : ℚ),
        (349371660578775218102384414455/4192092109273756588722023031709 : ℚ),
        (-376836958263046864328694969201075315856/1550771504934605085933370683630495893629 : ℚ),
        1], [(-137600673364837/1603337438583792 : ℚ),
        (334991211784428963689628497407/1524397130645002395898917466076 : ℚ),
        (221979769479196246892056350263481436606/704896138606638675424259401650225406195 : ℚ),
        (574349947174912489490471777414308988608172930531
        / 11276525912521549432022590605947184109027241806706 : ℚ), 1],
        [(3280447749799733/22268575535886 : ℚ),
        (12130262965551802157480386337202/381099282661250598974729366519 : ℚ),
        (35034009885465629252206631172273962979808/704896138606638675424259401650225406195 : ℚ),
        (15377507857972397815570227538921886878445412745728
        / 5638262956260774716011295302973592054513620903353 : ℚ),
        (251940600892702274382093341002989817602803828322407124050664
        / 25749703040433759664135851544805076576069626719410474098383 : ℚ), 1],
        [(388927408672705/7422858511962 : ℚ),
        (2381462836678374070505382240822/381099282661250598974729366519 : ℚ),
        (-9955463209682987504418048466600327419512/704896138606638675424259401650225406195 : ℚ),
        (101786149227421362074640199045867508336936483195222
        / 5638262956260774716011295302973592054513620903353 : ℚ),
        (628245641902474878918636779207393521178614278870879601842444
        / 25749703040433759664135851544805076576069626719410474098383 : ℚ),
        ((775801213 * 10 ^ 60 + 924963137658756464403431157599847712029352059821441008766389)
        / (2474769649 * 10 ^ 60
        + 644418521221332409365195125867079057644086477169679930461617) : ℚ), 1],
        [(-107965296470923/22268575535886 : ℚ),
        (-537709690835698696511583931974/381099282661250598974729366519 : ℚ),
        (-12848115474628355646494552391822891988808/704896138606638675424259401650225406195 : ℚ),
        ((-54103001929023158056234915657698809399576204097718)
        / 5638262956260774716011295302973592054513620903353 : ℚ),
        (375881450784950136600542565022793525729127260831536134770236
        / 25749703040433759664135851544805076576069626719410474098383 : ℚ),
        ((-(194758508 * 10 ^ 60 + 739555441483590703190074863381022053281112530236061318930207))
        / (2474769649 * 10 ^ 60
        + 644418521221332409365195125867079057644086477169679930461617) : ℚ),
        ((-(317134460769658288914 * 10 ^ 60
        + 917778060689542184411012324028904791075054404605301910099949))
        / (1221999967586029098498 * 10 ^ 60
        + 224902811254592035276093754043126564256993927686615149450390) : ℚ), 1],
        [(-799686808064767/11134287767943 : ℚ),
        (-8056572074008864500916112452884/381099282661250598974729366519 : ℚ),
        (-37842085016036580371149907144765515393768/704896138606638675424259401650225406195 : ℚ),
        ((-57077037885833942116978710050036297440761934504121)
        / 5638262956260774716011295302973592054513620903353 : ℚ), ((-(1 * 10 ^ 60
        + 53500273808259459919708703535043011444303241054023161182204))
        / 25749703040433759664135851544805076576069626719410474098383 : ℚ),
        ((188753047 * 10 ^ 60 + 778713381033355939658224938414110322476467745850756516647988)
        / (2474769649 * 10 ^ 60
        + 644418521221332409365195125867079057644086477169679930461617) : ℚ),
        ((-(13651918028194843008 * 10 ^ 60
        + 591937291881236182931956797492383994471088895036575808822791))
        / (111090906144184463499 * 10 ^ 60
        + 838627528295872003206917614003920596750635811607874104495490) : ℚ),
        ((-(38716983688775374797986949311980 * 10 ^ 60
        + 732183302348962248277092321617309745410681037446483028070267))
        / (173757839772555593427446960550076 * 10 ^ 60
        + 655339165702581437426213504367212112117813272351753121209667) : ℚ), 1]],
        [(173973246374109375/1406169071484928 : ℚ),
        (5954676291582040608980146351859375/20291071655613542127433137782784 : ℚ),
        (11014002165728729303504053150784771971796875
        / 1885603916804119106753518571116687521742848 : ℚ),
        (88097858691574604937676489108962375851775326614890625
        / 659390776829020314813150575402576098728486125961216 : ℚ), ((80 * 10 ^ 60
        + 467822001355498950424536077515864300217583498157731557446875) / (6 * 10 ^ 60
        + 974252640975832085632953857146556954625057878335616182124544) : ℚ),
        ((38668275775694 * 10 ^ 60
        + 39394083318896331173841673110275688851205776248913462765625) / (995347191 * 10 ^ 60
        + 963372870706086838374439943300952326809161791871690643341312) : ℚ),
        ((9546874746765852332017382 * 10 ^ 60
        + 53212926500275594482453461926283257765060051680855081171875)
        / (47830746196602700099 * 10 ^ 60
        + 120371040957787338159686880325326022578316748540896392249344) : ℚ),
        ((542993249289236229460771751718989547 * 10 ^ 60
        + 934892820566991956917201147537850368166476099228503780209375)
        / (9447209813691099080197629608928 * 10 ^ 60
        + 810480338399221807641173460730736625632281806889639364001792) : ℚ),
        ((4925378198006314891681021158044455315214878548 * 10 ^ 60
        + 90517948384341219190208088673692738335663028871762135609375)
        / (46642764952920897007047327771073837810923 * 10 ^ 60
        + 780032008532641088398170574765068331486595041491340232753152) : ℚ)]⟩
    loW := ⟨[[1], [(-52990149/43300121 : ℚ), 1], [(-50468586/43300121 : ℚ),
        (-10019184912411/716044578987551 : ℚ), 1], [(-52825097/43300121 : ℚ),
        (24091125511817/1432089157975102 : ℚ), (818873978651776914882/868996331315605917953 : ℚ),
        1], [(-51414885/43300121 : ℚ), (-54627943114884/716044578987551 : ℚ),
        (-1371058862462293930568/4344981656578029589765 : ℚ),
        (-982817774835926034281168165/18597741637805539342499768686 : ℚ), 1],
        [(104164177/43300121 : ℚ), (-5377388594971291/1432089157975102 : ℚ),
        (165738859944559629450343/4344981656578029589765 : ℚ),
        (-105587759505053331982044398773/18597741637805539342499768686 : ℚ),
        (16516747398685950069334475033614031193/2653715333109886039363380861409015727 : ℚ), 1],
        [(676011185/43300121 : ℚ), (-12110837096788792/716044578987551 : ℚ),
        (-503668776703254707643377/4344981656578029589765 : ℚ),
        (457448362932614891904433874977/9298870818902769671249884343 : ℚ),
        (55513597701129406730693500882167051708/2653715333109886039363380861409015727 : ℚ),
        ((-1730879751766689185792693452305984843673533357)
        / 10460861219476492411893509346976835723854385795 : ℚ), 1], [(35060138/43300121 : ℚ),
        (-787274205376605/260379846904564 : ℚ),
        (-8984055331949580923359/188912245938175199555 : ℚ),
        (-126049632002446309187559810651/37195483275611078684999537372 : ℚ),
        (-4984807542381569370986958246140138939/5307430666219772078726761722818031454 : ℚ),
        (19897257927120230728602610236145810103696086413
        / 198756363170053355825976677592559878753233330105 : ℚ),
        ((-103932496929348265843496189997211610320010012892870186749)
        / 8047302643840599140300754573071287869647151040017122054314 : ℚ), 1],
        [(1154623019/43300121 : ℚ), (-11405915758621737/2864178315950204 : ℚ),
        (-548314514102753007335692/4344981656578029589765 : ℚ),
        (-939063850925243464825710996057/37195483275611078684999537372 : ℚ),
        (-360526886003069486862536576927861758789/5307430666219772078726761722818031454 : ℚ),
        (9405661982818251096112898058197374314396519253
        / 39751272634010671165195335518511975750646666021 : ℚ),
        ((-2686838197726765438940990515137981555495692341107737434955)
        / 8047302643840599140300754573071287869647151040017122054314 : ℚ),
        ((-(6907561923 * 10 ^ 60
        + 566166665325704151097129550305160927128734174162658663913679)) / (1536636058 * 10 ^ 60
        + 589262268899365364399391896621518738792443447747149492643618) : ℚ), 1]],
        [(43300121/549755813888 : ℚ), (716044578987551/5951123315450970112 : ℚ),
        (4344981656578029589765/393649670301391403024908288 : ℚ),
        (9298870818902769671249884343/238867892694048516610060432965632 : ℚ),
        (2653715333109886039363380861409015727/51121082952852651957553823612118331555840 : ℚ),
        (198756363170053355825976677592559878753233330105
        / 1458895432780890433709144250847235971457877016576 : ℚ),
        (4023651321920299570150377286535643934823575520008561027157
        / 5750919273682715283183972362231785715650441479128570920960 : ℚ), ((768318029 * 10 ^ 60
        + 294631134449682682199695948310759369396221723873574746321809) / (42028488438 * 10 ^ 60
        + 392606319879147098483766390911006128158246628035862309371904) : ℚ),
        ((56798658535753032358 * 10 ^ 60
        + 87028578973552233530106044529120917896996963196957307941361)
        / (1689549214078776663472 * 10 ^ 60
        + 520231744130784838869983478966051840893938720596964637933568) : ℚ)]⟩
    hiW := ⟨[[1], [(52990149/1217020136833 : ℚ), 1], [(50468586/1217020136833 : ℚ),
        (-18510714249459531306/370257820808929202174729 : ℚ), 1], [(52825097/1217020136833 : ℚ),
        (-20008342598940845201/370257820808929202174729 : ℚ),
        (-24910352402935431077930441376696/450603222543769374838183012853650595 : ℚ), 1],
        [(51414885/1217020136833 : ℚ), (-35218547161765723941/740515641617858404349458 : ℚ),
        (-21507404341575652296442388117776/450603222543769374838183012853650595 : ℚ),
        ((-26906997517421385186277059299991784229481709)
        / 548371583214467134682070299980237777943639600801 : ℚ), 1],
        [(-104164177/1217020136833 : ℚ), (114356351046591246022/370257820808929202174729 : ℚ),
        (-1200776397675598174345059586889/12874377786964839281090943224390017 : ℚ),
        (15620657372154478707848953213592998287239830
        / 548371583214467134682070299980237777943639600801 : ℚ),
        ((-3426579162826785354065250225948532709540950638996553689)
        / 667353294977919067116054007052932837986474462938908670724634 : ℚ), 1],
        [(-676011185/1217020136833 : ℚ), (1184224125930577798537/740515641617858404349458 : ℚ),
        (78061031954418060883047227230217/64371888934824196405454716121950085 : ℚ),
        (204468794310769842055459302734664528622920256
        / 548371583214467134682070299980237777943639600801 : ℚ),
        ((-12544918411476866860826549233236112860643547799998538396)
        / 333676647488959533558027003526466418993237231469454335362317 : ℚ),
        ((1252443756 * 10 ^ 60 + 964848155944680417606590642228787489127745079478351145715888)
        / (39702538529 * 10 ^ 60
        + 621647402473692098796024141368289757927632402658720400569161) : ℚ), 1],
        [(-35060138/1217020136833 : ℚ), (295623323208030131403/1481031283235716808698916 : ℚ),
        (24189355001327321228270475500914/90120644508753874967636602570730119 : ℚ),
        (176017810475895731229872054043575837865301425
        / 548371583214467134682070299980237777943639600801 : ℚ),
        ((-45700568269802008403780015079480727809579247337754751615) / (1 * 10 ^ 60
        + 334706589955838134232108014105865675972948925877817341449268) : ℚ),
        ((3242655196 * 10 ^ 60 + 537165496793972551578900960349654086279117532475667404639681)
        / (1508696464125 * 10 ^ 60
        + 622601294000299754248917371995010801250031301031375221628118) : ℚ),
        ((-(2153659587553908366444 * 10 ^ 60
        + 155003801532580315542797788106073386029580239025205972922153))
        / (51926793747865814548398 * 10 ^ 60
        + 113026970540906376337224851963824224014742116184533573787818) : ℚ), 1],
        [(-1154623019/1217020136833 : ℚ), (2040308557544731358295/1481031283235716808698916 : ℚ),
        (780494201727831859496567711208073/450603222543769374838183012853650595 : ℚ),
        (1205455074935911717891436960217650316704476647
        / 548371583214467134682070299980237777943639600801 : ℚ),
        (3311765788488986598117270676057143132413993558725922098879 / (1 * 10 ^ 60
        + 334706589955838134232108014105865675972948925877817341449268) : ℚ),
        ((22314576137 * 10 ^ 60 + 518233470713915086217998273994196547590875016245750393571347)
        / (1508696464125 * 10 ^ 60
        + 622601294000299754248917371995010801250031301031375221628118) : ℚ),
        ((6884987703743628307351 * 10 ^ 60
        + 2460549330603378907728608360107793616723637273079339131351)
        / (51926793747865814548398 * 10 ^ 60
        + 113026970540906376337224851963824224014742116184533573787818) : ℚ),
        ((3456363138445160987574667552301768 * 10 ^ 60
        + 618729696937279026343471320102287342542797189200471915267161)
        / (1174499378390012654893483395516390477 * 10 ^ 60
        + 719330263350644558174217009776418735442470200691888854894602) : ℚ), 1]],
        [(1217020136833/549755813888 : ℚ),
        (370257820808929202174729/167265973960677760434176 : ℚ),
        (450603222543769374838183012853650595/203551389627210136079338640980836352 : ℚ),
        (548371583214467134682070299980237777943639600801
        / 247721741350105522367534250530454648286200463360 : ℚ),
        (333676647488959533558027003526466418993237231469454335362317
        / 150735233021560249441684434943233964964585101865650585862144 : ℚ),
        ((754348232062 * 10 ^ 60 + 811300647000149877124458685997505400625015650515687610814059)
        / (366881353831 * 10 ^ 60
        + 424439730979967598348784644655911508707428696721363400916992) : ℚ),
        ((25963396873932907274199 * 10 ^ 60
        + 56513485270453188168612425981912112007371058092266786893909)
        / (21826701382771827564450 * 10 ^ 60
        + 285704281923156736420505824120051728525768915528483988307968) : ℚ),
        ((587249689195006327446741697758195238 * 10 ^ 60
        + 859665131675322279087108504888209367721235100345944427447301)
        / (271197039214796667030633420040963247 * 10 ^ 60
        + 604352944558792005008763358848576437867264526140282291355648) : ℚ),
        ((1557048216562863971846474109687572642983855285332 * 10 ^ 60
        + 881193378930418945358324571198236508221243565577271284779161)
        / (1291375723355502972363173260099054114245207077917 * 10 ^ 60
        + 205954016929671013537469626133913965112116285236509935665152) : ℚ)]⟩
    outputW := ⟨[[1], [(-389821015891658809543180618977/344931099113774552702828216696 : ℚ), 1],
        [(-186742395542016956901277809105/172465549556887276351414108348 : ℚ),
        (1220965392024653956702323059079043238/25462415694618991980571629390670742523 : ℚ), 1],
        [(-391692902851868896681595641045/344931099113774552702828216696 : ℚ),
        (2036914464372066614780369149880237023/25462415694618991980571629390670742523 : ℚ),
        (4996265685659361402363726964674251834923507
        / 6856230132979698167796590526355234712105227 : ℚ), 1],
        [(-1908947095820382403023005477637/1724655495568872763514141083480 : ℚ),
        (-170437286666763304027999941041497259/42437359491031653300952715651117904205 : ℚ),
        (6197279070366795133575880802825010027585963
        / 34281150664898490838982952631776173560526135 : ℚ),
        ((-40886768133486887429266571545902253637501001237762)
        / 2783499075717307821418579454166407344514455319714825 : ℚ), 1],
        [(199550717435941762108017907325/344931099113774552702828216696 : ℚ),
        (-58430019248493047062580942980278148151/25462415694618991980571629390670742523 : ℚ),
        (5686659505090046932104777142147166067451564067
        / 342811506648984908389829526317761735605261350 : ℚ),
        ((-2270917708589025295361779681696491493535941739410628)
        / 556699815143461564283715890833281468902891063942965 : ℚ),
        (157886754466708979291884794913034116079066159693488115871895
        / 510395635905460859960753292479300574037718854571395444753846 : ℚ), 1],
        [(3273615420233646679462703660125/344931099113774552702828216696 : ℚ),
        (-314457615952259123184509414860653235463/25462415694618991980571629390670742523 : ℚ),
        ((-18685192957776016442459771555282744085434792163)
        / 342811506648984908389829526317761735605261350 : ℚ),
        (16148857534180724707503469274877467890269435690575996
        / 556699815143461564283715890833281468902891063942965 : ℚ), ((10 * 10 ^ 60
        + 144558908191964015617353761304110196656495476339496770777985)
        / 510395635905460859960753292479300574037718854571395444753846 : ℚ),
        ((-(626064133868 * 10 ^ 60
        + 300679087033433342036618408461442155443938460132052491085226))
        / (366502224726 * 10 ^ 60
        + 868288171222745852489621810747918240726205975623820053008159) : ℚ), 1],
        [(80333940546973226687654191025/172465549556887276351414108348 : ℚ),
        (-21598519360600498703275355390989373722/8487471898206330660190543130223580841 : ℚ),
        ((-3585147890554339551777000121974037545289344471)
        / 171405753324492454194914763158880867802630675 : ℚ),
        ((-569109262282018208595514360002156037411314759503781)
        / 111339963028692312856743178166656293780578212788593 : ℚ), ((1 * 10 ^ 60
        + 626933789812223287991616518932185568158858585135779635846175)
        / 510395635905460859960753292479300574037718854571395444753846 : ℚ),
        ((-(39528779742 * 10 ^ 60
        + 570689491741337646568024263613182116397474373408179931231093))
        / (733004449453 * 10 ^ 60
        + 736576342445491704979243621495836481452411951247640106016318) : ℚ),
        ((-(5514192031745102472166 * 10 ^ 60
        + 53685519556518197441345902194413718633747234885985882136231))
        / (52961670004591883644500 * 10 ^ 60
        + 843117778574742209270188255728171532183117141687651792577422) : ℚ), 1],
        [(8399333591464524306678704146255/344931099113774552702828216696 : ℚ),
        (-39453853488940454959019002367119177575/8487471898206330660190543130223580841 : ℚ),
        ((-21509091469953489011609201153708509355282088057)
        / 342811506648984908389829526317761735605261350 : ℚ),
        ((-15120358550078984536579298451111181752348149605156011)
        / 556699815143461564283715890833281468902891063942965 : ℚ), ((-(11 * 10 ^ 60
        + 289543844754599516195825097929498093642468427110805647270155))
        / 255197817952730429980376646239650287018859427285697722376923 : ℚ),
        ((-(185634061628 * 10 ^ 60
        + 95462162480307528995545337475446214395789885048395136846753))
        / (733004449453 * 10 ^ 60
        + 736576342445491704979243621495836481452411951247640106016318) : ℚ),
        ((-(105270431988727871053656 * 10 ^ 60
        + 936495386852936533643747494568678560661667518227941943797549))
        / (52961670004591883644500 * 10 ^ 60
        + 843117778574742209270188255728171532183117141687651792577422) : ℚ),
        ((-(306390996936769918072901174762296 * 10 ^ 60
        + 263195815743966116245211912009341093746469668540220284129859))
        / (144237993472719340656351852088560 * 10 ^ 60
        + 700805007062405149760750608839043845351963552664968946489199) : ℚ), 1]],
        [(129349162167665457263560581261/1531014693824728454443210217881600 : ℚ),
        (7006054633138723806384429510832381429656089490381
        / 52124513963336849010802339335406113355653488482189312 : ℚ),
        (15720923558187461069551600659935361060595816607870865575
        / 641295245062201298280755068761994255521877793259676422373376 : ℚ), ((51 * 10 ^ 60
        + 59168487531073164800717962271146353311983359527161073862785) / (1036084 * 10 ^ 60
        + 204122374948263152480188855797230113627296588837518514847744) : ℚ),
        ((70218390755 * 10 ^ 60 + 927582331495147739479890255992541661226195719711331935347181)
        / (1051576219221284 * 10 ^ 60
        + 96933467036100213602350159257517819261469607439112339456000) : ℚ),
        ((100844108445922837943646 * 10 ^ 60
        + 565994663581043874439759189937339152597441776474203877252873)
        / (964110097601154883079227 * 10 ^ 60
        + 1555729974740151943973215122848461851612660546715149926400) : ℚ),
        ((7286275543621145035371594640598873 * 10 ^ 60
        + 234315425172767352949328611100162511095461598741246897642017)
        / (55384250302314282061796997109417927 * 10 ^ 60
        + 44685963241744382024523440468000764239713048591397969461248) : ℚ),
        ((119062457533171570063583082309261131573726728 * 10 ^ 60
        + 173877160381686105394350630821870086833046412668796410777259)
        / (4001670644903797763854002033814832362700057083 * 10 ^ 60
        + 123193114332233328190470050278186259083136157337949036347392) : ℚ),
        ((126336272402268533463458238099093617541280628952633283 * 10 ^ 60
        + 967287880486908816441028461458219037151645858151291002427579)
        / (21796629309822095243691556187294914445226160763007981451 * 10 ^ 60
        + 875520448397910902290091203617553983206476503086505947824128) : ℚ)]⟩
    inputW := ⟨[[1]], [(86688368439571643/54392568451956736 : ℚ)]⟩ }
  xinf := [1, 0, 0, 0, 0, (-1/200 : ℚ), (-1/200 : ℚ), (-1/200 : ℚ), (-1/200 : ℚ)]
  g := (4196401/4194304 : ℚ)
  order := 10
  expTerms := 30
  points := [⟨[(-1), 0, 0, 0, 0, (1/200 : ℚ), (1/200 : ℚ), (1/200 : ℚ), (1/200 : ℚ)], 0,
      (23611562083/524288 : ℚ)⟩,
    ⟨[(-473647129989/549755813888 : ℚ), (12974742111/549755813888 : ℚ),
        (102542157527/1099511627776 : ℚ), (1511132629/274877906944 : ℚ),
        (11395814037/1099511627776 : ℚ), (5010252889/1099511627776 : ℚ),
        (2722087897/549755813888 : ℚ), (1368738793/274877906944 : ℚ),
        (2746456163/549755813888 : ℚ)], (18031/140737488355328 : ℚ), (5815582707/131072 : ℚ)⟩,
    ⟨[(-816149999979/1099511627776 : ℚ), (27104421665/1099511627776 : ℚ),
        (102492405233/549755813888 : ℚ), (1586134359/137438953472 : ℚ),
        (772663727/34359738368 : ℚ), (4062276057/1099511627776 : ℚ),
        (2642560339/549755813888 : ℚ), (2702482483/549755813888 : ℚ),
        (5478135377/1099511627776 : ℚ)], (139971/562949953421312 : ℚ), (45836529887/1048576 : ℚ)⟩,
    ⟨[(-87895183499/137438953472 : ℚ), (5208952049/549755813888 : ℚ),
        (151237798069/549755813888 : ℚ), (19940532837/1099511627776 : ℚ),
        (20225063147/549755813888 : ℚ), (3416999615/1099511627776 : ℚ),
        (2510761093/549755813888 : ℚ), (5282379473/1099511627776 : ℚ),
        (5451301427/1099511627776 : ℚ)], (403295/1125899906842624 : ℚ), (45158576061/1048576 : ℚ)⟩,
    ⟨[(-37863448055/68719476736 : ℚ), (-4843155563/1099511627776 : ℚ),
        (380128960985/1099511627776 : ℚ), (13558326897/549755813888 : ℚ),
        (57736620955/1099511627776 : ℚ), (838476115/274877906944 : ℚ),
        (4666031625/1099511627776 : ℚ), (2492691/536870912 : ℚ), (676341759/137438953472 : ℚ)],
        (501493/1125899906842624 : ℚ), (22245324819/524288 : ℚ)⟩,
    ⟨[(-521945578009/1099511627776 : ℚ), (-2695358357/549755813888 : ℚ),
        (428331775067/1099511627776 : ℚ), (33666940635/1099511627776 : ℚ),
        (9487830981/137438953472 : ℚ), (111531349/34359738368 : ℚ),
        (4245130949/1099511627776 : ℚ), (304740851/68719476736 : ℚ),
        (2677737669/549755813888 : ℚ)], (295595/562949953421312 : ℚ), (43832602307/1048576 : ℚ)⟩,
    ⟨[(-449686967903/1099511627776 : ℚ), (3409469021/549755813888 : ℚ),
        (450362205481/1099511627776 : ℚ), (4951842811/137438953472 : ℚ),
        (23806327871/274877906944 : ℚ), (891512721/274877906944 : ℚ),
        (1894343663/549755813888 : ℚ), (2299917043/549755813888 : ℚ),
        (660593839/137438953472 : ℚ)], (337513/562949953421312 : ℚ), (21592143975/524288 : ℚ)⟩,
    ⟨[(-48428988007/137438953472 : ℚ), (9855643505/549755813888 : ℚ),
        (457964226135/1099511627776 : ℚ), (45366205301/1099511627776 : ℚ),
        (116628430845/1099511627776 : ℚ), (1555415195/549755813888 : ℚ),
        (1659004891/549755813888 : ℚ), (4280064953/1099511627776 : ℚ),
        (324827213/68719476736 : ℚ)], (742303/1125899906842624 : ℚ), (42545562607/1048576 : ℚ)⟩,
    ⟨[(-166897743313/549755813888 : ℚ), (23169695309/1099511627776 : ℚ),
        (461199749427/1099511627776 : ℚ), (1600041657/34359738368 : ℚ),
        (70390801273/549755813888 : ℚ), (2368802911/1099511627776 : ℚ),
        (2842282231/1099511627776 : ℚ), (489592981/137438953472 : ℚ),
        (5090883077/1099511627776 : ℚ)], (400811/562949953421312 : ℚ), (10479071113/262144 : ℚ)⟩,
    ⟨[(-35948067817/137438953472 : ℚ), (8375417705/549755813888 : ℚ),
        (57754489373/137438953472 : ℚ), (56946222017/1099511627776 : ℚ),
        (41873150963/274877906944 : ℚ), (52767297/34359738368 : ℚ),
        (2364253631/1099511627776 : ℚ), (438699017/137438953472 : ℚ),
        (4963432313/1099511627776 : ℚ)], (858237/1125899906842624 : ℚ), (20648156877/524288 : ℚ)⟩,
    ⟨[(-61942770663/274877906944 : ℚ), (980471031/137438953472 : ℚ),
        (56992133295/137438953472 : ℚ), (62064862479/1099511627776 : ℚ),
        (195835394449/1099511627776 : ℚ), (1286846863/1099511627776 : ℚ),
        (944222127/549755813888 : ℚ), (1530589581/549755813888 : ℚ),
        (4813116903/1099511627776 : ℚ)], (452257/562949953421312 : ℚ), (20342756425/524288 : ℚ)⟩,
    ⟨[(-106734716785/549755813888 : ℚ), (1978623363/549755813888 : ℚ),
        (438310084985/1099511627776 : ℚ), (66015910573/1099511627776 : ℚ),
        (112381026265/549755813888 : ℚ), (1111173523/1099511627776 : ℚ),
        (1424684943/1099511627776 : ℚ), (2578367703/1099511627776 : ℚ),
        (4639033753/1099511627776 : ℚ)], (235969/281474976710656 : ℚ), (40083746111/1048576 : ℚ)⟩,
    ⟨[(-183916535299/1099511627776 : ℚ), (6689200627/1099511627776 : ℚ),
        (102369478079/274877906944 : ℚ), (2141907679/34359738368 : ℚ),
        (63403791069/274877906944 : ℚ), (949352227/1099511627776 : ℚ),
        (492620309/549755813888 : ℚ), (1035566707/549755813888 : ℚ),
        (1110251647/274877906944 : ℚ)], (490933/562949953421312 : ℚ), (39490879917/1048576 : ℚ)⟩,
    ⟨[(-158454966553/1099511627776 : ℚ), (5918544289/549755813888 : ℚ),
        (374500089591/1099511627776 : ℚ), (69681355297/1099511627776 : ℚ),
        (282170650505/1099511627776 : ℚ), (641133313/1099511627776 : ℚ),
        (289677257/549755813888 : ℚ), (775096229/549755813888 : ℚ),
        (2109605027/549755813888 : ℚ)], (63359/70368744177664 : ℚ), (38906782621/1048576 : ℚ)⟩,
    ⟨[(-136518320033/1099511627776 : ℚ), (14142985903/1099511627776 : ℚ),
        (21197060807/68719476736 : ℚ), (34790610047/549755813888 : ℚ),
        (155151192477/549755813888 : ℚ), (198246331/1099511627776 : ℚ),
        (105130133/549755813888 : ℚ), (256353577/274877906944 : ℚ),
        (3973935321/1099511627776 : ℚ)], (520007/562949953421312 : ℚ), (38331324527/1048576 : ℚ)⟩,
    ⟨[(-58809301185/549755813888 : ℚ), (5894774249/549755813888 : ℚ),
        (4783897461/17179869184 : ℚ), (68293417707/1099511627776 : ℚ),
        (84410306783/274877906944 : ℚ), (-60599291/274877906944 : ℚ),
        (-30854887/274877906944 : ℚ), (505845571/1099511627776 : ℚ),
        (1852831435/549755813888 : ℚ)], (1065355/1125899906842624 : ℚ), (18882188927/524288 : ℚ)⟩,
    ⟨[(-101335378433/1099511627776 : ℚ), (7090318927/1099511627776 : ℚ),
        (137343519215/549755813888 : ℚ), (65745910391/1099511627776 : ℚ),
        (363517789011/1099511627776 : ℚ), (-17379513/34359738368 : ℚ),
        (-423922213/1099511627776 : ℚ), (321621/549755813888 : ℚ),
        (3415310669/1099511627776 : ℚ)], (543643/562949953421312 : ℚ), (4650727089/131072 : ℚ)⟩,
    ⟨[(-43653209251/549755813888 : ℚ), (1848787781/549755813888 : ℚ),
        (30324783729/137438953472 : ℚ), (30930442587/549755813888 : ℚ),
        (96795379639/274877906944 : ℚ), (-727204785/1099511627776 : ℚ),
        (-691684539/1099511627776 : ℚ), (-240186527/549755813888 : ℚ),
        (3104404619/1099511627776 : ℚ)], (276239/281474976710656 : ℚ), (18327758537/524288 : ℚ)⟩,
    ⟨[(-75219640263/1099511627776 : ℚ), (1687787993/549755813888 : ℚ),
        (209238752119/1099511627776 : ℚ), (56693691983/1099511627776 : ℚ),
        (408066331541/1099511627776 : ℚ), (-209024155/274877906944 : ℚ),
        (-925537743/1099511627776 : ℚ), (-927234751/1099511627776 : ℚ),
        (693757467/274877906944 : ℚ)], (70111/70368744177664 : ℚ), (36113356747/1048576 : ℚ)⟩,
    ⟨[(-64806166355/1099511627776 : ℚ), (5033118009/1099511627776 : ℚ),
        (176173279649/1099511627776 : ℚ), (50471466415/1099511627776 : ℚ),
        (425886663779/1099511627776 : ℚ), (-486560911/549755813888 : ℚ),
        (-1124816317/1099511627776 : ℚ), (-1331053181/1099511627776 : ℚ),
        (303702851/137438953472 : ℚ)], (1136817/1125899906842624 : ℚ), (2223700959/65536 : ℚ)⟩,
    ⟨[(-27917171519/549755813888 : ℚ), (6271737029/1099511627776 : ℚ),
        (36472296081/274877906944 : ℚ), (43517597779/1099511627776 : ℚ),
        (27533254473/68719476736 : ℚ), (-1164392321/1099511627776 : ℚ),
        (-40347467/34359738368 : ℚ), (-1685081411/1099511627776 : ℚ),
        (1035385957/549755813888 : ℚ)], (1148815/1125899906842624 : ℚ), (8763243565/262144 : ℚ)⟩,
    ⟨[(-41444945117/1099511627776 : ℚ), (3528450211/1099511627776 : ℚ),
        (98140771223/1099511627776 : ℚ), (28582573355/1099511627776 : ℚ),
        (114948453665/274877906944 : ℚ), (-1520470633/1099511627776 : ℚ),
        (-385196387/274877906944 : ℚ), (-1114309351/549755813888 : ℚ),
        (1323530927/1099511627776 : ℚ)], (3134979/281474976710656 : ℚ), (34023727373/1048576 : ℚ)⟩,
    ⟨[(-7690980955/274877906944 : ℚ), (406993257/549755813888 : ℚ),
        (62439583821/1099511627776 : ℚ), (13678900161/1099511627776 : ℚ),
        (14514040983/34359738368 : ℚ), (-1636721005/1099511627776 : ℚ),
        (-1705572737/1099511627776 : ℚ), (-2545657553/1099511627776 : ℚ),
        (34769517/68719476736 : ℚ)], (20910133/1125899906842624 : ℚ), (16512350931/524288 : ℚ)⟩,
    ⟨[(-22835571531/1099511627776 : ℚ), (1011738963/549755813888 : ℚ),
        (8828008319/274877906944 : ℚ), (507453759/1099511627776 : ℚ),
        (454231734921/1099511627776 : ℚ), (-1725291245/1099511627776 : ℚ),
        (-1804905129/1099511627776 : ℚ), (-1324530837/549755813888 : ℚ),
        (-206185207/1099511627776 : ℚ)], (14011741/562949953421312 : ℚ), (32055010351/1048576 : ℚ)⟩,
    ⟨[(-16950481681/1099511627776 : ℚ), (1443363133/1099511627776 : ℚ),
        (20252732011/1099511627776 : ℚ), (-4624936313/549755813888 : ℚ),
        (215296010271/549755813888 : ℚ), (-58012959/34359738368 : ℚ),
        (-1860306463/1099511627776 : ℚ), (-2578259643/1099511627776 : ℚ),
        (-117551437/137438953472 : ℚ)], (33012105/1125899906842624 : ℚ), (31113791515/1048576 : ℚ)⟩,
    ⟨[(-12582073053/1099511627776 : ℚ), (180633205/1099511627776 : ℚ),
        (7226937985/549755813888 : ℚ), (-14844246761/1099511627776 : ℚ),
        (395240712053/1099511627776 : ℚ), (-950314475/549755813888 : ℚ),
        (-1895146041/1099511627776 : ℚ), (-1195812123/549755813888 : ℚ),
        (-1625562865/1099511627776 : ℚ)], (36971959/1125899906842624 : ℚ),
        (30200209323/1048576 : ℚ)⟩,
    ⟨[(-9339472783/1099511627776 : ℚ), (215271575/274877906944 : ℚ),
        (13703272897/1099511627776 : ℚ), (-8147349231/549755813888 : ℚ),
        (175149669209/549755813888 : ℚ), (-482235263/274877906944 : ℚ),
        (-961733439/549755813888 : ℚ), (-1076118821/549755813888 : ℚ),
        (-2243889179/1099511627776 : ℚ)], (20089909/562949953421312 : ℚ), (14656726145/524288 : ℚ)⟩,
    ⟨[(-6932542157/1099511627776 : ℚ), (141628137/137438953472 : ℚ),
        (17987689325/1099511627776 : ℚ), (-438251545/34359738368 : ℚ),
        (298619313687/1099511627776 : ℚ), (-500667347/274877906944 : ℚ),
        (-1955415455/1099511627776 : ℚ), (-479969041/274877906944 : ℚ),
        (-2781817413/1099511627776 : ℚ)], (42402351/1125899906842624 : ℚ), (3556591595/131072 : ℚ)⟩,
    ⟨[(-5145915821/1099511627776 : ℚ), (378815711/549755813888 : ℚ),
        (25666651993/1099511627776 : ℚ), (-4503156857/549755813888 : ℚ),
        (243029076517/1099511627776 : ℚ), (-2063163067/1099511627776 : ℚ),
        (-250037307/137438953472 : ℚ), (-1743907259/1099511627776 : ℚ),
        (-403821823/137438953472 : ℚ)], (44276777/1125899906842624 : ℚ), (6904321551/262144 : ℚ)⟩,
    ⟨[(-1909865749/549755813888 : ℚ), (582270337/549755813888 : ℚ),
        (33937991499/1099511627776 : ℚ), (-1269089269/549755813888 : ℚ),
        (186151653991/1099511627776 : ℚ), (-1061503269/549755813888 : ℚ),
        (-2061988083/1099511627776 : ℚ), (-1656008801/1099511627776 : ℚ),
        (-3585864981/1099511627776 : ℚ)], (22846157/562949953421312 : ℚ),
        (26806370541/1048576 : ℚ)⟩,
    ⟨[(-354415745/137438953472 : ℚ), (764299651/549755813888 : ℚ), (10523395711/274877906944 : ℚ),
        (129998685/34359738368 : ℚ), (130557333825/1099511627776 : ℚ),
        (-1107868115/549755813888 : ℚ), (-1070355269/549755813888 : ℚ),
        (-834315449/549755813888 : ℚ), (-961926841/274877906944 : ℚ)],
        (46713323/1125899906842624 : ℚ), (3252408185/131072 : ℚ)⟩,
    ⟨[(-2104617381/1099511627776 : ℚ), (707618393/549755813888 : ℚ),
        (24634125559/549755813888 : ℚ), (5010638009/549755813888 : ℚ),
        (78439523331/1099511627776 : ℚ), (-36152533/17179869184 : ℚ),
        (-1117785993/549755813888 : ℚ), (-1776999133/1099511627776 : ℚ),
        (-4020117867/1099511627776 : ℚ)], (23793001/562949953421312 : ℚ), (3156908985/131072 : ℚ)⟩,
    ⟨[(-390556005/274877906944 : ℚ), (1501750105/1099511627776 : ℚ),
        (53852335947/1099511627776 : ℚ), (14230863319/1099511627776 : ℚ),
        (15727997291/549755813888 : ℚ), (-1204368333/549755813888 : ℚ),
        (-2342820929/1099511627776 : ℚ), (-490486057/274877906944 : ℚ),
        (-2055145141/549755813888 : ℚ)], (48205283/1125899906842624 : ℚ),
        (24513711127/1048576 : ℚ)⟩,
    ⟨[(-289903513/274877906944 : ℚ), (1575708411/1099511627776 : ℚ),
        (13794870817/274877906944 : ℚ), (1023560281/68719476736 : ℚ),
        (-1146001955/137438953472 : ℚ), (-2512394691/1099511627776 : ℚ),
        (-2456226383/1099511627776 : ℚ), (-1097490807/549755813888 : ℚ),
        (-2063899773/549755813888 : ℚ)], (48686431/1125899906842624 : ℚ), (2974240567/131072 : ℚ)⟩,
    ⟨[(-430381537/549755813888 : ℚ), (1323447523/1099511627776 : ℚ),
        (26447013357/549755813888 : ℚ), (2051472735/137438953472 : ℚ),
        (-5339076605/137438953472 : ℚ), (-326195327/137438953472 : ℚ),
        (-642184867/274877906944 : ℚ), (-2444309457/1099511627776 : ℚ),
        (-4083849319/1099511627776 : ℚ)], (49082761/1125899906842624 : ℚ),
        (11547636379/524288 : ℚ)⟩,
    ⟨[(-79866343/137438953472 : ℚ), (129841747/137438953472 : ℚ), (46417748757/1099511627776 : ℚ),
        (14558392625/1099511627776 : ℚ), (-69006116955/1099511627776 : ℚ),
        (-2687376567/1099511627776 : ℚ), (-1336128295/549755813888 : ℚ),
        (-2679519637/1099511627776 : ℚ), (-3990371813/1099511627776 : ℚ)],
        (49356827/1125899906842624 : ℚ), (11208567611/524288 : ℚ)⟩,
    ⟨[(-474268133/1099511627776 : ℚ), (727243249/1099511627776 : ℚ), (2234137439/68719476736 : ℚ),
        (11255352573/1099511627776 : ℚ), (-44154625135/549755813888 : ℚ),
        (-686675631/274877906944 : ℚ), (-2757966245/1099511627776 : ℚ),
        (-1437637557/549755813888 : ℚ), (-964802315/274877906944 : ℚ)],
        (24792505/562949953421312 : ℚ), (2719863697/131072 : ℚ)⟩,
    ⟨[(-352041695/1099511627776 : ℚ), (229917491/1099511627776 : ℚ),
        (5340749403/274877906944 : ℚ), (440361649/68719476736 : ℚ),
        (-25312329581/274877906944 : ℚ), (-1389630489/549755813888 : ℚ),
        (-2817657995/1099511627776 : ℚ), (-3013799315/1099511627776 : ℚ),
        (-3701465049/1099511627776 : ℚ)], (49760791/1125899906842624 : ℚ),
        (21120011153/1048576 : ℚ)⟩,
    ⟨[(-261314953/1099511627776 : ℚ), (-323091287/1099511627776 : ℚ),
        (1926332581/549755813888 : ℚ), (2459223431/1099511627776 : ℚ),
        (-424866585/4294967296 : ℚ), (-2776035105/1099511627776 : ℚ),
        (-2844225161/1099511627776 : ℚ), (-3085497695/1099511627776 : ℚ),
        (-3526931887/1099511627776 : ℚ)], (49885591/1125899906842624 : ℚ),
        (10249936229/524288 : ℚ)⟩,
    ⟨[(-193969935/1099511627776 : ℚ), (-215944749/274877906944 : ℚ),
        (-7926612231/549755813888 : ℚ), (-2047894021/1099511627776 : ℚ),
        (-3499435903/34359738368 : ℚ), (-1368432707/549755813888 : ℚ),
        (-2832082229/1099511627776 : ℚ), (-96507755/34359738368 : ℚ),
        (-1671837899/549755813888 : ℚ)], (195283/4398046511104 : ℚ), (9948971327/524288 : ℚ)⟩,
    ⟨[(-143980799/1099511627776 : ℚ), (-723283451/549755813888 : ℚ),
        (-9128751547/274877906944 : ℚ), (-6133534033/1099511627776 : ℚ),
        (-112092727237/1099511627776 : ℚ), (-2660548679/1099511627776 : ℚ),
        (-694486875/274877906944 : ℚ), (-3025988159/1099511627776 : ℚ),
        (-1578916019/549755813888 : ℚ)], (50069397/1125899906842624 : ℚ),
        (19313687081/1048576 : ℚ)⟩,
    ⟨[(-53437329/549755813888 : ℚ), (-2009356957/1099511627776 : ℚ),
        (-56897331363/1099511627776 : ℚ), (-4797141207/549755813888 : ℚ),
        (-110283525141/1099511627776 : ℚ), (-2545715405/1099511627776 : ℚ),
        (-1340566019/549755813888 : ℚ), (-2906763993/1099511627776 : ℚ),
        (-1486776503/549755813888 : ℚ)], (50127889/1125899906842624 : ℚ),
        (18746586779/1048576 : ℚ)⟩,
    ⟨[(-79331359/1099511627776 : ℚ), (-2488862495/1099511627776 : ℚ),
        (-75796086563/1099511627776 : ℚ), (-12348465661/1099511627776 : ℚ),
        (-107633284023/1099511627776 : ℚ), (-299540169/137438953472 : ℚ),
        (-2543462251/1099511627776 : ℚ), (-342590983/137438953472 : ℚ),
        (-2793103265/1099511627776 : ℚ)], (25088385/562949953421312 : ℚ), (9098069011/524288 : ℚ)⟩,
    ⟨[(-29443203/549755813888 : ℚ), (-724526053/274877906944 : ℚ),
        (-46047173047/549755813888 : ℚ), (-3600945045/274877906944 : ℚ),
        (-52518876373/549755813888 : ℚ), (-2217555415/1099511627776 : ℚ),
        (-2369197143/1099511627776 : ℚ), (-634637521/274877906944 : ℚ),
        (-654276293/274877906944 : ℚ)], (50210647/1125899906842624 : ℚ), (17661851879/1048576 : ℚ)⟩,
    ⟨[(-43710443/1099511627776 : ℚ), (-1608114549/549755813888 : ℚ),
        (-104953471597/1099511627776 : ℚ), (-7913160835/549755813888 : ℚ),
        (-103170041569/1099511627776 : ℚ), (-1007228703/549755813888 : ℚ),
        (-2164644389/1099511627776 : ℚ), (-577576065/274877906944 : ℚ),
        (-1222439099/549755813888 : ℚ)], (12559601/281474976710656 : ℚ), (17143253773/1048576 : ℚ)⟩,
    ⟨[(-6020957/274877906944 : ℚ), (-875488071/274877906944 : ℚ), (-29649997187/274877906944 : ℚ),
        (-4281516873/274877906944 : ℚ), (-51532808107/549755813888 : ℚ),
        (-1564719975/1099511627776 : ℚ), (-1696242211/1099511627776 : ℚ),
        (-904854771/549755813888 : ℚ), (-2104875657/1099511627776 : ℚ)],
        (36283487/562949953421312 : ℚ), (8075646315/524288 : ℚ)⟩,
    ⟨[(-3317461/274877906944 : ℚ), (-3385520763/1099511627776 : ℚ),
        (-116396444423/1099511627776 : ℚ), (-8419271929/549755813888 : ℚ),
        (-107849244419/1099511627776 : ℚ), (-552227283/549755813888 : ℚ),
        (-1204904201/1099511627776 : ℚ), (-323754237/274877906944 : ℚ),
        (-1756794307/1099511627776 : ℚ)], (20790797/281474976710656 : ℚ), (7608364697/524288 : ℚ)⟩,
    ⟨[(-3655747/549755813888 : ℚ), (-2969558715/1099511627776 : ℚ),
        (-102336462257/1099511627776 : ℚ), (-15285605985/1099511627776 : ℚ),
        (-7193048435/68719476736 : ℚ), (-681209303/1099511627776 : ℚ),
        (-749116139/1099511627776 : ℚ), (-202146557/274877906944 : ℚ),
        (-1387856867/1099511627776 : ℚ)], (88044389/1125899906842624 : ℚ),
        (14336242849/1048576 : ℚ)⟩,
    ⟨[(-4028529/1099511627776 : ℚ), (-2416148123/1099511627776 : ℚ),
        (-41231408179/549755813888 : ℚ), (-12714052355/1099511627776 : ℚ),
        (-120980679757/1099511627776 : ℚ), (-323825083/1099511627776 : ℚ),
        (-365719189/1099511627776 : ℚ), (-192510635/549755813888 : ℚ),
        (-996091567/1099511627776 : ℚ)], (704955/8796093022208 : ℚ), (13506703951/1048576 : ℚ)⟩,
    ⟨[(-1109831/549755813888 : ℚ), (-116568913/68719476736 : ℚ), (-62458312627/1099511627776 : ℚ),
        (-9570459717/1099511627776 : ℚ), (-61000732177/549755813888 : ℚ),
        (-5119735/137438953472 : ℚ), (-16634319/274877906944 : ℚ), (-24470597/549755813888 : ℚ),
        (-592066975/1099511627776 : ℚ)], (91207519/1125899906842624 : ℚ), (1590645589/131072 : ℚ)⟩,
    ⟨[(-611501/549755813888 : ℚ), (-351965181/274877906944 : ℚ), (-46035254563/1099511627776 : ℚ),
        (-407602999/68719476736 : ℚ), (-116079424357/1099511627776 : ℚ),
        (174484091/1099511627776 : ℚ), (156394193/1099511627776 : ℚ), (96071793/549755813888 : ℚ),
        (-195844329/1099511627776 : ℚ)], (22911793/281474976710656 : ℚ), (11988847727/1048576 : ℚ)⟩,
    ⟨[(-673857/1099511627776 : ℚ), (-1075852913/1099511627776 : ℚ),
        (-34510473777/1099511627776 : ℚ), (-2102489909/549755813888 : ℚ),
        (-103046736445/1099511627776 : ℚ), (337603557/1099511627776 : ℚ),
        (80352513/274877906944 : ℚ), (351171515/1099511627776 : ℚ),
        (168784163/1099511627776 : ℚ)], (11481649/140737488355328 : ℚ), (1411892037/131072 : ℚ)⟩,
    ⟨[(-185643/549755813888 : ℚ), (-852857633/1099511627776 : ℚ),
        (-27292763735/1099511627776 : ℚ), (-2926535967/1099511627776 : ℚ),
        (-10552256007/137438953472 : ℚ), (58042033/137438953472 : ℚ),
        (448075899/1099511627776 : ℚ), (227946341/549755813888 : ℚ),
        (480392115/1099511627776 : ℚ)], (91952387/1125899906842624 : ℚ), (10641565133/1048576 : ℚ)⟩,
    ⟨[(-204573/1099511627776 : ℚ), (-348447209/549755813888 : ℚ),
        (-22764292577/1099511627776 : ℚ), (-317299869/137438953472 : ℚ),
        (-31367092321/549755813888 : ℚ), (70812535/137438953472 : ℚ),
        (551068799/1099511627776 : ℚ), (536417687/1099511627776 : ℚ),
        (362241277/549755813888 : ℚ)], (11500061/140737488355328 : ℚ), (10025811597/1048576 : ℚ)⟩,
    ⟨[(-112717/1099511627776 : ℚ), (-561085237/1099511627776 : ℚ), (-4778419871/274877906944 : ℚ),
        (-2566532309/1099511627776 : ℚ), (-40768279895/1099511627776 : ℚ),
        (649822697/1099511627776 : ℚ), (318860323/549755813888 : ℚ),
        (612914307/1099511627776 : ℚ), (895570609/1099511627776 : ℚ)],
        (46011725/562949953421312 : ℚ), (9445687447/1048576 : ℚ)⟩,
    ⟨[(-62105/1099511627776 : ℚ), (-102303053/274877906944 : ℚ), (-3726421407/274877906944 : ℚ),
        (-2484671435/1099511627776 : ℚ), (-10422716905/549755813888 : ℚ),
        (357199765/549755813888 : ℚ), (354249609/549755813888 : ℚ), (689765047/1099511627776 : ℚ),
        (498384247/549755813888 : ℚ)], (23008511/281474976710656 : ℚ), (8899131055/1048576 : ℚ)⟩,
    ⟨[(-34219/1099511627776 : ℚ), (-223560745/1099511627776 : ℚ), (-9366901971/1099511627776 : ℚ),
        (-1959974417/1099511627776 : ℚ), (-4427089183/1099511627776 : ℚ),
        (189176351/274877906944 : ℚ), (379622991/549755813888 : ℚ), (757960479/1099511627776 : ℚ),
        (518764815/549755813888 : ℚ)], (11504865/140737488355328 : ℚ), (4192100045/524288 : ℚ)⟩,
    ⟨[(-9427/549755813888 : ℚ), (-3135517/549755813888 : ℚ), (-1222780943/549755813888 : ℚ),
        (-950479663/1099511627776 : ℚ), (7996874465/1099511627776 : ℚ),
        (386100983/549755813888 : ℚ), (784105931/1099511627776 : ℚ), (50176455/68719476736 : ℚ),
        (515263835/549755813888 : ℚ)], (92041075/1125899906842624 : ℚ), (3949532303/524288 : ℚ)⟩,
    ⟨[(-2597/274877906944 : ℚ), (224601377/1099511627776 : ℚ), (5296880583/1099511627776 : ℚ),
        (354402937/1099511627776 : ℚ), (4188249085/274877906944 : ℚ),
        (757754141/1099511627776 : ℚ), (778340593/1099511627776 : ℚ),
        (406096045/549755813888 : ℚ), (247158863/274877906944 : ℚ)],
        (46021117/562949953421312 : ℚ), (7442000547/1048576 : ℚ)⟩,
    ⟨[(-1431/274877906944 : ℚ), (442435679/1099511627776 : ℚ), (12919309175/1099511627776 : ℚ),
        (837324791/549755813888 : ℚ), (22665691501/1099511627776 : ℚ),
        (89159859/137438953472 : ℚ), (370209147/549755813888 : ℚ), (781347753/1099511627776 : ℚ),
        (922720175/1099511627776 : ℚ)], (46021485/562949953421312 : ℚ), (7011383613/1048576 : ℚ)⟩,
    ⟨[(-1577/549755813888 : ℚ), (620682015/1099511627776 : ℚ), (19405787247/1099511627776 : ℚ),
        (173101177/68719476736 : ℚ), (3336795859/137438953472 : ℚ), (642308345/1099511627776 : ℚ),
        (84120895/137438953472 : ℚ), (356832769/549755813888 : ℚ), (840599345/1099511627776 : ℚ)],
        (2876365/35184372088832 : ℚ), (3302841747/524288 : ℚ)⟩,
    ⟨[(-869/549755813888 : ℚ), (185096073/274877906944 : ℚ), (23962475269/1099511627776 : ℚ),
        (3504166679/1099511627776 : ℚ), (29632026027/1099511627776 : ℚ),
        (137864371/274877906944 : ℚ), (291225993/549755813888 : ℚ), (618251885/1099511627776 : ℚ),
        (186780373/274877906944 : ℚ)], (92044385/1125899906842624 : ℚ), (6223458425/1048576 : ℚ)⟩,
    ⟨[(-479/549755813888 : ℚ), (794564955/1099511627776 : ℚ), (13109994087/549755813888 : ℚ),
        (3850155483/1099511627776 : ℚ), (31933308439/1099511627776 : ℚ),
        (449085127/1099511627776 : ℚ), (59723833/137438953472 : ℚ), (31663437/68719476736 : ℚ),
        (645042731/1099511627776 : ℚ)], (46022475/562949953421312 : ℚ), (5863350069/1048576 : ℚ)⟩,
    ⟨[(-33/68719476736 : ℚ), (24641937/34359738368 : ℚ), (13142305621/549755813888 : ℚ),
        (963414789/274877906944 : ℚ), (8422576801/274877906944 : ℚ),
        (343641395/1099511627776 : ℚ), (92108827/274877906944 : ℚ), (389895529/1099511627776 : ℚ),
        (536226233/1099511627776 : ℚ)], (1438213/17592186044416 : ℚ), (1381019671/262144 : ℚ)⟩,
    ⟨[(-291/1099511627776 : ℚ), (92084189/137438953472 : ℚ), (24639262177/1099511627776 : ℚ),
        (3598822453/1099511627776 : ℚ), (17364279111/549755813888 : ℚ), (7569457/34359738368 : ℚ),
        (32820417/137438953472 : ℚ), (277195029/1099511627776 : ℚ), (211355027/549755813888 : ℚ)],
        (92046123/1125899906842624 : ℚ), (5204438581/1048576 : ℚ)⟩,
    ⟨[(-5/34359738368 : ℚ), (657161723/1099511627776 : ℚ), (10975066131/549755813888 : ℚ),
        (198910951/68719476736 : ℚ), (34766340105/1099511627776 : ℚ), (74853921/549755813888 : ℚ),
        (165899819/1099511627776 : ℚ), (87420393/549755813888 : ℚ),
        (307334539/1099511627776 : ℚ)], (92046705/1125899906842624 : ℚ), (4903293833/1048576 : ℚ)⟩,
    ⟨[(-11/137438953472 : ℚ), (566916611/1099511627776 : ℚ), (2357561109/137438953472 : ℚ),
        (2698691561/1099511627776 : ℚ), (33574061707/1099511627776 : ℚ),
        (8575077/137438953472 : ℚ), (81395011/1099511627776 : ℚ), (86255979/1099511627776 : ℚ),
        (96912863/549755813888 : ℚ)], (23011777/281474976710656 : ℚ), (4619574241/1048576 : ℚ)⟩,
    ⟨[(-3/68719476736 : ℚ), (119511155/274877906944 : ℚ), (15841366663/1099511627776 : ℚ),
        (556240905/274877906944 : ℚ), (15178089/536870912 : ℚ), (-16989/34359738368 : ℚ),
        (9656291/1099511627776 : ℚ), (765633/68719476736 : ℚ), (10802713/137438953472 : ℚ)],
        (92047469/1125899906842624 : ℚ), (2176135767/524288 : ℚ)⟩,
    ⟨[(-13/549755813888 : ℚ), (99154891/274877906944 : ℚ), (6566177159/549755813888 : ℚ),
        (452912139/274877906944 : ℚ), (27432459649/1099511627776 : ℚ),
        (-58374667/1099511627776 : ℚ), (-50184199/1099511627776 : ℚ),
        (-48319777/1099511627776 : ℚ), (-5375067/549755813888 : ℚ)],
        (92048115/1125899906842624 : ℚ), (4100435779/1048576 : ℚ)⟩,
    ⟨[(-7/549755813888 : ℚ), (5054453/17179869184 : ℚ), (1345749093/137438953472 : ℚ),
        (737477989/549755813888 : ℚ), (2865374221/137438953472 : ℚ), (-13247845/137438953472 : ℚ),
        (-99537757/1099511627776 : ℚ), (-97602925/1099511627776 : ℚ), (-1473539/17179869184 : ℚ)],
        (92048429/1125899906842624 : ℚ), 0⟩]



/-- The first `k` steps of `StepBandCert.rowsOk`: each consecutive pair of rows with its grid
data passes `StepBandCert.stepOk`. -/
def stepsOk (c : StepBandCert) {n m p : ℕ} (G : RatLTI n m p) (v : List ℚ) (o : Fin p) :
    ℕ → List BandRow → List GridPoint → Bool
  | 0, _, _ => true
  | k + 1, b :: b' :: bs, q :: q' :: qs =>
    c.stepOk G v o b b' q q' && stepsOk c G v o k (b' :: bs) (q' :: qs)
  | _ + 1, _, _ => false

/-- `StepBandCert.rowsOk` in two parts: the first `k` steps, and the rest of the rows. This splits
the band check into several kernel checks. -/
theorem rowsOk_of_stepsOk (c : StepBandCert) {n m p : ℕ} (G : RatLTI n m p) (v : List ℚ)
    (o : Fin p) : ∀ (k : ℕ) (rows : List BandRow) (pts : List GridPoint),
    stepsOk c G v o k rows pts = true → c.rowsOk G v o (rows.drop k) (pts.drop k) = true →
      c.rowsOk G v o rows pts = true
  | 0, _, _, _, hr => by simpa using hr
  | k + 1, b :: b' :: bs, q :: q' :: qs, hs, hr => by
    simp only [stepsOk, Bool.and_eq_true] at hs
    simp only [StepBandCert.rowsOk, hs.1, Bool.true_and]
    exact rowsOk_of_stepsOk c G v o k _ _ hs.2 (by simpa using hr)
  | _ + 1, [], _, hs, _ => by simp [stepsOk] at hs
  | _ + 1, [_], _, hs, _ => by simp [stepsOk] at hs
  | _ + 1, _ :: _ :: _, [], hs, _ => by simp [stepsOk] at hs
  | _ + 1, _ :: _ :: _, [_], hs, _ => by simp [stepsOk] at hs

/-- The decay certificate of the band, the final state and the gain are accepted. -/
theorem droop_check_head : droopCert.decay.check droopLTI₀ = true ∧
    sumIsZero 9 (rowsMulVec 9 9 droopLTI₀.A droopCert.xinf) (rowsMulVec 9 1 droopLTI₀.B [1]) =
      true ∧ decide (0 ≤ droopCert.g) = true ∧ decide (droopCert.decay.γ ≤ droopCert.g ^ 2) =
      true ∧ droopCert.headOk 9 droopBand.rows droopCert.points = true := by
  decide +kernel

/-- Steps 1–18 of the band. -/
theorem droop_steps₁ : stepsOk droopCert droopLTI₀ [1] 0 18 droopBand.rows droopCert.points =
    true := by
  decide +kernel

/-- Steps 19–36 of the band. -/
theorem droop_steps₂ : stepsOk droopCert droopLTI₀ [1] 0 18 (droopBand.rows.drop 18)
    (droopCert.points.drop 18) = true := by
  decide +kernel

/-- Steps 37–54 of the band. -/
theorem droop_steps₃ : stepsOk droopCert droopLTI₀ [1] 0 18 (droopBand.rows.drop 36)
    (droopCert.points.drop 36) = true := by
  decide +kernel

/-- Steps 55–69 of the band and its last row. -/
theorem droop_steps₄ : stepsOk droopCert droopLTI₀ [1] 0 15 (droopBand.rows.drop 54)
    (droopCert.points.drop 54) = true ∧
    droopCert.rowsOk droopLTI₀ [1] 0 (droopBand.rows.drop 69) (droopCert.points.drop 69) =
      true := by
  decide +kernel

/-- **The band is accepted** for the step response of `droopLTI₀` to the input `1`, from the
five checks above. -/
theorem droop_check : droopCert.check droopLTI₀ [1] 0 droopBand = true := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := droop_check_head
  simp only [StepBandCert.check, h₁, h₂, h₃, h₄, h₅, Bool.true_and]
  refine rowsOk_of_stepsOk _ _ _ _ 18 _ _ droop_steps₁ ?_
  refine rowsOk_of_stepsOk _ _ _ _ 18 _ _ droop_steps₂ ?_
  refine rowsOk_of_stepsOk _ _ _ _ 18 _ _ droop_steps₃ ?_
  refine rowsOk_of_stepsOk _ _ _ _ 15 _ _ droop_steps₄.1 ?_
  exact droop_steps₄.2

/-- **The network driven at the open port is exponentially stable**: the decay certificate of the
step band proves it for `droopLTI`, whose poles are those of `Z` and the pole `-1 / τ` of the
load current's lag. This is the stability hypothesis of the time-domain statements below. -/
theorem droop_stable : (toEuclideanCLM (𝕜 := ℝ) droopLTI.toSystem.A).IsExponentiallyStable := by
  have h := droop_check
  simp only [StepBandCert.check, Bool.and_eq_true] at h
  exact (DecayCert.decayInequalities h.1.1.1.1.1).isExponentiallyStable

/-- The feedthrough `L_par / τ` of `droopLTI`, in ohms. -/
def droopD : ℚ := 483 / 569390

/-- The step response of `droopLTI₀` to the input `1`. -/
noncomputable def droop₀ (t : ℝ) : ℝ := droopLTI₀.toSystem.stepResponse (realOfList 1 [1]) t 0

/-- The band encloses `droop₀` on `[0, ∞)`. -/
theorem droop₀_encloses : droopBand.Encloses droop₀ :=
  droopCert.encloses droop_check

/-- The **rail droop** `-ΔV (t)`, in volts, `t` seconds after the start of a load step of `ΔI`
amperes with rise time constant `τ`: the step response of `droopLTI`, whose transfer function is
`Z (s) / (1 + τ s)` (`droop_transferFunction`). -/
noncomputable def droop (ΔI t : ℝ) : ℝ := droopLTI.toSystem.stepResponse (fun _ => ΔI) t 0

/-- The droop is `ΔI` times the feedthrough plus the step response of the strictly proper part. -/
theorem droop_eq (ΔI t : ℝ) : droop ΔI t = ΔI * (droopD + droop₀ t) := by
  have hv : (fun _ : Fin 1 => ΔI) = ΔI • realOfList 1 [1] := by
    funext i
    fin_cases i
    simp [realOfList, ofList_apply]
  have hD0 : droopLTI₀.toSystem.D = 0 := droopLTI₀.toSystem_D (by decide +kernel)
  have hK : droopLTI.toSystem.responseKernel = droopLTI₀.toSystem.responseKernel := by
    funext t
    rw [LTISystem.responseKernel_eq, LTISystem.responseKernel_eq]
    rfl
  have hD : (droopLTI.toSystem.D *ᵥ realOfList 1 [1]) 0 = droopD := by
    simp [RatLTI.toSystem, droopLTI, droopD, mulVec, dotProduct, realOfList, ofLists_apply,
      ofList_apply]
  simp only [droop, droop₀, LTISystem.stepResponse_def, hv, mulVec_smul,
    intervalIntegral.integral_smul, hD0, zero_mulVec, zero_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hD, Pi.zero_apply]
  rw [hK]
  ring

/-- **The droop at the start of the edge** is `ΔI · L_par / τ`, exactly: the inductive jump
`L_par di/dt` with `di/dt = ΔI / τ` at `t = 0`. -/
theorem droop_zero (ΔI : ℝ) : droop ΔI 0 = ΔI * (483 / 569390) := by
  rw [droop_eq, droop₀, LTISystem.stepResponse_def, droopLTI₀.toSystem_D (by decide +kernel)]
  simp [droopD]

/-- **Bounds on `[0, ∞)`**: for `ΔI ≥ 0`, `0.5 mV/A · ΔI ≤ droop ΔI t ≤ 8 mV/A · ΔI` at every
`t ≥ 0`. The upper bound is the certified **maximum droop**; the lower one says the rail never
rises above its value before the step. -/
theorem droop_bounds {ΔI : ℝ} (hI : 0 ≤ ΔI) {t : ℝ} (ht : 0 ≤ t) :
    ΔI * (1 / 2000) ≤ droop ΔI t ∧ droop ΔI t ≤ ΔI * (8 / 1000) := by
  have hs : droopBand.settles (17 / 4000 - droopD) (15 / 4000) 0 = true := by decide +kernel
  have h := droop₀_encloses.abs_sub_le_of_settles hs (by simpa using ht)
  rw [droop_eq]
  rw [abs_le] at h
  push_cast [droopD] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- **A lower bound on the peak**: for `ΔI ≥ 0`, at some `t ≤ 1 µs` the droop is at least
`7.2 mV/A · ΔI`. With `droop_bounds`, the maximum droop lies in `[7.2, 8] mV/A · ΔI`. -/
theorem droop_peak {ΔI : ℝ} (hI : 0 ≤ ΔI) :
    ∃ t ∈ Icc (0 : ℝ) (1 / 1000000), ΔI * (9 / 1250) ≤ droop ΔI t := by
  have h : droopBand.rows.any (fun r => decide (r.t ≤ 1 / 1000000) &&
      decide (9 / 1250 - droopD ≤ r.lo)) = true := by decide +kernel
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨h0, hlo, -⟩ := droop₀_encloses.mem_rows r hr
  have h1 := (Rat.cast_le (K := ℝ)).2 hp.1
  have h2 := (Rat.cast_le (K := ℝ)).2 hp.2
  push_cast at h1
  refine ⟨r.t, ⟨h0, h1⟩, ?_⟩
  rw [droop_eq]
  push_cast [droopD] at h2 ⊢
  nlinarith

/-- **Settling**: for `ΔI ≥ 0`, the droop stays within `1 mV/A · ΔI` of its final value
`ΔI · 5 mΩ` from `1.3 µs` on, and within `0.5 mV/A · ΔI` from `2.2 µs` on. -/
theorem droop_settles {ΔI : ℝ} (hI : 0 ≤ ΔI) {t : ℝ} :
    (13 / 10000000 ≤ t → |droop ΔI t - ΔI * (1 / 200)| ≤ ΔI * (1 / 1000)) ∧
      (11 / 5000000 ≤ t → |droop ΔI t - ΔI * (1 / 200)| ≤ ΔI * (1 / 2000)) := by
  have hs₁ : droopBand.settles (1 / 200 - droopD) (1 / 1000) (13 / 10000000) = true := by
    decide +kernel
  have hs₂ : droopBand.settles (1 / 200 - droopD) (1 / 2000) (11 / 5000000) = true := by
    decide +kernel
  have key : ∀ t, droop ΔI t - ΔI * (1 / 200) = ΔI * (droop₀ t - ((1 / 200 - droopD : ℚ) : ℝ)) :=
    fun t => by rw [droop_eq]; push_cast; ring
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have ht' : ((13 / 10000000 : ℚ) : ℝ) ≤ t := by push_cast; linarith
    have h := droop₀_encloses.abs_sub_le_of_settles hs₁ ht'
    rw [key, abs_mul, abs_of_nonneg hI]
    push_cast at h ⊢
    exact mul_le_mul_of_nonneg_left h hI
  · have ht' : ((11 / 5000000 : ℚ) : ℝ) ≤ t := by push_cast; linarith
    have h := droop₀_encloses.abs_sub_le_of_settles hs₂ ht'
    rw [key, abs_mul, abs_of_nonneg hI]
    push_cast at h ⊢
    exact mul_le_mul_of_nonneg_left h hI

/-- **The final value** is `ΔI · R_DC` with `R_DC = 5 mΩ`, the regulator's `2 mΩ` plus the
static path's `3 mΩ`: the capacitors block DC. -/
theorem droop_tendsto (ΔI : ℝ) : Tendsto (droop ΔI) atTop (𝓝 (ΔI * (1 / 200))) := by
  have h := droopCert.tendsto_stepResponse droop_check
  have hy : droopCert.yinf droopLTI₀ 0 = 1 / 200 - droopD := by decide +kernel
  rw [hy] at h
  have e : droop ΔI = fun t => ΔI * (droopD + droop₀ t) := funext (droop_eq ΔI)
  rw [e]
  simp only [droop₀]
  convert (h.const_add (droopD : ℝ)).const_mul ΔI using 2
  push_cast
  ring

/-! ### Against the frequency-domain heuristic -/

/-- The admittance of `lumpLTI` at `ω = 3 · 10⁶ rad/s` is small: `|Y|² < (1 / 10.6 mΩ)²`. -/
theorem lump_point : lumpLTI.pointOk band₁ 3000000 = true ∧ 0 < lumpLTI.sqGainAt 0 0 3000000 ∧
    lumpLTI.sqGainAt 0 0 3000000 < (1 / (53 / 5000 : ℚ)) ^ 2 := by
  decide +kernel

/-- **The impedance exceeds `10.6 mΩ` in the first band**: at `ω = 3 · 10⁶ rad/s`, below
`2π · 1 MHz`, the driving-point impedance of the checked realization of `lumpText` has modulus
above `10.6 mΩ`. -/
theorem impedance_gt :
    (3000000 : ℝ) < 2 * π * 10 ^ 6 ∧ 53 / 5000 < ‖drivingPointImpedance
      (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes)
      ((((3000000 : ℚ) : ℝ) : ℂ) * Complex.I)‖ := by
  refine ⟨by nlinarith [Real.pi_gt_d4], ?_⟩
  obtain ⟨hp, h0, h1⟩ := lump_point
  have hx := (lumpLTI.sq_norm_eq_sqGainAt hp 0 0).2.2
  have h0' := (Rat.cast_pos (K := ℝ)).2 h0
  have h1' := (Rat.cast_lt (K := ℝ)).2 h1
  push_cast at h1'
  rw [lump_realization]
  unfold drivingPointImpedance
  rw [norm_neg, norm_inv]
  exact lt_inv_of_sq_eq (norm_nonneg _) hx h0' h1' (by norm_num)

/-- **The heuristic `ΔI · max |Z|` overstates the droop**: for `ΔI > 0`, at every `t ≥ 0` the
droop is below `ΔI` times the impedance modulus at `ω = 3 · 10⁶ rad/s`, so below
`ΔI · max |Z|` on the first Table 7-9 band. -/
theorem droop_lt_heuristic {ΔI : ℝ} (hI : 0 < ΔI) {t : ℝ} (ht : 0 ≤ t) :
    droop ΔI t < ΔI * ‖drivingPointImpedance
      (lumpParsed.netlist.sparseRealization lumpCert.dec lumpCert.real lumpParsed.probes)
      ((((3000000 : ℚ) : ℝ) : ℂ) * Complex.I)‖ := by
  have h1 := (droop_bounds hI.le ht).2
  have h2 := impedance_gt.2
  calc droop ΔI t ≤ ΔI * (8 / 1000) := h1
    _ < _ := mul_lt_mul_of_pos_left (by linarith) hI

/-! ### What the band does not show -/

/-- The band does not certify settling within `0.5 mV/A` from `2 µs` on: the rows around `2 µs`
are too wide. (The untrusted simulation puts that settling time at about `2.0 µs`.) -/
theorem droop_settles_rejected :
    droopBand.settles (1 / 200 - droopD) (1 / 2000) (2 / 1000000) = false := by
  decide +kernel

end CslibFrontierTests.AM62PxPDNDroop
