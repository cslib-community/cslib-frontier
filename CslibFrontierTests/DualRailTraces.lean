/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import all CslibFrontierTests.DualRail
import all CslibFrontierTests.SupplyFilterTraces
import CslibFrontier.Languages.Digital.DualRailCurrent

/-! # A WDDL half adder behind an LC supply filter

The client of `Cslib.Digital.DualRailNetlist.abs_sub_supplyCurrent_le`: the WDDL half adder
`halfAdder` of `CslibFrontierTests.DualRail`, drawing its supply current through the LC supply
filter of `CslibFrontierTests.SupplyFilterTraces`.

## The model

All of this is declared, as hypotheses of the statements below:

* the half adder runs at `100 MHz` (`T = 10 ns`) on a `1 V` rail; every load capacitance is in
  `[0.9 fF, 1.1 fF]`;
* every rising wire draws the charge `C w * V` with the triangular pulse `tent` of width `T`,
  height `2 / T` and area `1`;
* the load current of the filter is a data-independent background current plus the current of
  the half adder, on the input sequence of the secret; the background is continuous and the
  same for both secrets.

## What is proved

* `adderCurrent_sub_le`: on any two input sequences, the two supply currents of the half adder
  differ by at most `6 * (0.2 fF) * (1 V) * (2 / 10 ns) = 0.24 µA` at every time.
* `adder_trace_count`: with Gaussian noise of variance at least `σ² = (100 µV)²` on one sample
  of the rail per run, independent across runs, a test with advantage `1/2` needs at least
  `652428` runs.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DualRailTraces

open Set MeasureTheory Cslib Cslib.Digital CslibFrontierTests.DualRail
  CslibFrontierTests.SupplyFilterTraces CslibFrontierTests.L1GainCertificate
open scoped NNReal

/-- The triangular pulse of width `T = 10 ns`, height `2 / T = 2 · 10⁸ s⁻¹` and area `1`. -/
noncomputable def tent (t : ℝ) : ℝ := 2 * 10 ^ 8 * max 0 (1 - |2 * 10 ^ 8 * t - 1|)

/-- The pulse is continuous. -/
theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

/-- The pulse vanishes outside the cycle `[0, 10 ns)`. -/
theorem tent_eq_zero (s : ℝ) (hs : s < 0 ∨ 1 / 10 ^ 8 ≤ s) : tent s = 0 := by
  unfold tent
  rcases hs with hs | hs
  · rw [abs_of_neg (by linarith), max_eq_left (by linarith), mul_zero]
  · rw [abs_of_nonneg (by linarith [show (2 : ℝ) * 10 ^ 8 * (1 / 10 ^ 8) = 2 by norm_num]),
      max_eq_left (by linarith [show (2 : ℝ) * 10 ^ 8 * (1 / 10 ^ 8) = 2 by norm_num]), mul_zero]

/-- The pulse is at most `2 · 10⁸`. -/
theorem abs_tent_le (s : ℝ) : |tent s| ≤ 2 * 10 ^ 8 := by
  unfold tent
  rw [abs_of_nonneg (by positivity)]
  have h : max 0 (1 - |2 * 10 ^ 8 * s - 1|) ≤ 1 :=
    max_le zero_le_one (by linarith [abs_nonneg (2 * 10 ^ 8 * s - 1)])
  nlinarith

/-- The supply current of the half adder over `K` cycles of `10 ns` on a `1 V` rail, with the
load capacitances `C`, on the input sequence `ab`. -/
noncomputable def adderCurrent (C : ℕ → ℝ) (K : ℕ) (ab : ℕ → Bool × Bool) : ℝ → ℝ :=
  halfAdder.netlist.supplyCurrent C 1 tent (1 / 10 ^ 8) K (fun k => encode (ab k).1 (ab k).2) ![]

/-- **The data-dependent current of the half adder**: with load capacitances in
`[0.9 fF, 1.1 fF]`, the supply currents on any two input sequences differ by at most
`0.24 µA = 3 / 12500000 A` at every time. -/
theorem adderCurrent_sub_le {C : ℕ → ℝ} (hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16)
    (K : ℕ) (ab ab' : ℕ → Bool × Bool) (t : ℝ) :
    |adderCurrent C K ab t - adderCurrent C K ab' t| ≤ 3 / 12500000 := by
  have h := DualRailNetlist.abs_sub_supplyCurrent_le halfAdder_isWDDL
    (fun k => halfAdder_inputsValid (ab k).1 (ab k).2) halfAdder_stateValid
    (fun k => halfAdder_inputsValid (ab' k).1 (ab' k).2) halfAdder_stateValid (fun w _ => hC w)
    zero_le_one
    (sum_abs_comp_sub_mul_le_of_support (by norm_num) tent_eq_zero abs_tent_le K t)
  refine h.trans_eq ?_
  rw [show halfAdder.pairs.length = 6 from rfl]
  norm_num

/-- `N` runs of the filter, loaded by the half adder: in run `r`, the load current under secret `b`
is the background `bg r` plus the half adder's current on the input sequence `ab_b r`, and the
circuit runs from rest. -/
structure AdderRuns (N : ℕ) where
  /-- The load capacitances. -/
  C : ℕ → ℝ
  /-- Every load capacitance is in `[0.9 fF, 1.1 fF]`. -/
  hC : ∀ w, 9 / 10 ^ 16 ≤ C w ∧ C w ≤ 11 / 10 ^ 16
  /-- The number of cycles. -/
  K : ℕ
  /-- The input sequences under secret `0`. -/
  ab₀ : Fin N → ℕ → Bool × Bool
  /-- The input sequences under secret `1`. -/
  ab₁ : Fin N → ℕ → Bool × Bool
  /-- The background current, the same under both secrets. -/
  bg : Fin N → ℝ → ℝ
  /-- The background current is continuous. -/
  hbg : ∀ r, Continuous (bg r)
  /-- The node potentials under secret `0`. -/
  φ₀ : Fin N → ℝ → Fin lcParsed.netlist.nodes → ℝ
  /-- The node potentials under secret `1`. -/
  φ₁ : Fin N → ℝ → Fin lcParsed.netlist.nodes → ℝ
  /-- The branch currents under secret `0`. -/
  i₀ : Fin N → ℝ → Fin lcParsed.netlist.branches.length → ℝ
  /-- The branch currents under secret `1`. -/
  i₁ : Fin N → ℝ → Fin lcParsed.netlist.branches.length → ℝ
  /-- Under secret `0`, every run is a trajectory of the circuit on `[0, ∞)`. -/
  h₀ : ∀ r, lcParsed.netlist.IsTrajectoryOn (fun t _ => bg r t + adderCurrent C K (ab₀ r) t)
    (φ₀ r) (i₀ r) (Ici 0)
  /-- Under secret `1`, every run is a trajectory of the circuit on `[0, ∞)`. -/
  h₁ : ∀ r, lcParsed.netlist.IsTrajectoryOn (fun t _ => bg r t + adderCurrent C K (ab₁ r) t)
    (φ₁ r) (i₁ r) (Ici 0)
  /-- Under secret `0`, every run starts from rest. -/
  rest₀ : ∀ r, i₀ r 0 1 = 0 ∧ φ₀ r 0 2 = φ₀ r 0 3
  /-- Under secret `1`, every run starts from rest. -/
  rest₁ : ∀ r, i₁ r 0 1 = 0 ∧ φ₁ r 0 2 = φ₁ r 0 3

/-- The load currents of `AdderRuns` differ by at most `0.24 µA`: they are load pairs of the
filter with `I = 3 / 12500000`. -/
noncomputable def AdderRuns.toLoadPairs {N : ℕ} (R : AdderRuns N) :
    LoadPairs N (3 / 12500000) where
  u₀ r t _ := R.bg r t + adderCurrent R.C R.K (R.ab₀ r) t
  u₁ r t _ := R.bg r t + adderCurrent R.C R.K (R.ab₁ r) t
  φ₀ := R.φ₀
  φ₁ := R.φ₁
  i₀ := R.i₀
  i₁ := R.i₁
  hu₀ r := (continuous_pi fun _ => (R.hbg r).add
    (continuous_pulseTrain _ continuous_tent _ _)).continuousOn
  hu₁ r := (continuous_pi fun _ => (R.hbg r).add
    (continuous_pulseTrain _ continuous_tent _ _)).continuousOn
  hI r t _ := by
    rw [add_sub_add_left_eq_sub]
    exact adderCurrent_sub_le R.hC _ _ _ t
  h₀ := R.h₀
  h₁ := R.h₁
  rest₀ := R.rest₀
  rest₁ := R.rest₁

/-- **The trace count for the half adder behind the filter.** With one sample of the rail per
run at a time `τ r 0 ≥ 0` and Gaussian noise of variance at least `(100 µV)²`, independent across
runs, a test with advantage `1/2` needs at least `652428` runs. -/
theorem adder_trace_count {N : ℕ} (R : AdderRuns N) {τ : Fin N → Fin 1 → ℝ}
    (hτ : ∀ r k, 0 ≤ τ r k) {v : ℝ≥0} (hv : (1 / 10 ^ 8 : ℝ) ≤ v)
    {A : Set (Fin N → Fin 1 → ℝ)} (hA : MeasurableSet A)
    (hadv : (1 / 2 : ℝ) ≤ |(railLaw R.φ₀ τ v).real A - (railLaw R.φ₁ τ v).real A|) :
    652428 ≤ N := by
  have h := lc_trace_count R.toLoadPairs hτ (by norm_num) hv hA (by norm_num) hadv
  have hN : (652427 : ℝ) < N := by norm_num at h; linarith
  exact_mod_cast hN

end CslibFrontierTests.DualRailTraces
