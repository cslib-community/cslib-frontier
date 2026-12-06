/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.DecideParse
public import CslibFrontier.Languages.Electrical.NetlistCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-! # TIDA-060021: the two stages of a fourth-order active low-pass, certified from netlist text

The first part of the pilot #9374 (milestone 1 and the first item of milestone 2): the two
inverting multiple-feedback (MFB) stages of TI's fourth-order, 40 dB, 1 MHz low-pass board
TIDA-060021 (design guide TIDUEH7B, March 2019, revised September 2019), each certified as a whole
feedback loop around a linear macromodel of one section of the dual OPA2810. The texts are read
by `Cslib.Electrical.Text.parse`, and every certificate below was produced by an untrusted exact
generator and is checked by the kernel (`decide +kernel`).

## The board (TIDRZ55 sheet 1, BOM TIDRZ56 variant 001)

Stage 1 (U1A): `R3 = 412 Ω` from the input to the summing node `nA`, `C12 = 270 pF` from `nA` to
ground, `R2 = 8.25 kΩ` from `nA` to the output, `R5 = 576 Ω` from `nA` to the inverting input
and `C8 = 10 pF` from the inverting input to the output. Stage 2 (U1B), in the same places:
`R6 = 732 Ω`, `C13 = 270 pF`, `R1 = 3.65 kΩ`, `R8 = 604 Ω`, `C9 = 10 pF`. The non-inverting
inputs are grounded (`R12`, `R15`, `R14`, `R16` are `0 Ω`; `C10`, `C11` are not populated), and
`R4`, `R7` are `0 Ω`. The output drives `R9 = 49.9 Ω` into the `50 Ω` load at J3. The values were
read from the schematic and checked against the bill of materials. The ideal-op-amp DC gains are
`-R2/R3 = -20.02` and `-R1/R6 = -4.986`.

## The OPA2810 macromodel (SBOS789C, August 2017, revised February 2020)

`GA` (`gm = 1 mS`) into `RPA ∥ CPA`, a unit buffer into `RXA`–`CXA`, a unit buffer, and the
output impedance `ROA + (LOA ∥ RLA)`:

* `RPA = 1 GΩ`: the open-loop gain `A0 = gm · RPA = 10⁶`, 120 dB (typical, `f = DC`,
  `Vo = ±8 V`; §7.6, Electrical Characteristics: 24 V, p. 9; the ±12 V supplies of the board
  are the 24 V table's conditions);
* `CPA = 2.274 pF`: `gm / (2π CPA) = 69.99 MHz`, the gain-bandwidth product 70 MHz (typical,
  `G = 11`; §7.6, p. 8), from `1 mS / (2π · 70 MHz) = 2.2736 pF` rounded to 4 digits;
* `RXA = 1 kΩ`, `CXA = 1.675 pF`: a second pole at `95.0 MHz`, a least-squares fit of the phase
  of Figure 44 (open-loop gain and phase, simulated, ±2.375 V to ±12 V; §7.11, p. 22) between
  10 kHz and 100 MHz with the gain-bandwidth product fixed at 70 MHz. The curves were read from
  the figure's vector paths. Against Figure 44 the model is within 1.6 dB and 5.2° over
  10 kHz–100 MHz. A joint fit of the magnitude and the phase gives 65.6 MHz and 89.5 MHz; the
  table value is kept for the gain-bandwidth product.
* `ROA = 2.52 Ω`, `LOA = 68.6 nH`, `RLA = 22.6 Ω`: a least-squares fit (log magnitude, rounded to
  3 digits) of the closed-loop output impedance of Figure 52 (simulated, gains 1 and 2; §7.11,
  p. 23) over 100 kHz–100 MHz, computed as `Zo / (1 + A β)` from this open-loop gain with the
  figure's `1 kΩ` load and `1 kΩ` feedback network. The fit is within 0.9 dB (gain 1) and 1.6 dB
  (gain 2). The datasheet gives no open-loop output impedance; these three values are fitted
  parameters, not measurements.

The input capacitances, the input noise and the slew and output-swing limits are not modelled.
The two sections are modelled independently: the supplies are ideal (the ferrite beads and
decoupling are the subject of the PDN pilot #9376), and the crosstalk of Figure 51 (p. 23) is
about -77 dBc at 1 MHz (read by eye from the plot).

`opa_transferFunction` checks the open-loop transfer function of the macromodel from its text:
from the differential input and from a test current into the output to the output voltage it is
`[A0 ω₁ ω₂ / ((s + ω₁) (s + ω₂)), RO + RL LO s / (LO s + RL)]` with `ω₁ = 1 / (RPA CPA)` and
`ω₂ = 1 / (RXA CXA)`. `opa_gain_ge_one` and `opa_gain_le_one` place the unity-gain crossover
between 58 and 61 MHz (the model's is 59.4 MHz; Figure 44's is about 53 MHz).

## The stages and their loads

Each stage is one text: the input source `V1`, the stage's five components, the macromodel and a
resistive load `RLOAD`; the probe is the op-amp output. The load of stage 2 is exact: `R9` in
series with the `50 Ω` termination, `99.9 Ω`. The load of stage 1 is a stand-in for the input of
stage 2: `R6 = 732 Ω` to ground. With an ideal op amp the summing node of stage 2 is at ground at
DC, so this is stage 2's input impedance at DC; numerically (untrusted), the product of the two
stage gains and the divider `50 / 99.9` differs from the gain of the flattened board by at most
0.004 dB, and the load changes stage 1's gain by at most 0.3 dB against no load. Ranged load
sets and the composition are milestone 3 of #9374.

## What is certified

* `opaText_check`, `opa_transferFunction`, `opa_gain_ge_one`, `opa_gain_le_one`: the macromodel.
* `stage1_guarantee`, `stage2_guarantee`: exponential stability of each stage with the
  macromodel and its load, and its input/output realization, from the text.
* `stage1_dcGain`, `stage2_dcGain`: the DC gains `-412499999874/20600434717 ≈ -20.0238` and
  `-10128749993007/2031312473783 ≈ -4.98631`, exactly.
* `stage1_gain_bands`, `stage2_gain_bands`: lower and upper bounds on `‖H (2π f i)‖` on 32 bands
  covering `[0, ∞)` (`stage1Bands_cover`, `stage2Bands_cover`). The band edges are 0, 100 kHz,
  ..., 900 kHz, 1.04 MHz, 1.1 MHz, ..., 1.5 MHz (100 kHz steps, with the corner 1.04 MHz of
  TIDUEH7B Table 1, p. 2, in place of 1.0 MHz), then 1.75, 2, 2.5, 3, 3.5, 4, 4.53 (the stopband
  edge of the same table), 5, 6, 8, 10, 15, 20, 30, 50 and 100 MHz.
* From the bands of `stage2_gain_bands`: `‖H‖ ≥ 6.0454` on `1.3–1.4 MHz`, while every band outside
  `1.2–1.5 MHz` has an upper bound below `6.0454`. So stage 2's maximum gain lies in
  `[6.0454, 6.0691]`, that is `1.673–1.707 dB` above its DC gain, at a frequency in
  `1.2–1.5 MHz`.

The bands are checked in rad/s on rational bands slightly wider than the hertz bands
(`GainBand.toFreqBand`, with `3.1415 < π < 3.1416`), and stated in hertz.

Numerically (untrusted; a floating-point sweep, not part of the proof): each bound is within
0.03 % of the gain's extremum on its widened rad/s band, and within 0.07 % on its hertz band
(the slack is larger on the hertz band because the widening of the upper edge moves the steep
rolloff). Stage 2 peaks at about 1.323 MHz with `‖H‖ ≈ 6.0679`, `1.705 dB` above its DC gain.

## Kernel cost (`decide +kernel`, one thread)

Measured on this file with `LEAN_NUM_THREADS=1`: the readings of the three texts 0.2–0.3 s each,
the netlist certificates 0.6 s (macromodel) and 1.2 s (each stage), the resolvent and coefficient
check of the macromodel 0.1 s, its two crossover bands 0.3 s, each DC-gain check 0.4 s, and each
stage's 32 bands (64 Sturm checks of degree-5 polynomials in `ω²`) 8.4 s. About 22 s of kernel
time, 26 s and 3.2 GB for the file.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021

open Set Matrix Real Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### Gain bands in hertz

Shared with the monolithic certificate `CslibFrontierTests.TIDA060021Board`. -/

public section

/-- The gain at the frequency `f` (in hertz) of the input `j` of a single-output model `S`:
`H (2π f i) 0 j`. -/
@[expose] noncomputable def hzGain {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (S : LTISystem n (Fin m) (Fin 1)) (j : Fin m) (f : ℝ) : ℂ :=
  S.transferFunction (((2 * π * f : ℝ) : ℂ) * Complex.I) 0 j

/-- A **gain band**: the claim that on the frequencies `flo ≤ f ≤ fhi` (in hertz; `fhi = none`
for `flo ≤ f`) the gain lies in `[lo, hi]`. -/
structure GainBand where
  /-- The lower edge, in hertz. -/
  flo : ℚ
  /-- The upper edge in hertz, or `none` for a half-line. -/
  fhi : Option ℚ
  /-- The lower gain bound. -/
  lo : ℚ
  /-- The upper gain bound. -/
  hi : ℚ

namespace GainBand

/-- Membership of a frequency (in hertz) in the band. -/
@[expose] def Mem (b : GainBand) (f : ℝ) : Prop := (b.flo : ℝ) ≤ f ∧ ∀ h ∈ b.fhi, f ≤ (h : ℝ)

/-- The band in rad/s, widened with `6.283 < 2π < 6.284`. -/
@[expose] def toFreqBand (b : GainBand) : FreqBand :=
  ⟨b.flo * (6283 / 1000), b.fhi.map (· * (6284 / 1000))⟩

/-- The kernel check of a gain band for the input `j` of a model: `0 ≤ flo`, `0 ≤ lo ≤ hi`, and
the lower and upper gain checks on the widened band. -/
@[expose] def check {n m : ℕ} (G : RatLTI n m 1) (j : Fin m) (b : GainBand) : Bool :=
  decide (0 ≤ b.flo) && decide (0 ≤ b.lo) && decide (b.lo ≤ b.hi) &&
    G.gainGe 0 j b.toFreqBand (b.lo ^ 2) && G.gainLe 0 j b.toFreqBand (b.hi ^ 2)

/-- A frequency of the band, in rad/s, lies in the widened band. -/
theorem mem_toFreqBand {b : GainBand} (h₀ : 0 ≤ b.flo) {f : ℝ} (hf : b.Mem f) :
    b.toFreqBand.Mem (2 * π * f) := by
  have := Real.pi_lt_d4
  have := Real.pi_gt_d4
  have h₀' : (0 : ℝ) ≤ b.flo := by exact_mod_cast h₀
  have hf₀ : 0 ≤ f := h₀'.trans hf.1
  refine ⟨?_, fun w hw => ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    simp only [toFreqBand]
    push_cast
    nlinarith [hf.1]
  · simp only [toFreqBand, Option.mem_def, Option.map_eq_some_iff] at hw
    obtain ⟨h, hh, rfl⟩ := hw
    have := hf.2 h hh
    rw [abs_of_nonneg (by positivity)]
    push_cast
    nlinarith

/-- **A checked gain band bounds the gain**: `lo ≤ ‖H (2π f i) 0 j‖ ≤ hi` on the band. -/
theorem bounds_of_check {n m : ℕ} {G : RatLTI n m 1} {j : Fin m} {b : GainBand}
    (h : b.check G j = true) {f : ℝ} (hf : b.Mem f) :
    b.lo ≤ ‖hzGain G.toSystem j f‖ ∧ ‖hzGain G.toSystem j f‖ ≤ b.hi := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₀, hlo⟩, hle⟩, hge⟩, hle'⟩ := h
  have hω := mem_toFreqBand h₀ hf
  exact ⟨G.le_norm_of_gainGe hlo hge hω, G.norm_le_of_gainLe (hlo.trans hle) hle' hω⟩

end GainBand

/-- The band traversal shared by `coversFrom` and `coversTo`: whether a list of gain bands
covers `[a, e]` (for `e = some x`) or `[a, ∞)` (for `e = none`). The first band starts at `a`,
each next one starts where the previous one ends, and the check accepts as soon as a band ends at
`e` (for `e = none`, at the first half-line); bands after that one are not inspected. -/
@[expose] def coversUntil (a : ℚ) (e : Option ℚ) : List GainBand → Bool
  | [] => false
  | b :: bs => decide (b.flo = a) && (decide (b.fhi = e) || match b.fhi with
    | none => false
    | some h => coversUntil h e bs)

/-- **Covering bands**: every `f ≥ a` (with `f ≤ x` when `e = some x`) lies in a band of a list
accepted by `coversUntil a e`. -/
theorem exists_mem_of_coversUntil {a : ℚ} {e : Option ℚ} {T : List GainBand}
    (h : coversUntil a e T = true) {f : ℝ} (ha : (a : ℝ) ≤ f) (he : ∀ x ∈ e, f ≤ (x : ℝ)) :
    ∃ b ∈ T, b.Mem f := by
  induction T generalizing a with
  | nil => simp [coversUntil] at h
  | cons b bs ih =>
    simp only [coversUntil, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    by_cases hb : b.Mem f
    · exact ⟨b, by simp, hb⟩
    rcases h with hfe | h
    · exact absurd ⟨ha, hfe ▸ he⟩ hb
    cases hw : b.fhi with
    | none => rw [hw] at h; simp at h
    | some w =>
      rw [hw] at h
      have hwf : (w : ℝ) ≤ f := le_of_lt (not_le.1 fun hfw => hb ⟨ha, by simp [hw, hfw]⟩)
      obtain ⟨c, hc, hcf⟩ := ih h hwf
      exact ⟨c, by simp [hc], hcf⟩

/-- Whether a list of gain bands covers `[a, ∞)`: `coversUntil` up to a half-line. -/
abbrev coversFrom (a : ℚ) : List GainBand → Bool := coversUntil a none

/-- **Covering bands**: every `f ≥ a` lies in a band of a list that covers `[a, ∞)`. -/
theorem exists_mem_of_coversFrom {a : ℚ} {T : List GainBand} (h : coversFrom a T = true) {f : ℝ}
    (hf : (a : ℝ) ≤ f) : ∃ b ∈ T, b.Mem f :=
  exists_mem_of_coversUntil h hf (by simp)

/-- Whether a prefix of a list of gain bands covers `[a, e]`: `coversUntil` up to the first band
that ends at `e`. Bands after that prefix are not inspected. -/
abbrev coversTo (a e : ℚ) : List GainBand → Bool := coversUntil a (some e)

/-- **Covering bands of an interval**: every `f ∈ [a, e]` lies in a band of a list whose prefix
covers `[a, e]`. -/
theorem exists_mem_of_coversTo {a e : ℚ} {T : List GainBand} (h : coversTo a e T = true)
    {f : ℝ} (ha : (a : ℝ) ≤ f) (he : f ≤ e) : ∃ b ∈ T, b.Mem f :=
  exists_mem_of_coversUntil h ha (by simpa using he)

/-! ### Decibel levels on sections of a band list

Shared with `CslibFrontierTests.TIDA060021Board` and `CslibFrontierTests.TIDA060021Cascade`. -/

/-- An upper decibel level from a squared bound: if `y² ≤ s` and `s / g₀² ≤ 10 ^ (L / 10)`
(`dbLe`), then `y ≤ 10 ^ (L / 20) g₀`. -/
theorem le_db_of_sq_le {y : ℝ} {s g₀ L : ℚ} (hy : 0 ≤ y) (hs : y ^ 2 ≤ s) (hg : 0 < g₀)
    (h : dbLe (s / g₀ ^ 2) L = true) : y ≤ (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ := by
  have h2 := (dbLe_eq_true_iff.1 h).2
  have hg' : (0 : ℝ) < g₀ := by exact_mod_cast hg
  push_cast at h2
  rw [div_le_iff₀ (by positivity)] at h2
  refine (pow_le_pow_iff_left₀ hy (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, sq_ten_rpow]
  linarith

/-- A lower decibel level from a squared bound: if `s ≤ y²` and `10 ^ (L / 10) ≤ s / g₀²`
(`dbGe`), then `10 ^ (L / 20) g₀ ≤ y`. -/
theorem db_le_of_le_sq {y : ℝ} {s g₀ L : ℚ} (hy : 0 ≤ y) (hs : (s : ℝ) ≤ y ^ 2) (hg : 0 < g₀)
    (h : dbGe (s / g₀ ^ 2) L = true) : (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ ≤ y := by
  have h2 := (dbGe_eq_true_iff.1 h).2
  have hg' : (0 : ℝ) < g₀ := by exact_mod_cast hg
  push_cast at h2
  rw [le_div_iff₀ (by positivity)] at h2
  refine (pow_le_pow_iff_left₀ (by positivity) hy two_ne_zero).1 ?_
  rw [mul_pow, sq_ten_rpow]
  linarith

/-- **An upper decibel level from bands**: if `0 ≤ y f ≤ hi` on every band of a section and every
band has `hi² / g₀² ≤ 10 ^ (L / 10)`, then `y ≤ 10 ^ (L / 20) g₀` on the section. The bands need
not be checked for `y` itself: the cascade client composes them from its stages. -/
theorem le_db_of_bands {T : List GainBand} {y : ℝ → ℝ} {g₀ L : ℚ} (hy : ∀ f, 0 ≤ y f)
    (hT : ∀ b ∈ T, ∀ f, b.Mem f → y f ≤ b.hi) (hc : ∀ b ∈ T, dbLe (b.hi ^ 2 / g₀ ^ 2) L = true)
    (hg : 0 < g₀) {f : ℝ} (hf : ∃ b ∈ T, b.Mem f) : y f ≤ (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ := by
  obtain ⟨b, hb, hm⟩ := hf
  refine le_db_of_sq_le (hy f) ?_ hg (hc b hb)
  push_cast
  exact pow_le_pow_left₀ (hy f) (hT b hb f hm) 2

/-- **A lower decibel level from bands**: if `0 ≤ lo ≤ y f` on every band of a section and every
band has `10 ^ (L / 10) ≤ lo² / g₀²`, then `10 ^ (L / 20) g₀ ≤ y` on the section. -/
theorem db_le_of_bands {T : List GainBand} {y : ℝ → ℝ} {g₀ L : ℚ} (hy : ∀ f, 0 ≤ y f)
    (hT : ∀ b ∈ T, ∀ f, b.Mem f → b.lo ≤ y f) (hlo : ∀ b ∈ T, 0 ≤ b.lo)
    (hc : ∀ b ∈ T, dbGe (b.lo ^ 2 / g₀ ^ 2) L = true) (hg : 0 < g₀) {f : ℝ}
    (hf : ∃ b ∈ T, b.Mem f) : (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ ≤ y f := by
  obtain ⟨b, hb, hm⟩ := hf
  refine db_le_of_le_sq (hy f) ?_ hg (hc b hb)
  push_cast
  exact pow_le_pow_left₀ (by exact_mod_cast hlo b hb) (hT b hb f hm) 2

end

/-! ### The OPA2810 macromodel, open loop -/

/-- The OPA2810 macromodel (one section) in open loop: the input port `V1` drives the
non-inverting input (the inverting input is grounded) and the input port `I1` injects a test
current into the output `voA`. -/
def opaText : String := ".title OPA2810 macromodel, open loop
V1 inpA 0 dc 0 ac 1
I1 0 voA dc 0 ac 1
GA 0 pA inpA 0 1m
RPA pA 0 1g
CPA pA 0 2.274p
EXA aA 0 pA 0 1
RXA aA qA 1k
CXA qA 0 1.675p
EA eA 0 qA 0 1
ROA eA zA 2.52
LOA zA voA 68.6n
RLA zA voA 22.6
.probe v voA
.end
"

/-- The netlist that `opaText` describes (nodes numbered in order of appearance). -/
abbrev opaParsed : ParsedNetlist where
  netlist := { nodes := 7, inputs := 2
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨0, 2, .currentSource 0 (some 1)⟩,
                 ⟨0, 3, .vccs (1/1000) 1 0⟩,
                 ⟨3, 0, .resistor 1000000000⟩,
                 ⟨3, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨4, 0, .vcvs 1 3 0⟩,
                 ⟨4, 5, .resistor 1000⟩,
                 ⟨5, 0, .capacitor (67/40000000000000)⟩,
                 ⟨6, 0, .vcvs 1 5 0⟩,
                 ⟨6, 7, .resistor (63/25)⟩,
                 ⟨7, 2, .inductor (343/5000000000)⟩,
                 ⟨7, 2, .resistor (113/5)⟩] }
  probes := [.voltage 2 0]
  nodeNames := ["inpA".toList, "voA".toList, "pA".toList, "aA".toList, "qA".toList, "eA".toList,
    "zA".toList]
  branchNames := ["V1".toList, "I1".toList, "GA".toList, "RPA".toList, "CPA".toList,
    "EXA".toList, "RXA".toList, "CXA".toList, "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList]
/-- **The reading of the macromodel text.** -/
theorem opaText_parse : parse opaText = .ok opaParsed := by
  decide_parse

/-- The certificate of `opaText`. -/
def opaCert : NetlistCert where
  dec := {
    k := 3
    r := 16
    T := [[(11, 1)], [(17, 1)], [(14, 1)], [(10, 1)], [(0, 1)], [(2, 1)], [(3, 1)], [(4, 1)],
    [(13, 1)], [(5, 1)], [(7, 1)], [(8, 1)], [(1, 1)], [(6, 1)], [(9, 1)], [(12, 1)], [(15, 1)],
    [(16, 1)], [(18, 1)]]
    Tᵢ := [[(4, 1)], [(12, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(9, 1)], [(13, 1)], [(10, 1)],
    [(11, 1)], [(14, 1)], [(3, 1)], [(0, 1)], [(15, 1)], [(8, 1)], [(2, 1)], [(16, 1)], [(17,
    1)], [(1, 1)], [(18, 1)]]
    U := [[(10, 1)], [(18, 1)], [(0, 1)], [(15, 1)], [(2, 1)], [(16, 1)], [(17, 1)], [(4, 1)],
    [(11, 1)], [(14, 1)], [(3, 1)], [(5, 1)], [(6, 1)], [(8, 1)], [(7, 1)], [(9, 1)], [(13, 1)],
    [(1, 1)], [(12, 1)]]
    Uᵢ := [[(2, 1)], [(17, 1)], [(4, 1)], [(10, 1)], [(7, 1)], [(11, 1)], [(12, 1)], [(14, 1)],
    [(13, 1)], [(15, 1)], [(0, 1)], [(8, 1)], [(18, 1)], [(16, 1)], [(9, 1)], [(3, 1)], [(5, 1)],
    [(6, 1)], [(1, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, (1137/500000000000000 : ℚ))], [(1, (343/5000000000 : ℚ))], [(2,
    (67/40000000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(0, (1/1000000000 : ℚ)), (2, 1)], [(3, 1)], [(4, 1)], [(5, 1)],
    [(6, 1)], [(7, 1)], [(8, 1)], [(8, (-1)), (9, 1)], [(9, (-1)), (10, 1)], [(7, (-1/1000 : ℚ)),
    (11, 1)], [(12, 1)], [(13, 1)], [(10, (-63/25 : ℚ)), (13, (-1)), (14, 1)], [(9,
    (-113/5 : ℚ)), (14, (-1)), (15, 1)]]
    UF := [[(0, (-1000000000))], [(1, (-1))], [(2, (-1)), (11, 1)], [(3, (-1)), (5, (-1))], [(4,
    (-1)), (5, 1)], [(5, (-1000)), (12, 1)], [(6, (-1)), (10, (-1))], [(7, (-1))], [(8, (-1))],
    [(9, 1)], [(10, 1)], [(11, (-1))], [(12, (-1))], [(13, (-1))], [(14, (-1))], [(15, (-1))]]
    K := [[(0, (-1/1000000000 : ℚ))], [], [(0, (1/1000000000 : ℚ))], [(0, (1/1000 : ℚ)), (2,
    (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (2, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (2,
    (1/1000 : ℚ))], [], [], [], [(1, 1)], [], [], [(0, (-1))], [(2, (-1))], [(2, (-1))], [(1,
    (-113/5 : ℚ)), (2, (-1))]]
    A := [[(-500000/1137 : ℚ), 0, 0], [0, (-113000000000/343 : ℚ), 0], [(40000000000/67 : ℚ), 0,
    (-40000000000/67 : ℚ)]] }
  real := { W := [[], [], [(0, (-1/1000 : ℚ))], [], [], [], [(1, (-1))], [(0, (-1))], [(1,
    (-1))], [(1, 1)], [(1, 1)], [(0, (-1/1000 : ℚ))], [], [], [(1, (-63/25 : ℚ))], [(1,
    (-628/25 : ℚ))]]
            B := [[(0, (500000000000/1137 : ℚ))], [(1, (-113000000000/343 : ℚ))], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(305211/134217728 : ℚ), 0, (1885881/2251799813685248 : ℚ)], [0,
    (6835109/4503599627370496 : ℚ), 0], [(1885881/2251799813685248 : ℚ), 0,
    (15087059/18014398509481984 : ℚ)]]
  lyap := ⟨⟨[[1], [0, 1], [(628627/1706863624192 : ℚ), 0, 1]], [(305211/134217728 : ℚ),
    (6835109/4503599627370496 : ℚ), (3218942839876601029/3843515190941672760846319616 : ℚ)]⟩,
    ⟨[[1], [0, 1], [(428009/114359901801728 : ℚ), 0, 1]],
    [(6979974475203125/6979974691028992 : ℚ), (1508529916015625/1508529953308672 : ℚ),
    (204346683745842573945069623734375/204346680382623299158805426733056 : ℚ)]⟩⟩
/-- **The certificate is accepted against the macromodel text.** -/
theorem opaText_check : checkText opaText opaCert = true := by decide +kernel

/-- The checked realization of `opaText` as a rational model. -/
def opaLTI : RatLTI 3 2 1 where
  A := opaCert.dec.A
  B := [[(500000000000/1137 : ℚ), 0], [0, (-113000000000/343 : ℚ)], [0, 0]]
  C := [[0, (113/5 : ℚ), 1]]
  D := [[0, (628/25 : ℚ)]]
/-- The computed input, output and feedthrough rows of the realization of `opaText` agree with
`opaLTI`. -/
theorem opa_rows :
    eqSparse opaCert.real.B (sparseOfRows opaLTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows opaCert.dec
        (opaParsed.netlist.probeSparse opaParsed.probes)) (sparseOfRows opaLTI.C) = true ∧
      eqSparse (opaCert.real.feedthroughRows opaCert.dec
        (opaParsed.netlist.probeSparse opaParsed.probes)) (sparseOfRows opaLTI.D) = true := by
  decide +kernel

/-- **The checked realization of `opaText` is the rational model `opaLTI`.** -/
theorem opa_realization :
    opaParsed.netlist.sparseRealization opaCert.dec opaCert.real opaParsed.probes =
      opaLTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem, realOfSparse_eq_of_eqSparse opa_rows.1,
    realOfSparse_eq_of_eqSparse opa_rows.2.1, realOfSparse_eq_of_eqSparse opa_rows.2.2,
    realOfSparse_sparseOfRows]
  rfl

/-- The resolvent of `opaLTI` is accepted, with the characteristic polynomial
`(s + ω₁) (s + RL/LO) (s + ω₂)` and the numerators of the two entries. -/
theorem opa_coeffs :
    opaLTI.resolventOk = true ∧
      opaLTI.charCoeffs = [(2260000000000000000000000000/26129397 : ℚ),
    (1713083548500000000000000/8709799 : ℚ), (24207878490500000/26129397 : ℚ), 1] ∧
      opaLTI.numCoeffs 0 0 = [(2260000000000000000000000000000000/26129397 : ℚ),
    (20000000000000000000000/76179 : ℚ)] ∧
      opaLTI.numCoeffs 0 1 = [(271200000000000000000000000/1244257 : ℚ),
    (1850152380380000000000000/3732771 : ℚ), (59079425354480000/3732771 : ℚ), (628/25 : ℚ)] := by
  decide +kernel

/-- **The open-loop transfer function of the macromodel**, from the differential input and from a
test current into the output to the output voltage:
`H s = [A0 ω₁ ω₂ / ((s + ω₁) (s + ω₂)), RO + RL LO s / (LO s + RL)]` with `A0 = 10⁶`,
`ω₁ = 1/(RPA CPA) = 500000/1137 rad/s`, `ω₂ = 1/(RXA CXA) = 40000000000/67 rad/s`,
`RO = 63/25`, `RL = 113/5` and `LO = 343/5000000000`, for every `s` off the three poles. -/
theorem opa_transferFunction {s : ℂ} (h₁ : s + 500000 / 1137 ≠ 0)
    (h₂ : s + 40000000000 / 67 ≠ 0) (h₃ : 343 / 5000000000 * s + 113 / 5 ≠ 0) :
    (opaParsed.netlist.sparseRealization opaCert.dec opaCert.real
        opaParsed.probes).transferFunction s =
      !![1000000 * (500000 / 1137) * (40000000000 / 67) /
          ((s + 500000 / 1137) * (s + 40000000000 / 67)),
        63 / 25 + 113 / 5 * (343 / 5000000000 * s) / (343 / 5000000000 * s + 113 / 5)] := by
  obtain ⟨hc, hχ, hn₀, hn₁⟩ := opa_coeffs
  have h₄ : s + 113000000000 / 343 ≠ 0 := fun h => h₃ (by linear_combination 343 / 5000000000 * h)
  have hd : Polynomial.aeval s (Polynomial.ofCoeffList opaLTI.charCoeffs) =
      (s + 500000 / 1137) * (s + 113000000000 / 343) * (s + 40000000000 / 67) := by
    rw [hχ]
    simp only [Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil, map_add, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, map_zero, map_div₀, map_ofNat, map_one]
    ring
  have hd₀ : Polynomial.aeval s (Polynomial.ofCoeffList opaLTI.charCoeffs) ≠ 0 := by
    rw [hd]; exact mul_ne_zero (mul_ne_zero h₁ h₄) h₂
  have hχ' : (s + 500000 / 1137) * (s + 113000000000 / 343) * (s + 40000000000 / 67) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h₁ h₄) h₂
  have hm₀ : Polynomial.aeval s
      (Polynomial.ofCoeffList (opaLTI.numCoeffs ((0 : Fin 1) : ℕ) ((0 : Fin 2) : ℕ))) =
      1000000 * (500000 / 1137) * (40000000000 / 67) * (s + 113000000000 / 343) := by
    erw [hn₀]
    simp only [Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil, map_add, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, map_zero, map_div₀, map_ofNat]
    ring
  have hm₁ : Polynomial.aeval s
      (Polynomial.ofCoeffList (opaLTI.numCoeffs ((0 : Fin 1) : ℕ) ((1 : Fin 2) : ℕ))) =
      (s + 500000 / 1137) * (s + 40000000000 / 67) *
        (63 / 25 * (s + 113000000000 / 343) + 113 / 5 * s) := by
    erw [hn₁]
    simp only [Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil, map_add, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, map_zero, map_div₀, map_ofNat]
    ring
  have e₀ : opaLTI.toSystem.transferFunction s 0 0 = 1000000 * (500000 / 1137) *
      (40000000000 / 67) / ((s + 500000 / 1137) * (s + 40000000000 / 67)) := by
    rw [opaLTI.transferFunction_apply_eq hc hd₀, hd, hm₀,
      div_eq_div_iff hχ' (mul_ne_zero h₁ h₂)]
    ring
  have e₁ : opaLTI.toSystem.transferFunction s 0 1 =
      63 / 25 + 113 / 5 * (343 / 5000000000 * s) / (343 / 5000000000 * s + 113 / 5) := by
    have hr : (63 / 25 : ℂ) + 113 / 5 * (343 / 5000000000 * s) /
        (343 / 5000000000 * s + 113 / 5) =
        (63 / 25 * (343 / 5000000000 * s + 113 / 5) + 113 / 5 * (343 / 5000000000 * s)) /
          (343 / 5000000000 * s + 113 / 5) := by
      rw [add_div, mul_div_cancel_right₀ _ h₃]
    rw [opaLTI.transferFunction_apply_eq hc hd₀, hd, hm₁, hr, div_eq_div_iff hχ' h₃]
    ring
  rw [opa_realization]
  change LTISystem.transferFunction (n := Fin 3) (m := Fin 2) (p := Fin 1) _ s = _
  ext i j
  fin_cases i; fin_cases j
  · simpa using e₀
  · simpa using e₁

/-- The open-loop gain is at least `1` up to 58 MHz. -/
def opaBandLow : GainBand := ⟨0, some 58000000, 1, 1000001⟩

/-- The open-loop gain is at most `1` from 61 MHz on. -/
def opaBandHigh : GainBand := ⟨61000000, none, 0, 1⟩

/-- The kernel checks of the two open-loop bands. -/
theorem opa_bands_check : opaBandLow.check opaLTI 0 = true ∧ opaBandHigh.check opaLTI 0 = true :=
  by decide +kernel

/-- **The open-loop gain is at least `1` up to 58 MHz**: `1 ≤ ‖A (2π f i)‖` for `0 ≤ f ≤ 58 MHz`,
for the open-loop gain `A` of the checked realization of the macromodel text. -/
theorem opa_gain_ge_one {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 58000000) :
    1 ≤ ‖hzGain (opaParsed.netlist.sparseRealization opaCert.dec opaCert.real opaParsed.probes)
      0 f‖ := by
  rw [opa_realization]
  refine le_trans (le_of_eq ?_) (GainBand.bounds_of_check opa_bands_check.1 (f := f)
    ⟨by simpa [opaBandLow] using h₀, by simpa [opaBandLow] using h₁⟩).1
  simp [opaBandLow]

/-- **The open-loop gain is at most `1` from 61 MHz on**: the unity-gain crossover of the
macromodel lies between 58 and 61 MHz. -/
theorem opa_gain_le_one {f : ℝ} (h₀ : 61000000 ≤ f) :
    ‖hzGain (opaParsed.netlist.sparseRealization opaCert.dec opaCert.real opaParsed.probes)
      0 f‖ ≤ 1 := by
  rw [opa_realization]
  refine le_trans (GainBand.bounds_of_check opa_bands_check.2 (f := f)
    ⟨by simpa [opaBandHigh] using h₀, by simp [opaBandHigh]⟩).2 (le_of_eq ?_)
  simp [opaBandHigh]

/-! ### Stage 1 (U1A) -/

/-- Stage 1 of the TIDA-060021 fourth-order board (U1A with the OPA2810 macromodel),
driven by the input port `V1` and loaded by
`RLOAD = 732 Ω` to ground (a stand-in for the input of stage 2); the probe is the op-amp output. -/
def stage1Text : String := ".title TIDA-060021 stage 1 (U1A), loaded by 732 ohm
V1 vin 0 dc 0 ac 1
R3 vin nA 412
C12 nA 0 270p
R2 nA voA 8.25k
R5 nA inmA 576
C8 inmA voA 10p
GA 0 pA 0 inmA 1m
RPA pA 0 1g
CPA pA 0 2.274p
EXA aA 0 pA 0 1
RXA aA qA 1k
CXA qA 0 1.675p
EA eA 0 qA 0 1
ROA eA zA 2.52
LOA zA voA 68.6n
RLA zA voA 22.6
RLOAD voA 0 732
.probe v voA
.end
"

/-- The netlist that `stage1Text` describes (nodes numbered in order of appearance). -/
abbrev stage1Parsed : ParsedNetlist where
  netlist := { nodes := 9, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 412⟩,
                 ⟨2, 0, .capacitor (27/100000000000)⟩,
                 ⟨2, 3, .resistor 8250⟩,
                 ⟨2, 4, .resistor 576⟩,
                 ⟨4, 3, .capacitor (1/100000000000)⟩,
                 ⟨0, 5, .vccs (1/1000) 0 4⟩,
                 ⟨5, 0, .resistor 1000000000⟩,
                 ⟨5, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨6, 0, .vcvs 1 5 0⟩,
                 ⟨6, 7, .resistor 1000⟩,
                 ⟨7, 0, .capacitor (67/40000000000000)⟩,
                 ⟨8, 0, .vcvs 1 7 0⟩,
                 ⟨8, 9, .resistor (63/25)⟩,
                 ⟨9, 3, .inductor (343/5000000000)⟩,
                 ⟨9, 3, .resistor (113/5)⟩,
                 ⟨3, 0, .resistor 732⟩] }
  probes := [.voltage 3 0]
  nodeNames := ["vin".toList, "nA".toList, "voA".toList, "inmA".toList, "pA".toList, "aA".toList,
    "qA".toList, "eA".toList, "zA".toList]
  branchNames := ["V1".toList, "R3".toList, "C12".toList, "R2".toList, "R5".toList, "C8".toList,
    "GA".toList, "RPA".toList, "CPA".toList, "EXA".toList, "RXA".toList, "CXA".toList,
    "EA".toList, "ROA".toList, "LOA".toList, "RLA".toList, "RLOAD".toList]
/-- **The reading of the stage 1 text.** -/
theorem stage1Text_parse : parse stage1Text = .ok stage1Parsed := by
  decide_parse

/-- The certificate of `stage1Text`. -/
@[expose] public def stage1Cert : NetlistCert where
  dec := {
    k := 5
    r := 21
    T := [[(17, 1)], [(23, 1)], [(20, 1)], [(11, 1)], [(14, 1)], [(16, 1)], [(0, 1)], [(1, 1)],
    [(10, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(19, 1)], [(7, 1)], [(9, 1)], [(15, 1)], [(18, 1)],
    [(21, 1)], [(12, 1)], [(13, 1)], [(25, 1)], [(22, 1)], [(8, 1)], [(24, 1)], [(2, 1)], [(3, 1)]]
    Tᵢ := [[(6, 1)], [(7, 1)], [(24, 1)], [(25, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(13, 1)],
    [(22, 1)], [(14, 1)], [(8, 1)], [(3, 1)], [(18, 1)], [(19, 1)], [(4, 1)], [(15, 1)], [(5,
    1)], [(0, 1)], [(16, 1)], [(12, 1)], [(2, 1)], [(17, 1)], [(21, 1)], [(1, 1)], [(23, 1)],
    [(20, 1)]]
    U := [[(14, 1)], [(3, 1)], [(4, 1), (24, 1)], [(24, 1)], [(0, 1)], [(16, 1)], [(2, 1)], [(17,
    1)], [(22, 1)], [(6, 1)], [(8, 1)], [(7, 1)], [(18, 1)], [(19, 1)], [(25, 1)], [(15, 1)],
    [(5, 1)], [(9, 1)], [(10, 1)], [(12, 1)], [(11, 1)], [(13, 1)], [(21, 1)], [(1, 1)], [(23,
    1)], [(20, 1)]]
    Uᵢ := [[(4, 1)], [(23, 1)], [(6, 1)], [(1, 1)], [(2, 1), (3, (-1))], [(16, 1)], [(9, 1)],
    [(11, 1)], [(10, 1)], [(17, 1)], [(18, 1)], [(20, 1)], [(19, 1)], [(21, 1)], [(0, 1)], [(15,
    1)], [(5, 1)], [(7, 1)], [(12, 1)], [(13, 1)], [(25, 1)], [(22, 1)], [(8, 1)], [(24, 1)],
    [(3, 1)], [(14, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)]]
    UE := [[(0, (1137/500000000000000 : ℚ))], [(1, (343/5000000000 : ℚ))], [(2,
    (67/40000000000000 : ℚ))], [(3, (27/100000000000 : ℚ))], [(4, (-1/100000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(0, (1/1000000000 : ℚ)), (4, 1)], [(5, 1)],
    [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14,
    1)], [(15, 1)], [(12, (-1)), (16, 1)], [(16, (-25/63 : ℚ)), (17, 1)], [(17, (-63/25 : ℚ)),
    (18, 1)], [(13, (-1/8250 : ℚ)), (15, (1/732 : ℚ)), (18, (-25/628 : ℚ)), (19, 1)], [(14,
    (-1/576 : ℚ)), (19, (13168375/313231392 : ℚ)), (20, 1)]]
    UF := [[(0, (-1000000000))], [(1, (-1)), (3, (-1))], [(2, (-1)), (3, 1), (13, (-1)), (14,
    (-1))], [(3, (-412)), (9, 1)], [(4, (-1)), (10, 1)], [(5, (-1)), (7, (-1))], [(6, (-1)), (7,
    1)], [(7, (-1000)), (11, 1)], [(8, (-1)), (16, (-1))], [(9, (-1))], [(10, (-1)), (19,
    (-1/1000 : ℚ))], [(11, (-1))], [(12, (-1))], [(13, (-8250)), (19, (-1))], [(14, (-576)), (19,
    (-1))], [(15, (-732)), (19, 1)], [(16, (-63/25 : ℚ)), (17, (-1))], [(17, (-25/63 : ℚ)), (18,
    (-1))], [(18, (-628/25 : ℚ)), (19, (-1))], [(19, (-1087609/26336750 : ℚ)), (20, 1)], [(20,
    (-326399767/313231392 : ℚ))]]
    K := [[(0, (-1/1000000000 : ℚ))], [(3, (-1/412 : ℚ))], [(1, (-50698015/1305599068 : ℚ)), (2,
    (-2243275/1305599068 : ℚ)), (3, (1696158817/403430112012 : ℚ)), (4,
    (1626625/979199301 : ℚ))], [(3, (1/412 : ℚ))], [(0, (1/1000000000 : ℚ)), (1,
    (6824070/326399767 : ℚ)), (2, (301950/326399767 : ℚ)), (3, (14087767/326399767000 : ℚ)), (4,
    (-39153924/40799970875 : ℚ))], [(0, (1/1000 : ℚ)), (2, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ)),
    (2, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (2, (1/1000 : ℚ))], [(1, (87988015/1305599068 : ℚ)),
    (2, (3893275/1305599068 : ℚ)), (3, (-2243275/1305599068 : ℚ)), (4,
    (-2096875/1305599068 : ℚ))], [], [(1, (6824070/326399767 : ℚ)), (2, (301950/326399767 : ℚ)),
    (3, (14087767/326399767000 : ℚ)), (4, (-39153924/40799970875 : ℚ))], [(0, (-1))], [(2,
    (-1))], [(1, (827160/326399767 : ℚ)), (2, (36600/326399767 : ℚ)), (3,
    (-37856/326399767 : ℚ)), (4, (9577/1958398602 : ℚ))], [(1, (47389375/1305599068 : ℚ)), (2,
    (2096875/1305599068 : ℚ)), (3, (-1626625/979199301 : ℚ)), (4, (-1087609/652799534 : ℚ))],
    [(1, (-9322500/326399767 : ℚ)), (2, (-412500/326399767 : ℚ)), (3, (-230947/3916797204 : ℚ)),
    (4, (-215875/3916797204 : ℚ))], [(1, (-87988015/1305599068 : ℚ)), (2,
    (-3893275/1305599068 : ℚ)), (3, (2243275/1305599068 : ℚ)), (4, (2096875/1305599068 : ℚ))],
    [(1, (1108648989/6527995340 : ℚ)), (2, (-1295788015/1305599068 : ℚ)), (3,
    (-5653053/1305599068 : ℚ)), (4, (-5284125/1305599068 : ℚ))], [(1,
    (1217611053/1305599068 : ℚ)), (2, (-3893275/1305599068 : ℚ)), (3, (2243275/1305599068 : ℚ)),
    (4, (2096875/1305599068 : ℚ))], [(1, (-6824070000/326399767 : ℚ)), (2,
    (-301950000/326399767 : ℚ)), (3, (-14087767/326399767 : ℚ)), (4, (313231392/326399767 : ℚ))],
    [(1, (47389375/1305599068 : ℚ)), (2, (2096875/1305599068 : ℚ)), (3,
    (-1626625/979199301 : ℚ)), (4, (-1087609/652799534 : ℚ))]]
    A := [[(-500000/1137 : ℚ), (-1137345000000000000000/123705511693 : ℚ),
    (-50325000000000000000/123705511693 : ℚ), (-7043883500000000000/371116535079 : ℚ),
    (52205232000000000000/123705511693 : ℚ)], [0, (-34397512247250000000/111955120081 : ℚ),
    (109985018750000000/111955120081 : ℚ), (-63372518750000000/111955120081 : ℚ),
    (-59236718750000000/111955120081 : ℚ)], [(40000000000/67 : ℚ), 0, (-40000000000/67 : ℚ), 0,
    0], [0, (1267450375000000000/8812793709 : ℚ), (56081875000000000/8812793709 : ℚ),
    (-42403970425000000000/2723153256081 : ℚ), (-162662500000000000/26438381127 : ℚ)], [0,
    (1184734375000000000/326399767 : ℚ), (52421875000000000/326399767 : ℚ),
    (-162662500000000000/979199301 : ℚ), (-54380450000000000/326399767 : ℚ)]] }
  real := { W := [[], [(0, (1/412 : ℚ))], [(0, (-1/412 : ℚ))], [(0, (-1/412 : ℚ))], [], [], [],
    [], [], [(0, (-1))], [], [], [], [], [], [], [], [], [], [], []]
            B := [[], [], [], [(0, (25000000000/2781 : ℚ))], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(1719667/70368744177664 : ℚ), (-3656673/70368744177664 : ℚ),
    (-7543367/9007199254740992 : ℚ), (-5465305/8796093022208 : ℚ),
    (11207411/140737488355328 : ℚ)], [(-3656673/70368744177664 : ℚ),
    (12653891/17592186044416 : ℚ), (4257333/281474976710656 : ℚ), (5147255/17592186044416 : ℚ),
    (-1450829/17592186044416 : ℚ)], [(-7543367/9007199254740992 : ℚ),
    (4257333/281474976710656 : ℚ), (1239145/1125899906842624 : ℚ), (1879993/281474976710656 : ℚ),
    (-6757857/4503599627370496 : ℚ)], [(-5465305/8796093022208 : ℚ),
    (5147255/17592186044416 : ℚ), (1879993/281474976710656 : ℚ), (1031601/34359738368 : ℚ),
    (-1507077/549755813888 : ℚ)], [(11207411/140737488355328 : ℚ), (-1450829/17592186044416 : ℚ),
    (-6757857/4503599627370496 : ℚ), (-1507077/549755813888 : ℚ), (2693423/8796093022208 : ℚ)]]
  lyap := ⟨⟨[[1], [(-3656673/1719667 : ℚ), 1], [(-7543367/220117376 : ℚ),
    (206694615741561/9429844181537152 : ℚ), 1], [(-43722440/1719667 : ℚ),
    (-124472407585780/73670657668259 : ℚ),
    (168436585521249360312448/16549570947017962132701 : ℚ), 1], [(11207411/3439334 : ℚ),
    (21022295172059/147341315336518 : ℚ), (-14342715871310978588800/16549570947017962132701 : ℚ),
    (-327854868335253778285342945013/7224735881304100471447766308706 : ℚ), 1]],
    [(1719667/70368744177664 : ℚ), (73670657668259/121010807193770917888 : ℚ),
    (16549570947017962132701/21234121371066278791862546333696 : ℚ),
    (3612367940652050235723883154353/291143131055201878362182480472047616 : ℚ),
    (1040167049002333171345042851091154589/(10 ^ 22 * 12709889774566952696039 +
    9720727113359683485696) : ℚ)]⟩,
    ⟨[[1], [(-45193350701887347839/10802680194639283549869312 : ℚ), 1],
    [(-205158841218203074381/1382743064913828294383271936 : ℚ),
    (-(10 ^ 23 * 28955948309199306782793 + 46869695522426842788659)/(10 ^ 26 *
    149372006032021464049442210 + 59205318215375392909066112) : ℚ), 1],
    [(212685538412085327305/834507045035884654227404352 : ℚ), (-(10 ^ 24 *
    194416706149763287876403 + 544903300594326041230140)/(10 ^ 25 * 35009063913755030636588018 +
    1075124645672860771306237) : ℚ), (-(10 ^ 28 * 30772015351755564464414796516 +
    2417909379142232930480609792)/(10 ^ 31 * 1247207462169890645706193101308 +
    5516298826657073331599967416077) : ℚ), 1], [(13530293761589538919/64816081167835701299215872 :
    ℚ), ((10 ^ 23 * 416957659046155570166633 + 76088755046708265142041)/(10 ^ 25 *
    70018127827510061273176036 + 2150249291345721542612474) : ℚ), ((10 ^ 27 *
    1560582956234500223620854145 + 68923953697766982950033152)/(10 ^ 30 *
    605440515616451769760287913256 + 578461108090149190854367350295) : ℚ), ((10 ^ 32 *
    101799580440871954282154980787721 + 19058074339443371877973714201877)/(10 ^ 34 *
    40680695016142410712699436848711708 + 678947119935973911001235426104855) : ℚ), 1]],
    [(654372606453125/654372627283968 : ℚ), ((10 ^ 27 * 1823388745508074512322292609 +
    766274196212816517219984375)/(10 ^ 27 * 1823404735977057736256395898 +
    519904135484280105267625984) : ℚ), ((10 ^ 33 * 131389000784820262534784703397694 +
    978539082063626487492914560546875)/(10 ^ 33 * 131389005997147528573418295610329 +
    746399867692866742790024956215296) : ℚ), ((10 ^ 37 * 79454482453403145923241087595140054820 +
    1068593624949044924287941611044921875)/(10 ^ 37 * 79450800756296294084839989992992445430 +
    7836273053596096686368416749211090944) : ℚ), ((10 ^ 40 *
    6709297973393139149896824370365797110328 + 235018965556854684018812352339904296875)/(10 ^ 40 *
    6709334579438662889842334712684828897942 + 340064194466367725597595531912645967872) : ℚ)]⟩⟩
/-- **The certificate is accepted against the stage 1 text.** -/
theorem stage1Text_check : checkText stage1Text stage1Cert = true := by decide +kernel

/-- **Certified exponential stability and realization of stage 1** with the macromodel and
its load, as described by `stage1Text`. -/
theorem stage1_guarantee : stage1Cert.Guarantee stage1Parsed :=
  guarantee_of_checkText_of_parse stage1Text_parse stage1Text_check

/-- The checked realization of `stage1Text` as a rational model. -/
@[expose] public def stage1LTI : RatLTI 5 1 1 where
  A := stage1Cert.dec.A
  B := [[0], [0], [0], [(25000000000/2781 : ℚ)], [0]]
  C := [[0, (6824070000/326399767 : ℚ), (301950000/326399767 : ℚ), (14087767/326399767 : ℚ),
    (13168375/326399767 : ℚ)]]
  D := [[0]]
/-- The computed input, output and feedthrough rows of the realization of `stage1Text` agree
with `stage1LTI`. -/
theorem stage1_rows :
    eqSparse stage1Cert.real.B (sparseOfRows stage1LTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows stage1Cert.dec
        (stage1Parsed.netlist.probeSparse stage1Parsed.probes))
          (sparseOfRows stage1LTI.C) = true ∧
      eqSparse (stage1Cert.real.feedthroughRows stage1Cert.dec
        (stage1Parsed.netlist.probeSparse stage1Parsed.probes))
          (sparseOfRows stage1LTI.D) = true := by
  decide +kernel

/-- **The checked realization of `stage1Text` is the rational model `stage1LTI`.** -/
theorem stage1_realization :
    stage1Parsed.netlist.sparseRealization stage1Cert.dec stage1Cert.real
      stage1Parsed.probes = stage1LTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem,
    realOfSparse_eq_of_eqSparse stage1_rows.1, realOfSparse_eq_of_eqSparse stage1_rows.2.1,
    realOfSparse_eq_of_eqSparse stage1_rows.2.2, realOfSparse_sparseOfRows]
  rfl

/-- The DC-gain check of `stage1LTI` and its exact DC gain. -/
public theorem stage1_dc_check :
    stage1LTI.dcCheck = true ∧ stage1LTI.dcGain = [[-412499999874/20600434717]] := by
  decide +kernel

/-- **The DC gain of stage 1**: `H 0 = -412499999874/20600434717 ≈ -20.0238`, exactly, for the
checked realization of `stage1Text` (the ideal-op-amp value is `-R2/R3 = -8250/412 ≈ -20.0243`). -/
theorem stage1_dcGain :
    hzGain (stage1Parsed.netlist.sparseRealization stage1Cert.dec stage1Cert.real
      stage1Parsed.probes) 0 0 = -412499999874/20600434717 := by
  rw [stage1_realization]
  simp only [hzGain, mul_zero, Complex.ofReal_zero, zero_mul]
  change LTISystem.transferFunction (n := Fin 5) (m := Fin 1) (p := Fin 1)
    stage1LTI.toSystem 0 0 0 = _
  rw [stage1LTI.transferFunction_zero_eq_of_dcGain_eq stage1_dc_check.1 stage1_dc_check.2]
  norm_num

/-- The gain bands of `stage1LTI`. -/
@[expose] public def stage1Bands : List GainBand := [
  ⟨0, some 100000, (3983/200 : ℚ), (5007/250 : ℚ)⟩,
  ⟨100000, some 200000, (2451/125 : ℚ), (4981/250 : ℚ)⟩,
  ⟨200000, some 300000, (19107/1000 : ℚ), (19617/1000 : ℚ)⟩,
  ⟨300000, some 400000, (9217/500 : ℚ), (4779/250 : ℚ)⟩,
  ⟨400000, some 500000, (3523/200 : ℚ), (18443/1000 : ℚ)⟩,
  ⟨500000, some 600000, (4171/250 : ℚ), (2203/125 : ℚ)⟩,
  ⟨600000, some 700000, (7839/500 : ℚ), (16693/1000 : ℚ)⟩,
  ⟨700000, some 800000, (7317/500 : ℚ), (15687/1000 : ℚ)⟩,
  ⟨800000, some 900000, (1698/125 : ℚ), (7321/500 : ℚ)⟩,
  ⟨900000, some 1040000, (3039/250 : ℚ), (1699/125 : ℚ)⟩,
  ⟨1040000, some 1100000, (11571/1000 : ℚ), (12163/1000 : ℚ)⟩,
  ⟨1100000, some 1200000, (10643/1000 : ℚ), (5789/500 : ℚ)⟩,
  ⟨1200000, some 1300000, (489/50 : ℚ), (213/20 : ℚ)⟩,
  ⟨1300000, some 1400000, (44923/5000 : ℚ), (97857/10000 : ℚ)⟩,
  ⟨1400000, some 1500000, (82571/10000 : ℚ), (899/100 : ℚ)⟩,
  ⟨1500000, some 1750000, (67157/10000 : ℚ), (82621/10000 : ℚ)⟩,
  ⟨1750000, some 2000000, (55147/10000 : ℚ), (168/25 : ℚ)⟩,
  ⟨2000000, some 2500000, (19239/5000 : ℚ), (3449/625 : ℚ)⟩,
  ⟨2500000, some 3000000, (28053/10000 : ℚ), (7701/2000 : ℚ)⟩,
  ⟨3000000, some 3500000, (4247/2000 : ℚ), (28073/10000 : ℚ)⟩,
  ⟨3500000, some 4000000, (829/500 : ℚ), (21251/10000 : ℚ)⟩,
  ⟨4000000, some 4530000, (13113/10000 : ℚ), (16593/10000 : ℚ)⟩,
  ⟨4530000, some 5000000, (5431/5000 : ℚ), (13123/10000 : ℚ)⟩,
  ⟨5000000, some 6000000, (76421/100000 : ℚ), (10871/10000 : ℚ)⟩,
  ⟨6000000, some 8000000, (4357/10000 : ℚ), (19119/25000 : ℚ)⟩,
  ⟨8000000, some 10000000, (351/1250 : ℚ), (21801/50000 : ℚ)⟩,
  ⟨10000000, some 15000000, (12601/100000 : ℚ), (28101/100000 : ℚ)⟩,
  ⟨15000000, some 20000000, (71391/1000000 : ℚ), (12611/100000 : ℚ)⟩,
  ⟨20000000, some 30000000, (32173/1000000 : ℚ), (71443/1000000 : ℚ)⟩,
  ⟨30000000, some 50000000, (1473/125000 : ℚ), (32197/1000000 : ℚ)⟩,
  ⟨50000000, some 100000000, (23411/10000000 : ℚ), (5897/500000 : ℚ)⟩,
  ⟨100000000, none, 0, (23431/10000000 : ℚ)⟩]
/-- The bands of `stage1Bands` cover `[0, ∞)`. -/
theorem stage1Bands_cover : coversFrom 0 stage1Bands = true := by decide +kernel

/-- The kernel checks of the gain bands of stage 1. -/
public theorem stage1_bands_check : stage1Bands.all (·.check stage1LTI 0) = true := by
  decide +kernel

/-- **The gain bands of stage 1**: on each band `b` of `stage1Bands`, which together cover
`[0, ∞)`, `b.lo ≤ ‖H (2π f i)‖ ≤ b.hi` for the transfer function `H` of the checked realization of
`stage1Text`. -/
theorem stage1_gain_bands : ∀ b ∈ stage1Bands, ∀ f : ℝ, b.Mem f →
    b.lo ≤ ‖hzGain (stage1Parsed.netlist.sparseRealization stage1Cert.dec
      stage1Cert.real stage1Parsed.probes) 0 f‖ ∧
    ‖hzGain (stage1Parsed.netlist.sparseRealization stage1Cert.dec stage1Cert.real
      stage1Parsed.probes) 0 f‖ ≤ b.hi := by
  rw [stage1_realization]
  exact fun b hb _ hf => GainBand.bounds_of_check (List.all_eq_true.1 stage1_bands_check b hb) hf

/-! ### Stage 2 (U1B) -/

/-- Stage 2 of the TIDA-060021 fourth-order board (U1B with the OPA2810 macromodel),
driven by the input port `V1` and loaded by
`RLOAD = 99.9 Ω` (`R9` in series with the `50 Ω` termination); the probe is the op-amp output. -/
def stage2Text : String := ".title TIDA-060021 stage 2 (U1B), loaded by R9 + 50 ohm
V1 vin 0 dc 0 ac 1
R6 vin nB 732
C13 nB 0 270p
R1 nB voB 3.65k
R8 nB inmB 604
C9 inmB voB 10p
GB 0 pB 0 inmB 1m
RPB pB 0 1g
CPB pB 0 2.274p
EXB aB 0 pB 0 1
RXB aB qB 1k
CXB qB 0 1.675p
EB eB 0 qB 0 1
ROB eB zB 2.52
LOB zB voB 68.6n
RLB zB voB 22.6
RLOAD voB 0 99.9
.probe v voB
.end
"

/-- The netlist that `stage2Text` describes (nodes numbered in order of appearance). -/
abbrev stage2Parsed : ParsedNetlist where
  netlist := { nodes := 9, inputs := 1
               branches := [
                 ⟨1, 0, .voltageSource 0 (some 0)⟩,
                 ⟨1, 2, .resistor 732⟩,
                 ⟨2, 0, .capacitor (27/100000000000)⟩,
                 ⟨2, 3, .resistor 3650⟩,
                 ⟨2, 4, .resistor 604⟩,
                 ⟨4, 3, .capacitor (1/100000000000)⟩,
                 ⟨0, 5, .vccs (1/1000) 0 4⟩,
                 ⟨5, 0, .resistor 1000000000⟩,
                 ⟨5, 0, .capacitor (1137/500000000000000)⟩,
                 ⟨6, 0, .vcvs 1 5 0⟩,
                 ⟨6, 7, .resistor 1000⟩,
                 ⟨7, 0, .capacitor (67/40000000000000)⟩,
                 ⟨8, 0, .vcvs 1 7 0⟩,
                 ⟨8, 9, .resistor (63/25)⟩,
                 ⟨9, 3, .inductor (343/5000000000)⟩,
                 ⟨9, 3, .resistor (113/5)⟩,
                 ⟨3, 0, .resistor (999/10)⟩] }
  probes := [.voltage 3 0]
  nodeNames := ["vin".toList, "nB".toList, "voB".toList, "inmB".toList, "pB".toList, "aB".toList,
    "qB".toList, "eB".toList, "zB".toList]
  branchNames := ["V1".toList, "R6".toList, "C13".toList, "R1".toList, "R8".toList, "C9".toList,
    "GB".toList, "RPB".toList, "CPB".toList, "EXB".toList, "RXB".toList, "CXB".toList,
    "EB".toList, "ROB".toList, "LOB".toList, "RLB".toList, "RLOAD".toList]
/-- **The reading of the stage 2 text.** -/
theorem stage2Text_parse : parse stage2Text = .ok stage2Parsed := by
  decide_parse

/-- The certificate of `stage2Text`. -/
@[expose] public def stage2Cert : NetlistCert where
  dec := {
    k := 5
    r := 21
    T := [[(17, 1)], [(23, 1)], [(20, 1)], [(11, 1)], [(14, 1)], [(16, 1)], [(0, 1)], [(1, 1)],
    [(10, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(19, 1)], [(7, 1)], [(9, 1)], [(15, 1)], [(18, 1)],
    [(21, 1)], [(12, 1)], [(13, 1)], [(25, 1)], [(22, 1)], [(8, 1)], [(24, 1)], [(2, 1)], [(3, 1)]]
    Tᵢ := [[(6, 1)], [(7, 1)], [(24, 1)], [(25, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(13, 1)],
    [(22, 1)], [(14, 1)], [(8, 1)], [(3, 1)], [(18, 1)], [(19, 1)], [(4, 1)], [(15, 1)], [(5,
    1)], [(0, 1)], [(16, 1)], [(12, 1)], [(2, 1)], [(17, 1)], [(21, 1)], [(1, 1)], [(23, 1)],
    [(20, 1)]]
    U := [[(14, 1)], [(3, 1)], [(4, 1), (24, 1)], [(24, 1)], [(0, 1)], [(16, 1)], [(2, 1)], [(17,
    1)], [(22, 1)], [(6, 1)], [(8, 1)], [(7, 1)], [(18, 1)], [(19, 1)], [(25, 1)], [(15, 1)],
    [(5, 1)], [(9, 1)], [(10, 1)], [(12, 1)], [(11, 1)], [(13, 1)], [(21, 1)], [(1, 1)], [(23,
    1)], [(20, 1)]]
    Uᵢ := [[(4, 1)], [(23, 1)], [(6, 1)], [(1, 1)], [(2, 1), (3, (-1))], [(16, 1)], [(9, 1)],
    [(11, 1)], [(10, 1)], [(17, 1)], [(18, 1)], [(20, 1)], [(19, 1)], [(21, 1)], [(0, 1)], [(15,
    1)], [(5, 1)], [(7, 1)], [(12, 1)], [(13, 1)], [(25, 1)], [(22, 1)], [(8, 1)], [(24, 1)],
    [(3, 1)], [(14, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)]]
    UE := [[(0, (1137/500000000000000 : ℚ))], [(1, (343/5000000000 : ℚ))], [(2,
    (67/40000000000000 : ℚ))], [(3, (27/100000000000 : ℚ))], [(4, (-1/100000000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(0, (1/1000000000 : ℚ)), (4, 1)], [(5, 1)],
    [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14,
    1)], [(15, 1)], [(12, (-1)), (16, 1)], [(16, (-25/63 : ℚ)), (17, 1)], [(17, (-63/25 : ℚ)),
    (18, 1)], [(13, (-1/3650 : ℚ)), (15, (10/999 : ℚ)), (18, (-25/628 : ℚ)), (19, 1)], [(14,
    (-1/604 : ℚ)), (19, (286238475/8660463211 : ℚ)), (20, 1)]]
    UF := [[(0, (-1000000000))], [(1, (-1)), (3, (-1))], [(2, (-1)), (3, 1), (13, (-1)), (14,
    (-1))], [(3, (-732)), (9, 1)], [(4, (-1)), (10, 1)], [(5, (-1)), (7, (-1))], [(6, (-1)), (7,
    1)], [(7, (-1000)), (11, 1)], [(8, (-1)), (16, (-1))], [(9, (-1))], [(10, (-1)), (19,
    (-1/1000 : ℚ))], [(11, (-1))], [(12, (-1))], [(13, (-3650)), (19, (-1))], [(14, (-604)), (19,
    (-1))], [(15, (-999/10 : ℚ)), (19, 1)], [(16, (-63/25 : ℚ)), (17, (-1))], [(17,
    (-25/63 : ℚ)), (18, (-1))], [(18, (-628/25 : ℚ)), (19, (-1))], [(19,
    (-57354061/1144953900 : ℚ)), (20, 1)], [(20, (-8946701686/8660463211 : ℚ))]]
    K := [[(0, (-1/1000000000 : ℚ))], [(3, (-1/732 : ℚ))], [(1, (-1200553245/35786806744 : ℚ)),
    (2, (-53121825/35786806744 : ℚ)), (3, (21112429141/6548985634152 : ℚ)), (4,
    (57040375/35786806744 : ℚ))], [(3, (1/732 : ℚ))], [(0, (1/1000000000 : ℚ)), (1,
    (1244353401/71573613488 : ℚ)), (2, (55059885/71573613488 : ℚ)), (3,
    (333605061/8946701686000 : ℚ)), (4, (-8660463211/8946701686000 : ℚ))], [(0, (1/1000 : ℚ)),
    (2, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (2, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ)), (2,
    (1/1000 : ℚ))], [(1, (7428548245/35786806744 : ℚ)), (2, (328696825/35786806744 : ℚ)), (3,
    (-53121825/35786806744 : ℚ)), (4, (-45579375/35786806744 : ℚ))], [], [(1,
    (1244353401/71573613488 : ℚ)), (2, (55059885/71573613488 : ℚ)), (3,
    (333605061/8946701686000 : ℚ)), (4, (-8660463211/8946701686000 : ℚ))], [(0, (-1))], [(2,
    (-1))], [(1, (85229685/17893403372 : ℚ)), (2, (3771225/17893403372 : ℚ)), (3,
    (-4719505/17893403372 : ℚ)), (4, (156843/17893403372 : ℚ))], [(1,
    (1030093875/35786806744 : ℚ)), (2, (45579375/35786806744 : ℚ)), (3,
    (-57040375/35786806744 : ℚ)), (4, (-57354061/35786806744 : ℚ))], [(1,
    (-778499375/4473350843 : ℚ)), (2, (-34446875/4473350843 : ℚ)), (3,
    (-1669695/4473350843 : ℚ)), (4, (-1432625/4473350843 : ℚ))], [(1,
    (-7428548245/35786806744 : ℚ)), (2, (-328696825/35786806744 : ℚ)), (3,
    (53121825/35786806744 : ℚ)), (4, (45579375/35786806744 : ℚ))], [(1,
    (93599707887/178934033720 : ℚ)), (2, (-34958490745/35786806744 : ℚ)), (3,
    (-133866999/35786806744 : ℚ)), (4, (-114860025/35786806744 : ℚ))], [(1,
    (28358258499/35786806744 : ℚ)), (2, (-328696825/35786806744 : ℚ)), (3,
    (53121825/35786806744 : ℚ)), (4, (45579375/35786806744 : ℚ))], [(1,
    (-155544175125/8946701686 : ℚ)), (2, (-6882485625/8946701686 : ℚ)), (3,
    (-333605061/8946701686 : ℚ)), (4, (8660463211/8946701686 : ℚ))], [(1,
    (1030093875/35786806744 : ℚ)), (2, (45579375/35786806744 : ℚ)), (3,
    (-57040375/35786806744 : ℚ)), (4, (-57354061/35786806744 : ℚ))]]
    A := [[(-500000/1137 : ℚ), (-12962014593750000000000/1695399969497 : ℚ),
    (-573540468750000000000/1695399969497 : ℚ), (-27800421750000000000/1695399969497 : ℚ),
    (2165115802750000000000/5086199908491 : ℚ)], [0, (-400560401298375000000/1534359339149 : ℚ),
    (4642842653125000000/1534359339149 : ℚ), (-750345778125000000/1534359339149 : ℚ),
    (-643808671875000000/1534359339149 : ℚ)], [(40000000000/67 : ℚ), 0, (-40000000000/67 : ℚ), 0,
    0], [0, (555811687500000000/4473350843 : ℚ), (24593437500000000/4473350843 : ℚ),
    (-263905364262500000000/22102826515263 : ℚ), (-713004687500000000/120780472761 : ℚ)], [0,
    (12876173437500000000/4473350843 : ℚ), (569742187500000000/4473350843 : ℚ),
    (-713004687500000000/4473350843 : ℚ), (-716925762500000000/4473350843 : ℚ)]] }
  real := { W := [[], [(0, (1/732 : ℚ))], [(0, (-1/732 : ℚ))], [(0, (-1/732 : ℚ))], [], [], [],
    [], [], [(0, (-1))], [], [], [], [], [], [], [], [], [], [], []]
            B := [[], [], [], [(0, (25000000000/4941 : ℚ))], []] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(9655641/562949953421312 : ℚ), (-7399069/140737488355328 : ℚ),
    (-15086831/18014398509481984 : ℚ), (-15255359/70368744177664 : ℚ),
    (13265123/281474976710656 : ℚ)], [(-7399069/140737488355328 : ℚ),
    (3046785/4398046511104 : ℚ), (16393095/1125899906842624 : ℚ), (13219783/35184372088832 : ℚ),
    (-13117205/140737488355328 : ℚ)], [(-15086831/18014398509481984 : ℚ),
    (16393095/1125899906842624 : ℚ), (9821853/9007199254740992 : ℚ),
    (9766131/1125899906842624 : ℚ), (-15844815/9007199254740992 : ℚ)],
    [(-15255359/70368744177664 : ℚ), (13219783/35184372088832 : ℚ),
    (9766131/1125899906842624 : ℚ), (9868245/549755813888 : ℚ), (-2903521/2199023255552 : ℚ)],
    [(13265123/281474976710656 : ℚ), (-13117205/140737488355328 : ℚ),
    (-15844815/9007199254740992 : ℚ), (-2903521/2199023255552 : ℚ), (12467513/70368744177664 : ℚ)]]
  lyap := ⟨⟨[[1], [(-29596276/9655641 : ℚ), 1], [(-15086831/308980512 : ℚ),
    (521514857235241/23117193631580032 : ℚ), 1], [(-122042872/9655641 : ℚ),
    (-98105428975639/180603075246719 : ℚ), (29953266225589785102184/5068857812806296842613 : ℚ),
    1], [(26530246/9655641 : ℚ), (69644098337569/722412300986876 : ℚ),
    (-3996486908129796914810/5068857812806296842613 : ℚ),
    (-7912604944418150856551587855721/171507755556284308101887209860580 : ℚ), 1]],
    [(9655641/562949953421312 : ℚ), (180603075246719/339727665700181901312 : ℚ),
    (5068857812806296842613/6506911539064714706723371220992 : ℚ),
    (42876938889071077025471802465145/2853513269618558228482083282543968256 : ℚ),
    (62019476303266671864010026168844522107/(10 ^ 23 * 60343926876127509755952 +
    61151083559482095042560) : ℚ)]⟩,
    ⟨[[1], [(143366167744664300846/65800945092200684522304603 : ℚ), 1],
    [(518622462302849383127/4211260485900843809427494592 : ℚ),
    (-(10 ^ 24 * 110767339419739847751968 + 519813855793709739677721)/(10 ^ 27 *
    138548957695163306165185216 + 321309224732489017326857088) : ℚ), 1],
    [(2881860906764933463064/108374156566854527408235681141 : ℚ), ((10 ^ 25 *
    5754777181338779135518405 + 7212949992479281040633964)/(10 ^ 27 * 1782735416593234103547344150
    + 634346040112573527635418937) : ℚ), ((10 ^ 29 * 166457746871692461961673338953 +
    79072880951890611278021804416)/(10 ^ 32 * 123321237693900137680229115023005 +
    77452399251811213853807080513325) : ℚ), 1],
    [(-84462264271422902819/592208505829806160700741427 : ℚ), (-(10 ^ 24 *
    205530700233764971992802 + 67637705493584514146313)/(10 ^ 26 * 194834471758823399294791710 +
    45184109728006268061589278) : ℚ), (-(10 ^ 27 * 6354184869147362906458867946 +
    466287894555278022582642704)/(10 ^ 31 * 1347773089550821176833105082218 +
    6423445245083946681807439432255) : ℚ), (-(10 ^ 34 * 8291147481251167678612731541626827 +
    7718367998158160250372392742521365)/(10 ^ 37 * 3430222041154329069777929899174236375 +
    6421305522927676981105017644657189584) : ℚ), 1]], [(223359187736703125/223359190112927744 :
    ℚ), ((10 ^ 28 * 1691271456239786452211733597 + 6722317472227663247907359375)/(10 ^ 28 *
    1691314226988029158971367664 + 4269048218722977569755365376) : ℚ), ((10 ^ 33 *
    4874757991720273353707700673533862 + 646573019367289426880581689453125)/(10 ^ 33 *
    4874758080066469374842516913215148 + 426274035122979049762208104841216) : ℚ), ((10 ^ 39 *
    167491310603238724110250483358117010529 + 400905873670297759301843968052683515625)/(10 ^ 39 *
    167491419756970411563574039943700566575 + 85247428853399677459757995916691243008) : ℚ), ((10 ^
    42 * 9428935189578946953085824867544438789466440 +
    592569560713258656982896742298993955078125)/(10 ^ 42 *
    9428922550256774043851718975701710489060173 + 901990307251654275886419557017251318071296) :
    ℚ)]⟩⟩
/-- **The certificate is accepted against the stage 2 text.** -/
theorem stage2Text_check : checkText stage2Text stage2Cert = true := by decide +kernel

/-- **Certified exponential stability and realization of stage 2** with the macromodel and
its load, as described by `stage2Text`. -/
theorem stage2_guarantee : stage2Cert.Guarantee stage2Parsed :=
  guarantee_of_checkText_of_parse stage2Text_parse stage2Text_check

/-- The checked realization of `stage2Text` as a rational model. -/
@[expose] public def stage2LTI : RatLTI 5 1 1 where
  A := stage2Cert.dec.A
  B := [[0], [0], [0], [(25000000000/4941 : ℚ)], [0]]
  C := [[0, (155544175125/8946701686 : ℚ), (6882485625/8946701686 : ℚ),
    (333605061/8946701686 : ℚ), (286238475/8946701686 : ℚ)]]
  D := [[0]]
/-- The computed input, output and feedthrough rows of the realization of `stage2Text` agree
with `stage2LTI`. -/
theorem stage2_rows :
    eqSparse stage2Cert.real.B (sparseOfRows stage2LTI.B) = true ∧
      eqSparse (SparseRealizationCert.outputRows stage2Cert.dec
        (stage2Parsed.netlist.probeSparse stage2Parsed.probes))
          (sparseOfRows stage2LTI.C) = true ∧
      eqSparse (stage2Cert.real.feedthroughRows stage2Cert.dec
        (stage2Parsed.netlist.probeSparse stage2Parsed.probes))
          (sparseOfRows stage2LTI.D) = true := by
  decide +kernel

/-- **The checked realization of `stage2Text` is the rational model `stage2LTI`.** -/
theorem stage2_realization :
    stage2Parsed.netlist.sparseRealization stage2Cert.dec stage2Cert.real
      stage2Parsed.probes = stage2LTI.toSystem := by
  simp only [Netlist.sparseRealization, RatLTI.toSystem,
    realOfSparse_eq_of_eqSparse stage2_rows.1, realOfSparse_eq_of_eqSparse stage2_rows.2.1,
    realOfSparse_eq_of_eqSparse stage2_rows.2.2, realOfSparse_sparseOfRows]
  rfl

/-- The DC-gain check of `stage2LTI` and its exact DC gain. -/
public theorem stage2_dc_check :
    stage2LTI.dcCheck = true ∧ stage2LTI.dcGain = [[-10128749993007/2031312473783]] := by
  decide +kernel

/-- **The DC gain of stage 2**: `H 0 = -10128749993007/2031312473783 ≈ -4.98631`, exactly, for the
checked realization of `stage2Text` (the ideal-op-amp value is `-R1/R6 = -3650/732 ≈ -4.98634`). -/
theorem stage2_dcGain :
    hzGain (stage2Parsed.netlist.sparseRealization stage2Cert.dec stage2Cert.real
      stage2Parsed.probes) 0 0 = -10128749993007/2031312473783 := by
  rw [stage2_realization]
  simp only [hzGain, mul_zero, Complex.ofReal_zero, zero_mul]
  change LTISystem.transferFunction (n := Fin 5) (m := Fin 1) (p := Fin 1)
    stage2LTI.toSystem 0 0 0 = _
  rw [stage2LTI.transferFunction_zero_eq_of_dcGain_eq stage2_dc_check.1 stage2_dc_check.2]
  norm_num

/-- The gain bands of `stage2LTI`. -/
@[expose] public def stage2Bands : List GainBand := [
  ⟨0, some 100000, (49853/10000 : ℚ), (24983/5000 : ℚ)⟩,
  ⟨100000, some 200000, (9989/2000 : ℚ), (12561/2500 : ℚ)⟩,
  ⟨200000, some 300000, (50223/10000 : ℚ), (25353/5000 : ℚ)⟩,
  ⟨300000, some 400000, (12671/2500 : ℚ), (51351/10000 : ℚ)⟩,
  ⟨400000, some 500000, (51329/10000 : ℚ), (52173/10000 : ℚ)⟩,
  ⟨500000, some 600000, (52151/10000 : ℚ), (53163/10000 : ℚ)⟩,
  ⟨600000, some 700000, (2657/500 : ℚ), (54303/10000 : ℚ)⟩,
  ⟨700000, some 800000, (54279/10000 : ℚ), (55559/10000 : ℚ)⟩,
  ⟨800000, some 900000, (27767/5000 : ℚ), (56879/10000 : ℚ)⟩,
  ⟨900000, some 1040000, (56853/10000 : ℚ), (58673/10000 : ℚ)⟩,
  ⟨1040000, some 1100000, (58647/10000 : ℚ), (7419/1250 : ℚ)⟩,
  ⟨1100000, some 1200000, (29663/5000 : ℚ), (30121/5000 : ℚ)⟩,
  ⟨1200000, some 1300000, (12043/2000 : ℚ), (2427/400 : ℚ)⟩,
  ⟨1300000, some 1400000, (30227/5000 : ℚ), (60691/10000 : ℚ)⟩,
  ⟨1400000, some 1500000, (59503/10000 : ℚ), (60481/10000 : ℚ)⟩,
  ⟨1500000, some 1750000, (10761/2000 : ℚ), (59531/10000 : ℚ)⟩,
  ⟨1750000, some 2000000, (45261/10000 : ℚ), (13459/2500 : ℚ)⟩,
  ⟨2000000, some 2500000, (29659/10000 : ℚ), (11323/2500 : ℚ)⟩,
  ⟨2500000, some 3000000, (1246/625 : ℚ), (14841/5000 : ℚ)⟩,
  ⟨3000000, some 3500000, (7087/5000 : ℚ), (1247/625 : ℚ)⟩,
  ⟨3500000, some 4000000, (10579/10000 : ℚ), (7093/5000 : ℚ)⟩,
  ⟨4000000, some 4530000, (40427/50000 : ℚ), (2647/2500 : ℚ)⟩,
  ⟨4530000, some 5000000, (13099/20000 : ℚ), (16183/20000 : ℚ)⟩,
  ⟨5000000, some 6000000, (357/800 : ℚ), (13109/20000 : ℚ)⟩,
  ⟨6000000, some 8000000, (3079/12500 : ℚ), (22329/50000 : ℚ)⟩,
  ⟨8000000, some 10000000, (391/2500 : ℚ), (24651/100000 : ℚ)⟩,
  ⟨10000000, some 15000000, (17309/250000 : ℚ), (15653/100000 : ℚ)⟩,
  ⟨15000000, some 20000000, (39087/1000000 : ℚ), (34643/500000 : ℚ)⟩,
  ⟨20000000, some 30000000, (17597/1000000 : ℚ), (9779/250000 : ℚ)⟩,
  ⟨30000000, some 50000000, (63673/10000000 : ℚ), (17611/1000000 : ℚ)⟩,
  ⟨50000000, some 100000000, (11167/10000000 : ℚ), (1593/250000 : ℚ)⟩,
  ⟨100000000, none, 0, (5589/5000000 : ℚ)⟩]
/-- The bands of `stage2Bands` cover `[0, ∞)`. -/
theorem stage2Bands_cover : coversFrom 0 stage2Bands = true := by decide +kernel

/-- The kernel checks of the gain bands of stage 2. -/
public theorem stage2_bands_check : stage2Bands.all (·.check stage2LTI 0) = true := by
  decide +kernel

/-- **The gain bands of stage 2**: on each band `b` of `stage2Bands`, which together cover
`[0, ∞)`, `b.lo ≤ ‖H (2π f i)‖ ≤ b.hi` for the transfer function `H` of the checked realization of
`stage2Text`.
The bands give `6.0454 ≤ ‖H‖ ≤ 6.0691` on `1.3–1.4 MHz`, and upper bounds below `6.0454`
outside `1.2–1.5 MHz`: the maximum gain is in `[6.0454, 6.0691]`, `1.673–1.707 dB` over the DC gain
`4.9863`, at a frequency in `1.2–1.5 MHz` (numerically, untrusted: `6.0679` at about `1.323 MHz`).
-/
theorem stage2_gain_bands : ∀ b ∈ stage2Bands, ∀ f : ℝ, b.Mem f →
    b.lo ≤ ‖hzGain (stage2Parsed.netlist.sparseRealization stage2Cert.dec
      stage2Cert.real stage2Parsed.probes) 0 f‖ ∧
    ‖hzGain (stage2Parsed.netlist.sparseRealization stage2Cert.dec stage2Cert.real
      stage2Parsed.probes) 0 f‖ ≤ b.hi := by
  rw [stage2_realization]
  exact fun b hb _ hf => GainBand.bounds_of_check (List.all_eq_true.1 stage2_bands_check b hb) hf

end CslibFrontierTests.TIDA060021
