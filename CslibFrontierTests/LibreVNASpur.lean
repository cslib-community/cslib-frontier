/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.LibreVNASpur.Cells

/-! # LibreVNA: integer-boundary spur offsets of the two MAX2871 synthesizers

A client of `Cslib.Electrical.FracNPlan` (cslib-community/cslib-frontier#9978, optional
milestone 10). It states the frequency plan of the LibreVNA's stimulus source and first LO as
facts of the firmware at commit `e21e2fe218b7cc61dca85f3897a945711118389d` of jankae/LibreVNA,
with locators (paths under `Software/VNA_embedded/Application/`).

## The plan (facts, with locators)

* Output divider by band (`Drivers/max2871.cpp:143-167`): `128` below 46.875 MHz, then `64`,
  `32`, `16`, `8`, `4`, `2` with band edges doubling up to 3 GHz, and `1` from 3 GHz. Requests
  are limited to 23.5 MHz - 6.1 GHz (`max2871.cpp:136`, `max2871.hpp:72`).
* VCO `x = (N + F / M) f_PFD` with `M ≤ 4095` (`max2871.cpp:187-222`), `f_PFD` the reference
  (doubler off, `R = 1`; `Hardware.cpp:176,193`). The fraction comes from a best rational
  approximation with denominator bound 4095 (`max2871.cpp:203-206`). **Assumption:** that
  approximation is a closest fraction with denominator at most 4095, so that
  `|x - D f| ≤ f_PFD / 8190 ≤ 10^8 / 8190` Hz (`vcoErr`). The special cases of
  `max2871.cpp:208-217` do not change `x`.
* References `100` and `99` MHz (`Hardware.hpp:43`; `VNA.cpp:53`).
* With "suppress peaks" on, after setting the source to `f` (for `f ≥ 25 MHz`) and LO1 to
  `f + IF1`, `IF1 = 62 MHz` (`VNA.cpp:78-93`, `Hardware.hpp:38`), each synthesizer whose
  distance to the nearest integer spur is in `(0, 3 · IF2)`, `IF2 = 250 kHz`
  (`Hardware.hpp:39`), toggles its reference and is set again, without a further check
  (`VNA.cpp:95-116`). The reference index persists between points (`VNA.cpp:53-54`), so both
  starting references are covered.
* That distance is the distance of the set **output** frequency to the nearest multiple of
  `f_PFD` (`max2871.hpp:63-70`), with the set frequency
  `floor((N f_PFD + floor(f_PFD F / M)) / D)` (`max2871.cpp:219-234`), which is within 2 Hz
  of `x / D` (`obsErr`).

The unit of the plan is `1 / 6552000` Hz (`hz`), so that every quantity, including
`10^8 / 8190` Hz and the cell endpoints, is an integer.

## What is certified (for every admissible rounding of the fraction)

The property is that the boundary spur after the rule is at offset `δ = 0` or `δ ≥ Delta`,
with `Delta = 3 · IF2 = 750 kHz` for the rule at the VCO and `Delta = 750 kHz − 2 Hz` for the
firmware's rule (its reading is off by up to 2 Hz, so `750 kHz` itself is not guaranteed at
`D = 1`).

* `vco_source_spurFree`, `vco_lo_spurFree`: with the distance measured **at the VCO**, the
  property holds for every requested stimulus `f ∈ [25 MHz, 6 GHz]` (source) and every
  `f ∈ [0, 6 GHz]` (LO1 at `f + 62 MHz`), from either starting reference.
* `fw_source_spurFree_high`, `fw_lo_spurFree_high`: with the firmware's rule (after the output
  divider), it holds for source requests in `[3 GHz, 6 GHz]` and LO1 requests in
  `[3 GHz, 6.062 GHz]`, where `D = 1`.
* `fw_source_spurForced`, `fw_lo_spurForced`: below 3 GHz it fails on the `bad` cells of the
  certificates, for every admissible rounding: about 28.6 / 28.4 MHz of `[25 MHz, 3 GHz)` for
  the source (starting at 100 / 99 MHz, about 0.96 % of that range) and 28.1 / 27.9 MHz for
  LO1 (`*_badWidth`). The `undecided` slivers total about 1.5-2.2 MHz.
* `fw_source_25_001MHz`: at `f = 25.001 MHz` from the 100 MHz reference (the state at sweep
  start), every run leaves the source's boundary spur at an offset in `[115789, 140211]` Hz
  (`D = 128`, `x about 3200.128 MHz`), which the firmware does not see because the output
  `25.001 MHz` is far from a multiple of 100 MHz.

This does not say that the firmware is wrong: the spur level drops by `20 log₁₀ D` through the
divider, and amplitudes are not modelled. The alias clause of #9978 (spurs that fold outside the
IF bandwidth after sampling) is not certified here.
-/

public section

namespace LibreVNASpur

open Cslib.Electrical

/-- A frequency in Hz, in the unit `1 / 6552000` Hz of the plans. -/
def hz (f : ℚ) : ℚ := 6552000 * f

/-- The output-divider bands of the MAX2871 driver, in the plans' unit. -/
def bands : List DividerBand :=
  [⟨23500000 * 6552000, 46875000 * 6552000, 128⟩, ⟨46875000 * 6552000, 93750000 * 6552000, 64⟩,
   ⟨93750000 * 6552000, 187500000 * 6552000, 32⟩, ⟨187500000 * 6552000, 375000000 * 6552000, 16⟩,
   ⟨375000000 * 6552000, 750000000 * 6552000, 8⟩, ⟨750000000 * 6552000, 1500000000 * 6552000, 4⟩,
   ⟨1500000000 * 6552000, 3000000000 * 6552000, 2⟩,
   ⟨3000000000 * 6552000, 6100000001 * 6552000, 1⟩]

/-- The plan with the firmware's rule: references 100 / 99 MHz, threshold `3 · IF2 = 750 kHz`
measured after the output divider, `M ≤ 4095`, VCO error `10^8 / 8190` Hz, reading error 2 Hz. -/
def fwPlan : FracNPlan where
  bands := bands
  ref := fun b => if b then 99000000 * 6552000 else 100000000 * 6552000
  threshold := 750000 * 6552000
  domain := .output
  maxDen := 4095
  vcoErr := 100000000 * 800
  obsErr := 2 * 6552000

/-- The same plan with the rule measuring the distance at the VCO, read exactly. -/
def vcoPlan : FracNPlan := { fwPlan with domain := .vco, obsErr := 0 }

/-- Bad offsets for the firmware's rule: `(0, 750 kHz − 2 Hz)`. -/
def badFw : List OffsetBand := [⟨0, 749998 * 6552000, false⟩]

/-- Bad offsets for the rule at the VCO: `(0, 750 kHz)`. -/
def badVco : List OffsetBand := [⟨0, 750000 * 6552000, false⟩]

/-- The lowest source request, 25 MHz. -/
def sourceLo : ℤ := 25000000 * 6552000

/-- The lowest LO1 request, `0 + IF1 = 62 MHz`. -/
def loLo : ℤ := 62000000 * 6552000

/-- 3 GHz, where the firmware certificates are split. -/
def split : ℤ := 3000000000 * 6552000

/-- The firmware certificate of the source below 3 GHz from the starting reference `s`. -/
noncomputable def fwSourceLow (s : Bool) : List SpurCell :=
  if s then fwSource99Low else fwSource100Low

/-- The firmware certificate of LO1 below 3 GHz from the starting reference `s`. -/
noncomputable def fwLOLow (s : Bool) : List SpurCell := if s then fwLO99Low else fwLO100Low

/-- The total width of the cells with verdict `v`. -/
def verdictWidth (v : SpurVerdict) : ℤ → List SpurCell → ℤ
  | _, [] => 0
  | lo, c :: cs => (if c.verdict = v then c.hi - lo else 0) + verdictWidth v c.hi cs

/-! ### The kernel checks -/

theorem vcoSource100_check : vcoPlan.checkCells badVco false sourceLo vcoSource100 = true := by
  decide +kernel
theorem vcoSource99_check : vcoPlan.checkCells badVco true sourceLo vcoSource99 = true := by
  decide +kernel
theorem vcoLO100_check : vcoPlan.checkCells badVco false loLo vcoLO100 = true := by
  decide +kernel
theorem vcoLO99_check : vcoPlan.checkCells badVco true loLo vcoLO99 = true := by
  decide +kernel
theorem fwSource100High_check : fwPlan.checkCells badFw false split fwSource100High = true := by
  decide +kernel
theorem fwSource99High_check : fwPlan.checkCells badFw true split fwSource99High = true := by
  decide +kernel
theorem fwLO100High_check : fwPlan.checkCells badFw false split fwLO100High = true := by
  decide +kernel
theorem fwLO99High_check : fwPlan.checkCells badFw true split fwLO99High = true := by
  decide +kernel
theorem fwSource100Low_check : fwPlan.checkCells badFw false sourceLo fwSource100Low = true := by
  decide +kernel
theorem fwSource99Low_check : fwPlan.checkCells badFw true sourceLo fwSource99Low = true := by
  decide +kernel
theorem fwLO100Low_check : fwPlan.checkCells badFw false loLo fwLO100Low = true := by
  decide +kernel
theorem fwLO99Low_check : fwPlan.checkCells badFw true loLo fwLO99Low = true := by
  decide +kernel

theorem vco_ends :
    spurCellsEnd sourceLo vcoSource100 = 6000000000 * 6552000 ∧
    spurCellsEnd sourceLo vcoSource99 = 6000000000 * 6552000 ∧
    spurCellsEnd loLo vcoLO100 = 6062000000 * 6552000 ∧
    spurCellsEnd loLo vcoLO99 = 6062000000 * 6552000 := by
  decide +kernel

theorem fw_ends :
    spurCellsEnd split fwSource100High = 6000000000 * 6552000 ∧
    spurCellsEnd split fwSource99High = 6000000000 * 6552000 ∧
    spurCellsEnd split fwLO100High = 6062000000 * 6552000 ∧
    spurCellsEnd split fwLO99High = 6062000000 * 6552000 := by
  decide +kernel

theorem fw_low_ends :
    spurCellsEnd sourceLo fwSource100Low = split ∧ spurCellsEnd sourceLo fwSource99Low = split ∧
    spurCellsEnd loLo fwLO100Low = split ∧ spurCellsEnd loLo fwLO99Low = split := by
  decide +kernel

theorem all_good :
    vcoSource100.all (·.verdict == .good) = true ∧ vcoSource99.all (·.verdict == .good) = true ∧
    vcoLO100.all (·.verdict == .good) = true ∧ vcoLO99.all (·.verdict == .good) = true ∧
    fwSource100High.all (·.verdict == .good) = true ∧
    fwSource99High.all (·.verdict == .good) = true ∧
    fwLO100High.all (·.verdict == .good) = true ∧ fwLO99High.all (·.verdict == .good) = true := by
  decide +kernel

/-! ### The rule at the VCO: spur-free over the whole range -/

private lemma range_le {lo : ℤ} {f : ℚ} (a : ℚ) (hlo : (lo : ℚ) = 6552000 * a) (h : a ≤ f) :
    (lo : ℚ) ≤ hz f := by
  rw [hlo, hz]; linarith

private lemma le_range {e : ℤ} {f : ℚ} (b : ℚ) (he : (e : ℚ) = 6552000 * b) (h : f ≤ b) :
    hz f ≤ e := by
  rw [he, hz]; linarith

/-- **The rule at the VCO, source.** For every requested stimulus `f ∈ [25 MHz, 6 GHz]` and
either starting reference, no admissible run leaves a boundary spur at an offset in
`(0, 750 kHz)`. -/
theorem vco_source_spurFree (s : Bool) {f : ℚ} (h₁ : 25000000 ≤ f) (h₂ : f ≤ 6000000000) :
    vcoPlan.SpurFree badVco s (hz f) := by
  have hl := range_le (lo := sourceLo) 25000000 (by norm_num [sourceLo]) h₁
  cases s
  · exact FracNPlan.spurFree_Icc_of_checkCells vcoSource100_check (List.cons_ne_nil _ _)
      all_good.1 hl (le_range 6000000000 (by rw [vco_ends.1]; norm_num) h₂)
  · exact FracNPlan.spurFree_Icc_of_checkCells vcoSource99_check (List.cons_ne_nil _ _)
      all_good.2.1 hl (le_range 6000000000 (by rw [vco_ends.2.1]; norm_num) h₂)

/-- **The rule at the VCO, LO1.** For every requested stimulus `f ∈ [0, 6 GHz]`, LO1 at
`f + 62 MHz`, and either starting reference, no admissible run leaves a boundary spur at an
offset in `(0, 750 kHz)`. -/
theorem vco_lo_spurFree (s : Bool) {f : ℚ} (h₁ : 0 ≤ f) (h₂ : f ≤ 6000000000) :
    vcoPlan.SpurFree badVco s (hz (f + 62000000)) := by
  have hl := range_le (lo := loLo) 62000000 (by norm_num [loLo])
    (show (62000000 : ℚ) ≤ f + 62000000 by linarith)
  cases s
  · exact FracNPlan.spurFree_Icc_of_checkCells vcoLO100_check (List.cons_ne_nil _ _)
      all_good.2.2.1 hl (le_range 6062000000 (by rw [vco_ends.2.2.1]; norm_num) (by linarith))
  · exact FracNPlan.spurFree_Icc_of_checkCells vcoLO99_check (List.cons_ne_nil _ _)
      all_good.2.2.2.1 hl (le_range 6062000000 (by rw [vco_ends.2.2.2]; norm_num) (by linarith))

/-! ### The firmware's rule -/

/-- **The firmware's rule, source, `D = 1`.** For every source request in `[3 GHz, 6 GHz]` and
either starting reference, no admissible run leaves a boundary spur at an offset in
`(0, 750 kHz − 2 Hz)`. -/
theorem fw_source_spurFree_high (s : Bool) {f : ℚ} (h₁ : 3000000000 ≤ f)
    (h₂ : f ≤ 6000000000) : fwPlan.SpurFree badFw s (hz f) := by
  have hl := range_le (lo := split) 3000000000 (by norm_num [split]) h₁
  cases s
  · exact FracNPlan.spurFree_Icc_of_checkCells fwSource100High_check (List.cons_ne_nil _ _)
      all_good.2.2.2.2.1 hl (le_range 6000000000 (by rw [fw_ends.1]; norm_num) h₂)
  · exact FracNPlan.spurFree_Icc_of_checkCells fwSource99High_check (List.cons_ne_nil _ _)
      all_good.2.2.2.2.2.1 hl (le_range 6000000000 (by rw [fw_ends.2.1]; norm_num) h₂)

/-- **The firmware's rule, LO1, `D = 1`.** For every stimulus `f ∈ [2.938 GHz, 6 GHz]` (LO1 in
`[3 GHz, 6.062 GHz]`) and either starting reference, no admissible run leaves LO1's boundary spur
at an offset in `(0, 750 kHz − 2 Hz)`. -/
theorem fw_lo_spurFree_high (s : Bool) {f : ℚ} (h₁ : 2938000000 ≤ f) (h₂ : f ≤ 6000000000) :
    fwPlan.SpurFree badFw s (hz (f + 62000000)) := by
  have hl := range_le (lo := split) 3000000000 (by norm_num [split])
    (show (3000000000 : ℚ) ≤ f + 62000000 by linarith)
  cases s
  · exact FracNPlan.spurFree_Icc_of_checkCells fwLO100High_check (List.cons_ne_nil _ _)
      all_good.2.2.2.2.2.2.1 hl
      (le_range 6062000000 (by rw [fw_ends.2.2.1]; norm_num) (by linarith))
  · exact FracNPlan.spurFree_Icc_of_checkCells fwLO99High_check (List.cons_ne_nil _ _)
      all_good.2.2.2.2.2.2.2 hl
      (le_range 6062000000 (by rw [fw_ends.2.2.2]; norm_num) (by linarith))

/-- **The firmware's rule fails below 3 GHz, source.** On every `bad` cell `[a, b]` of the
certificate, every admissible run from the starting reference `s` leaves the source's boundary
spur at an offset in `(0, 750 kHz − 2 Hz)`, and such a run exists. -/
theorem fw_source_spurForced (s : Bool) {a b : ℤ}
    (hc : (a, b, .bad) ∈ spurCells sourceLo (fwSourceLow s)) {f : ℚ}
    (hf : (a : ℚ) ≤ hz f ∧ hz f ≤ b) : fwPlan.SpurForced badFw s (hz f) := by
  cases s
  · exact FracNPlan.spurForced_of_checkCells fwSource100Low_check hc hf
  · exact FracNPlan.spurForced_of_checkCells fwSource99Low_check hc hf

/-- **The firmware's rule fails below 3 GHz, LO1** (requests `f + 62 MHz` in plan units), as in
`fw_source_spurForced`. -/
theorem fw_lo_spurForced (s : Bool) {a b : ℤ} (hc : (a, b, .bad) ∈ spurCells loLo (fwLOLow s))
    {g : ℚ} (hg : (a : ℚ) ≤ hz g ∧ hz g ≤ b) : fwPlan.SpurForced badFw s (hz g) := by
  cases s
  · exact FracNPlan.spurForced_of_checkCells fwLO100Low_check hc hg
  · exact FracNPlan.spurForced_of_checkCells fwLO99Low_check hc hg

/-- The total widths, in the plans' unit, of the `bad` cells below 3 GHz: about 28.61, 28.43,
28.08 and 27.89 MHz. -/
theorem fw_badWidth :
    verdictWidth .bad sourceLo fwSource100Low = 187485348854744 ∧
    verdictWidth .bad sourceLo fwSource99Low = 186296852156952 ∧
    verdictWidth .bad loLo fwLO100Low = 183994141693594 ∧
    verdictWidth .bad loLo fwLO99Low = 182731363976760 := by
  decide +kernel

/-- The total widths of the `undecided` cells below 3 GHz. -/
theorem fw_undecidedWidth :
    verdictWidth .undecided sourceLo fwSource100Low = 9583109356256 ∧
    verdictWidth .undecided sourceLo fwSource99Low = 14247509330048 ∧
    verdictWidth .undecided loLo fwLO100Low = 9464432390656 ∧
    verdictWidth .undecided loLo fwLO99Low = 14067507338240 := by
  decide +kernel

/-- The offset band of the example: `[115789 Hz, 140211 Hz]`. -/
def exampleBand : List OffsetBand := [⟨115789 * 6552000, 140211 * 6552000, true⟩]

/-- **A witness.** At the request `25.001 MHz` (`D = 128`, `D f = 3200.128 MHz`) from the
100 MHz reference, every admissible run of the firmware's rule leaves the source's boundary spur
at an offset in `[115789 Hz, 140211 Hz]`; the rule does not fire because the output is
25.001 MHz from the nearest multiple of 100 MHz. -/
theorem fw_source_25_001MHz : fwPlan.SpurForced exampleBand false (hz 25001000) :=
  FracNPlan.spurForced_of_checkCells (lo := 25001000 * 6552000) (a := 25001000 * 6552000)
    (b := 25001000 * 6552000)
    (cs := [⟨25001000 * 6552000, .bad⟩]) (by decide +kernel) (by simp [spurCells])
    (by norm_num [hz])

end LibreVNASpur
