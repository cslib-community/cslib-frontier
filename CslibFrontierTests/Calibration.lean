/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.Calibration.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two-point calibration of an ADC over the rationals

Clients of `CslibFrontier.Foundations.GroupTheory.Calibration.Affine`, with exact rational data.

## The data

A 12-bit converter with gain `1640` codes per volt and offset `-3` codes (constructed for this
test, not taken from a datasheet) is calibrated with two references stated as `0.25 V` and
`2.25 V`, read as codes `407` and `3687`.

## The checks

* `twoPoint_adc`, `correct_adc`: the two-point solve, run by the kernel, returns the converter's
  gain and offset, and corrects the code `2048` to `2051/1640 V`.
* `sub_correct_le`: if each reference is only known to within `0.5 mV` of its stated value,
  then for every converter that reads the true references as `407` and `3687` and every input
  read as `2048`, the input is within `0.5 mV` of the corrected value. This applies
  `GainOffset.abs_sub_correct_le`; the kernel evaluates its bound.
* `not_exists_isSolver_coincident`, `twoPoint_coincident`: with two references at the same
  value no solver exists (two different converters read them alike), and the two-point solve
  degenerates to the ideal instrument, which leaves the code uncorrected.

Every computation is by `decide +kernel`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Calibration

open Cslib.Calibration Cslib.Calibration.GainOffset

/-- The stated references, in volts. -/
def refs : Fin 2 → ℚ := ![0.25, 2.25]

/-- Their readings, in codes. -/
def codes : Fin 2 → ℚ := ![407, 3687]

/-- The converter: gain `1640` codes per volt, offset `-3` codes. -/
def adc : GainOffset ℚ := ⟨Units.mk0 1640 (by norm_num), -3⟩

/-- The converter reads the references as `codes`. -/
theorem adc_smul_refs : adc • refs = codes := by
  decide +kernel

/-- The two-point solve returns the converter's gain and offset. -/
theorem twoPoint_adc :
    ((twoPoint refs codes).gain : ℚ) = 1640 ∧ (twoPoint refs codes).offset = -3 := by
  decide +kernel

/-- The code `2048` is corrected to `2051/1640 V`. -/
theorem correct_adc : (twoPoint refs codes)⁻¹ • (2048 : ℚ) = 2051 / 1640 := by
  decide +kernel

/-- **A posteriori error**: with each reference within `0.5 mV` of its stated value, every input
read as `2048` by a converter reading the true references as `codes` is within `0.5 mV` of the
corrected value `2051/1640 V`. -/
theorem sub_correct_le {x : Fin 2 → ℚ} (hx : ∀ i, |x i - refs i| ≤ 1 / 2000) {g : GainOffset ℚ}
    (hg : g • x = codes) {z : ℚ} (hz : g • z = 2048) : |z - 2051 / 1640| ≤ 1 / 2000 := by
  have h0 := abs_le.1 (hx 0)
  have h1 := abs_le.1 (hx 1)
  have hx01 : x 0 ≠ x 1 := by
    norm_num [refs] at h0 h1
    intro h
    linarith [h0.2, h1.1]
  have hb := abs_sub_correct_le hx01 (by decide +kernel : refs 0 ≠ refs 1)
    (r := fun _ => 1 / 2000) hx g z
  rw [hg, hz, correct_adc] at hb
  exact hb.trans (by decide +kernel)

/-- Two references at the same value. -/
def coincident : Fin 2 → ℚ := ![0.5, 0.5]

/-- **No solver for coincident references**: they do not identify the converter. -/
theorem not_exists_isSolver_coincident :
    ¬ ∃ solve : (Fin 2 → ℚ) → GainOffset ℚ, IsSolver coincident solve := by
  rw [exists_isSolver_iff, fixingSubgroup_range_eq_bot_iff ⟨2, by norm_num, by norm_num⟩]
  decide +kernel

/-- Two different converters read the coincident references alike. -/
theorem smul_coincident :
    adc • coincident = (⟨Units.mk0 3280 (by norm_num), -823⟩ : GainOffset ℚ) • coincident := by
  decide +kernel

/-- With coincident references the two-point solve degenerates to the ideal instrument and
leaves the code `2048` uncorrected. -/
theorem twoPoint_coincident :
    ((twoPoint coincident (adc • coincident)).gain : ℚ) = 1 ∧
      (twoPoint coincident (adc • coincident))⁻¹ • (2048 : ℚ) = 2048 := by
  decide +kernel

end CslibFrontierTests.Calibration
