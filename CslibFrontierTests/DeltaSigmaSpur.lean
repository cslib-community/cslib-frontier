/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests: delta-sigma spur offsets)

public import CslibFrontier.Languages.Electrical.DeltaSigmaSpur

/-! # Spur offsets of a MASH modulator: Banerjee's Table 21.2 and the `3/10` example

Clients of `CslibFrontier.Languages.Electrical.DeltaSigmaSpur` (D. Banerjee, *PLL Performance,
Simulation, and Design*, 5th ed., TI SNAA106C, May 2017, Ch. 21).

* The cells of Table 21.2 (p. 171): the sub-fractional denominator `x` of
  `MASH.dft_output_eq_zero_table` for each row (no factor of 2 or 3, 2 but not 3, 3 but not 2,
  both) and order 1 to 4, on the representative denominators `5`, `4`, `9` and `12`.
* The `3/10` third-order example of p. 170 ("a repeat length of 20, not 10"): a window of the 20
  outputs of one period has a nonzero line at an odd bin, a ½ sub-fractional spur, because the
  output is not periodic with period 10.
-/

public section

namespace CslibFrontierTests.DeltaSigmaSpur

open Cslib.Electrical.DeltaSigma ZMod

/-- The sub-fractional denominator `x` of Table 21.2, as in `MASH.dft_output_eq_zero_table`. -/
def subFrac (k M : ℕ) : ℕ :=
  (if 2 ∣ M then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
    (if 3 ∣ M ∧ 3 ≤ k then 3 else 1)

/-- Table 21.2, row by row for orders 1 to 4: `None`, `None`, `None`, `None` (no factor of 2 or
3, `M = 5`); `None`, `½`, `½`, `1/4` (factor 2, `M = 4`); `None`, `None`, `1/3`, `1/3` (factor 3,
`M = 9`); `None`, `½`, `1/6`, `1/12` (both, `M = 12`). -/
example : (List.range' 1 4).map (subFrac · 5) = [1, 1, 1, 1] ∧
    (List.range' 1 4).map (subFrac · 4) = [1, 2, 2, 4] ∧
    (List.range' 1 4).map (subFrac · 9) = [1, 1, 3, 3] ∧
    (List.range' 1 4).map (subFrac · 12) = [1, 2, 6, 12] := by
  decide +kernel

/-- The "None" row as a spectrum statement: with `M = 5`, `F = 2` and a fourth-order MASH, a
window of `L` periods of `5` outputs has its lines on the multiples of `L` only, the primary
fractional spurs at the multiples of `f_PFD / 5`. -/
example {L : ℕ} [NeZero (L * 5)] (n₀ : ℕ) (j : ZMod (L * 5)) (hj : ¬ L ∣ j.val) :
    𝓕 (fun i : ZMod (L * 5) ↦
      ((runOutput (MASH.step 5) (fun _ ↦ 2) (MASH.reset 4) (n₀ + i.val) : ℤ) : ℂ)) j = 0 :=
  MASH.dft_output_eq_zero_table (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) n₀ j hj

/-- p. 170, `3/10` at third order: the window of the first 20 outputs (one period) has a nonzero
line at an odd bin, a ½ sub-fractional spur at an odd multiple of `f_PFD / 20`, because
`y 10 = −2 ≠ 0 = y 0`. -/
example : ∃ j : ZMod 20, ¬ 2 ∣ j.val ∧
    𝓕 (fun i : ZMod 20 ↦
      ((runOutput (MASH.step 10) (fun _ ↦ 3) (MASH.reset 3) i.val : ℤ) : ℂ)) j ≠ 0 := by
  by_contra h
  push Not at h
  have h10 := (add_eq_iff_dft_eq_zero (N := 20) (d := 2) (by norm_num) _).2 h 0
  have e : runOutput (MASH.step 10) (fun _ ↦ 3) (MASH.reset 3) 10 = -2 ∧
      runOutput (MASH.step 10) (fun _ ↦ 3) (MASH.reset 3) 0 = 0 := by
    decide +kernel
  simp only [zero_add, show (((20 / 2 : ℕ) : ZMod 20)).val = 10 from rfl, val_zero, e.1,
    e.2] at h10
  norm_num at h10

end CslibFrontierTests.DeltaSigmaSpur
