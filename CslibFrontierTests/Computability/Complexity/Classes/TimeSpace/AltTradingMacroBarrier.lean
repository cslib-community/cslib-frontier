/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier`

Concrete witnesses exercising `AltTradingMacroDerives` rules directly (Kannan, golden-ratio step,
and block-split speedup) as well as both sides of the `2 cos(π / 7)` phase transition at
`c = 9 / 5 < 2 cos(π / 7) < 19 / 10`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier

open Cslib.Complexity

/-- Concrete derivation steps inside `AltTradingMacroDerives`: starting from Kannan's `τ = 1 / 2`
at `c = 9 / 5`, one golden-ratio step derives `speedup 2 (9 / 19)` and one block-split derives
`speedup 3 (9 / 28)`. -/
example :
    AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 2 (9 / 19)) ∧
      AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 3 (9 / 28)) := by
  have h1 : AltTradingMacroDerives ((9 : ℝ) / 5)
      (.speedup 2 (((9 : ℝ) / 5 * (1 / 2)) / (1 + (9 : ℝ) / 5 * (1 / 2)))) :=
    .golden_ratio_step (by norm_num) .kannan
  have h1' : AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 2 (9 / 19)) := by
    convert h1 using 2
    norm_num
  have h2 : AltTradingMacroDerives ((9 : ℝ) / 5)
      (.speedup 3 ((9 / 19 : ℝ) / (1 + 9 / 19))) :=
    .block_split_pure le_rfl (by norm_num) h1'
  have h2' : AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 3 (9 / 28)) := by
    convert h2 using 2
    norm_num
  exact ⟨h1', h2'⟩

/-- Phase transition witness across `2 cos(π / 7)`: `c = 1` and `c = 9 / 5` lie below the threshold
and derive `.contradiction`, whereas `c = 19 / 10` lies above the threshold (cubic `> 0`) and
cannot derive `.contradiction`. -/
example :
    AltTradingMacroDerives (1 : ℝ) .contradiction ∧
      AltTradingMacroDerives ((9 : ℝ) / 5) .contradiction ∧
      ¬ AltTradingMacroDerives ((19 : ℝ) / 10) .contradiction := by
  refine ⟨altTradingMacro_refutes_of_lt_two_cos_pi_div_seven
        (lt_trans (by norm_num) three_halves_lt_two_cos_pi_div_seven),
      altTradingMacro_refutes_of_lt_two_cos_pi_div_seven nine_fifths_lt_two_cos_pi_div_seven, ?_⟩
  have hge : 2 * Real.cos (Real.pi / 7) ≤ (19 : ℝ) / 10 := by
    by_contra hlt
    push Not at hlt
    have hneg := (cubic_neg_iff_lt_two_cos_pi_div_seven (by norm_num : (1 : ℝ) ≤ 19 / 10)).mpr hlt
    norm_num at hneg
  exact not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le hge

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier
