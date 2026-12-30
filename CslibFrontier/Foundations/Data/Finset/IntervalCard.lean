/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate (Mathlib, finset interval cardinality)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Cardinality of Natural Numbers in a Real Interval

Elementary cardinality bound for finite sets of natural numbers falling inside a closed real
interval `[c - r, c + r]`.

## Main results

* `Cslib.ForMathlib.Finset.card_filter_abs_sub_le`: any finite set of natural numbers within
  distance `r ≥ 0` of `c : ℝ` has cardinality at most `2 * r + 1`.
-/

public section

namespace Cslib.ForMathlib.Finset

/-- Any finite set of natural numbers in the closed real interval `[c - r, c + r]` (for `0 ≤ r`)
has cardinality at most `2 * r + 1`. -/
theorem card_filter_abs_sub_le (s : Finset ℕ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r)
    [DecidablePred fun k : ℕ => |(k : ℝ) - c| ≤ r] :
    ((s.filter fun k : ℕ => |(k : ℝ) - c| ≤ r).card : ℝ) ≤ 2 * r + 1 := by
  set K : Finset ℕ := s.filter fun k : ℕ => |(k : ℝ) - c| ≤ r
  rcases K.eq_empty_or_nonempty with hE | hNE
  · rw [hE, Finset.card_empty, Nat.cast_zero]
    linarith
  · let lo := K.min' hNE
    let hi := K.max' hNE
    have hle : lo ≤ hi := Finset.min'_le K hi (Finset.max'_mem K hNE)
    have hcard : K.card ≤ hi - lo + 1 := by
      have h1 := Finset.card_le_card (s := K) (t := Finset.Icc lo hi) fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
      rw [Nat.card_Icc] at h1
      omega
    have hlo_ge : c - r ≤ (lo : ℝ) := by
      linarith [(abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem K hNE)).2).1]
    have hhi_le : (hi : ℝ) ≤ c + r := by
      linarith [(abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem K hNE)).2).2]
    have hcardR : (K.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    rw [Nat.cast_sub hle] at hcardR
    linarith

end Cslib.ForMathlib.Finset
