/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit.Semantics
import CslibFrontier.Tactic.LinarithCast

/-!
# Ranges of the input signals of a netlist

A source of a netlist whose value is not fixed is an input port, and a requirement that must hold
for every value of the source declares a range for it.

## Main definitions

* `Cslib.Electrical.SignalRange`: a range with rational ends, and `SignalRange.toSet`.
* `Cslib.Electrical.SignalRange.mid`, `SignalRange.rad`: its middle and half its width.
* `Cslib.Electrical.SignalRange.mulMax`, `SignalRange.mul`: the greatest product of numbers of two
  ranges, and the range of the products.
* `Cslib.Electrical.Netlist.InputsWithin`: the inputs of a netlist are in their ranges.
-/

public section

open Set

namespace Cslib.Electrical

/-- The range of an input signal. -/
structure SignalRange where
  /-- The least value. -/
  lo : ℚ
  /-- The greatest value. -/
  hi : ℚ
  deriving @[expose] DecidableEq, Repr

instance : Inhabited SignalRange := ⟨⟨0, 0⟩⟩

namespace SignalRange

/-- The range as a set of real numbers. -/
@[expose] def toSet (r : SignalRange) : Set ℝ := Icc (r.lo : ℝ) r.hi

/-- The middle of the range. -/
@[expose] def mid (r : SignalRange) : ℚ := (r.lo + r.hi) / 2

/-- Half the width of the range. -/
@[expose] def rad (r : SignalRange) : ℚ := (r.hi - r.lo) / 2

/-- A value in the range is within half the width of the middle. -/
theorem abs_sub_mid_le {r : SignalRange} {x : ℝ} (h : x ∈ r.toSet) : |x - r.mid| ≤ r.rad := by
  rw [toSet, mem_Icc] at h
  rw [abs_le, mid, rad]
  constructor <;> cast_linarith only [h.1, h.2]

/-- The greatest product of a number of the range `v` and a number of the range `i`: the greatest
of the four products of their ends. -/
@[expose] def mulMax (v i : SignalRange) : ℚ :=
  max (max (v.lo * i.lo) (v.lo * i.hi)) (max (v.hi * i.lo) (v.hi * i.hi))

/-- A product of a number in `v` and a number in `i` is at most `mulMax v i`. -/
theorem mul_le_mulMax {v i : SignalRange} {x y : ℝ} (hx : x ∈ v.toSet) (hy : y ∈ i.toSet) :
    x * y ≤ (mulMax v i : ℝ) := by
  simp only [toSet, mem_Icc] at hx hy
  simp only [mulMax, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 y with h | h
  · refine (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_of_le_right ?_)
    rcases le_total 0 (v.hi : ℝ) with hb | hb
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hb)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hb)
  · refine (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_of_le_left ?_)
    rcases le_total 0 (v.lo : ℝ) with ha | ha
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 ha)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 ha)

/-- The range of the products of a number of the range `v` and a number of the range `i`: the least
and the greatest of the four products of their ends. The ends of `v` and `i` may have any sign. -/
@[expose] def mul (v i : SignalRange) : SignalRange where
  lo := min (min (v.lo * i.lo) (v.lo * i.hi)) (min (v.hi * i.lo) (v.hi * i.hi))
  hi := mulMax v i

/-- A product of a number in `v` and a number in `i` is in `mul v i`. -/
theorem mul_mem_mul {v i : SignalRange} {x y : ℝ} (hx : x ∈ v.toSet) (hy : y ∈ i.toSet) :
    x * y ∈ (mul v i).toSet := by
  refine ⟨?_, mul_le_mulMax hx hy⟩
  have h := mul_le_mulMax (v := ⟨-v.hi, -v.lo⟩) (x := -x)
    (by simpa [toSet, and_comm] using hx) hy
  simp only [mulMax, neg_mul, max_neg_neg, Rat.cast_neg, neg_le_neg_iff] at h
  rw [min_comm] at h
  exact h

end SignalRange

namespace Netlist

/-- The input values `v` are in the ranges `U`, one per port of `c`. A port without a range is at
`0`. -/
@[expose] def InputsWithin (c : Netlist) (U : List SignalRange) (v : Fin c.inputs → ℝ) : Prop :=
  ∀ j : Fin c.inputs, v j ∈ (U.getD j default).toSet

end Netlist

end Cslib.Electrical
