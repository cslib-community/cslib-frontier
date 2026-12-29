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
* `Cslib.Electrical.SignalRange.between`, `SignalRange.cutsCover`: the ranges between consecutive
  cuts, and the check that increasing cuts cover a range.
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
and the greatest of the four products of their ends, which may have any sign. If `v` and `i` are
nonempty, both ends are such products, so no smaller range contains them all; if one is reversed,
there are no products and the result means nothing. -/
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

/-- The ranges between consecutive numbers of a list of cuts. -/
@[expose] def between : List ℚ → List SignalRange
  | a :: b :: cuts => ⟨a, b⟩ :: between (b :: cuts)
  | _ => []

/-- **The ranges between the cuts cover what lies between the first and the last cut.** The cuts
need not be ordered. -/
theorem exists_mem_between {x : ℚ} : ∀ {cuts : List ℚ}, (∀ a ∈ cuts.head?, a ≤ x) →
    (∀ b ∈ cuts.getLast?, x ≤ b) → 2 ≤ cuts.length → ∃ I ∈ between cuts, I.lo ≤ x ∧ x ≤ I.hi
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | [a, b], ha, hb, _ => ⟨⟨a, b⟩, by simp [between], ha a rfl, hb b rfl⟩
  | a :: b :: c :: cuts, ha, hb, _ => by
    rcases le_total x b with h | h
    · exact ⟨⟨a, b⟩, List.mem_cons_self, ha a rfl, h⟩
    · obtain ⟨I, hI, hx⟩ := exists_mem_between (cuts := b :: c :: cuts) (by simpa using h)
        (by simpa [List.getLast?_cons_cons] using hb) (by simp)
      exact ⟨I, List.mem_cons_of_mem _ hI, hx⟩

/-- Whether increasing cuts cover `[lo, hi]`: there are at least two, none is below the one before
it, the first is at most `lo` and the last at least `hi`. Lists that are not increasing are
rejected, also when some of their ranges cover `[lo, hi]`, as for the cuts `2, 0, 2` of `[0, 2]`:
the range between descending cuts is empty, and the box computed for it would not be. -/
@[expose] def cutsCover (cuts : List ℚ) (lo hi : ℚ) : Bool :=
  decide (2 ≤ cuts.length) && (between cuts).all (fun I => decide (I.lo ≤ I.hi)) &&
    cuts.head?.all (fun a => decide (a ≤ lo)) && cuts.getLast?.all fun b => decide (hi ≤ b)

/-- A number of a covered range is between the first and the last cut. -/
theorem mem_of_cutsCover {cuts : List ℚ} {lo hi x : ℚ} (h : cutsCover cuts lo hi = true)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ((∀ a ∈ cuts.head?, a ≤ x) ∧ ∀ b ∈ cuts.getLast?, x ≤ b) ∧ 2 ≤ cuts.length := by
  simp only [cutsCover, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at h
  exact ⟨⟨fun a ha => (h.1.2 a ha).trans hlo, fun b hb => hhi.trans (h.2 b hb)⟩, h.1.1.1⟩

end SignalRange

namespace Netlist

/-- The input values `v` are in the ranges `U`, one per port of `c`. A port without a range is at
`0`. -/
@[expose] def InputsWithin (c : Netlist) (U : List SignalRange) (v : Fin c.inputs → ℝ) : Prop :=
  ∀ j : Fin c.inputs, v j ∈ (U.getD j default).toSet

end Netlist

end Cslib.Electrical
