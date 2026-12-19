/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.LocalBits

/-!
# Hirsch construction: `Board`

Formalizes the `Board` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Board`, `place`, `Middle`, `Shore`, `loc`, `num`, and 11 further entries.

## Main results

* `num_lt`, `same`, `reverse`, `loc_step`, `shore_loc`, `middle_loc`, and 12 further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Board` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

open Classical in
/-- Definition `Board` in the `Board` stage of [OpenAI2026Hirsch]. -/
abbrev Board (I : Type*) (n : ℕ) := World I (n * 3)

namespace Board

variable {I : Type*} {n : ℕ} (w : Board I n)

open Classical in
/-- Definition `place` in the `Board` stage of [OpenAI2026Hirsch]. -/
def place (i : I) := w.layer i / 3
open Classical in
/-- Definition `Middle` in the `Board` stage of [OpenAI2026Hirsch]. -/
def Middle (i : I) := w.layer i % 3 = 1
open Classical in
/-- Definition `Shore` in the `Board` stage of [OpenAI2026Hirsch]. -/
def Shore (d : Bool) (i : I) := w.layer i % 3 = if d then 2 else 0

open Classical in
/-- Definition `loc` in the `Board` stage of [OpenAI2026Hirsch]. -/
def loc (d : Bool) (i : I) := if d then w.layer i else n * 3 - 1-w.layer i

open Classical in
/-- Definition `num` in the `Board` stage of [OpenAI2026Hirsch]. -/
def num (d : Bool) (i : I) := w.loc d i / 3

open Classical in
/-- Theorem `num_lt` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem num_lt (d : Bool) (i : I) : w.num d i < n := by
  have := w.bound i
  unfold num loc
  split <;> omega

open Classical in
/-- Theorem `same` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem same (d : Bool) (i j : I) : w.num d i = w.num d j ↔ w.place i = w.place j := by
  have := w.bound i
  have := w.bound j
  cases d <;> simp [num, loc, place]
  omega

open Classical in
/-- Theorem `reverse` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem reverse (d : Bool) (i : I) : w.num (!d) i + w.num d i + 1 = n := by
  have := w.bound i
  cases d <;> simp [num, loc] <;> omega

open Classical in
/-- Theorem `loc_step` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem loc_step (d : Bool) {i : I} (hi : w.live i) : w.loc d (w.step i d) = w.loc d i + 1 := by
  have := w.bound i
  have := w.east i hi
  have := w.west i hi
  cases d <;> simp [loc] <;> omega

open Classical in
/-- Theorem `shore_loc` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem shore_loc (d : Bool) (i : I) : w.Shore d i ↔ w.loc d i % 3 = 2 := by
  have := w.bound i
  cases d <;> simp [Shore, loc]
  omega

open Classical in
/-- Theorem `middle_loc` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem middle_loc (d : Bool) (i : I) : w.Middle i ↔ w.loc d i % 3 = 1 := by
  have := w.bound i
  cases d <;> simp [Middle, loc]
  omega

open Classical in
/-- Theorem `middle_step` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem middle_step {i : I} (hm : w.Middle i) (hl : w.live i) (d : Bool) :
    w.Shore d (w.step i d) ∧ w.place (w.step i d) = w.place i := by
  have := w.loc_step d hl
  have := (w.middle_loc d i).mp hm
  rw [w.shore_loc, ← w.same d]
  unfold num
  omega

open Classical in
/-- `Round` in the `Board` stage of [OpenAI2026Hirsch]. -/
structure Round where
  /-- Field `mark` of `Round`. -/
  mark : I → Bool → Prop
  /-- Field `middle` of `Round`. -/
  middle : ∀ i d, mark i d → w.Middle i ∧ w.live i
  /-- Field `jump` of `Round`. -/
  jump : I → Bool → I → Prop
  /-- Field `localJump` of `Round`. -/
  localJump : ∀ i d j, jump i d j → w.live i ∧ w.layer j = w.layer i ∧ w.rank j < w.rank i

open Classical in
/-- Definition `Budget` in the `Board` stage of [OpenAI2026Hirsch]. -/
abbrev Budget := ℕ → ℕ

open Classical in
/-- Definition `flat` in the `Board` stage of [OpenAI2026Hirsch]. -/
def flat (d : ℕ) : Budget := fun _ => d

open Classical in
/-- Definition `atLayer` in the `Board` stage of [OpenAI2026Hirsch]. -/
def atLayer (j : ℕ) : Budget := fun k => if k = j then 1 else 0

open Classical in
/-- Definition `ahead` in the `Board` stage of [OpenAI2026Hirsch]. -/
def ahead (d : Bool) (i : I) : Budget :=
  fun j => if (if d then w.layer i ≤ j else j ≤ w.layer i) then 1 else 0

open Classical in
/-- Theorem `ahead_one` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem ahead_one (d : Bool) (i : I) : w.ahead d i ≤ flat 1 := by
    intro j; simp only [ahead, flat]; split_ifs <;> omega

open Classical in
/-- Theorem `ahead_step` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem ahead_step (d : Bool) {i : I} (hi : w.live i) :
    atLayer (w.layer i) + w.ahead d (w.step i d) = w.ahead d i := by
  have := w.east i hi
  have := w.west i hi
  ext j
  cases d <;> simp only [atLayer, ahead, Pi.add_apply, Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> omega

namespace Round

variable {w} (r : w.Round)

open Classical in
/-- Definition `charge` in the `Board` stage of [OpenAI2026Hirsch]. -/
def charge (i : I) (d : Bool) : List I := if r.mark i d then [w.step i d] else []

open Classical in
/-- Theorem `charge_mem` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem charge_mem {i j : I} {d : Bool} : j ∈ r.charge i d ↔ r.mark i d ∧ j = w.step i d := by
  by_cases h : r.mark i d <;> simp [charge, h]

open Classical in
/-- Definition `Move` in the `Board` stage of [OpenAI2026Hirsch]. -/
def Move (i : I) (d : Bool) (j : I) := w.live i ∧ (j = w.step i d ∨ r.jump i d j)

open Classical in
/-- Theorem `basic` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem basic {i : I} (hi : w.live i) (d : Bool) : r.Move i d (w.step i d) := ⟨hi,.inl rfl⟩

open Classical in
/-- Theorem `falls` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem falls {i j : I} {d : Bool} (hm : r.Move i d j) : w.rank j < w.rank i := by
  rcases hm with ⟨hl, rfl | hh⟩
  · exact w.decrease _ hl _
  · exact (r.localJump _ _ _ hh).2.2

open Classical in
/-- Definition `Trip` in the `Board` stage of [OpenAI2026Hirsch]. -/
inductive Trip (area : Set ℕ) : I → I → Budget → List I → Prop
  | nil {i b} : Trip area i i b []
  | go {i j k d b a path} (inside : w.place i ∈ area) (move : r.Move i d j)
      (allow : atLayer (w.layer i) + a ≤ b) (tail : Trip area j k a path) :
      Trip area i k b (r.charge i d ++ path)

open Classical in
/-- Definition `Ends` in the `Board` stage of [OpenAI2026Hirsch]. -/
def Ends (w : Board I n) (area : Set ℕ) (d : Bool) (i : I) :=
  (w.place i ∈ area ∧ ¬w.live i) ∨ (w.place i ∉ area ∧ w.Shore (!d) i)

open Classical in
/-- Definition `test` in the `Board` stage of [OpenAI2026Hirsch]. -/
def test (area : Set ℕ) (d : Bool) (b : Budget) (i : I) : Trial I :=
  {path | ∃ j, Ends w area d j ∧ r.Trip area i j b path}

open Classical in
/-- Definition `paths` in the `Board` stage of [OpenAI2026Hirsch]. -/
def paths (area : Set ℕ) (b : Budget) (i : I) : Trial I :=
  {path | ∃ j, r.Trip area i j b path}

variable {r} {area : Set ℕ} {i j k : I} {a b c : Budget} {path path' : List I}

open Classical in
/-- Theorem `Trip.more` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem Trip.more (h : r.Trip area i j a path) (hb : a ≤ b) : r.Trip area i j b path := by
  cases h with
  | nil => exact .nil
  | go hi hm ha ht => exact .go hi hm (ha.trans hb) ht

open Classical in
/-- Theorem `Trip.append` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem Trip.append (h : r.Trip area i j a path) (h' : r.Trip area j k b path') :
    r.Trip area i k (a + b) (path ++ path') := by
  induction h with
  | nil => exact h'.more (fun _ => Nat.le_add_left ..)
  | go hi hm ha ht ih =>
    rw [List.append_assoc]
    exact .go hi hm (by rw [← add_assoc]; exact add_le_add_left ha _) (ih h')

open Classical in
/-- Theorem `Trip.widen` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem Trip.widen (h : r.Trip area i j a path) {s : Set ℕ}
    (hs : area ⊆ s) : r.Trip s i j a path := by
  induction h with
  | nil => exact .nil
  | go hi hm ha ht ih => exact .go (hs hi) hm ha ih

open Classical in
/-- Theorem `Trip.rank` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem Trip.rank (h : r.Trip area i j a path) : w.rank j ≤ w.rank i := by
  induction h with
  | nil => rfl
  | go hi hm ha ht ih => exact ih.trans (r.falls hm).le

open Classical in
/-- Theorem `Trip.member` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem Trip.member (h : r.Trip area i j a path) {g : I} (hg : g ∈ path) :
    w.place g ∈ area ∧ w.rank g < w.rank i := by
  induction h with
  | nil => simp at hg
  | go hi hm ha ht ih =>
    rcases List.mem_append.mp hg with hh | hh
    · obtain ⟨hc, rfl⟩ := r.charge_mem.mp hh
      exact ⟨(w.middle_step (r.middle _ _ hc).1 hm.1 _).2.symm ▸ hi, w.decrease _ hm.1 _⟩
    · exact ⟨(ih hh).1, (ih hh).2.trans (r.falls hm)⟩

open Classical in
/-- Theorem `test_mono` in the `Board` stage of [OpenAI2026Hirsch]. -/
theorem test_mono (r : w.Round) (area : Set ℕ) (d : Bool) (i : I) (h : a ≤ b) :
    (r.test area d a i).Refines (r.test area d b i) := by
  rintro s hs path ⟨j, hj, hp⟩
  exact hs path ⟨j, hj, hp.more h⟩

end Round
end Board
end Cslib.Polyhedra.Hirsch.Layer
