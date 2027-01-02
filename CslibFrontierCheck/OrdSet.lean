/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

/-!
# Canonical sorted-array finite set for explicit-state BFS

Provides a lightweight, `Init`-only sorted, duplicate-free `Array α` representation so
small per-state finite sets have canonical equality and hashing (`{a, b} = {b, a}`) when
built through `OrdSet.empty`, `OrdSet.insert`, `OrdSet.erase`, `OrdSet.filter`, and
`OrdSet.ofList`, without hand-packing states into bitmasks or importing `Mathlib`.

`OrdSet` derives `DecidableEq` (rather than both `DecidableEq` and `BEq`) so callers
inherit `LawfulBEq` directly.

## Main definitions

* `CslibFrontierCheck.OrdSet`: canonical sorted-array finite set wrapper with `empty`,
  `isEmpty`, `size`, `contains`, `insert`, `erase`, `union`, `any`, `all`, `countP`,
  `filter`, `find?`, and `ofList`.
-/

public section

namespace CslibFrontierCheck

/-- Sorted, duplicate-free `Array α` representing a canonical finite set when constructed
through the `OrdSet` operations. -/
@[ext]
structure OrdSet (α : Type) where
  /-- Underlying elements in strictly ascending `Ord α` order. -/
  elems : Array α := #[]
  deriving @[expose] DecidableEq, Hashable, Repr, Inhabited

namespace OrdSet

variable {α : Type}

/-- The empty `OrdSet`. -/
@[expose] def empty : OrdSet α := ⟨#[]⟩

/-- Whether the set has no elements. -/
@[expose, inline] def isEmpty (s : OrdSet α) : Bool := s.elems.isEmpty

/-- Number of elements stored in the set. -/
@[expose, inline] def size (s : OrdSet α) : Nat := s.elems.size

/-- Whether `s` contains an element comparing `.eq` to `x`. -/
@[expose, inline] def contains [Ord α] (s : OrdSet α) (x : α) : Bool :=
  s.elems.any fun y => compare x y == .eq

/-- Insert `x` in ascending `Ord α` order if no `.eq` element is already present. -/
@[expose] def insert [Ord α] (s : OrdSet α) (x : α) : OrdSet α :=
  match s.elems.findFinIdx? (fun y => compare x y != .gt) with
  | none => ⟨s.elems.push x⟩
  | some i =>
    if compare x s.elems[i] == .eq then s
    else ⟨s.elems.insertIdx i.val x (Nat.le_of_lt i.isLt)⟩

/-- Remove every element comparing `.eq` to `x`. -/
@[expose] def erase [Ord α] (s : OrdSet α) (x : α) : OrdSet α :=
  ⟨s.elems.filter fun y => compare x y != .eq⟩

/-- Union of two `OrdSet`s, preserving canonical order when `s₁` is sorted. -/
@[expose] def union [Ord α] (s₁ s₂ : OrdSet α) : OrdSet α :=
  s₂.elems.foldl (fun acc x => acc.insert x) s₁

/-- Build a canonical `OrdSet` from a list of elements. -/
@[expose] def ofList [Ord α] (xs : List α) : OrdSet α :=
  xs.foldl (fun acc x => acc.insert x) empty

/-- Build the canonical `OrdSet` containing `0, 1, ..., n - 1`. -/
@[expose] def range (n : Nat) : OrdSet Nat :=
  ⟨Array.range n⟩

/-- Whether some element of `s` satisfies `p`. -/
@[expose, inline] def any (s : OrdSet α) (p : α → Bool) : Bool := s.elems.any p

/-- Whether every element of `s` satisfies `p`. -/
@[expose, inline] def all (s : OrdSet α) (p : α → Bool) : Bool := s.elems.all p

/-- Count elements of `s` satisfying `p`. -/
@[expose, inline] def countP (s : OrdSet α) (p : α → Bool) : Nat :=
  s.elems.foldl (fun c x => if p x then c + 1 else c) 0

/-- Retain only elements of `s` satisfying `p`. -/
@[expose] def filter (s : OrdSet α) (p : α → Bool) : OrdSet α := ⟨s.elems.filter p⟩

/-- Return the first (smallest, when sorted) element of `s` satisfying `p`. -/
@[expose] def find? (s : OrdSet α) (p : α → Bool) : Option α := s.elems.find? p

/-- The empty set is empty. -/
@[simp, scoped grind =]
theorem isEmpty_empty : (empty : OrdSet α).isEmpty = true := rfl

/-- The empty set has size `0`. -/
@[simp, scoped grind =]
theorem size_empty : (empty : OrdSet α).size = 0 := rfl

/-- The empty set contains no elements. -/
@[simp, scoped grind =]
theorem contains_empty [Ord α] (x : α) : (empty : OrdSet α).contains x = false := by
  simp [empty, contains]

/-- `contains` for `Nat` agrees with membership in the underlying array. -/
@[simp, scoped grind =]
theorem contains_nat_iff (s : OrdSet Nat) (x : Nat) :
    s.contains x = true ↔ x ∈ s.elems := by
  simp only [contains, Array.any_eq_true', beq_iff_eq, Nat.compare_eq_eq]
  exact ⟨fun ⟨_, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Membership in `OrdSet.insert` for `Nat`. -/
@[simp, scoped grind =]
theorem mem_elems_insert_nat (s : OrdSet Nat) (x y : Nat) :
    y ∈ (s.insert x).elems ↔ y = x ∨ y ∈ s.elems := by
  simp only [insert]
  cases hfind : s.elems.findFinIdx? (fun z => compare x z != .gt) with
  | none =>
    simp only [Array.mem_push, or_comm]
  | some i =>
    by_cases heq : compare x s.elems[i] == .eq
    · simp only [heq, ↓reduceIte]
      have hxi : x = s.elems[i] := Nat.compare_eq_eq.mp (beq_iff_eq.mp heq)
      exact ⟨Or.inr, fun h => h.elim (fun hy => hy ▸ hxi ▸ Array.getElem_mem i.isLt) id⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, Array.mem_insertIdx]

/-- Membership in `OrdSet.erase` for `Nat`. -/
@[simp, scoped grind =]
theorem mem_elems_erase_nat (s : OrdSet Nat) (x y : Nat) :
    y ∈ (s.erase x).elems ↔ y ∈ s.elems ∧ y ≠ x := by
  simp only [erase, Array.mem_filter, bne_iff_ne, ne_eq, Nat.compare_eq_eq]
  exact and_congr_right fun _ => ⟨fun h hy => h hy.symm, fun h hx => h hx.symm⟩

/-- Membership in `OrdSet.range`. -/
@[simp, scoped grind =]
theorem mem_elems_range (n x : Nat) :
    x ∈ (range n).elems ↔ x < n := by
  simp [range]

/-- `any` holds iff some element of `s.elems` satisfies `p`. -/
@[simp, scoped grind =]
theorem any_eq_true_iff (s : OrdSet α) (p : α → Bool) :
    s.any p = true ↔ ∃ x ∈ s.elems, p x = true :=
  Array.any_eq_true'

/-- `all` holds iff every element of `s.elems` satisfies `p`. -/
@[simp, scoped grind =]
theorem all_eq_true_iff (s : OrdSet α) (p : α → Bool) :
    s.all p = true ↔ ∀ x ∈ s.elems, p x = true :=
  Array.all_eq_true'

end OrdSet

end CslibFrontierCheck

end
