/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.Basic

/-!
# Strict van Emde Boas predecessor

This module defines and verifies strict predecessor lookup on recursive minimum-excluded
van Emde Boas trees ([CLRS2009], Section 20.3, p. 552). [Demaine2015VanEmdeBoas] gives only
`Successor` (p. 4), which this mirrors. The algorithm returns the greatest represented key
strictly less than its query, or `none` when every represented key is at least the query.
Queries need not lie inside `[0, universeSize d)`.

Because each internal node stores its minimum `m` outside its clusters, `predecessor` is slightly
asymmetric with `successor`: when `m < x ≤ M` and neither `x`'s cluster nor any earlier nonempty
cluster recorded in `summary` contains a key below `x`, `predecessor` falls back to returning
`some m` in `O(1)`. These are mathematical correctness statements, without a machine cost claim.

## Main definitions

* `Tree.predecessor`: strict predecessor query on `Tree d`.

## Main results

* `Tree.predecessor_empty`: predecessor lookup on `empty d` returns `none`.
* `Tree.predecessor_spec`: the successful and unsuccessful result specifications.
* `Tree.predecessor_eq_some_iff`: success is equivalent to being the greatest smaller stored key.
* `Tree.predecessor_eq_none_iff`: failure is equivalent to having no smaller stored key.
* `Tree.predecessor_isSome_of_gt_min`: a query strictly above the cached minimum always has a
  strict predecessor in `[0, universeSize d)`.

## References

* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 20.3][CLRS2009]
-/

public section

namespace Cslib.DataStructure.VanEmdeBoas.Tree

/-- The greatest stored key strictly less than the query, or `none` if it does not exist.
The cached cluster minimum chooses between one cluster recursion and one summary recursion;
when no cluster entry precedes `x > m`, the excluded node minimum `m` is returned
([CLRS2009], Section 20.3, p. 552; it mirrors `Successor` in [Demaine2015VanEmdeBoas], p. 4). -/
@[expose] def predecessor : {d : ℕ} → Tree d → ℕ → Option ℕ
  | 0, .leaf b, x => match b with
    | none => none
    | some (m, M) => if M < x then some M else if m < x then some m else none
  | d + 1, .node b s c, x => match b with
    | none => none
    | some (m, M) =>
      if M < x then some M
      else if x ≤ m then none
      else if h : x / universeSize d < universeSize d then
        let i : Fin (universeSize d) := ⟨x / universeSize d, h⟩
        let low := x % universeSize d
        if (c i).minimum.any (· < low) then
          (predecessor (c i) low).map (i.val * universeSize d + ·)
        else
          match predecessor s i.val with
          | some j =>
            if hj : j < universeSize d then
              (c ⟨j, hj⟩).maximum.map (j * universeSize d + ·)
            else none
          | none => some m
      else none

/-- Predecessor lookup on the empty tree at depth `d` always returns `none`. -/
@[simp] theorem predecessor_empty (d x : ℕ) : (empty d).predecessor x = none := by
  cases d <;> rfl

/-- A returned key is the greatest represented key strictly below the query; failure certifies
that every represented key is at least the query. No bound on the query is required. -/
theorem predecessor_spec {d : ℕ} {t : Tree d} (ht : t.Valid) (x : ℕ) :
    match t.predecessor x with
    | some y => t.Contains y ∧ y < x ∧ ∀ z, t.Contains z → z < x → z ≤ y
    | none => ∀ z, t.Contains z → x ≤ z :=
  ht.isStrictNeighbor_rec (up := false) (fun t x => t.predecessor x)
    (fun b x => by
      rcases b with _ | ⟨m, M⟩ <;>
        simp only [predecessor, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq])
    (fun {d} b s c x => by
      rcases b with _ | ⟨m, M⟩
      · rfl
      · cases hq : s.predecessor (x / universeSize d) <;>
          simp only [predecessor, hq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]) x

/-- A successful result is exactly the greatest represented key strictly less than the query. -/
theorem predecessor_eq_some_iff {d : ℕ} {t : Tree d} (ht : t.Valid) (x y : ℕ) :
    t.predecessor x = some y ↔
      t.Contains y ∧ y < x ∧ ∀ z, t.Contains z → z < x → z ≤ y :=
  IsStrictNeighbor.eq_some_iff (up := false) (predecessor_spec ht x) y

/-- Failure is exactly the absence of a represented key strictly below the query. -/
theorem predecessor_eq_none_iff {d : ℕ} {t : Tree d} (ht : t.Valid) (x : ℕ) :
    t.predecessor x = none ↔ ∀ z, t.Contains z → x ≤ z :=
  IsStrictNeighbor.eq_none_iff (up := false) (predecessor_spec ht x)

/-- A valid node with a query strictly above its cached minimum always has a strict predecessor
in `[0, universeSize d)`. -/
theorem predecessor_isSome_of_gt_min {d m M query : ℕ} {tree : Tree d}
    (ht : tree.Valid) (hb : tree.bounds = some (m, M)) (hq : m < query) :
    ∃ ans < universeSize d, tree.predecessor query = some ans :=
  IsStrictNeighbor.exists_lt_of_contains (up := false) (predecessor_spec ht query) ht
    (ht.contains_minimum hb) hq

end Cslib.DataStructure.VanEmdeBoas.Tree
