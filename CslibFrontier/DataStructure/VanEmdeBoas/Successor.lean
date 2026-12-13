/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.Basic

/-!
# Correctness of strict van Emde Boas successor

The recursive algorithm returns the least represented key strictly greater than its query.
Queries may lie outside the represented universe; failure means that every represented key is
at most the query. These are mathematical correctness statements, without a machine cost claim.

## Main definitions

The algorithm and recursive invariant are `Tree.successor` and `Tree.Valid`, imported from `Basic`.

## Main results

* `Tree.successor_spec`: the successful and unsuccessful result specifications.
* `Tree.successor_eq_some_iff`: success is equivalent to being the least greater stored key.
* `Tree.successor_eq_none_iff`: failure is equivalent to having no greater stored key.
* `Tree.successor_isSome_of_lt_max`: a query strictly below the cached maximum always has a
  strict successor in `[0, universeSize d)`.

## References

* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
-/

public section

namespace Cslib.DataStructure.VanEmdeBoas.Tree

/-- A returned key is the least represented key strictly above the query; failure certifies
that every represented key is at most the query. No bound on the query is required. -/
theorem successor_spec {d : ℕ} {t : Tree d} (ht : t.Valid) (x : ℕ) :
    match t.successor x with
    | some y => t.Contains y ∧ x < y ∧ ∀ z, t.Contains z → x < z → y ≤ z
    | none => ∀ z, t.Contains z → z ≤ x :=
  ht.isStrictNeighbor_rec (up := true) (fun t x => t.successor x)
    (fun b x => by
      rcases b with _ | ⟨m, M⟩ <;> simp only [successor, ↓reduceIte, decide_eq_true_eq])
    (fun {d} b s c x => by
      rcases b with _ | ⟨m, M⟩
      · rfl
      · cases hq : s.successor (x / universeSize d) <;>
          simp only [successor, hq, ↓reduceIte, decide_eq_true_eq, bind, Option.bind_none,
            Option.bind_some]) x

/-- A successful result is exactly the least represented key strictly greater than the query. -/
theorem successor_eq_some_iff {d : ℕ} {t : Tree d} (ht : t.Valid) (x y : ℕ) :
    t.successor x = some y ↔
      t.Contains y ∧ x < y ∧ ∀ z, t.Contains z → x < z → y ≤ z :=
  IsStrictNeighbor.eq_some_iff (up := true) (successor_spec ht x) y

/-- Failure is exactly the absence of a represented key strictly above the query. -/
theorem successor_eq_none_iff {d : ℕ} {t : Tree d} (ht : t.Valid) (x : ℕ) :
    t.successor x = none ↔ ∀ z, t.Contains z → z ≤ x :=
  IsStrictNeighbor.eq_none_iff (up := true) (successor_spec ht x)

/-- A valid node with a query strictly below its cached maximum always has a strict successor
in `[0, universeSize d)`. -/
theorem successor_isSome_of_lt_max {d m M query : ℕ} {tree : Tree d}
    (ht : tree.Valid) (hb : tree.bounds = some (m, M)) (hq : query < M) :
    ∃ ans < universeSize d, tree.successor query = some ans :=
  IsStrictNeighbor.exists_lt_of_contains (up := true) (successor_spec ht query) ht
    (ht.contains_maximum hb) hq

end Cslib.DataStructure.VanEmdeBoas.Tree
