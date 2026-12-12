/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.Prescan
public meta import CslibFrontier.Algorithms.Lean.Prescan

/-!
# Ordered scan boundary witnesses

List concatenation makes reversed multiplication observable. The range example also checks
the incoming prefix and preservation on both sides of an uneven selected range.
The staged-job examples exercise a prefix transfer and its consumer and an empty range.
-/

open Cslib.Algorithms.Lean

set_option linter.privateModule false
set_option linter.hashCommand false

private instance : Monoid (List Nat) where
  one := []
  mul := (· ++ ·)
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

#guard (prescan (#v[] : Vector (List Nat) 0)).toArray == #[]
#guard (prescan #v[[7]]).toArray == #[[]]
#guard (prescan #v[[1], [2], [3], [4], [5]]).toArray ==
  #[[], [1], [1, 2], [1, 2, 3], [1, 2, 3, 4]]
#guard (prescanRange #v[[1], [2], [3], [4], [5]] 1 3 [9]
  #v[[10], [20], [30], [40], [50]] (by decide)).toArray ==
  #[[10], [9], [9, 2], [9, 2, 3], [50]]
#guard (prescanRange #v[[1], [2], [3]] 3 0 [9]
  #v[[10], [20], [30]] (by decide)).toArray == #[[10], [20], [30]]

-- The rightmost leaf of the uneven range receives its prefix at stage 5 and writes at stage 6.
#guard
  let jobs := prescanRangeJobs (n := 5) 1 3 (by decide)
  (jobs.filterMap fun job =>
    match job.op with
    | .advance 2 1 => some job.stage
    | .write i => if i.val = 3 then some job.stage else none
    | _ => none) == [5, 6]

#guard (prescanRangeJobs (n := 5) 5 0 (by decide)).isEmpty

-- The public specification applies without unfolding the implementation.
example (xs out : Vector (List Nat) 5) :
    (prescanRange xs 1 3 [9] out (by decide))[0] = out[0] := by
  simp [getElem_prescanRange]

-- An empty range strictly inside another range is still disjoint from it.
example (xs ys out : Vector (List Nat) 5) :
    prescanRange xs 2 0 [9] (prescanRange ys 0 5 [] out (by decide)) (by decide) =
      prescanRange ys 0 5 [] (prescanRange xs 2 0 [9] out (by decide)) (by decide) :=
  prescanRange_comm xs ys 2 0 0 5 [9] [] out (by decide) (by decide) (by simp)
