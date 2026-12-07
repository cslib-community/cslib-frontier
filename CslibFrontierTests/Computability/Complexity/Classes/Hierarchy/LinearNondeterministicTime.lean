/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Data.Nat.Size

/-!
# Tests for the sharp linear-time nondeterministic hierarchy

Strict `module`, ordinary-`import` client checks for
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime`:

* concrete evaluation of `Nat.logStar` at small inputs and tower thresholds;
* concrete instantiation of `NTIME_id_ssubset_NTIME_of_unbounded` with binary bit-length
  `g := Nat.size`;
* extraction of a separating language witness from `NTIME_id_ssubset_NTIME_mul_logStar` and a
  non-vacuous input-reading membership witness lifting from `NTIME encBits id`.
-/

namespace CslibFrontierTests.LinearNondeterministicTime

open Cslib.Complexity Filter Turing.MultiTapeTM

example : Nat.logStar 0 = 0 := rfl
example : Nat.logStar 1 = 0 := rfl
example : Nat.logStar 2 = 1 := rfl
example : Nat.logStar 4 = 2 := rfl
example : Nat.logStar 16 = 3 := rfl
example : Nat.twoTower 4 = 65536 := rfl
example : Nat.logStar 65536 = 4 := Nat.logStar_twoTower 4

/-- Concrete instantiation of `NTIME_id_ssubset_NTIME_of_unbounded` with binary bit-length
`g := Nat.size`. -/
example : NTIME encBits id ⊂ NTIME encBits (fun n => n * Nat.size n) :=
  NTIME_id_ssubset_NTIME_of_unbounded ComputableInPolyTime.binary_size
    (fun _ _ h => Nat.size_le_size h)
    (by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨2 ^ b, fun n hn => by
        by_contra h
        have hlt : n < 2 ^ b := Nat.size_le.mp (Nat.le_of_not_ge h)
        omega⟩)

/-- Concrete separating language witness from the `log*`-gap linear hierarchy. -/
example :
    ∃ L : Set (List Bool),
      L ∈ NTIME encBits (fun n => n * (Nat.logStar n + 1)) ∧ L ∉ NTIME encBits id :=
  Set.exists_of_ssubset NTIME_id_ssubset_NTIME_mul_logStar

/-- Non-vacuous input-reading membership witness `{[true]} ∈ NTIME encBits id` (accepting `[true]`
and rejecting `[false]` and `[]`) lifting into
`NTIME encBits (fun n => n * (Nat.logStar n + 1))`. -/
example :
    let L : Set (List Bool) := {w | w = [true]}
    [true] ∈ L ∧ [false] ∉ L ∧ [] ∉ L ∧
      L ∈ NTIME encBits (fun n => n * (Nat.logStar n + 1)) := by
  intro L
  have hcomp : ComputableInO (fun w : List Bool => decide ([true] = w)) encBits encBool
      (fun w => w.length) (fun w => w.length) :=
    (ComputableInO.eqWords.comp
      ((ComputableInO.const (encIn := encBits) (encMid := encBits) [true]).prod
        (ComputableInO.of_eq (encIn := encBits) (encMid := encBits) fun _ => rfl))).mono 16
      (fun _ => by simp only [encBits_apply, List.length_singleton]; omega)
      (fun _ => by simp only [encBits_apply, List.length_singleton]; omega)
  have hset : {w : List Bool | decide ([true] = w) = true} = L := by
    ext w
    simp [L, eq_comm]
  have hL_dt : L ∈ DTIME encBits id := by
    rw [← hset]
    exact setOf_mem_DTIME_of_computableInO hcomp (fun _ => le_rfl)
  exact ⟨rfl, by decide, by decide,
    NTIME_id_ssubset_NTIME_mul_logStar.subset (DTIME_subset_NTIME hL_dt)⟩

end CslibFrontierTests.LinearNondeterministicTime
