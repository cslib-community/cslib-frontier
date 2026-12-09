/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # Tests for polynomial-time list prefix scans (`findIdx`, `takeWhile`, `dropWhile`) -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Concrete boundary values for `List.findIdx`, `List.takeWhile`, and `List.dropWhile` on empty,
all-matching, all-failing, and split lists. -/
example :
    ([] : List ℕ).findIdx (fun n => decide (3 ≤ n)) = 0 ∧
      [0, 1, 2].findIdx (fun n => decide (3 ≤ n)) = 3 ∧
      [3, 1, 4].findIdx (fun n => decide (3 ≤ n)) = 0 ∧
      [0, 2, 5, 1, 6].findIdx (fun n => decide (3 ≤ n)) = 2 ∧
      ([] : List ℕ).takeWhile (fun n => decide (n < 3)) = [] ∧
      [0, 2, 5, 1, 6].takeWhile (fun n => decide (n < 3)) = [0, 2] ∧
      [3, 1, 0].takeWhile (fun n => decide (n < 3)) = [] ∧
      [0, 1, 2].takeWhile (fun n => decide (n < 3)) = [0, 1, 2] ∧
      ([] : List ℕ).dropWhile (fun n => decide (n < 3)) = [] ∧
      [0, 2, 5, 1, 6].dropWhile (fun n => decide (n < 3)) = [5, 1, 6] ∧
      [3, 1, 0].dropWhile (fun n => decide (n < 3)) = [3, 1, 0] ∧
      [0, 1, 2].dropWhile (fun n => decide (n < 3)) = [] := by
  decide

/-- `fun_prop` synthesizes `listFindIdxWithInput` on a concrete input-dependent binary-natural
predicate. -/
example :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.findIdx (fun n => decide (p.2 ≤ n)))
      (encProd (encList encNat) encNat) encUnary := by
  fun_prop

/-- `fun_prop` synthesizes `listTakeWhileWithInput` on a concrete input-dependent binary-natural
predicate. -/
example :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.takeWhile (fun n => decide (n < p.2)))
      (encProd (encList encNat) encNat) (encList encNat) := by
  fun_prop

/-- `fun_prop` synthesizes `listDropWhileWithInput` on a concrete input-dependent binary-natural
predicate. -/
example :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.dropWhile (fun n => decide (n < p.2)))
      (encProd (encList encNat) encNat) (encList encNat) := by
  fun_prop

/-- Explicit application of `listFindIdxWithInput` with named `{xs}` and `{pred}` arguments. -/
example :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.findIdx (fun n => decide (p.2 ≤ n)))
      (encProd (encList encNat) encNat) encUnary :=
  listFindIdxWithInput (xs := fun p : List ℕ × ℕ => p.1)
    (pred := fun p n => decide (p.2 ≤ n)) (fst _ _) (by fun_prop)

/-- Explicit application of `listTakeWhileWithInput` with named `{xs}` and `{pred}` arguments. -/
example :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.takeWhile (fun n => decide (n < p.2)))
      (encProd (encList encNat) encNat) (encList encNat) :=
  listTakeWhileWithInput (xs := fun p : List ℕ × ℕ => p.1)
    (pred := fun p n => decide (n < p.2)) (fst _ _) (by fun_prop)

/-- Explicit application of `listDropWhileWithInput` with named `{xs}` and `{pred}` arguments. -/
example :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.dropWhile (fun n => decide (n < p.2)))
      (encProd (encList encNat) encNat) (encList encNat) :=
  listDropWhileWithInput (xs := fun p : List ℕ × ℕ => p.1)
    (pred := fun p n => decide (n < p.2)) (fst _ _) (by fun_prop)
