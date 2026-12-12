/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.Perm.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Native polynomial time for successor tables

The walk reads binary indices from a framed list and uses a unary step count. Each lookup
returns an encoded table entry or zero, which bounds the state even on malformed inputs.
The orbit scan uses the same walk at each step in its unary search interval.

## Main results

* `Cslib.PermutationTable.computableInPolyTime_walk`: native iteration of successor-table lookup.
* `Cslib.PermutationTable.computableInPolyTime_orbitBool`: native bounded orbit membership.
-/

public section

namespace Cslib.PermutationTable

open Turing.MultiTapeTM

/-- The table and unary iteration count are paired and framed before the binary start index. -/
abbrev encWalk := encProd (encProd (encList encNat) encUnary) encNat

/-- Iterating a binary-indexed successor table has a native polynomial-time implementation
for a unary number of steps, including invalid and oversized table indices. -/
theorem computableInPolyTime_walk :
    ComputableInPolyTime (fun x : (List ℕ × ℕ) × ℕ => walk x.1.1 x.1.2 x.2)
      encWalk encNat := by
  have hpar : ComputableInPolyTime
      (fun x : (List ℕ × ℕ) × ℕ => x.1.1) encWalk (encList encNat) := by
    polytime [encWalk]
  unfold walk
  refine ComputableInPolyTime.iterateWith_of_bounded_growth
    (count := fun x => x.1.2) (init := fun x => x.2)
    (step := fun table i => table.getD i 0) (encState := encNat) hpar
    (by polytime [encWalk]) (by polytime [encWalk])
    (ComputableInPolyTime.listGetD_binary 0 (by polytime) (by polytime))
    hpar.polyBounded_length fun x state => ?_
  by_cases hi : state < x.1.1.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      x.1.1 _ (List.getElem_mem hi)).trans (Nat.le_add_left _ _)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [encNat_apply]

/-- Iterating a computed binary-indexed successor table for a computed unary step count from a
computed binary start index is native polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_walk_comp {α : Type} {enc : α ↪ List Bool}
    {table : α → List ℕ} {steps start : α → ℕ}
    (ht : ComputableInPolyTime table enc (encList encNat))
    (hs : ComputableInPolyTime steps enc encUnary)
    (hi : ComputableInPolyTime start enc encNat) :
    ComputableInPolyTime (fun x => walk (table x) (steps x) (start x)) enc encNat :=
  computableInPolyTime_walk.comp (g := fun x => ((table x, steps x), start x))
    (by polytime [encWalk])

/-- Orbit input: unary step count, binary successor list, then two binary indices.
Each left part is framed by its enclosing pair. -/
abbrev encOrbit :=
  encProd (encProd encUnary (encList encNat)) (encProd encNat encNat)

/-- Bounded orbit membership is native polynomial-time on all tables. -/
theorem computableInPolyTime_orbitBool :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × (ℕ × ℕ) =>
      orbitBool x.1.1 x.1.2 x.2.1 x.2.2)
      encOrbit encBool := by
  unfold orbitBool encOrbit
  fun_prop

/-- Bounded orbit scanning composes native table, binary endpoint and unary clock computations.
The supplied clock bounds the search on every raw table and index. -/
theorem orbitBool_polyTime {α : Type} {enc : α ↪ List Bool}
    {n i j : α → ℕ} {table : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime table enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun x => orbitBool (n x) (table x) (i x) (j x)) enc encBool :=
  computableInPolyTime_orbitBool.comp (g := fun x => ((n x, table x), (i x, j x)))
    (by polytime [encOrbit])

end Cslib.PermutationTable
