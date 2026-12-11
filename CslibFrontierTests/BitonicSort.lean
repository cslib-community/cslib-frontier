/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- module: exempt (compiled #eval circuit checks)
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Flat
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Trace
import CslibFrontier.Computability.Circuit.Boolean.Sorting
import CslibFrontier.Computability.Circuit.Evaluation
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.List.Sort

/-!
# Bitonic sort, flat schedule, circuit, and trace tests

Consolidated functional, flat-schedule, traced, and compiled `#eval` circuit tests for bitonic
sorting.
-/
namespace CslibFrontierTests.Merged.BitonicFlat

namespace CslibFrontierTests.BitonicFlat

open Cslib.BitonicSort

private abbrev Rec := ℕ × ℕ

private def tiedInput : Fin (2 ^ 2) → Rec
  | ⟨0, _⟩ => (2, 10)
  | ⟨1, _⟩ => (2, 20)
  | ⟨2, _⟩ => (1, 30)
  | ⟨3, _⟩ => (1, 40)

/-- Inactive padded coordinates (`sub > s`) act as the identity on tied-key inputs. -/
example : flatBitonicLayer Prod.fst 2 0 1 true tiedInput = tiedInput := rfl

example : flatBitonicLayer Prod.fst 2 1 2 true tiedInput = tiedInput := rfl

/-- In stage `0`, sublayer `0`: pair `(0, 1)` is ascending and keeps tied keys `(2, 10), (2, 20)`
in order, while pair `(2, 3)` is descending and exchanges tied keys `(1, 30), (1, 40)`. -/
example :
    flatBitonicLayer Prod.fst 2 0 0 true tiedInput =
      fun
        | ⟨0, _⟩ => (2, 10)
        | ⟨1, _⟩ => (2, 20)
        | ⟨2, _⟩ => (1, 40)
        | ⟨3, _⟩ => (1, 30) := by
  funext i
  fin_cases i <;> rfl

/-- The full `2 × 3` padded bitonic sort (`d = 2 ≤ L = 3`) sorts keys in ascending order while
preserving distinct payloads on tied keys. -/
example :
    flatBitonicSort Prod.fst 2 3 true tiedInput =
      fun
        | ⟨0, _⟩ => (1, 40)
        | ⟨1, _⟩ => (1, 30)
        | ⟨2, _⟩ => (2, 10)
        | ⟨3, _⟩ => (2, 20) := by
  funext i
  fin_cases i <;> rfl

example : Monotone (Prod.fst ∘ flatBitonicSort Prod.fst 2 3 true tiedInput) :=
  monotone_flatBitonicSort Prod.fst 2 3 (by omega) tiedInput

end CslibFrontierTests.BitonicFlat

end CslibFrontierTests.Merged.BitonicFlat

namespace CslibFrontierTests.Merged.BitonicSort

namespace CslibFrontierTests.BitonicSort

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

example : List.ofFn (BitonicSort.sort id 2 true (![3, 1, 2, 0] : Fin 4 → ℕ)) =
    [0, 1, 2, 3] := by
  decide +kernel

example : List.ofFn (BitonicSort.sort id 2 false (![3, 1, 2, 0] : Fin 4 → ℕ)) =
    [3, 2, 1, 0] := by
  decide +kernel

-- The full algorithm is deliberately not claimed stable: descending intermediate ties swap.
example : List.ofFn (BitonicSort.sort (fun _ : ℕ => 0) 2 true ![10, 11, 12, 13]) =
    [10, 11, 13, 12] := by
  decide +kernel

example {α κ : Type*} [LinearOrder κ] (key : α → κ) (x : Fin 1 → α) (ascending : Bool) :
    BitonicSort.sort key 0 ascending x = x := rfl

example {k r : ℕ} (key : Fin k → Fin r) (ascending : Bool) (x : BitString (1 * r)) :
    (bitonicSortCircuit key 0 ascending).eval interpretation x = x := by
  change BitString (BitonicSort.arity 0 * r) at x
  simpa only [BitonicSort.sort, BitString.blocksEquiv_symm_block] using
    congrArg bitonicSortTraceCircuit.flatten (eval_bitonicSortCircuit key 0 ascending x)

example : (bitonicSortCircuit (fun _ : Fin 1 => (0 : Fin 2)) 2 true).size = 120 := by
  have h := four_mul_size_bitonicSortCircuit (fun _ : Fin 1 => (0 : Fin 2)) 2 true
  norm_num at h
  lia

example : (bitonicSortCircuit (![1, 0, 1] : Fin 3 → Fin 2) 2 false).size = 192 := by
  have h := four_mul_size_bitonicSortCircuit (![1, 0, 1] : Fin 3 → Fin 2) 2 false
  norm_num at h
  lia

example (depth : ℕ) (ascending : Bool) :
    (bitonicSortCircuit (Fin.elim0 : Fin 0 → Fin 0) depth ascending).size = 0 := by
  have h := four_mul_size_bitonicSortCircuit (Fin.elim0 : Fin 0 → Fin 0) depth ascending
  simpa using h

/-- info: #[] -/
#guard_msgs in
#eval ((bitonicSortCircuit (Fin.elim0 : Fin 0 → Fin 0) 3 true).evalVector
  interpretation Fin.elim0).toArray

-- Empty records bypass the traced recursion, even at depths with enormous comparison counts.
/-- info: (0, 0, 0) -/
#guard_msgs in
#eval
  ((bitonicLayerCircuit (Fin.elim0 : Fin 0 → Fin 0) 1000000 false).size,
    (bitonicMergeCircuit (Fin.elim0 : Fin 0 → Fin 0) 30 false).size,
    (bitonicSortCircuit (Fin.elim0 : Fin 0 → Fin 0) 30 false).size)

-- Four whole records are retained even when the key is empty.
/-- info: #[false, false, false, true, true, true, true, false] -/
#guard_msgs in
#eval ((bitonicSortCircuit (Fin.elim0 : Fin 0 → Fin 2) 2 true).evalVector interpretation
  ![false, false, false, true, true, false, true, true]).toArray

-- Eight distinct three-bit records exercise another recursion level. Lexicographic order
-- treats coordinate zero as most significant, whereas equivFin uses little-endian bits.
/-- info: [0, 4, 2, 6, 1, 5, 3, 7] -/
#guard_msgs in
#eval
  let records : Fin 8 → Fin 8 := ![7, 2, 6, 1, 5, 0, 4, 3]
  let input : BitString (8 * 3) := fun i =>
    let jb := finProdFinEquiv.symm i
    (BitString.equivFin 3).symm (records jb.1) jb.2
  let output := ((bitonicSortCircuit (id : Fin 3 → Fin 3) 3 true).evalVector
    interpretation input).get
  List.ofFn fun j : Fin 8 => (BitString.equivFin 3 (BitString.block output j)).val

-- All 256 four-record inputs, four two-coordinate selectors (including repetitions), and both
-- directions: 2048 checks of sorted keys and preservation of the complete record multiset.
/-- info: true -/
#guard_msgs in
#eval
  (List.finRange 2).all fun a => (List.finRange 2).all fun b =>
    [false, true].all fun ascending =>
      let key : Fin 2 → Fin 2 := ![a, b]
      let c := bitonicSortCircuit key 2 ascending
      (List.finRange 256).all fun raw =>
        let input := (BitString.equivFin 8).symm raw
        let output := (c.evalVector interpretation input).get
        let records := fun x : BitString 8 => List.ofFn (BitString.block (m := 4) (k := 2) x)
        let values := fun x => (records x).map fun row => (BitString.equivFin 2 row).val
        let keys := fun x => (records x).map fun row =>
          (List.ofFn (row ∘ key)).foldl (fun n bit => 2 * n + if bit then 1 else 0) 0
        let sortedKeys := (keys input).mergeSort
        keys output == (if ascending then sortedKeys else sortedKeys.reverse) &&
          (values output).mergeSort == (values input).mergeSort

-- Executed `sort` compiles to `sortImpl`: depth zero, depth one in both directions (the
-- descending layer swaps a tie), the descending tie swap checked by the kernel above, and
-- depth 6 with repeated keys in both directions (one entry of the closure recursion took about
-- 3 ^ 21 input reads at this depth). Then the stored merge of a bitonic tuple at depth 6, and a
-- caller that keeps the sorted vector at depth 8.
/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval
  let repeated : Fin (BitonicSort.arity 6) → ℕ := fun i => (7 * i.val) % 10
  let bitonic : Fin (BitonicSort.arity 6) → ℕ := fun i => if i.val < 32 then i.val else 64 - i.val
  let distinct : Fin (BitonicSort.arity 8) → ℕ := fun i => (37 * i.val + 11) % 256
  let sorted := (List.ofFn repeated).mergeSort
  [List.ofFn (BitonicSort.sort id 0 false (![5] : Fin 1 → ℕ)) == [5],
    List.ofFn (BitonicSort.sort Prod.fst 1 true ![(2, 0), (1, 1)]) == [(1, 1), (2, 0)] &&
      List.ofFn (BitonicSort.sort Prod.fst 1 true ![(1, 0), (1, 1)]) == [(1, 0), (1, 1)] &&
      List.ofFn (BitonicSort.sort Prod.fst 1 false ![(1, 0), (1, 1)]) == [(1, 1), (1, 0)],
    List.ofFn (BitonicSort.sort (fun _ : ℕ => 0) 2 true ![10, 11, 12, 13]) == [10, 11, 13, 12],
    List.ofFn (BitonicSort.sort id 6 true repeated) == sorted &&
      List.ofFn (BitonicSort.sort id 6 false repeated) == sorted.reverse,
    (BitonicSort.mergeVector id 6 true (.ofFn bitonic)).toList == (List.ofFn bitonic).mergeSort,
    (BitonicSort.sortVector id 8 true (.ofFn distinct)).toList == (List.ofFn distinct).mergeSort]

end CslibFrontierTests.BitonicSort

end CslibFrontierTests.Merged.BitonicSort

namespace CslibFrontierTests.Merged.BitonicTrace

namespace CslibFrontierTests.BitonicTrace

open Cslib BitonicSort

example : sortTraceSize 0 = 0 := rfl
example : mergeTraceSize 3 = 12 := by decide +kernel
example : sortTraceSize 3 = 24 := by decide +kernel

example {α : Type*} (x : Fin 1 → α) : unrouteSort 0 Fin.elim0 x = x := rfl

example : routeLayer Fin.elim0 (Fin.elim0 : Fin 0 → ℕ) = Fin.elim0 := by
  funext i
  exact i.elim0

-- This trace is supplied directly, with no comparison-origin assumption.
example : List.ofFn (routeSort 2 ![true, false, true, true, false, true]
    (![0, 1, 2, 3] : Fin 4 → ℕ)) = [2, 3, 0, 1] := by decide +kernel

-- The descending child swaps ties; the other five comparisons retain them.
example : List.ofFn (sortTrace (fun _ : ℕ => 0) 2 true ![10, 11, 12, 13]) =
    [false, true, false, false, false, false] := by decide +kernel

-- Changed payloads follow the saved positions, even though all keys were identical.
example : List.ofFn (unrouteSort 2
    (sortTrace (fun _ : ℕ => 0) 2 true ![10, 11, 12, 13]) ![100, 110, 130, 120]) =
    [100, 110, 120, 130] := by decide +kernel

-- A client can replace sorted records with answers of an entirely different type.
example {κ α β : Type*} [LinearOrder κ] (depth : ℕ) (ascending : Bool)
    (records : Fin (arity depth) → κ × α) (answer : κ → β) :
    unrouteSort depth (sortTrace Prod.fst depth ascending records)
      (fun i => answer (sort Prod.fst depth ascending records i).1) =
        fun i => answer (records i).1 :=
  unrouteSort_comp_sort Prod.fst depth ascending (answer ∘ Prod.fst) records

private def checkArbitrary (depth : ℕ) : Bool :=
  let input := fun i : Fin (arity depth) => 10 + i.val
  let mergeChecks := (List.finRange (2 ^ mergeTraceSize depth)).all fun raw =>
    let flags := (BitString.equivFin (mergeTraceSize depth)).symm raw
    List.ofFn (unrouteMerge depth flags (routeMerge depth flags input)) == List.ofFn input &&
      List.ofFn (routeMerge depth flags (unrouteMerge depth flags input)) == List.ofFn input
  let sortChecks := (List.finRange (2 ^ sortTraceSize depth)).all fun raw =>
    let flags := (BitString.equivFin (sortTraceSize depth)).symm raw
    List.ofFn (unrouteSort depth flags (routeSort depth flags input)) == List.ofFn input &&
      List.ofFn (routeSort depth flags (unrouteSort depth flags input)) == List.ofFn input
  mergeChecks && sortChecks

private def checkTrace (depth : ℕ) : Bool :=
  (List.finRange (2 ^ (arity depth * 2))).all fun raw =>
    let bits := (BitString.equivFin (arity depth * 2)).symm raw
    let input := fun i : Fin (arity depth) =>
      let key := BitString.equivFin 2 (fun j => bits (finProdFinEquiv (i, j)))
      (key.val, i.val)
    [false, true].all fun ascending =>
      let flags := sortTrace Prod.fst depth ascending input
      let sorted := sort Prod.fst depth ascending input
      let payload := fun record : ℕ × ℕ => 7 * record.1 + record.2 + 10
      let expectedKeys := (List.ofFn (Prod.fst ∘ input)).mergeSort
      List.ofFn (routeSort depth flags input) == List.ofFn sorted &&
        List.ofFn (unrouteSort depth flags sorted) == List.ofFn input &&
        List.ofFn (unrouteSort depth flags (payload ∘ sorted)) ==
          List.ofFn (payload ∘ input) &&
        List.ofFn (Prod.fst ∘ sorted) ==
          (if ascending then expectedKeys else expectedKeys.reverse)

-- 86 arbitrary merge/sort traces and 552 key-array/direction combinations.
/-- info: true -/
#guard_msgs in
#eval [0, 1, 2].all fun depth => checkArbitrary depth && checkTrace depth

-- Another recursion level, with repeated keys and distinct payloads.
/-- info: [100, 200, 300, 400, 500, 600, 700, 800] -/
#guard_msgs in
#eval
  let input : Fin 8 → ℕ × ℕ := ![(3, 1), (0, 2), (3, 3), (1, 4),
    (2, 5), (0, 6), (1, 7), (2, 8)]
  let flags := sortTrace Prod.fst 3 false input
  let sorted := sort Prod.fst 3 false input
  List.ofFn (unrouteSort 3 flags (fun i => 100 * (sorted i).2))

end CslibFrontierTests.BitonicTrace

end CslibFrontierTests.Merged.BitonicTrace
