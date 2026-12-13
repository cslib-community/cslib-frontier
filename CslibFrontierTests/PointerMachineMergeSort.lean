/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.PointerMachine.MergeSort
meta import CslibFrontier.Algorithms.PointerMachine.MergeSort
import Mathlib.Data.List.Sort

set_option linter.privateModule false

/-! # Executable checks for in-place pointer-machine merge sort -/

set_option linter.hashCommand false

namespace CslibFrontierTests.PointerMachineMergeSort

open Cslib.PointerMachine Cslib.Algorithms.PointerMachine.MergeSort

private meta abbrev model : Model where
  Value := ℕ
  undefined := 0
  Op := Empty
  Test := Unit
  evalOp op := op.elim
  evalTest _ a b := decide (a < b)

private meta def program := (code (M := model) ()).program

-- The physical order of the records is independent of the input list order.
private meta def input (keys order : List ℕ) : State model layout :=
  ⟨0, fun r => if r = head then order.head? else none, fun _ => 0,
    (List.range keys.length).map fun i =>
      ⟨fun _ => (order.dropWhile (· != i)).tail.head?, fun _ => keys[i]?.getD 0⟩⟩

private meta def execute : ℕ → State model layout → Option (State model layout × ℕ)
  | 0, _ => none
  | fuel + 1, x =>
    match step program x with
    | some y => (execute fuel y).map fun (z, steps) => (z, steps + 1)
    | none => if x.pc == (code (M := model) ()).size then some (x, 0) else none

-- Read exactly the expected number of nodes and require a null terminator.
private meta def readList (heap : List (Record model layout)) :
    ℕ → Pointer → Option (List ℕ)
  | 0, none => some []
  | n + 1, some i => do
    let node ← heap[i]?
    let rest ← readList heap n (node.ptr 0)
    pure (i :: rest)
  | _, _ => none

private meta def checksSort (keys order : List ℕ) : Bool :=
  match execute (100 * (order.length + 1) ^ 2) (input keys order) with
  | none => false
  | some (y, _) =>
    y.heap.map (fun node => node.data 0) == keys &&
      readList y.heap order.length (y.ptr head) ==
        some (order.mergeSort fun i j => keys[i]?.getD 0 ≤ keys[j]?.getD 0)

#guard checksSort [] []
#guard checksSort [7] [0]
#guard checksSort [4, 1, 4, 0, 3, 2, 0] [5, 3, 6, 0, 1, 2, 4]
#guard checksSort [2, 2, 0, 1] [1, 0, 3]

private meta def ternaryLists : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (ternaryLists n).flatMap fun xs => [0, 1, 2].map (· :: xs)

#guard (List.range 7).all fun n =>
  (ternaryLists n).all fun keys => checksSort keys (List.range n)

-- A final suffix is attached whole, including when the entire input is one run.
private meta def countSteps (keys : List ℕ) : Option ℕ :=
  (execute (100 * (keys.length + 1) ^ 2) (input keys (List.range keys.length))).map Prod.snd

#guard countSteps (List.range 32) == some 298
#guard countSteps (List.range 32).reverse == some 3177
#guard countSteps ((List.range 128).map fun i => (47 * i + 11) % 17) == some 19725

end CslibFrontierTests.PointerMachineMergeSort

/-! # A checked client of the native pointer-machine sorting theorem -/


namespace CslibFrontierTests.PointerMachineMergeSortProof

open Cslib.PointerMachine Cslib.Algorithms.PointerMachine.MergeSort

private abbrev model : Model where
  Value := ℕ
  undefined := 0
  Op := Empty
  Test := Unit
  evalOp op := op.elim
  evalTest _ a b := decide (a < b)

private def node (next : Pointer) (k : ℕ) : Record model layout :=
  ⟨fun _ => next, fun _ => k⟩

-- The input chain starts at record two and visits records zero and one.
private def input : State model layout :=
  ⟨0, fun r => if r = head then some 2 else none, fun _ => 0,
    [node (some 1) 3, node none 1, node (some 0) 1]⟩

example : ∃ y time output, Executes (code (M := model) ()).program input y time ∧
    time ≤ 234 ∧ y.ptr head = output.head? ∧ Segment y output none ∧
    output.map (key y) = [1, 1, 3] ∧
    output.filter (fun a => decide (key input a = 1)) = [2, 1] := by
  have chain : Segment input [2, 0, 1] none := by
    rw [segment_cons_iff]
    refine ⟨by decide, rfl, ?_⟩
    rw [segment_cons_iff]
    refine ⟨by decide, rfl, ?_⟩
    rw [segment_cons_iff]
    exact ⟨by decide, rfl, segment_nil _ _⟩
  obtain ⟨y, time, output, he, hb, out⟩ := executes_sort () (fun _ _ => rfl) input [2, 0, 1] chain
    (by decide) rfl rfl
  have hsort : ([2, 0, 1].map (key input)).mergeSort = [1, 1, 3] := by
    have hp : ([2, 0, 1].map (key input)).Perm [1, 1, 3] := by decide
    exact ((List.mergeSort_perm _ _).trans hp).eq_of_pairwise'
      (List.pairwise_mergeSort' _ _) (by decide)
  exact ⟨y, time, output, he, hb.trans (by decide), out.head_eq, out.chain,
    out.payloads_eq.trans hsort, (out.stable 1).trans (by decide)⟩

end CslibFrontierTests.PointerMachineMergeSortProof
