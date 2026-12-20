/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.PointerMachine.Local
public import CslibFrontier.Computability.WordRAM.Compile

/-!
# Data model and memory layouts for local-address merge sort

Defines the scalar basis `Scalar` and pointer-machine model `model`, together with the prepared
input states (`inputState`, `wordRAMInput`) and permutation readback functions (`permutation`,
`pointerPermutation`) shared across the local-address RAM, packed pointer machine, and interleaved
standard Word RAM backends.

## Main definitions

* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Scalar`, `model`: natural-number keys and counters
  with addition, subtraction, and less-than comparisons.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.resultReg`, `wordRAMResultReg`: output buffer
  registers for the local/pointer-machine and standard Word-RAM backends.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.inputState`, `wordRAMInput`: prepared initial states
  for both layouts.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.permutation`, `pointerPermutation`: readback of the
  sorted index permutation from local memory and the compiled pointer-machine heap.

## Main results

* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.pointerPermutation_encode`: pointer-machine readback
  agrees with local-memory readback on any encoded state.

## Implementation notes

For `n = keys.length`, the local-address RAM allocates `3 * n` cells: keys in `[0, n)`, the primary
merge buffer in `[n, 2 * n)`, and the scratch buffer in `[2 * n, 3 * n)`. The standard Word-RAM
lowering interleaves each buffer cell's value and key reference into two adjacent words, placing
keys in `[0, n)` and the two merge buffers in `[n, 3 * n)` and `[3 * n, 5 * n)`. `inputState`,
`permutation`, and `wordRAMInput` are `@[expose]` so the internal simulation and correctness
modules can unfold them without exposing private subroutines.
-/

public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef

open Cslib.WordRAM.Local

/-- Scalar operations used for the run lengths and counters. -/
inductive Scalar where
  /-- Natural-number addition (used for doubling run widths). -/
  | add
  /-- Truncated natural-number subtraction (used for countdowns and indices). -/
  | sub

/-- Natural-number keys and counters with addition, subtraction, and less-than. -/
@[expose, reducible] def model : Cslib.PointerMachine.Model where
  Value := ℕ
  undefined := 0
  Op := Scalar
  Test := Unit
  evalOp
    | .add, a, b => a + b
    | .sub, a, b => a - b
  evalTest _ a b := decide (a < b)

/-- Holds the current source buffer, including the final numeric permutation on exit. -/
abbrev resultReg : Fin 8 := 1

/-- The register naming the active interleaved output buffer after sorting. -/
abbrev wordRAMResultReg : Fin 20 := 1

/-- Packed keys followed by equally sized output and scratch slices. -/
@[expose] def inputState (keys : List ℕ) : Data model (3 * keys.length) 8 11 :=
  let n := keys.length
  { addr := fun r =>
      if _ : 0 < n then
        if r = 0 then some ⟨0, by omega⟩
        else if r = resultReg then some ⟨n, by omega⟩
        else if r = 2 then some ⟨2 * n, by omega⟩
        else none
      else none
    scalars := fun r =>
      if r = 2 then n else if r = 1 then 1 else if r = 10 then 2 else 0
    values := fun a => keys[a.val]?.getD 0
    refs := fun _ => none }

/-- Prepare the three slices for the ordinary word-RAM program. Each key occupies one
word, followed by two buffers of two-word entries. -/
@[expose] def wordRAMInput (keys : List ℕ) : Cslib.WordRAM.State 20 :=
  let n := keys.length
  ⟨0, ⟨fun i =>
    if i = wordRAMResultReg then n
    else if i = 2 then 3 * n
    else if i = 10 then n
    else if i = 9 then 1
    else if i = 18 then 2
    else 0,
    fun a => keys[a]?.getD 0⟩⟩

/-- Read the numeric permutation from the returned buffer. -/
@[expose] def permutation {n : ℕ} (x : Data model (3 * n) 8 11) : List ℕ :=
  (x.addr resultReg).elim [] fun base =>
    (List.range n).filterMap fun i =>
      if h : base.val + i < 3 * n then some (x.values ⟨base.val + i, h⟩) else none

/-- Read the numeric output buffer of the compiled packed pointer-machine sorter. -/
def pointerPermutation (n : ℕ) (x : PointerMachine.State model (layout 8 11)) : List ℕ :=
  (x.ptr resultReg).elim [] fun base =>
    (List.range n).filterMap fun i => (x.heap[base + i]?).map fun cell => cell.data 0

/-- Pointer-machine readback agrees with local-memory readback on the encoded state. -/
theorem pointerPermutation_encode {n : ℕ} (x : Data model (3 * n) 8 11) (pc : ℕ) :
    pointerPermutation n { encode x with pc := pc } = permutation x := by
  have hptr : ({ encode x with pc := pc }).ptr resultReg =
      (x.addr resultReg).map Fin.val := encode_ptr x resultReg
  have hheap : ({ encode x with pc := pc }).heap = (encode x).heap := rfl
  unfold pointerPermutation permutation
  rw [hptr, hheap]
  cases hp : x.addr resultReg with
  | none => rfl
  | some base =>
    simp only [Option.map_some, Option.elim_some, List.filterMap_eq_flatMap_toList]
    apply List.flatMap_congr
    intro i _
    apply congrArg Option.toList
    by_cases hi : base.val + i < 3 * n
    · have hh : base.val + i < (encode x).heap.length := by simpa using hi
      rw [dite_eq_left hi, List.getElem?_eq_getElem hh, Option.map_some]
      exact congrArg some (encode_heap_getElem_data x ⟨base.val + i, hi⟩ hh)
    · have hh : ¬base.val + i < (encode x).heap.length := by simpa using hi
      rw [dite_eq_right hi, List.getElem?_eq_none (Nat.le_of_not_gt hh), Option.map_none]

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef
