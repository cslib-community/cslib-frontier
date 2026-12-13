/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Defs
public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Spec

/-!
# Buffered merge sort with local addresses

The input is a packed key array. Each cell in the two merge buffers holds a numeric index and a
reference to its key. The merge compares keys through those references and copies both fields of
the selected entry. Cursors move one cell at a time.

After each pass the program swaps the source and destination registers. The caller reads the
numeric permutation from the buffer named by `resultReg` after the last pass.

## Main definitions

* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.code`: the structured local-address sorter.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.inputState`, `resultReg`, `permutation`: the
  prepared input and the numeric output.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.wordRAMProgram`, `wordRAMInput`: the ordinary
  word-RAM program and its prepared input.

## Main results

* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.code_exec`: the structured sorter's instruction
  bound.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.pointer_sorts` and `pointer_sorts_small`: stable
  permutation output and instruction counts on the packed pointer machine.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.packed_backends_agree`: the two backends return the
  same numeric permutation.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.wordRAM_sorts` and `wordRAM_sorts_small`: stable
  permutation output and instruction counts for the interleaved standard word-RAM program.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.wordRAM_address_arithmetic`, `wordRAM_offsets`:
  fixed-offset arithmetic in that program.

## Implementation notes

This umbrella module re-exports the public definitions (`Local.Defs`) and the programs and
correctness theorems (`Local.Spec`). The internal simulation (`Local.Simulation`), single-pair
merge (`Local.Merge`), and pass/initialization/outer-loop (`Local.Pass`) modules live under
`Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal` as a layered internal stack imported
privately by `Local.Spec` so they stay outside the exported API.
-/
