/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.Program
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.Ops
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.Client

/-!
# Fibonacci Heap with Handles and Satellite Values

This umbrella module re-exports the Word-RAM implementation of the relational priority-queue
specification `Cslib.DataStructure.PriorityQueue.minPQSpec` (returning an opaque handle
`h : Fin n_max` on `insert` and `(u, v, h)` on `extractMin`) layered on top of
`Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap`:

* `CslibFrontier/DataStructure/PriorityQueue/WordRAM/FibonacciHeap/MinPQ/Program.lean`:
  `48`-register layout, injective embedding `f42` of the inner `42`-register Fibonacci heap,
  `(11 * n_max + 1)`-word footprint, structured `Basis.exact` subprograms (`subroutineCode`),
  calling convention (`encode`, `argMatch`, `decode`), and the structured representation invariants
  `AllocRep` and `Rep`.
* `CslibFrontier/DataStructure/PriorityQueue/WordRAM/FibonacciHeap/MinPQ/Ops.lean`:
  initialization (`allocSpan_exec`, `initSetup_exec`, `incCur_eval`), per-operation execution and
  amortized potential specifications (`isEmptyCode_exec`, `getCode_exec`, `insertCode_exec`,
  `decreaseKeyCode_exec`, `extractMinCode_exec`), and unified dispatcher proofs
  (`dispatchCode_exec_raw`, `dispatchCode_exec`).
* `CslibFrontier/DataStructure/PriorityQueue/WordRAM/FibonacciHeap/MinPQ/Client.lean`:
  `StateTransitionImpl` certificate (`impl`), `9`-instruction `Basis.standard` native result
  recoding (`nativeResultCode`, `resultRecoding`), standalone `Basis.standard` certificates
  (`dynamicProgram`, `certificate`, `amortized`, `run_client_amortized`), and standalone
  `Basis.exact` flat-program adaptive-client theorems (`RunsClient`, `run_client_exact_fresh`,
  `run_client_exact_reusable`).

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.rMinPQ`, `space`, `subroutineCode`:
  `48`-register, `(11 * n_max + 1)`-word `SubroutineCode .exact rMinPQ 1`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.Rep`, `charge`: relational
  representation invariant and per-operation amortized instruction charges (`O(log n + 1)` on
  `extractMin` in the current number of stored elements `n = MinPQ.size s`).
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.impl`:
  `StateTransitionImpl` certificate over `Basis.exact`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.RunsClient`:
  sequential `Basis.exact` flat-program execution predicate for adaptive `Client`s.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.amortized`,
  `run_client_amortized`: standalone `Amortized` certificate and adaptive-client bound
  over `Basis.standard`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.run_client_exact_fresh`,
  `run_client_exact_reusable`: standalone `Basis.exact` flat-program adaptive-client execution
  theorems.

## Implementation notes

The development is split into `Program`, `Ops`, and `Client` so callers that only need the static
subroutine definitions and invariants do not pull in the full symbolic-execution proofs, while
importing `CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ` continues to
re-export the entire `FibonacciHeap.MinPQ` API unchanged.

## References

* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
  algorithms*][FredmanTarjan1987]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 19][CLRS2009]
-/
