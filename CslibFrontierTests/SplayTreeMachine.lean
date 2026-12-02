/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.DataStructure.SplayTree.WordRAM
import Mathlib.Tactic.FinCases

/-!
# Concrete tests and non-vacuity witnesses for pointer-machine and word-RAM splay trees

These kernel-checked tests (using no `native_decide`) exercise:

1. Concrete execution of the assembled pointer-machine program `splayAccessCode` on:
   * empty trees (`O(1)` halt without modifying the heap),
   * root accesses (`0` rotations),
   * left and right `zig` steps,
   * left-left and right-right `zig-zig` steps (specifically verifying Sleator–Tarjan's
     grandparent-first rotation order, distinct from move-to-root),
   * left-right and right-left `zig-zag` steps,
   * unsuccessful searches (splaying the last visited node along the search path),
   * multi-step access sequences on a 7-node spine preserving all extra payloads and client
     registers with zero allocation.
2. Concrete non-vacuity instantiations of the pointer-machine amortized theorems
   (`splayAccessSeq_amortized_balance`, `splayAccessSeq_amortized_working_set`,
   `splayAccessSeq_le_splayStrategy`) and the compiled standard word-RAM theorems
   (`WordRAM.splayAccess_correct`, `WordRAM.splayAccessSeq_amortized_balance`) on a linked tree
   with an extra payload field and explicit `8`-bit word-fit witnesses.
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

open Cslib.PointerMachine Cslib.DataStructure
open SearchTree.PointerMachine
open Cslib.PointerMachine.WordRAM (Repr Fits encodeState repr_encodeState dataReg regCount)
open Cslib.PointerMachine.WordRAM.Natural (model scalars)

/-- Record layout with one extra payload field (`extra = 1`) and one client data register
(`regs = 1`, giving data registers `0 = query`, `1 = scratch`, `2 = client`). -/
private abbrev L := layout 1 1

private abbrev splayCode : List (Instr model L) :=
  SplayTree.WordRAM.splayAccessCode (extra := 1) (regs := 1)

/-- Tail-recursive bounded step counter returning `(finalState, stepsBeforeHalt)`. -/
private def runCountAux (code : List (Instr model L)) :
    ℕ → State model L → ℕ → State model L × ℕ
  | 0, s, n => (s, n)
  | fuel + 1, s, n =>
    match step code s with
    | none => (s, n)
    | some t => runCountAux code fuel t (n + 1)

private def runCount (fuel : ℕ) (s : State model L) : State model L × ℕ :=
  runCountAux splayCode fuel s 0

/-- Run a sequence of query keys on a persistent heap, returning `(finalState, perAccessCounts)`
(counting each `halt`). -/
private def runSeqAux : List ℕ → State model L → List ℕ → State model L × List ℕ
  | [], s, acc => (s, acc.reverse)
  | x :: xs, s, acc =>
    let r := runCount 240 { s.setData 0 x with pc := 0 }
    runSeqAux xs r.1 ((r.2 + 1) :: acc)

private def lbl (addr key payload : ℕ) : Label model 1 :=
  ⟨addr, fun f => if f = 0 then key else payload⟩

private def mkState (top : Pointer) (query : ℕ) (heap : List (Record model L)) :
    State model L where
  pc := 0
  ptr i := if i = 1 then top else none
  data i := if i = 0 then query else if i = 2 then 99 else 0
  heap := heap

/-- Decidable view of a heap node's links, key, and payload. -/
private structure NodeView where
  left : Option ℕ
  right : Option ℕ
  parent : Option ℕ
  key : ℕ
  payload : ℕ
  deriving DecidableEq

private def nodeView (s : State model L) (a : ℕ) : Option NodeView :=
  (s.heap[a]?).map fun r => ⟨r.ptr 0, r.ptr 1, r.ptr 2, r.data 0, r.data 1⟩

/-! ### 1. Empty Tree and Root Access -/

private def emptyRun := runCount 30 (mkState none 42 [])

example :
    emptyRun.1.pc + 1 = splayCode.length ∧ emptyRun.1.ptr 1 = none ∧ emptyRun.1.ptr 0 = none ∧
      emptyRun.1.heap.length = 0 ∧ emptyRun.1.data 2 = 99 ∧ emptyRun.2 + 1 ≤ 21 := by
  decide +kernel

/-! ### 2. Root Access and Left / Right `zig` Steps -/

/-- Tree `20` (root, addr 0, payload 200) with left child `10` (addr 1, payload 100) and right
child `30` (addr 2, payload 300). -/
private def balanced3Heap : List (Record model L) :=
  [record (some 1) (some 2) none (lbl 0 20 200),
   record none none (some 0) (lbl 1 10 100),
   record none none (some 0) (lbl 2 30 300)]

private def rootRun := runCount 40 (mkState (some 0) 20 balanced3Heap)
private def zigLeftRun := runCount 80 (mkState (some 0) 10 balanced3Heap)
private def zigRightRun := runCount 80 (mkState (some 0) 30 balanced3Heap)

-- Root access (key 20): zero rotations, tree unchanged, payloads and client register preserved.
example :
    rootRun.1.pc + 1 = splayCode.length ∧ rootRun.1.ptr 1 = some 0 ∧ rootRun.1.data 2 = 99 ∧
      rootRun.2 + 1 ≤ 21 ∧
      nodeView rootRun.1 0 = some ⟨some 1, some 2, none, 20, 200⟩ ∧
      nodeView rootRun.1 1 = some ⟨none, none, some 0, 10, 100⟩ ∧
      nodeView rootRun.1 2 = some ⟨none, none, some 0, 30, 300⟩ := by
  decide +kernel

-- Left `zig` (key 10): promotes addr 1 to root, with right child addr 0 whose right child is 2.
example :
    zigLeftRun.1.pc + 1 = splayCode.length ∧ zigLeftRun.1.ptr 1 = some 1 ∧
      zigLeftRun.1.ptr 0 = some 1 ∧ zigLeftRun.1.heap.length = 3 ∧
      zigLeftRun.1.data 2 = 99 ∧ zigLeftRun.2 + 1 ≤ 57 ∧
      nodeView zigLeftRun.1 1 = some ⟨none, some 0, none, 10, 100⟩ ∧
      nodeView zigLeftRun.1 0 = some ⟨none, some 2, some 1, 20, 200⟩ ∧
      nodeView zigLeftRun.1 2 = some ⟨none, none, some 0, 30, 300⟩ := by
  decide +kernel

-- Right `zig` (key 30): promotes addr 2 to root, with left child addr 0 whose left child is 1.
example :
    zigRightRun.1.pc + 1 = splayCode.length ∧ zigRightRun.1.ptr 1 = some 2 ∧
      zigRightRun.1.ptr 0 = some 2 ∧ zigRightRun.1.heap.length = 3 ∧
      zigRightRun.1.data 2 = 99 ∧ zigRightRun.2 + 1 ≤ 57 ∧
      nodeView zigRightRun.1 2 = some ⟨some 0, none, none, 30, 300⟩ ∧
      nodeView zigRightRun.1 0 = some ⟨some 1, none, some 2, 20, 200⟩ ∧
      nodeView zigRightRun.1 1 = some ⟨none, none, some 0, 10, 100⟩ := by
  decide +kernel

/-! ### 3. `zig-zig` (LL and RR), `zig-zag` (LR and RL), and Absent Key -/

/-- Left spine `30 → 20 → 10` (addrs 0, 1, 2). -/
private def leftSpine3Heap : List (Record model L) :=
  [record (some 1) none none (lbl 0 30 300),
   record (some 2) none (some 0) (lbl 1 20 200),
   record none none (some 1) (lbl 2 10 100)]

private def zigZigLLRun := runCount 100 (mkState (some 0) 10 leftSpine3Heap)

-- LL `zig-zig` (key 10): grandparent-first rotation gives `10 → (right) 20 → (right) 30`.
example :
    zigZigLLRun.1.pc + 1 = splayCode.length ∧ zigZigLLRun.1.ptr 1 = some 2 ∧
      zigZigLLRun.1.heap.length = 3 ∧ zigZigLLRun.2 + 1 ≤ 93 ∧
      nodeView zigZigLLRun.1 2 = some ⟨none, some 1, none, 10, 100⟩ ∧
      nodeView zigZigLLRun.1 1 = some ⟨none, some 0, some 2, 20, 200⟩ ∧
      nodeView zigZigLLRun.1 0 = some ⟨none, none, some 1, 30, 300⟩ := by
  decide +kernel

/-- Right spine `10 → 20 → 30` (addrs 0, 1, 2). -/
private def rightSpine3Heap : List (Record model L) :=
  [record none (some 1) none (lbl 0 10 100),
   record none (some 2) (some 0) (lbl 1 20 200),
   record none none (some 1) (lbl 2 30 300)]

private def zigZigRRRun := runCount 100 (mkState (some 0) 30 rightSpine3Heap)

-- RR `zig-zig` (key 30): grandparent-first rotation gives `30 → (left) 20 → (left) 10`.
example :
    zigZigRRRun.1.pc + 1 = splayCode.length ∧ zigZigRRRun.1.ptr 1 = some 2 ∧
      zigZigRRRun.1.heap.length = 3 ∧ zigZigRRRun.2 + 1 ≤ 93 ∧
      nodeView zigZigRRRun.1 2 = some ⟨some 1, none, none, 30, 300⟩ ∧
      nodeView zigZigRRRun.1 1 = some ⟨some 0, none, some 2, 20, 200⟩ ∧
      nodeView zigZigRRRun.1 0 = some ⟨none, none, some 1, 10, 100⟩ := by
  decide +kernel

/-- LR zig-zag tree `30 → (left) 10 → (right) 20` (addrs 0, 1, 2). -/
private def lrZigZagHeap : List (Record model L) :=
  [record (some 1) none none (lbl 0 30 300),
   record none (some 2) (some 0) (lbl 1 10 100),
   record none none (some 1) (lbl 2 20 200)]

private def zigZagLRRun := runCount 100 (mkState (some 0) 20 lrZigZagHeap)

-- LR `zig-zag` (key 20): yields balanced `20` with left child `10` and right child `30`.
example :
    zigZagLRRun.1.pc + 1 = splayCode.length ∧ zigZagLRRun.1.ptr 1 = some 2 ∧
      zigZagLRRun.1.heap.length = 3 ∧ zigZagLRRun.2 + 1 ≤ 93 ∧
      nodeView zigZagLRRun.1 2 = some ⟨some 1, some 0, none, 20, 200⟩ ∧
      nodeView zigZagLRRun.1 1 = some ⟨none, none, some 2, 10, 100⟩ ∧
      nodeView zigZagLRRun.1 0 = some ⟨none, none, some 2, 30, 300⟩ := by
  decide +kernel

/-- RL zig-zag tree `10 → (right) 30 → (left) 20` (addrs 0, 1, 2). -/
private def rlZigZagHeap : List (Record model L) :=
  [record none (some 1) none (lbl 0 10 100),
   record (some 2) none (some 0) (lbl 1 30 300),
   record none none (some 1) (lbl 2 20 200)]

private def zigZagRLRun := runCount 100 (mkState (some 0) 20 rlZigZagHeap)
private def absentRun := runCount 100 (mkState (some 0) 25 rlZigZagHeap)

-- RL `zig-zag` (key 20): yields balanced `20` with left child `10` and right child `30`.
example :
    zigZagRLRun.1.pc + 1 = splayCode.length ∧ zigZagRLRun.1.ptr 1 = some 2 ∧
      zigZagRLRun.1.heap.length = 3 ∧ zigZagRLRun.2 + 1 ≤ 93 ∧
      nodeView zigZagRLRun.1 2 = some ⟨some 0, some 1, none, 20, 200⟩ ∧
      nodeView zigZagRLRun.1 0 = some ⟨none, none, some 2, 10, 100⟩ ∧
      nodeView zigZagRLRun.1 1 = some ⟨none, none, some 2, 30, 300⟩ := by
  decide +kernel

-- Unsuccessful search (absent key 25 in `10 → 30 → 20`): last visited node is 20, splayed to root.
example :
    absentRun.1.pc + 1 = splayCode.length ∧ absentRun.1.ptr 1 = some 2 ∧
      absentRun.1.heap.length = 3 ∧ absentRun.1.data 2 = 99 ∧ absentRun.2 + 1 ≤ 93 := by
  decide +kernel

/-! ### 4. Multi-Step Access Sequence on a 7-Node Spine -/

/-- Degenerate 7-node right spine `1 → 2 → 3 → 4 → 5 → 6 → 7` (addrs 0..6, payloads 10..70). -/
private def rightSpine7Heap : List (Record model L) :=
  [record none (some 1) none (lbl 0 1 10),
   record none (some 2) (some 0) (lbl 1 2 20),
   record none (some 3) (some 1) (lbl 2 3 30),
   record none (some 4) (some 2) (lbl 3 4 40),
   record none (some 5) (some 3) (lbl 4 5 50),
   record none (some 6) (some 4) (lbl 5 6 60),
   record none none (some 5) (lbl 6 7 70)]

private def spineSeqRun :=
  runSeqAux [7, 5, 1, 7, 7] (mkState (some 0) 0 rightSpine7Heap) []

-- Access sequence `[7, 5, 1, 7, 7]` on `rightSpine7Heap`: zero allocation, client register and all
-- 7 payloads preserved, last root is `7` (addr 6), and repeating `7` drops to `≤ 21` steps.
example :
    spineSeqRun.1.ptr 1 = some 6 ∧ spineSeqRun.1.heap.length = 7 ∧ spineSeqRun.1.data 2 = 99 ∧
      (List.range 7).all
        (fun i => (spineSeqRun.1.heap[i]?).map (fun r => r.data 1) = some (10 * (i + 1))) ∧
      spineSeqRun.2.getLastD 100 ≤ 21 ∧
      spineSeqRun.2.sum ≤ 57 * SplayTree.splaySeqCost [7, 5, 1, 7, 7]
        (.node 1 .nil (.node 2 .nil (.node 3 .nil
          (.node 4 .nil (.node 5 .nil (.node 6 .nil (.node 7 .nil .nil))))))) := by
  decide +kernel

/-! ### 5. Non-Vacuity Witnesses for Pointer-Machine and Compiled Word-RAM Theorems -/

/-- Ghost-labelled tree corresponding to `lrSmallHeap` (keys `30, 10, 20`, payloads `33, 11, 22`
fitting in 8-bit words). -/
private def lrSmallTree : BinaryTree (Label model 1) :=
  .node (lbl 0 30 33) (.node (lbl 1 10 11) .nil (.node (lbl 2 20 22) .nil .nil)) .nil

private def lrSmallHeap : List (Record model L) :=
  [record (some 1) none none (lbl 0 30 33),
   record none (some 2) (some 0) (lbl 1 10 11),
   record none none (some 1) (lbl 2 20 22)]

private def lrSmallState (q : ℕ) : State model L :=
  mkState (some 0) q lrSmallHeap

private theorem lrSmall_rep (q : ℕ) : Represents (lrSmallState q).heap none lrSmallTree := by
  simp [lrSmallState, mkState, lrSmallHeap, lrSmallTree, Represents, root, lbl]

private theorem lrSmall_distinct : AddressesDistinct lrSmallTree := by
  simp [lrSmallTree, AddressesDistinct.node_iff, addresses, SearchTree.elements, BinaryTree.map,
    lbl]

private theorem lrSmall_ordered : SearchTree.Ordered (keys lrSmallTree) := by
  simp [lrSmallTree, keys, BinaryTree.map, SearchTree.Ordered, SearchTree.elements, lbl]

private theorem lrSmall_valid (q : ℕ) : (lrSmallState q).Valid := by
  refine ⟨fun r a ha => ?_, fun n hn f a ha => ?_⟩
  · fin_cases r <;> simp [lrSmallState, mkState, lrSmallHeap] at ha ⊢
    omega
  · simp only [lrSmallState, mkState, lrSmallHeap, List.mem_cons, List.not_mem_nil, or_false] at hn
    simp only [lrSmallState, mkState, lrSmallHeap, List.length_cons, List.length_nil]
    rcases hn with rfl | rfl | rfl <;> fin_cases f <;> simp [record] at ha <;> omega

private theorem lrSmall_fits {q : ℕ} (hq : q < 256) :
    Fits (scalars L).encode 8 (lrSmallState q) := by
  refine ⟨?_, fun r => ?_, fun n hn f => ?_⟩
  · change Cslib.WordRAM.Fits 8 (Cslib.PointerMachine.WordRAM.nodeAddr L 3)
    decide
  · fin_cases r <;> simp [lrSmallState, mkState, Cslib.WordRAM.Fits, scalars, hq]
  · simp only [lrSmallState, mkState, lrSmallHeap, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> fin_cases f <;> decide

-- Non-vacuity witness: Pointer-Machine Balance Theorem.
example :
    ∃ t result totalTime,
      SplayTree.PointerMachine.AccessSeqExec (M := model) splayCode [20, 10, 30, 20]
        (lrSmallState 0) t totalTime ∧
      (totalTime : ℝ) ≤ 57 * ((3 * (4 : ℝ) + 3) * Real.logb 2 3 + 4) ∧
      SplayTree.PointerMachine.SplaySeqResult (M := model) [20, 10, 30, 20] (lrSmallState 0) t
        lrSmallTree result := by
  have hcard : (SearchTree.elements (keys lrSmallTree)).card = 3 := by
    simp [lrSmallTree, keys, BinaryTree.map, SearchTree.elements, lbl]
  obtain ⟨t, result, totalTime, hseq, hbal, hres⟩ :=
    SplayTree.PointerMachine.splayAccessSeq_amortized_balance (M := model) .lt (fun _ _ => rfl)
      [20, 10, 30, 20] (lrSmallState 0) lrSmallTree (lrSmall_rep 0) lrSmall_distinct rfl
      lrSmall_ordered (by simp [lrSmallTree])
  refine ⟨t, result, totalTime, hseq, ?_, hres⟩
  rw [hcard] at hbal
  norm_num at hbal ⊢
  exact hbal

-- Non-vacuity witness: Pointer-Machine Working Set Theorem and BSTModel domination.
example :
    ∃ t result totalTime,
      SplayTree.PointerMachine.AccessSeqExec (M := model) splayCode [20, 10, 30, 20]
        (lrSmallState 0) t totalTime ∧
      totalTime ≤ 57 *
        (SplayTree.splayStrategy.execute lrSmall_ordered (xs := [20, 10, 30, 20])
          (by intro x hx; simp [lrSmallTree, keys, BinaryTree.map, SearchTree.elements, lbl] at hx ⊢
              omega)).stepCost ∧
      SplayTree.PointerMachine.SplaySeqResult (M := model) [20, 10, 30, 20] (lrSmallState 0) t
        lrSmallTree result := by
  have hxs : ∀ x ∈ ([20, 10, 30, 20] : List ℕ), x ∈ SearchTree.elements (keys lrSmallTree) := by
    intro x hx
    simp [lrSmallTree, keys, BinaryTree.map, SearchTree.elements, lbl] at hx ⊢
    omega
  obtain ⟨t, result, totalTime, hseq, -, -, hstep, hres⟩ :=
    SplayTree.PointerMachine.splayAccessSeq_le_splayStrategy (M := model) .lt (fun _ _ => rfl)
      [20, 10, 30, 20] (lrSmallState 0) lrSmallTree (lrSmall_rep 0) lrSmall_distinct rfl
      lrSmall_ordered hxs
  exact ⟨t, result, totalTime, hseq, hstep, hres⟩

-- Non-vacuity witness: Compiled Standard Word-RAM single access (`w = 8`) from `encodeState`.
example :
    ∃ (t : State model L) (result : BinaryTree (Label model 1))
      (z : Cslib.WordRAM.Data (regCount L)) (k : ℕ),
      SplayTree.PointerMachine.SplayAccessResult (lrSmallState 20) t lrSmallTree result ∧
      k + 1 ≤ 651 ∧
      Cslib.WordRAM.Runs 8 (SplayTree.WordRAM.splayAccessProgram (extra := 1) (regs := 1))
        ⟨0, encodeState (scalars L).encode (lrSmallState 20)⟩
        ⟨(scalars L).blockSize splayCode * t.pc, z⟩ k ∧
      Cslib.WordRAM.step 8 (SplayTree.WordRAM.splayAccessProgram (extra := 1) (regs := 1))
        ⟨(scalars L).blockSize splayCode * t.pc, z⟩ = .halt 0 ∧
      Repr (scalars L).encode t z := by
  obtain ⟨t, result, z, k, res, hrot, -, hrun, hhalt, hzr, -, -⟩ :=
    SplayTree.WordRAM.splayAccess_correct (w := 8) (lrSmallState 20) lrSmallTree
      (encodeState (scalars L).encode (lrSmallState 20))
      (lrSmall_valid 20) (repr_encodeState (scalars L).encode (lrSmallState 20))
      (lrSmall_fits (by omega)) (lrSmall_rep 20) lrSmall_distinct rfl rfl
  have hrot2 : (SplayTree.splay 20 (keys lrSmallTree)).rotations = 2 := by
    decide +kernel
  refine ⟨t, result, z, k, res, ?_, hrun, hhalt, hzr⟩
  change k + 1 ≤ 252 * (SplayTree.splay 20 (keys lrSmallTree)).rotations + 147 at hrot
  omega

-- Non-vacuity witness: Compiled Standard Word-RAM persistent-memory Balance Theorem (`w = 8`).
example :
    ∃ (t : State model L) (result : BinaryTree (Label model 1))
      (z : Cslib.WordRAM.Data (regCount L)) (totalSteps : ℕ),
      SplayTree.WordRAM.WordRAMAccessSeq 8 (dataReg L 0)
        (SplayTree.WordRAM.splayAccessProgram (extra := 1) (regs := 1))
        [20, 10, 30, 25, 20] (encodeState (scalars L).encode (lrSmallState 0)) z totalSteps ∧
      (totalSteps : ℝ) ≤ 399 * ((3 * (5 : ℝ) + 3) * Real.logb 2 3 + 5) ∧
      SplayTree.PointerMachine.SplaySeqResult (M := model) [20, 10, 30, 25, 20] (lrSmallState 0) t
        lrSmallTree result ∧
      Repr (scalars L).encode t z := by
  have hcard : (SearchTree.elements (keys lrSmallTree)).card = 3 := by
    simp [lrSmallTree, keys, BinaryTree.map, SearchTree.elements, lbl]
  have hxsFit : ∀ x ∈ ([20, 10, 30, 25, 20] : List ℕ), Cslib.WordRAM.Fits 8 x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨t, result, z, totalSteps, hseq, hbal, hres, hzr⟩ :=
    SplayTree.WordRAM.splayAccessSeq_amortized_balance (w := 8) [20, 10, 30, 25, 20]
      (lrSmallState 0) lrSmallTree (encodeState (scalars L).encode (lrSmallState 0))
      (lrSmall_valid 0) (repr_encodeState (scalars L).encode (lrSmallState 0))
      (lrSmall_fits (by omega)) hxsFit (lrSmall_rep 0) lrSmall_distinct rfl
      lrSmall_ordered (by simp [lrSmallTree])
  refine ⟨t, result, z, totalSteps, hseq, ?_, hres, hzr⟩
  rw [hcard] at hbal
  norm_num at hbal ⊢
  exact hbal
