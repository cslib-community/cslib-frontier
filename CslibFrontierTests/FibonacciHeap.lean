/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Basic
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.DecreaseKey
import Mathlib.Tactic.FinCases
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.ExtractMin
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Memory
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.MinPQ

/-!
# Fibonacci heap tests

Consolidated tests for Fibonacci heap records, memory layout, decrease-key, extract-min, and
indexed min-PQ interface.
-/

set_option linter.privateModule false

/-! ## Records and the Fibonacci heap's record, on concrete data -/
namespace CslibFrontierTests.FibonacciHeapRecord

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue
  Cslib.DataStructure.PriorityQueue.FibonacciHeap

/-! ## A record of two cells in memory -/

/-- Cell `false` at address `5` and cell `true` at address `3`. -/
def layout : Record.Layout (fun _ : Bool => True) where
  addr b := if b then 3 else 5
  addr_injOn i j _ _ h := by cases i <;> cases j <;> simp_all

/-- Read cell `false` and write its successor to cell `true`. -/
def bump : Record.Prog Bool Unit := do
  let x ← Record.read false
  Record.write true (x + 1)

/-- Memory holding `6` at address `5`, with six words allocated. -/
def mem : Memory.State := ⟨fun a => if a = 5 then 6 else 0, 6⟩

/-- The record stored in `mem` holds `6` in cell `false`. -/
example : layout.abs mem false = 6 ∧ layout.abs mem true = 0 := by decide

/-- The specification of `bump`: two admissible operations, after which cell `true` holds `7`. -/
theorem bump_spec : Record.wp (fun _ : Bool => True) 4 bump
    (fun _ g t => g true = 7 ∧ g false = 6 ∧ t = 2) (layout.abs mem) := by
  simp only [bump, Record.wp_read_bind, Record.wp_write]
  decide

/-- Both cells are allocated in `mem`. -/
theorem mem_inv : (Record.refinement layout 4).inv mem := fun i _ => by cases i <;> decide

/-- Over memory, `bump` reads address `5` and writes address `3`. -/
example : ((Memory.spec 4).clientState mem (link (layout.methods 4) bump)).mem 3 = 7 := by decide

/-- The refinement theorem applies: the memory run is admissible and stores the record that the
record specification computes. -/
example : (Record.refinement layout 4).abs
      ((Memory.spec 4).clientState mem (link (Record.refinement layout 4).methods bump)) =
    (Record.spec (fun _ : Bool => True) 4).clientState (layout.abs mem) bump :=
  ((Record.refinement layout 4).simulates_client bump mem_inv
    ((Record.wp_iff _ _ _).mp bump_spec).1).2.2.1

/-! ## The heap's record -/

/-- The record specification for heaps on three handles at word size `4`. -/
abbrev heap : StateTransitionSpec := Record.spec (Cell.ok 3) 4

/-- The empty heap: every cell zero. -/
def empty : Cell → ℕ := fun _ => 0

/-- **The invariant is not vacuous**: the all-zero record is a valid empty heap. -/
theorem inv_empty : Inv 3 9 empty :=
  (inv_of_fibRawInv (WordRAM.FibonacciHeap.FibRawInv.empty (fun _ => rfl) (fun _ _ => rfl) rfl rfl
    rfl rfl)).1

/-- Insert handle `1` with key `4`, handle `0` with key `7`, and handle `2` with key `4`. -/
def inserts : Prog Unit := do
  insert 1 4
  insert 0 7
  insert 2 4

/-- All three handles are present with their keys. -/
example : abs 3 (heap.clientState empty inserts) = ![some 7, some 4, some 4] := by decide

/-- The minimum root is handle `1`: it ties with handle `2` on the key and has the smaller handle.
The three handles are roots, and none is marked. -/
example : (view 3 (heap.clientState empty inserts)).minRoot = 1 + 1 ∧
    (view 3 (heap.clientState empty inserts)).numRoots = 3 ∧
    (view 3 (heap.clientState empty inserts)).numMarked = 0 := by decide

/-- The run's exact cost: `14` record operations for the first insertion, into an empty root list,
and `18` for each of the others, which leave the minimum root in place. -/
example : (heap.clientHistory empty inserts).length = 50 := by decide

/-- **The specifications compose on this run**: three applications of `wp_insert` give the
invariant of the final record, its contents, and the amortized bound `3 * (19 + credit)`. -/
theorem inserts_spec : Record.wp (Cell.ok 3) 4 inserts (fun _ g t => Inv 3 9 g ∧
    abs 3 g = ![some 7, some 4, some 4] ∧
      t + potential 3 g ≤ 3 * (19 + credit) + potential 3 empty) empty := by
  have hn : Fits 4 3 := by decide
  have hK : Fits 4 9 := by decide
  simp only [inserts, Record.wp_bind]
  refine Record.wp_mono ?_ (wp_insert (v := 1) (k := 4) inv_empty (by decide) (by decide) hn hK)
  rintro _ g₁ t₁ ⟨habs₁, hI₁, hc₁⟩
  refine Record.wp_mono ?_ (wp_insert (v := 0) (k := 7) hI₁ (by rw [habs₁]; decide) (by decide)
    hn hK)
  rintro _ g₂ t₂ ⟨habs₂, hI₂, hc₂⟩
  refine Record.wp_mono ?_ (wp_insert (v := 2) (k := 4) hI₂ (by rw [habs₂, habs₁]; decide)
    (by decide) hn hK)
  rintro _ g₃ t₃ ⟨habs₃, hI₃, hc₃⟩
  refine ⟨hI₃, by rw [habs₃, habs₂, habs₁]; decide, ?_⟩
  omega

/-- So every operation of the run is admissible, and the record after it satisfies the
invariant. -/
example : heap.ValidHistory empty (heap.clientHistory empty inserts) ∧
    Inv 3 9 (heap.clientState empty inserts) :=
  ⟨((Record.wp_iff _ _ _).mp inserts_spec).1, ((Record.wp_iff _ _ _).mp inserts_spec).2.1⟩

end CslibFrontierTests.FibonacciHeapRecord

/-! ## The record Fibonacci heap's `decreaseKey` on a concrete heap -/
namespace CslibFrontierTests.FibonacciHeapDecreaseKey

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue
  Cslib.DataStructure.PriorityQueue.FibonacciHeap
  Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap

/-- The record specification for heaps on three handles at word size `4`. -/
abbrev heap : StateTransitionSpec := Record.spec (Cell.ok 3) 4

/-- Root `0` (key `1`) with child `1` (key `5`, marked) with child `2` (key `7`). Each child list
and the root list is a one-element circular list. -/
def chain : Cell → ℕ
  | .key 0 => 1 | .key 1 => 5 | .key 2 => 7
  | .par 1 => 0 + 1 | .par 2 => 1 + 1
  | .child 0 => 1 + 1 | .child 1 => 2 + 1
  | .left 1 => 1 | .right 1 => 1 | .left 2 => 2 | .right 2 => 2
  | .deg 0 => 1 | .deg 1 => 1
  | .mark 1 => 1
  | .inHeap 0 => 1 | .inHeap 1 => 1 | .inHeap 2 => 1
  | .minRoot => 0 + 1 | .numRoots => 1 | .numMarked => 1 | .sz => 3
  | _ => 0

/-- The chain as a tree. -/
def tree : FHTree 3 := .node 0 [.node 1 [.node 2 []]]

/-- The chain is a valid root tree. -/
theorem valid_tree : ValidRoot (view 3 chain) none tree := by
  refine ⟨.mk (by decide) (by decide) rfl
      (Or.inr ⟨1, [], rfl, by unfold IsCircList ChainLinks; decide, by decide⟩)
      (by decide) (by decide) (fun i hi => by simp at hi; omega) fun T hT => ?_, rfl, rfl⟩
  simp only [List.mem_singleton] at hT
  subst hT
  refine .mk (by decide) (by decide) rfl
    (Or.inr ⟨2, [], rfl, by unfold IsCircList ChainLinks; decide, by decide⟩)
    (by decide) (by decide) (fun i hi => by simp at hi; omega) fun T hT => ?_
  simp only [List.mem_singleton] at hT
  subst hT
  exact .mk (by decide) (by decide) rfl (Or.inl ⟨rfl, rfl⟩) (by simp) (by simp) (by simp) (by simp)

/-- **The invariant has an instance with a marked node**: the chain is a valid heap. -/
theorem inv_chain : Inv 3 9 chain := by
  refine ⟨[tree], by simpa using valid_tree, by decide, fun v => by revert v; decide,
    fun v => by revert v; decide, fun v k h => ?_, by decide, rfl, by decide, by decide,
    Or.inr ⟨0, [], rfl, by unfold IsCircList ChainLinks; decide, by decide, by decide⟩⟩
  fin_cases v <;> simp [FibonacciHeap.abs, absRaw, view, chain] at h ⊢ <;> omega

/-- So the forest is `Cascading` for `2`, with nothing pending. -/
example : ∃ m ts, Cascading 3 9 (abs 3 chain) (view 3 chain) 2 m none ts :=
  cascading_of_fibRawInv inv_chain (by decide)

/-- Decrease the key of `2` from `7` to `3`. -/
abbrev lower : Prog Unit := decreaseKey 3 2 3

/-- The keys after the run. -/
example : abs 3 (heap.clientState chain lower) = ![some 1, some 5, some 3] := by decide

/-- Both cuts happened: the three handles are unmarked roots, and `0` is still the minimum. -/
example : (view 3 (heap.clientState chain lower)).numRoots = 3 ∧
    (view 3 (heap.clientState chain lower)).numMarked = 0 ∧
    (∀ v : Fin 3, (view 3 (heap.clientState chain lower)).par v = 0 ∧
      (view 3 (heap.clientState chain lower)).mark v = 0) ∧
    (view 3 (heap.clientState chain lower)).minRoot = 0 + 1 := by decide

/-- The run's exact cost in record operations. -/
example : (heap.clientHistory chain lower).length = 40 := by decide

/-- The potential before and after: one root and one mark, then three roots. -/
example : potential 3 chain = 72 ∧ potential 3 (heap.clientState chain lower) = 72 := by decide

/-- **The specification applies**: `wp_decreaseKey` on this run. -/
theorem lower_spec : Record.wp (Cell.ok 3) 4 lower (fun _ g' t =>
    abs 3 g' = Function.update (abs 3 chain) 2 (some 3) ∧ Inv 3 9 g' ∧
      t + potential 3 g' ≤ 104 + potential 3 chain) chain :=
  wp_decreaseKey (v := 2) (k₀ := 7) (k := 3) (w := 4) inv_chain (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- So the run is admissible, the result is a valid heap, and the cost is within the bound. -/
example : heap.ValidHistory chain (heap.clientHistory chain lower) ∧
    Inv 3 9 (heap.clientState chain lower) ∧
    (heap.clientHistory chain lower).length + potential 3 (heap.clientState chain lower) ≤
      104 + potential 3 chain := by
  obtain ⟨hv, -, hI, hc⟩ := (Record.wp_iff _ _ _).mp lower_spec
  exact ⟨hv, hI, hc⟩

end CslibFrontierTests.FibonacciHeapDecreaseKey

/-! ## The record Fibonacci heap's `extractMin` on concrete heaps -/
namespace CslibFrontierTests.FibonacciHeapExtractMin

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue
  Cslib.DataStructure.PriorityQueue.FibonacciHeap
  Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap

/-- The record specification for heaps on four handles at word size `4`. -/
abbrev heap : StateTransitionSpec := Record.spec (Cell.ok 4) 4

/-- Roots `0` and `3`; the root `0` has the children `1` and `2`, linked in this order, and `2`
is marked. The root list and the child list are two-element circular lists. -/
def twoRoots : Cell → ℕ
  | .key 0 => 1 | .key 1 => 5 | .key 2 => 6 | .key 3 => 7
  | .par 1 => 0 + 1 | .par 2 => 0 + 1
  | .child 0 => 1 + 1
  | .left 0 => 3 | .right 0 => 3 | .left 3 => 0 | .right 3 => 0
  | .left 1 => 2 | .right 1 => 2 | .left 2 => 1 | .right 2 => 1
  | .deg 0 => 2
  | .mark 2 => 1
  | .inHeap 0 => 1 | .inHeap 1 => 1 | .inHeap 2 => 1 | .inHeap 3 => 1
  | .minRoot => 0 + 1 | .numRoots => 2 | .numMarked => 1 | .sz => 4
  | _ => 0

/-- The two trees. The second child `2` may have no children, as its mark makes up its rank. -/
def trees : List (FHTree 4) := [.node 0 [.node 1 [], .node 2 []], .node 3 []]

/-- **The invariant has an instance with a marked child of the minimum root.** -/
theorem inv_twoRoots : Inv 4 9 twoRoots := by
  have hleaf : ∀ v : Fin 4, (view 4 twoRoots).inHeap v ≠ 0 → (view 4 twoRoots).mark v ≤ 1 →
      (view 4 twoRoots).deg v = 0 → (view 4 twoRoots).child v = 0 →
      ValidSubtree (view 4 twoRoots) none (.node v []) := fun v h1 h2 h3 h4 =>
    .mk h1 h2 h3 (Or.inl ⟨rfl, h4⟩) (by simp) (by simp) (by simp) (by simp)
  refine ⟨trees, fun T hT => ?_, by decide, fun v => by revert v; decide,
    fun v => by revert v; decide, fun v k h => ?_, by decide, rfl, by decide, by decide,
    Or.inr ⟨0, [3], rfl, by simp only [IsCircList, ChainLinks]; decide, by decide, by decide⟩⟩
  · simp only [trees, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · refine ⟨.mk (by decide) (by decide) rfl
        (Or.inr ⟨1, [2], rfl, by simp only [IsCircList, ChainLinks]; decide, by decide⟩) (by decide)
        (by decide) (fun i hi => ?_) fun T hT => ?_, rfl, rfl⟩
      · match i with
        | 0 => exact Nat.zero_le _
        | 1 => simp [view, twoRoots]
        | _ + 2 => simp at hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl <;> exact hleaf _ (by decide) (by decide) rfl rfl
    · exact ⟨hleaf _ (by decide) (by decide) rfl rfl, rfl, rfl⟩
  · have hkeys : ∀ v : Fin 4, ∀ k ∈ abs 4 twoRoots v, (view 4 twoRoots).key v = k ∧ k ≤ 9 := by
      decide
    exact hkeys v k h

/-- The answer: handle `0` with key `1`. -/
example : heap.clientResult twoRoots (extractMin 4) = some (0, 1) := by decide

/-- The final record. -/
abbrev after : Cell → ℕ := heap.clientState twoRoots (extractMin 4)

/-- `0` is gone; the other keys are unchanged. -/
example : abs 4 after = ![none, some 5, some 6, some 7] := by decide

/-- The marked child `2` was made an unmarked root, collided with `1` in the slot of degree `0`,
and was linked below it: `1` is a root of degree `1` with the child `2`. -/
example : (view 4 after).par 2 = 1 + 1 ∧ (view 4 after).child 1 = 2 + 1 ∧
    (view 4 after).deg 1 = 1 ∧ (view 4 after).par 1 = 0 ∧ (view 4 after).par 3 = 0 := by decide

/-- No mark is left, two roots remain, the new minimum root is `1`, and the table is empty. -/
example : (∀ v : Fin 4, (view 4 after).mark v = 0) ∧ (view 4 after).numMarked = 0 ∧
    (view 4 after).numRoots = 2 ∧ (view 4 after).minRoot = 1 + 1 ∧
    (∀ d ≤ 4, (view 4 after).cons d = 0) := by decide

/-- The run's exact cost in record operations. -/
example : (heap.clientHistory twoRoots (extractMin 4)).length = 65 := by decide

/-- The potential before and after: two roots and one mark, then two roots. -/
example : potential 4 twoRoots = 96 ∧ potential 4 after = 48 := by decide

/-- **The specification applies**: `wp_extractMin` on this run. -/
theorem extract_spec : Record.wp (Cell.ok 4) 4 (extractMin 4) (fun a g' t =>
    IndexedMinPQ.step (abs 4 twoRoots) .extractMin = (abs 4 g', a) ∧ Inv 4 9 g' ∧
      t + potential 4 g' ≤ extractCharge (IndexedMinPQ.dom (abs 4 twoRoots)).card +
        potential 4 twoRoots) twoRoots :=
  wp_extractMin inv_twoRoots (by decide)

/-- So the run is admissible, the result is a valid heap, and the cost is within the bound
`extractCharge 4 = 92 * (log₂ 4 + 1) = 276`. -/
example : heap.ValidHistory twoRoots (heap.clientHistory twoRoots (extractMin 4)) ∧
    Inv 4 9 after ∧
    (heap.clientHistory twoRoots (extractMin 4)).length + potential 4 after ≤
      276 + potential 4 twoRoots := by
  obtain ⟨hv, -, hI, hc⟩ := (Record.wp_iff _ _ _).mp extract_spec
  refine ⟨hv, hI, ?_⟩
  have hcard : (IndexedMinPQ.dom (abs 4 twoRoots)).card = 4 := by decide
  rw [hcard] at hc
  exact hc

/-! ## Edge cases -/

/-- The empty heap: every cell zero. -/
def empty : Cell → ℕ := fun _ => 0

/-- The empty heap is valid. -/
theorem inv_empty : Inv 4 9 empty :=
  (inv_of_fibRawInv (FibRawInv.empty (fun _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl)).1

/-- Extraction from the empty heap answers `none` in one operation and changes nothing. -/
example : heap.clientResult empty (extractMin 4) = none ∧
    heap.clientState empty (extractMin 4) = empty ∧
    (heap.clientHistory empty (extractMin 4)).length = 1 := by
  refine ⟨by decide, rfl, by decide⟩

/-- One handle, `3` with key `2`, inserted into the empty heap. -/
abbrev single : Cell → ℕ := heap.clientState empty (insert 3 2)

/-- It is valid, by `wp_insert`. -/
theorem inv_single : Inv 4 9 single :=
  ((Record.wp_iff _ _ _).mp (wp_insert (v := 3) (k := 2) (w := 4) inv_empty (by decide)
    (by decide) (by decide) (by decide))).2.2.1

/-- Extracting its only handle answers `(3, 2)` and leaves an empty heap with an empty table. -/
example : heap.clientResult single (extractMin 4) = some (3, 2) ∧
    abs 4 (heap.clientState single (extractMin 4)) = IndexedMinPQ.empty 4 ∧
    (view 4 (heap.clientState single (extractMin 4))).minRoot = 0 ∧
    (view 4 (heap.clientState single (extractMin 4))).numRoots = 0 ∧
    (∀ d ≤ 4, (view 4 (heap.clientState single (extractMin 4))).cons d = 0) := by
  decide

/-- The result satisfies the invariant, by `wp_extractMin`. -/
example : Inv 4 9 (heap.clientState single (extractMin 4)) :=
  ((Record.wp_iff _ _ _).mp (wp_extractMin (w := 4) inv_single (by decide))).2.2.1

end CslibFrontierTests.FibonacciHeapExtractMin

/-! ## The Fibonacci heap over memory, on a concrete client -/
namespace CslibFrontierTests.FibonacciHeapMemory

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue
  Cslib.DataStructure.PriorityQueue.FibonacciHeap

/-- The indexed priority queue on four handles with keys at most `9`. -/
abbrev pq : StateTransitionSpec := indexedMinPQSpec 4 9

/-- Insert keys `5, 3, 8, 6` at handles `0, 1, 2, 3`; extract the minimum; lower the key of `2`
to `1`; extract the minimum twice. -/
def client : pq.Client (List (Option (Fin 4 × ℕ))) := do
  pq.call (.insert 0 5)
  pq.call (.insert 1 3)
  pq.call (.insert 2 8)
  pq.call (.insert 3 6)
  let a ← pq.call .extractMin
  pq.call (.decreaseKey 2 1)
  let b ← pq.call .extractMin
  let c ← pq.call .extractMin
  pure [a, b, c]

/-- The specification's answers: `(1, 3)`, then the lowered `(2, 1)`, then `(0, 5)`. -/
example :
    pq.clientResult (IndexedMinPQ.empty 4) client = [some (1, 3), some (2, 1), some (0, 5)] := by
  decide

/-- The client is admissible: handles are fresh on insertion, and the key decrease lowers a
present key. -/
theorem client_valid : pq.ValidHistory (IndexedMinPQ.empty 4)
    (pq.clientHistory (IndexedMinPQ.empty 4) client) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    trivial, ⟨⟨8, by decide, by decide⟩, by decide⟩, trivial, trivial, trivial⟩

/-- Word size `6` fits the handle count and the key bound. -/
theorem hn : Fits 6 4 := by decide

theorem hK : Fits 6 9 := by decide

/-- The heap over memory at base address `0`. -/
abbrev heap : Refinement pq (Memory.spec 6) := memRefinement hn hK 0

/-- Memory with the heap's 41 cells allocated and zeroed. -/
def mem : Memory.State := ⟨fun _ => 0, 41⟩

/-- The zeroed cells hold the empty heap. -/
theorem mem_inv : heap.inv mem := by
  refine ⟨fun i hi => ?_, ?_⟩
  · cases i <;> simp only [Cell.ok, layout, mem] at hi ⊢ <;> omega
  · have hzero : (layout 4 0).abs mem = fun _ => 0 := by
      funext i
      simp [Record.Layout.abs, mem]
    change Inv 4 9 ((layout 4 0).abs mem)
    rw [hzero]
    exact (inv_of_fibRawInv (WordRAM.FibonacciHeap.FibRawInv.empty (fun _ => rfl)
      (fun _ _ => rfl) rfl rfl rfl rfl)).1

theorem abs_mem : heap.abs mem = IndexedMinPQ.empty 4 := by
  funext v
  fin_cases v <;> decide

attribute [local irreducible] memRefinement

/-- The run over memory gives the same answers. -/
example : (Memory.spec 6).clientResult mem (link heap.methods client) =
    [some (1, 3), some (2, 1), some (0, 5)] := by
  decide +kernel

/-- Its exact cost: `213` memory units, one per record operation. -/
example : (Memory.spec 6).totalCost Memory.charge mem
    ((Memory.spec 6).clientHistory mem (link heap.methods client)) = 213 := by
  decide +kernel

/-- The amortized bound: `43` per insertion, `104` for the key decrease, and
`92 · (log₂ m + 1)` for an extraction from `m` handles: `276` from four, `184` from three and
from two. -/
example : pq.totalCost (charge 4) (IndexedMinPQ.empty 4)
    (pq.clientHistory (IndexedMinPQ.empty 4) client) = 920 := by
  decide

/-- **The refinement theorem applies**: the memory run is admissible and answers as the
specification. -/
example : (Memory.spec 6).ValidHistory mem
      ((Memory.spec 6).clientHistory mem (link heap.methods client)) ∧
    (Memory.spec 6).clientResult mem (link heap.methods client) =
      pq.clientResult (IndexedMinPQ.empty 4) client := by
  obtain ⟨hv, hres, -⟩ :=
    heap.simulates_client client mem_inv (by rw [abs_mem]; exact client_valid)
  rw [abs_mem] at hres
  exact ⟨hv, hres⟩

/-- **The amortized bound applies**: the memory cost and the final potential are at most `920`,
the empty heap's potential being `0`. -/
example : (Memory.spec 6).totalCost Memory.charge mem
      ((Memory.spec 6).clientHistory mem (link heap.methods client)) ≤ 920 := by
  have h := (mem_amortized hn hK 0).client client mem_inv (by rw [abs_mem]; exact client_valid)
  have hΦ : potential 4 ((layout 4 0).abs mem) + 0 = 0 := by decide
  have hcharge : pq.totalCost (charge 4) (heap.abs mem) (pq.clientHistory (heap.abs mem) client) =
      920 := by
    rw [abs_mem]
    decide
  rw [hcharge, hΦ] at h
  exact (Nat.le_add_right _ _).trans h

end CslibFrontierTests.FibonacciHeapMemory

/-! ## The Fibonacci heap with handles and values, run over memory -/
namespace CslibFrontierTests.FibonacciHeapMinPQ

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue
  Cslib.DataStructure.PriorityQueue.FibonacciHeap.MinPQ

/-- The allocator on three handles, keys below `9`, values below `99`. -/
abbrev Q : StateTransitionSpec := allocSpec 3 9 99

/-- Insert `(5, 50)` and `(3, 30)`; extract; insert `(7, 70)`; get handle `1`; lower handle
`0`'s key to `2`; extract twice. -/
def client : Q.Client (List (Option (ℕ × ℕ × Fin 3)) × Option (ℕ × ℕ)) := do
  let _ ← Q.call (.insert 5 50)
  let _ ← Q.call (.insert 3 30)
  let x ← Q.call .extractMin
  let _ ← Q.call (.insert 7 70)
  let g ← Q.call (.get 1)
  Q.call (.decreaseKey 0 2)
  let y ← Q.call .extractMin
  let z ← Q.call .extractMin
  pure ([x, y, z], g)

theorem hn : Fits 7 3 := by decide

theorem hU : Fits 7 9 := by decide

theorem hV : Fits 7 99 := by decide

/-- The queue in memory. -/
abbrev pq : Memory.Allocator Q 7 := allocAllocator hn hU hV

/-- Empty memory. -/
def empty : Memory.State := ⟨fun _ => 0, 0⟩

/-- The specification's answers: `(3, 30)` at handle `1`; then handle `1` is reused for
`(7, 70)`; then `(2, 50)` at handle `0`, and `(7, 70)`. -/
example : Q.clientResult pq.init client =
    ([some (3, 30, 1), some (2, 50, 0), some (7, 70, 1)], some (7, 70)) := by
  decide

/-- The client is admissible. -/
theorem client_valid : Q.ValidHistory pq.init (Q.clientHistory pq.init client) :=
  ⟨by simp only [minPQSpec]; decide, by simp only [minPQSpec]; decide, trivial,
    by simp only [minPQSpec]; decide, trivial, ⟨5, 50, by decide, by decide⟩, trivial, trivial,
    trivial⟩

/-- The amortized bound: `720` for the eight operations, plus `42` for the allocation. -/
private theorem client_charges :
    Q.totalCost (allocCharge 3) pq.init (Q.clientHistory pq.init client) = 720 ∧
      pq.cost = 42 ∧ pq.room = 40 := by
  decide

/-- The memory has room for the queue at word size `7`. -/
theorem room : Fits 7 (empty.frontier + pq.room) := by decide

attribute [local irreducible] allocAllocator client

/-- The run over memory gives the same answers. -/
example : (Memory.spec 7).clientResult empty (pq.run client) =
    ([some (3, 30, 1), some (2, 50, 0), some (7, 70, 1)], some (7, 70)) := by
  decide +kernel

/-- Its exact cost: `182` memory units, `42` of them for zeroing the `40` cells. -/
example : (Memory.spec 7).totalCost Memory.charge empty
    ((Memory.spec 7).clientHistory empty (pq.run client)) = 182 := by
  decide +kernel

/-- **The general theorems apply**: the run is admissible, answers as the allocator, and costs at
most `42 + 720`. -/
example : (Memory.spec 7).ValidHistory empty ((Memory.spec 7).clientHistory empty (pq.run client)) ∧
    (Memory.spec 7).clientResult empty (pq.run client) = Q.clientResult pq.init client ∧
    (Memory.spec 7).totalCost Memory.charge empty
      ((Memory.spec 7).clientHistory empty (pq.run client)) ≤ 42 + 720 := by
  obtain ⟨hv, hres⟩ := run_correct hn hU hV client room client_valid
  have hc := run_cost hn hU hV client room client_valid
  rw [client_charges.1, client_charges.2.1] at hc
  exact ⟨hv, hres, hc⟩

end CslibFrontierTests.FibonacciHeapMinPQ
