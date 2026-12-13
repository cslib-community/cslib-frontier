/-
Copyright (c) 2026 Stefan Langerman, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.AVLTree.PointerMachine
import CslibFrontier.DataStructure.DisjointSet.PointerMachine.WordRAM
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Context
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Encoding
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Graft
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Allocation
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Search
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Seek
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Update
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

namespace CslibFrontierTests.PointerMachineSearchTree

/-! A linked three-node tree with an unrelated record, metadata and client registers,
testing the logarithmic AVL search theorem, representation invariants, scalar updates,
ancestor contexts and canonical encoding. -/

-- This regression module intentionally exports no declarations.

open Cslib.PointerMachine Cslib.DataStructure
open SearchTree.PointerMachine

private abbrev model : Model where
  Value := ℕ
  undefined := 0
  Op := Empty
  Test := Unit
  evalOp o := nomatch o
  evalTest _ a b := decide (a < b)

private def label (address key : ℕ) : Label model 1 :=
  ⟨address, fun i => if i = 0 then key else 99⟩

private def tree : BinaryTree (Label model 1) :=
  .node (label 0 2) (.node (label 1 1) .nil .nil) (.node (label 2 3) .nil .nil)

private def initial (query : ℕ) : State model (layout 1 1) where
  pc := 0
  ptr i := if i = 0 ∨ i = 1 then some 0 else some 3
  data i := if i = 0 then query else 42
  heap := [record (some 1) (some 2) none (label 0 2),
    record none none (some 0) (label 1 1), record none none (some 0) (label 2 3),
    record none none none (label 3 100)]

private def avl : AVLTree ℕ :=
  .node 2 2 (.node 1 1 .nil .nil) (.node 3 1 .nil .nil)

example (query : ℕ) :
    ∃ y time, Executes (Structured.search ()).program (initial query) y time ∧ time ≤ 32 ∧
      SearchResult (initial query) y tree ∧
      ((y.ptr 0).isSome = true ↔ query ∈ ({1, 2, 3} : Finset ℕ)) := by
  obtain ⟨y, time, exec, bound, result, member⟩ := AVLTree.search_correct
    (M := model) () (fun _ _ => rfl) avl (by
      simp [avl, AVLTree.Valid, AVLTree.Ordered, SearchTree.Ordered, AVLTree.toBinaryTree,
        SearchTree.elements, AVLTree.HeightConsistent, AVLTree.Balanced])
    tree rfl (initial query) none
    (by simp [Represents, initial, tree, root, label]) rfl rfl
  refine ⟨y, time, exec, ?_, result, ?_⟩
  · norm_num [avl, AVLTree.elements, SearchTree.elements, AVLTree.toBinaryTree, Nat.log] at bound
    exact bound
  · simpa [initial, avl, AVLTree.elements, SearchTree.elements, AVLTree.toBinaryTree,
      Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm] using member

-- A falsely labelled root does not satisfy the representation invariant.
example : ¬ Represents (initial 1).heap none (.node (label 0 8) .nil .nil) := by
  intro h
  have data := congrArg (fun n => n.map (fun r => r.data 0)) h.1
  norm_num [initial, record, label] at data

-- An arbitrary payload is stored at the cursor without changing any key or client register.
example (value : ℕ) :
    ∃ y, Executes [.storeData 1 0 2, .halt]
        ((initial 2).setData 2 value) y 2 ∧
      Represents y.heap none (updateData tree 0 1 value) ∧
      y.ptr = (initial 2).ptr ∧
      y.data = ((initial 2).setData 2 value).data ∧
      y.heap.length = 4 ∧
      (∀ b, b ≠ 0 → y.heap[b]? = (initial 2).heap[b]?) := by
  exact storeData_correct ((initial 2).setData 2 value) tree none
    (by simp [State.setData, Represents, initial, tree, root, label]) 0 0 rfl 1 2 rfl

example (value : ℕ) : keys (updateData tree 0 1 value) = keys tree :=
  keys_updateData tree 0 1 value (by decide)

-- Writing the key itself is deliberately not covered by the key-preservation theorem.
example : keys (updateData tree 0 0 8) =
    .node 8 (.node 1 .nil .nil) (.node 3 .nil .nil) := by decide

-- The ghost ancestor context reconstructs the original whole tree.
private def ancestors : List (Frame model 1) :=
  [.left (label 0 2) (.node (label 2 3) .nil .nil)]

example (query : ℕ) :
    Represents (initial query).heap (contextParent ancestors) (.node (label 1 1) .nil .nil) ∧
      ContextRep (initial query).heap (some 1) ancestors := by
  apply (represents_plug_iff (initial query).heap ancestors
    (.node (label 1 1) .nil .nil)).mp
  simp [ancestors, plug, Represents, initial, root, label]

example (query : ℕ) :
    ∃ t, Executes [.loadPtr 0 2 0, .halt] ((initial query).setPtr 0 (some 1)) t 2 ∧
      t.heap = (initial query).heap ∧ t.data = (initial query).data ∧ t.ptr 0 = some 0 ∧
      (∀ i, i ≠ 0 → t.ptr i = ((initial query).setPtr 0 (some 1)).ptr i) := by
  apply ascend_correct ((initial query).setPtr 0 (some 1)) ancestors
    (label 1 1) .nil .nil
  · simp [State.setPtr, Represents, ancestors, contextParent, initial, label, root]
  · simp [State.setPtr, label]
  · rfl

-- Canonical serialization agrees with the manually specified three-node input above.
example : labelTree 0 (tree.map Label.data) = tree := rfl

example : encodeHeap (regs := 1) (tree.map Label.data) 0 none =
    (initial 0).heap.take 3 := rfl

example : Represents (encodeHeap (regs := 1) (tree.map Label.data) 0 none) none tree := by
  have eq : labelTree 0 (tree.map Label.data) = tree := rfl
  simpa only [List.length_nil, List.nil_append, List.append_nil, eq] using
    represents_encodeHeap (regs := 1) (tree.map Label.data) [] [] none

example : AddressesDistinct tree := by
  exact addressesDistinct_labelTree 0 (tree.map Label.data)

-- Two positions cannot own the same heap record in the separation invariant.
example : ¬ AddressesDistinct
    (.node (label 0 3) (.node (label 0 1) .nil .nil) .nil) := by
  intro h
  cases h .one (.bit0 .one) (label 0 3) (label 0 1) rfl rfl rfl

-- The generic encoding creates valid parent/child links, including for an empty tree.
example (t : BinaryTree (Fin 2 → model.Value)) :
    (⟨0, fun _ => none, fun _ => 0, encodeHeap t 0 none⟩ :
      State model (layout 1 1)).Valid := by
  constructor
  · simp
  · simpa using encodeHeap_links (regs := 1) t 0 none (size := t.numNodes)
      (by omega) (by simp)

end CslibFrontierTests.PointerMachineSearchTree

namespace CslibFrontierTests.PointerMachineGraft

/-! Fresh-leaf attachment under two ancestors, including the root and exact address footprint. -/


open Cslib.PointerMachine Cslib.DataStructure SearchTree.PointerMachine

private abbrev model : Model where
  Value := ℕ
  undefined := 0
  Op := Empty
  Test := Empty
  evalOp op := nomatch op
  evalTest test := nomatch test

private def label (a : ℕ) : Label model 0 := ⟨a, fun _ => 10 + a⟩

private def context : List (Frame model 0) :=
  [.right .nil (label 1), .left (label 0) .nil]

private def heap : List (Record model (layout 0 0)) :=
  [record (some 1) none none (label 0), record none none (some 0) (label 1)]

private def expected : List (Record model (layout 0 0)) :=
  [record (some 1) none none (label 0), record none (some 2) (some 0) (label 1),
    record none none (some 1) (label 2)]

example : Represents expected none (plug context (.node (label 2) .nil .nil)) ∧
    AddressesDistinct (plug context (.node (label 2) .nil .nil)) ∧
    addresses (plug context (.node (label 2) .nil .nil)) = {0, 1, 2} ∧
    root (plug context (.node (label 2) .nil .nil)) = some 0 := by
  obtain ⟨rep, distinct, _, root⟩ := graftLeaf heap context (label 2) 1
    (by simp [heap, context, plug, Represents, root, label])
    (by simp [context, plug, AddressesDistinct.node_iff, addresses,
      BinaryTree.map, SearchTree.elements, label]) rfl rfl
  refine ⟨?_, distinct, ?_, root⟩
  · convert rep using 1
    simp [expected, heap, context, contextParent, record, label, Function.update,
      funext_iff, Fin.forall_fin_succ]
  · simp [context, plug, addresses, BinaryTree.map, SearchTree.elements, label]

-- The same theorem handles an empty tree, with no parent record to update.
example : Represents ([record none none none (label 0)] : List (Record model (layout 0 0)))
    none (.node (label 0) .nil .nil) ∧ AddressesDistinct (.node (label 0) .nil .nil) := by
  obtain ⟨rep, distinct, _, _⟩ := graftLeaf ([] : List (Record model (layout 0 0))) []
    (label 0) 0 trivial AddressesDistinct.nil rfl trivial
  exact ⟨rep, distinct⟩

end CslibFrontierTests.PointerMachineGraft

namespace CslibFrontierTests.PointerMachineStructuredSearch

/-! The structured search, assembled and run on a linked three-node tree with an unrelated
record, plus boundary witnesses for `SearchPath` and minimal-layout (`layout 0 0`) `seek` and
`insertLeaf`. -/

-- This regression module intentionally exports no declarations.

open Cslib.PointerMachine Cslib.DataStructure
open SearchTree.PointerMachine

private abbrev treeModel : Model where
  Value := ℕ
  undefined := 0
  Op := Empty
  Test := Unit
  evalOp o := nomatch o
  evalTest _ a b := decide (a < b)

private def label (address key : ℕ) : Label treeModel 1 :=
  ⟨address, fun i => if i = 0 then key else 99⟩

private def tree : BinaryTree (Label treeModel 1) :=
  .node (label 0 2) (.node (label 1 1) .nil .nil) (.node (label 2 3) .nil .nil)

private def initial (query : ℕ) : State treeModel (layout 1 1) where
  pc := 0
  ptr i := if i = 0 ∨ i = 1 then some 0 else some 3
  data i := if i = 0 then query else 42
  heap := [record (some 1) (some 2) none (label 0 2),
    record none none (some 0) (label 1 1), record none none (some 0) (label 2 3),
    record none none none (label 3 100)]

example : (Structured.search (M := treeModel) (extra := 1) (regs := 1) ()).program =
    [.null 5, .ifPtrEq 0 5 11, .loadData 1 0 0, .ifTest () 0 1 9, .ifTest () 1 0 7,
     .movePtr 5 0, .goto 8, .loadPtr 0 1 0, .goto 10, .loadPtr 0 0 0, .goto 1, .halt] := rfl

private def run (x : State treeModel (layout 1 1)) : State treeModel (layout 1 1) :=
  (fun x => (step (Structured.search ()).program x).getD x)^[30] x

example : ((run (initial 1)).ptr 0 == some 1) = true := by decide
example : ((run (initial 2)).ptr 0 == some 0) = true := by decide
example : ((run (initial 3)).ptr 0 == some 2) = true := by decide
example : ((run (initial 0)).ptr 0 == none) = true := by decide
example : ((run (initial 4)).ptr 0 == none) = true := by decide
example : ((run (initial 1)).data 2 == 42) = true := by decide
example : ((run (initial 1)).ptr 6 == some 3) = true := by decide
example : ((run (initial 4)).pc == 11) = true := by decide
example : ((run ((initial 2).setPtr 0 none)).pc == 11) = true := by decide

example (query : ℕ) :
    ∃ y time, Executes (Structured.search ()).program (initial query) y time ∧ time ≤ 18 ∧
      SearchResult (initial query) y tree := by
  obtain ⟨y, time, exec, bound, result⟩ := Structured.search_executes (M := treeModel) ()
    (fun _ _ => rfl) (initial query) tree none
    (by simp [Represents, initial, tree, root, label]) rfl rfl
  refine ⟨y, time, exec, bound.trans ?_, result⟩
  have := SearchTree.searchVisits_le_height ((initial query).data 0) (keys tree)
  have height : (keys tree).height = 2 := by decide
  omega

-- Positive and negative `SearchPath` witnesses on a right-then-left ancestor context.
private def missContext : List (Frame treeModel 1) :=
  [.left (label 2 30) .nil, .right (.node (label 1 10) .nil .nil) (label 0 20)]

example : SearchPath (M := treeModel) 25 missContext := by
  simp [SearchPath, missContext, label]

example : ¬ SearchPath (M := treeModel) 35 missContext := by
  simp [SearchPath, missContext, label]

-- Empty-tree `seek` works on the minimal layout without extra metadata fields (`layout 0 0`).
example :
    ∃ y cs focus,
      ExecWithin (Structured.seek ()) (State.empty : State treeModel (layout 0 0)) y 3 ∧
        SeekResult State.empty y .nil focus cs := by
  simpa [keys, BinaryTree.map, SearchTree.searchVisits] using
    Structured.seek_correct () (fun _ _ => rfl)
      (State.empty : State treeModel (layout 0 0)) .nil trivial rfl

-- Empty-root `insertLeaf` works without metadata fields (`layout 0 0`) and for either side.
example (side : Fin 2) :
    ∃ y, ExecWithin (Structured.insertLeaf (fun _ : Fin 1 => (0 : Fin 2)) side)
        ((State.empty : State treeModel (layout 0 0)).setData 0 9) y 7 ∧
      Represents y.heap none (.node ⟨0, fun _ => 9⟩ .nil .nil) ∧
      y.heap.length = 1 ∧ y.ptr 1 = some 0 := by
  obtain ⟨y, exec, _, leaf, len, _, rootReg, _, _, _, _⟩ :=
    Structured.insertLeaf_correct (fun _ : Fin 1 => (0 : Fin 2)) side
      ((State.empty : State treeModel (layout 0 0)).setData 0 9) rfl
  refine ⟨y, exec, ?_, ?_, ?_⟩
  · simpa [State.empty, State.setData] using leaf
  · simpa [State.empty, State.setData] using len
  · simpa [State.empty, State.setData] using rootReg

end CslibFrontierTests.PointerMachineStructuredSearch

namespace CslibFrontierTests.PointerMachineDisjointSet

/-!
# Concrete Tests and Non-Vacuity Witnesses for Pointer-Machine & Word-RAM Union–Find

These kernel-checked tests (using no `native_decide`) exercise:

1. Concrete execution of `makeSetCode.program` and `disjointSetCode.program` with `extra = 1`
   client payload field, `regs = 1` client scalar register, and a pre-existing external sentinel
   heap record at address `0`:
   * dynamic allocation of `5` singleton nodes in exact `5` instructions each;
   * all four branches of union-by-rank (`rx = ry`, `rank[ry] < rank[rx]`, `rank[rx] < rank[ry]`,
     and rank-tie increment `rank[rx] = rank[ry]`);
   * **strictly fewer pointer-machine instructions** on a repeated `same` query after two-pass
     path compression flattens a depth-2 path;
   * exact preservation of heap size (zero allocation during `same`/`union`), all extra payloads,
     the client scalar register, and the pre-existing external sentinel record;
   * `n = 1` self-`same` (`true`) and self-`union` (`false`) boundaries.
2. Positive and negative `RepresentsForest` witnesses (valid singleton, rejected duplicate address,
   rejected rank mismatch).
3. Non-vacuity witnesses instantiating:
   * `makeSet_then_disjointSetSeq_tarjan_two_param` (pointer-machine two-parameter bound);
   * `makeSet_then_disjointSetSeq_wordRAM_tarjan_two_param` (compiled standard word-RAM end-to-end
     theorem with an explicit `8`-bit word-fit witness, external sentinel record, and final
     word-RAM register preservation via `Repr`).
-/

-- This regression module intentionally exports no declarations.

open Cslib.PointerMachine Cslib.DataStructure Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.PointerMachine
open Cslib.PointerMachine.WordRAM (Repr Fits encodeState repr_encodeState nodeAddr regCount dataReg)
open Cslib.PointerMachine.WordRAM.Natural (model scalars)

/-- Layout with `extra = 1` payload field and `regs = 1` client scalar register. -/
private abbrev L := layout 1 1

private abbrev mkProg : List (Instr model L) :=
  (makeSetCode (extra := 1) (regs := 1)).program

private abbrev dsProg : List (Instr model L) :=
  (disjointSetCode (extra := 1) (regs := 1)).program

/-- Tail-recursive bounded step counter returning `(finalState, stepsBeforeHalt)`. -/
private def runCountAux (code : List (Instr model L)) :
    ℕ → State model L → ℕ → State model L × ℕ
  | 0, s, n => (s, n)
  | fuel + 1, s, n =>
    match step code s with
    | none => (s, n)
    | some t => runCountAux code fuel t (n + 1)

private def runMakeSet (s : State model L) : State model L × ℕ :=
  runCountAux mkProg 20 { s with pc := 0 } 0

private def runOp {n : ℕ} (addr : Fin n → ℕ) (s : State model L) (op : PMOp n) :
    State model L × ℕ :=
  let sIn : State model L :=
    { ((s.setPtr PtrReg.argX (some (addr op.argX))).setPtr PtrReg.argY
        (some (addr op.argY))).setData DataReg.tagAns op.tag with pc := 0 }
  runCountAux dsProg 200 sIn 0

/-- Decidable snapshot of a heap node's parent pointer, rank, and extra payload. -/
private structure NodeView where
  parent : Option ℕ
  rank : ℕ
  payload : ℕ
  deriving DecidableEq

private def nodeView (s : State model L) (a : ℕ) : Option NodeView :=
  (s.heap[a]?).map fun r => ⟨r.ptr Field.parent, r.data Field.rank, r.data (Field.extraField 0)⟩

/-- External sentinel record at address `0` (payload `55`, rank `77`, self-parent `some 0`). -/
private def sentinelRec : Record model L where
  ptr _ := some 0
  data f := if f.val = 0 then 77 else 55

/-- Initial pointer-machine state with 1 external sentinel record and client register `99`. -/
private def initState : State model L where
  pc := 0
  ptr _ := none
  data r := if r.val = 3 then 99 else 0
  heap := [sentinelRec]

/-! ### 1. Dynamic `makeSet` Allocation + External Heap Preservation -/

private def mk1 := runMakeSet initState
private def mk2 := runMakeSet mk1.1
private def mk3 := runMakeSet mk2.1
private def mk4 := runMakeSet mk3.1
private def mk5 := runMakeSet mk4.1

-- Each `makeSet` halts in exact 5 instructions (`4 + halt`), preserves sentinel & client reg.
example :
    mk1.2 + 1 = 5 ∧ mk2.2 + 1 = 5 ∧ mk3.2 + 1 = 5 ∧ mk4.2 + 1 = 5 ∧ mk5.2 + 1 = 5 ∧
    mk5.1.pc + 1 = mkProg.length ∧ mk5.1.heap.length = 6 ∧
    mk5.1.data (DataReg.clientData 0) = 99 ∧
    nodeView mk5.1 0 = some ⟨some 0, 77, 55⟩ ∧
    nodeView mk5.1 1 = some ⟨some 1, 0, 0⟩ ∧
    nodeView mk5.1 5 = some ⟨some 5, 0, 0⟩ := by
  decide +kernel

/-! ### 2. Union-by-Rank (All 4 Branches) & Path-Compression Speedup -/

/-- Attach distinct payloads `101..105` to the 5 newly allocated nodes (`addrs 1..5`). -/
private def withPayloads (s : State model L) : State model L :=
  { s with
    heap := s.heap.mapIdx fun a r =>
      if a = 0 then r
      else { r with data := Function.update r.data (Field.extraField 0) (100 + a) } }

private abbrev addr5 : Fin 5 → ℕ := fun i => 1 + i.val

private def s0 := withPayloads mk5.1
-- Rank-tie merges: `0` under `1` (rank[1] = 1), `2` under `3` (rank[3] = 1).
private def rU01 := runOp addr5 s0 (.union 0 1)
private def rU23 := runOp addr5 rU01.1 (.union 2 3)
-- Asymmetric merge (`rank[3] = 1 > rank[4] = 0`): `4` attaches under `3`, rank[3] stays `1`.
private def rU34 := runOp addr5 rU23.1 (.union 3 4)
-- Rank-tie merge (`rank[1] = 1 = rank[3]`): `1` attaches under `3`, rank[3] becomes `2`,
-- producing depth-2 path `0 → 1 → 3`.
private def rU13 := runOp addr5 rU34.1 (.union 1 3)
-- Redundant merge (`rx = ry = 3`): returns `0` (`false`).
private def rURed := runOp addr5 rU13.1 (.union 4 1)
-- First `same 0 4`: traverses `0 → 1 → 3` (2 hops) and compresses `0` directly to `3` (addr 4).
private def rSame1 := runOp addr5 rURed.1 (.same 0 4)
-- Second `same 0 4`: `0` now points directly to `3` (1 hop) — strictly fewer instructions!
private def rSame2 := runOp addr5 rSame1.1 (.same 0 4)

-- All union answers, ranks, path compression, strict instruction speedup, and framing checks.
example :
    rU01.1.data DataReg.tagAns = 1 ∧ rU23.1.data DataReg.tagAns = 1 ∧
    rU34.1.data DataReg.tagAns = 1 ∧ rU13.1.data DataReg.tagAns = 1 ∧
    rURed.1.data DataReg.tagAns = 0 ∧
    rSame1.1.data DataReg.tagAns = 1 ∧ rSame2.1.data DataReg.tagAns = 1 ∧
    -- Before `rSame1`, node `0` (addr 1) points to `1` (addr 2); after, directly to `3` (addr 4)!
    nodeView rURed.1 1 = some ⟨some 2, 0, 101⟩ ∧
    nodeView rSame1.1 1 = some ⟨some 4, 0, 101⟩ ∧
    -- Strict concrete instruction drop from path compression (`rSame2 < rSame1`)!
    rSame2.2 < rSame1.2 ∧
    -- Ranks: `rank[3] = 2`, `rank[1] = 1`, others `0`; all extra payloads preserved.
    nodeView rSame2.1 4 = some ⟨some 4, 2, 104⟩ ∧
    nodeView rSame2.1 2 = some ⟨some 4, 1, 102⟩ ∧
    nodeView rSame2.1 3 = some ⟨some 4, 0, 103⟩ ∧
    nodeView rSame2.1 5 = some ⟨some 4, 0, 105⟩ ∧
    -- Zero allocation, external sentinel record untouched, client scalar register untouched.
    rSame2.1.heap.length = 6 ∧
    nodeView rSame2.1 0 = some ⟨some 0, 77, 55⟩ ∧
    rSame2.1.data (DataReg.clientData 0) = 99 := by
  decide +kernel

-- Also test the `rank[rx] < rank[ry]` asymmetric branch (`union 4 3`, rank `0 < 1`).
private def rU43 := runOp addr5 rU23.1 (.union 4 3)

example :
    rU43.1.data DataReg.tagAns = 1 ∧
    nodeView rU43.1 5 = some ⟨some 4, 0, 105⟩ ∧
    nodeView rU43.1 4 = some ⟨some 4, 1, 104⟩ := by
  decide +kernel

/-! ### 3. `n = 1` Boundary Cases -/

private abbrev addr1 : Fin 1 → ℕ := fun _ => 1
private def r1Same := runOp addr1 mk1.1 (.same 0 0)
private def r1Union := runOp addr1 mk1.1 (.union 0 0)

example :
    r1Same.1.data DataReg.tagAns = 1 ∧ r1Same.2 + 1 = 19 ∧
    r1Union.1.data DataReg.tagAns = 0 ∧ r1Union.2 + 1 = 17 ∧
    r1Union.1.heap.length = 2 ∧
    nodeView r1Union.1 0 = some ⟨some 0, 77, 55⟩ := by
  decide +kernel

/-! ### 4. Positive and Negative `RepresentsForest` Witnesses -/

-- Positive witness: `mk1` represents `(UnionFind.init 1).uf` at address `1`.
example : RepresentsForest mk1.1.heap (fun _ : Fin 1 => 1) (UnionFind.init 1).uf := by
  refine ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, fun i => ?_⟩
  fin_cases i
  exact ⟨(mk1.1.heap[1]?).get (by decide +kernel), (Option.some_get _).symm,
    by decide +kernel, by decide +kernel⟩

-- Negative witness 1: duplicate addresses (`addr 0 = addr 1`) fail `RepresentsForest`.
example : ¬RepresentsForest mk2.1.heap (fun _ : Fin 2 => 1) (UnionFind.init 2).uf := by
  intro h
  have := h.injective (a₁ := 0) (a₂ := 1) rfl
  exact absurd this (by decide)

-- Negative witness 2: wrong rank (`sentinelRec` has rank `77 ≠ 0`) fails `RepresentsForest`.
example : ¬RepresentsForest initState.heap (fun _ : Fin 1 => 0) (UnionFind.init 1).uf := by
  intro h
  obtain ⟨r, hr, _, hrk⟩ := h.node 0
  have h0 : r = sentinelRec := Option.some.inj (by simpa [initState] using hr.symm)
  have huf : (UnionFind.init 1).uf.rank (0 : Fin 1).val = 0 := by decide +kernel
  have h77 : r.data Field.rank = 77 := by rw [h0]; decide
  rw [h77, huf] at hrk
  exact absurd hrk (by decide)

/-! ### 5. Non-Vacuity Witnesses for Pointer-Machine & Compiled Word-RAM Theorems -/

private def sampleOps : List (PMOp 4) :=
  [.same 0 3, .union 0 1, .union 2 3, .union 1 3, .same 0 2, .union 0 3]

-- Pointer-machine end-to-end dynamic `makeSet` + Tarjan two-parameter bound witness.
example :
    ∃ s₁ s₂ opTime,
      MakeSetSeqExec mkProg 4 initState s₁ 20 ∧
      OpSeqExec (fun i : Fin 4 => 1 + i.val) dsProg sampleOps s₁ s₂
        [false, true, true, true, true, false] opTime ∧
      opTime ≤ 6 * (45 * Nat.inverseAckermannTwo 6 4 + 19) ∧
      s₂.heap[0]? = some sentinelRec ∧
      s₂.data (DataReg.clientData 0) = 99 := by
  obtain ⟨s₁, s₂, answers, opTime, hmk, hseq, hans, _, htime, _, _, hprior, hdata⟩ :=
    makeSet_then_disjointSetSeq_tarjan_two_param sampleOps initState
  have hans' : answers = [false, true, true, true, true, false] := hans.trans (by decide +kernel)
  subst hans'
  exact ⟨s₁, s₂, opTime, hmk, hseq, by simp [sampleOps] at htime; omega,
    hprior 0 (by decide), hdata 0⟩

private theorem initState_valid : initState.Valid := by
  refine ⟨fun r a ha => by fin_cases r <;> simp [initState] at ha, fun n hn f a ha => ?_⟩
  simp only [initState, List.mem_singleton] at hn
  subst hn
  have ha0 : a = 0 := by simpa [sentinelRec] using ha.symm
  subst ha0
  decide

private theorem initState_fits8 : Fits (scalars L).encode 8 initState := by
  refine ⟨by change Cslib.WordRAM.Fits 8 (nodeAddr L 1); decide,
    fun r => by fin_cases r <;> decide,
    fun n hn f => ?_⟩
  simp only [initState, List.mem_singleton] at hn
  subst hn
  fin_cases f <;> decide

-- End-to-end compiled standard word-RAM witness (`w = 8`, `extra = 1`, `regs = 1`, sentinel + 4
-- dynamic `makeSet` calls + 6 `{same, union}` ops on persistent word-RAM memory, verifying the
-- preserved client scalar register directly on the final word-RAM state `y₂`).
example :
    ∃ (y₁ y₂ : Cslib.WordRAM.Data (regCount L)) (mkSteps opSteps : ℕ),
      WordRAMMakeSetSeq 8 (makeSetProgram (extra := 1) (regs := 1)) 4
        (encodeState (scalars L).encode initState) y₁ mkSteps ∧
      WordRAMOpSeq 8 (fun i : Fin 4 => 1 + i.val)
        (disjointSetProgram (extra := 1) (regs := 1)) sampleOps y₁ y₂
        [false, true, true, true, true, false] opSteps ∧
      mkSteps ≤ 90 * 4 ∧
      opSteps ≤ 6 * (315 * Nat.inverseAckermannTwo 6 4 + 133) ∧
      y₂.regs (dataReg L (DataReg.clientData 0)) = 99 := by
  have hfinalFit : Cslib.WordRAM.Fits 8 (nodeAddr L (initState.heap.length + 4)) := by
    change Cslib.WordRAM.Fits 8 (nodeAddr L 5)
    decide
  obtain ⟨s₂, y₁, y₂, answers, mkSteps, opSteps, hmk, hseq, hans, _, hmkT, hopT,
      _, _, _, hdata, hzr₂, _, _⟩ :=
    makeSet_then_disjointSetSeq_wordRAM_tarjan_two_param (w := 8) sampleOps initState
      (encodeState (scalars L).encode initState) initState_valid
      (repr_encodeState (scalars L).encode initState) initState_fits8 hfinalFit
  have hans' : answers = [false, true, true, true, true, false] := hans.trans (by decide +kernel)
  subst hans'
  have hreg : y₂.regs (dataReg L (DataReg.clientData 0)) = 99 := by
    rw [hzr₂.data (DataReg.clientData 0), hdata 0]
    decide
  exact ⟨y₁, y₂, mkSteps, opSteps, hmk, hseq, hmkT, hopT, hreg⟩

end CslibFrontierTests.PointerMachineDisjointSet
