/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Allocation
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Search
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Seek

/-! The structured search, assembled and run on a linked three-node tree with an unrelated
record, plus boundary witnesses for `SearchPath` and minimal-layout (`layout 0 0`) `seek` and
`insertLeaf`. -/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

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
