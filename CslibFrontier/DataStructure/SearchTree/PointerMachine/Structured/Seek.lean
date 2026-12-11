/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PointerMachine.Assemble
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Context
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Registers

/-!
# Parent-preserving search as a structured pointer-machine program

`Structured.seek` follows the ordinary binary-search decisions while retaining the immediate
parent in register two, including when the search reaches an empty child. Its ghost context
records ancestors and the inequalities (`SearchPath`) that selected each child, meeting the
postcondition `SeekResult`.

As in `Structured.search`, a successful search leaves the loop by copying the cursor into the
register that the loop compares it with, pointer register five.

## Main definitions

* `SearchPath`: strict comparison predicate along a ghost ancestor context.
* `SeekResult`: postcondition packaging the final focus, ancestor context and register frame.
* `Structured.seek`: the structured search program.

## Main results

* `SearchPath.vacant`: an unsuccessful search path selects a vacant parent slot on the side
  recorded by the ghost context.
* `Structured.seek_correct`: it returns the focus and its ancestor context within
  `8 * searchVisits + 3` instructions.
-/

public section

namespace Cslib.DataStructure.SearchTree.PointerMachine

open Cslib.PointerMachine

variable {M : Model} {extra regs : ℕ}

/-- Every ancestor frame records the strict comparison that selected its focused child. -/
@[expose] def SearchPath [LT M.Value] (query : M.Value) : List (Frame M extra) → Prop
  | [] => True
  | .left label _ :: cs => query < label.data 0 ∧ SearchPath query cs
  | .right _ label :: cs => label.data 0 < query ∧ SearchPath query cs

/-- An unsuccessful search path selects a vacant parent slot. The concrete comparison
with that parent's key chooses exactly the side recorded by the ghost context. -/
theorem SearchPath.vacant [LinearOrder M.Value] (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (s : State M (layout extra regs)) (cs : List (Frame M extra))
    (path : SearchPath (s.data 0) cs) (rep : Represents s.heap none (plug cs .nil))
    (parent : s.ptr 2 = contextParent cs) (rootReg : s.ptr 1 = root (plug cs .nil)) :
    let parentKey := ((s.deref 2).map (fun n => n.data 0)).getD (s.data 2)
    let side : Fin 2 := if M.evalTest lt (s.data 0) parentKey then 0 else 1
    (match s.ptr 2 with
      | none => s.ptr 1 = none
      | some a => ∃ par, s.heap[a]? = some par ∧
          par.ptr (if M.evalTest lt (s.data 0) (par.data 0) then 0 else 1) = none) ∧
    (match cs with
      | [] => True
      | .left _ _ :: _ => side = 0
      | .right _ _ :: _ => side = 1) := by
  have context := ((represents_plug_iff s.heap cs .nil).mp rep).2
  cases cs with
  | nil => simpa [parent, contextParent, plug, root] using rootReg
  | cons frame cs =>
    cases frame with
    | left label sibling =>
      dsimp only
      rw [parent]
      exact ⟨⟨_, context.1, by simp [root, record, compare, path.1]⟩,
        by simp [State.deref, parent, contextParent, context.1, record, compare, path.1]⟩
    | right sibling label =>
      have less : ¬ s.data 0 < label.data 0 := not_lt_of_gt path.1
      dsimp only
      rw [parent]
      exact ⟨⟨_, context.1, by simp [root, record, compare, less]⟩,
        by simp [State.deref, parent, contextParent, context.1, record, compare, less]⟩

/-- A search focus and its ancestor context, with the comparison decisions and register frame.
The context is mathematical proof data, not storage used by the machine. -/
structure SeekResult [LinearOrder M.Value] (x y : State M (layout extra regs))
    (whole focus : BinaryTree (Label M extra)) (cs : List (Frame M extra)) : Prop where
  /-- No record is modified or allocated. -/
  heap : y.heap = x.heap
  /-- Only comparison scratch data register one may change. -/
  data : ∀ i, i ≠ 1 → y.data i = x.data i
  /-- Only cursor, parent and null scratch pointers may change. -/
  ptr : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 5 → y.ptr i = x.ptr i
  /-- The cursor identifies the final focus. -/
  cursor : y.ptr 0 = root focus
  /-- The parent survives even when the focus is empty. -/
  parent : y.ptr 2 = contextParent cs
  /-- The original whole tree is recovered from the returned focus and context. -/
  reconstruction : whole = plug cs focus
  /-- The focused subtree retains its complete heap representation. -/
  rep : Represents y.heap (contextParent cs) focus
  /-- All ancestor links and sibling subtrees retain their representation. -/
  context : ContextRep y.heap (root focus) cs
  /-- Each descent follows the query comparison at its ancestor. -/
  path : SearchPath (x.data 0) cs
  /-- The focus is empty or its root key equals the query. -/
  stop : match focus with | .nil => True | .node a _ _ => a.data 0 = x.data 0
  /-- A nonnull focus agrees with the existing functional search. -/
  found : (y.ptr 0).isSome = contains (x.data 0) (keys whole)

namespace Structured

open Register in
/-- One step of the search: move the cursor to the child on the side of the key searched for,
remembering its parent, or stop at a node with that key. -/
@[expose] def seekStep (lt : M.Test) : Code M (layout extra regs) := pm[
  here := cur[key];
  if lt query here then [ par ← cur; cur ← cur[left] ] else [
    if lt here query then [ par ← cur; cur ← cur[right] ] else [ stop ← cur ] ] ]

open Register in
/-- Search from cursor zero for query data register zero, retaining the parent in pointer two.
Pointer five and data one are scratch. -/
@[expose] def seek (lt : M.Test) : Code M (layout extra regs) := pm[
  stop ← null;
  par ← null;
  while cur ≠ stop do [ ⟪seekStep lt⟫ ] ]

variable [LinearOrder M.Value] (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))

include compare

/-- The search stopped at the focus `f` in the context `ds`: the cursor is its root and register
two its parent, and `f` is empty or has the key `q` at its root. -/
private def Sought (q : M.Value) (whole : BinaryTree (Label M extra))
    (y : State M (layout extra regs)) (ds : List (Frame M extra))
    (f : BinaryTree (Label M extra)) : Prop :=
  y.ptr 0 = root f ∧ y.ptr 2 = contextParent ds ∧ whole = plug ds f ∧ SearchPath q ds ∧
    (match f with | .nil => True | .node a _ _ => a.data 0 = q)

/-- The loop, from the root of a represented focus in its context. -/
private theorem loop (t : BinaryTree (Label M extra)) (x : State M (layout extra regs))
    (cs : List (Frame M extra)) (rep : Represents x.heap (contextParent cs) t)
    (cursor : x.ptr 0 = root t) (parent : x.ptr 2 = contextParent cs)
    (path : SearchPath (x.data 0) cs) (nil : x.ptr 5 = none) :
    WP (.loopUntil (.ptrEq 0 5) (seekStep lt)) x fun y n =>
      n ≤ 8 * searchVisits (x.data 0) (keys t) + 1 ∧
      ∃ ds f, Sought (x.data 0) (plug cs t) y ds f ∧
        (root f).isSome = contains (x.data 0) (keys t) := by
  induction t generalizing x cs with
  | nil =>
    exact Program.WP.loopUntil_exit (by simp [pm_simps, cursor, nil, root])
      ⟨by omega, cs, .nil, ⟨cursor, parent, rfl, path, trivial⟩, rfl⟩
  | node a l r il ir =>
    have read : x.deref 0 = some (record (root l) (root r) (contextParent cs) a) := by
      simpa [State.deref, cursor, root] using rep.1
    refine Program.WP.loopUntil_iter (by simp [pm_simps, cursor, nil, root]) ?_
    by_cases less : x.data 0 < a.data 0
    · pm_exec [seekStep, read, record, compare, less]
      refine (il _ (.left a r :: cs) (by exact rep.2.1) (by simp)
        (by simp [cursor, root, contextParent])
        (by simpa [SearchPath] using And.intro less path) (by simp [nil])).mono ?_
      rintro y n ⟨time, ds, f, sought, found⟩
      refine ⟨?_, ds, f, by simpa [plug] using sought,
        by simpa [keys, BinaryTree.map, contains, less] using found⟩
      simp [keys, BinaryTree.map, searchVisits, less] at time ⊢
      omega
    · by_cases greater : a.data 0 < x.data 0
      · pm_exec [seekStep, read, record, compare, less, greater]
        refine (ir _ (.right l a :: cs) (by exact rep.2.2) (by simp)
          (by simp [cursor, root, contextParent])
          (by simpa [SearchPath] using And.intro greater path) (by simp [nil])).mono ?_
        rintro y n ⟨time, ds, f, sought, found⟩
        refine ⟨?_, ds, f, by simpa [plug] using sought,
          by simpa [keys, BinaryTree.map, contains, less, greater] using found⟩
        simp [keys, BinaryTree.map, searchVisits, less, greater] at time ⊢
        omega
      · pm_exec [seekStep, read, record, compare, less, greater]
        refine Program.WP.loopUntil_exit (by simp [pm_simps])
          ⟨?_, cs, .node a l r, ⟨by simp [cursor], by simp [parent], rfl, path,
            le_antisymm (le_of_not_gt less) (le_of_not_gt greater)⟩, ?_⟩
        · simp only [keys, BinaryTree.map, searchVisits, less, greater, ↓reduceIte]
          omega
        · simp [root, keys, BinaryTree.map, contains, less, greater]

/-- Parent-preserving search uses at most eight instructions per visited node plus three for
initialization and leaving the loop. It returns the entire comparison path; no ordering premise
is needed for agreement with the functional search algorithm. -/
theorem seek_correct (x : State M (layout extra regs))
    (t : BinaryTree (Label M extra)) (rep : Represents x.heap none t)
    (cursor : x.ptr 0 = root t) :
    ∃ y cs focus, ExecWithin (seek lt) x y (8 * searchVisits (x.data 0) (keys t) + 3) ∧
      SeekResult x y t focus cs := by
  have main : ∃ y, ExecWithin (seek lt) x y (8 * searchVisits (x.data 0) (keys t) + 3) ∧
      ∃ ds f, Sought (x.data 0) t y ds f ∧
        (root f).isSome = contains (x.data 0) (keys t) := by
    apply WP.exists_execWithin
    pm_exec [seek]
    refine (loop lt compare t _ [] (by exact rep)
      (by exact cursor) rfl trivial rfl).mono fun y n ⟨time, post⟩ =>
      ⟨by simp at time; omega, post⟩
  obtain ⟨y, run, cs, focus, ⟨cur, par, whole, path, stop⟩, found⟩ := main
  have heap := run.heap_eq (by pm_frame)
  have reps := (represents_plug_iff x.heap cs focus).mp (whole ▸ rep)
  exact ⟨y, cs, focus, run, heap, fun i hi => run.data_keep [1] (by pm_frame) (by simpa using hi),
    fun i h0 h2 h5 => run.ptr_keep [0, 2, 5] (by pm_frame) (by simp [h0, h2, h5]), cur, par,
    whole, heap ▸ reps.1, heap ▸ reps.2, path, by cases focus <;> exact stop,
    by rw [cur]; exact found⟩

end Structured

end Cslib.DataStructure.SearchTree.PointerMachine
