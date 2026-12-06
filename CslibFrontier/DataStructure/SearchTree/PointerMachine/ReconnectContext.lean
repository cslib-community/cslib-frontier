/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Context
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Reconnect
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Child

/-!
# Reconnecting a subtree within its complete tree

The local mutation supplies a replacement subtree and a frame for the old subtree's exterior.
The concrete reconnection program restores the complete heap representation and root register.
Separation follows from the original tree's distinct addresses and the preserved footprint.
-/

public section
namespace Cslib.DataStructure.SearchTree.PointerMachine
open Cslib.PointerMachine
variable {M : Model} {extra regs : ℕ}

/-- Whole-tree and register guarantees after reconnecting a changed focus. -/
structure ReconnectResult (s : State M (layout extra regs)) (cs : List (Frame M extra))
    (tree : BinaryTree (Label M extra)) (t : State M (layout extra regs)) : Prop where
  /-- The complete tree is again linked correctly. -/
  rep : Represents t.heap none (plug cs tree)
  /-- Complete-tree addresses remain distinct. -/
  distinct : AddressesDistinct (plug cs tree)
  /-- The global root tracks the reconstructed tree. -/
  root : t.ptr 1 = PointerMachine.root (plug cs tree)
  /-- The cursor remains at the changed focus. -/
  cursor : t.ptr 0 = s.ptr 0
  /-- Reconnection preserves scalar registers. -/
  data : t.data = s.data
  /-- Reconnection allocates nothing. -/
  size : t.heap.length = s.heap.length
  /-- Only the global root and navigation scratch pointers can change. -/
  ptr : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 5 → t.ptr i = s.ptr i
  /-- All scalar fields of all heap records survive reconnection. -/
  payload : ∀ (a : ℕ) (f : Fin (extra + 1)), (t.heap[a]?).map (fun n => n.data f) =
    (s.heap[a]?).map (fun n => n.data f)

/-- Lift root-case and child-case reconnection step theorems to whole-tree `ReconnectResult`
preservation, parameterized by an execution predicate `P` on the resulting state. -/
theorem reconnect_context_of_steps {P : State M (layout extra regs) → Prop}
    (h : List (Record M (layout extra regs))) (s : State M (layout extra regs))
    (cs : List (Frame M extra)) (old new : BinaryTree (Label M extra))
    (rep : Represents h none (plug cs old)) (distinct : AddressesDistinct (plug cs old))
    (newRep : Represents s.heap (contextParent cs) new) (newDistinct : AddressesDistinct new)
    (same : addresses new = addresses old)
    (frame : ∀ a, a ∉ addresses old → s.heap[a]? = h[a]?)
    (oldNonempty : old ≠ .nil) (newNonempty : new ≠ .nil)
    (cursor : s.ptr 0 = root new) (saved : s.ptr 6 = root old)
    (rootReg : s.ptr 1 = root (plug cs old))
    (onRoot : ∀ node, s.deref 0 = some node → node.ptr 2 = none →
      ∃ t, P t ∧ t.heap = s.heap ∧ t.data = s.data ∧ t.ptr 1 = s.ptr 0 ∧
        ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 5 → t.ptr i = s.ptr i)
    (onChild : ∀ node par a, s.deref 0 = some node → node.ptr 2 = some a →
      s.heap[a]? = some par → (par.ptr 0 = s.ptr 6 ∨ par.ptr 1 = s.ptr 6) →
      ∃ t, ∃ field : Fin 3, P t ∧ (field = 0 ∨ field = 1) ∧ par.ptr field = s.ptr 6 ∧
        t.heap = s.heap.modify a
          (fun r => { r with ptr := Function.update r.ptr field (s.ptr 0) }) ∧
        t.data = s.data ∧ ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 5 → t.ptr i = s.ptr i) :
    ∃ t, P t ∧ ReconnectResult s cs new t := by
  cases new with
  | nil => exact (newNonempty rfl).elim
  | node a l r =>
    have read : s.deref 0 = some (record (root l) (root r) (contextParent cs) a) := by
      simpa [State.deref, cursor, root] using newRep.1
    cases cs with
    | nil =>
      obtain ⟨t, run, heap, data, rt, ptr⟩ := onRoot _ read rfl
      exact ⟨t, run, by simpa only [heap, plug, contextParent] using newRep, newDistinct,
        rt.trans cursor, ptr 0 (by simp [layout]) (by simp [layout]) (by simp [layout]),
        data, by rw [heap], fun i h1 h2 _ h5 => ptr i h1 h2 h5, fun _ _ => by rw [heap]⟩
    | cons f cs =>
      have ⟨right, label, sibling, hplug, hpar⟩ :
          ∃ (right : Bool) (label : Label M extra) (sibling : BinaryTree (Label M extra)),
            (∀ t, plug (f :: cs) t = plug cs (nodeAt right label t sibling)) ∧
            contextParent (f :: cs) = some label.address := by
        cases f with
        | left label sibling => exact ⟨false, label, sibling, fun _ => rfl, rfl⟩
        | right sibling label => exact ⟨true, label, sibling, fun _ => rfl, rfl⟩
      rw [hpar] at newRep read
      rw [hplug] at rep distinct rootReg
      have localRep := ((represents_plug_iff h cs _).mp rep).1
      have localDistinct := AddressesDistinct.focus (cs := cs) distinct
      obtain ⟨_, _, no, _, dis⟩ := (nodeAt_distinct_iff ..).mp localDistinct
      let par : Record M (layout extra regs) :=
        record (if right then root sibling else root old)
          (if right then root old else root sibling) (contextParent cs) label
      have parentRead : s.heap[label.address]? = some par := by
        rw [frame _ no]
        cases right <;> exact localRep.1
      have oldRootNe : root sibling ≠ root old := by
        cases old with
        | nil => exact (oldNonempty rfl).elim
        | node o ol or =>
          exact fun eq =>
            Finset.disjoint_left.mp dis (root_mem_addresses rfl) (root_mem_addresses eq)
      have attached : par.ptr 0 = s.ptr 6 ∨ par.ptr 1 = s.ptr 6 := by
        cases right <;> simp [par, record, saved]
      obtain ⟨t, field, run, choice, selected, heap, data, ptr⟩ :=
        onChild _ par label.address read rfl parentRead attached
      have selectedField : field = if right then 1 else 0 := by
        rcases choice with rfl | rfl <;> cases right <;>
          first | rfl | exact (oldRootNe (by simpa [par, record, saved] using selected)).elim
      obtain ⟨parentRep, parentDistinct, exterior⟩ := replaceChild right h s.heap label old
        (.node a l r) sibling (contextParent cs) localRep localDistinct newRep newDistinct
        (by simpa only [same] using no) (by simpa only [same] using dis) frame
      have complete : Represents t.heap none
          (plug cs (nodeAt right label (.node a l r) sibling)) := by
        rw [heap, selectedField, cursor]
        exact rep.plug_of_frame distinct parentRep (by cases right <;> rfl) exterior
      have wholeDistinct := distinct.plug parentDistinct (by simp only [nodeAt_addresses, same])
      refine ⟨t, run, ⟨hplug _ ▸ complete, hplug _ ▸ wholeDistinct, ?_,
        ptr 0 (by simp [layout]) (by simp [layout]) (by simp [layout]), data, by simp [heap],
        fun i _ h2 h3 h5 => ptr i h2 h3 h5, fun b f => ?_⟩⟩
      · rw [ptr 1 (by simp [layout]) (by simp [layout]) (by simp [layout]), rootReg, hplug]
        exact root_plug_congr cs (by cases right <;> rfl)
      · rw [heap]
        by_cases hb : label.address = b
        · rw [hb, List.getElem?_modify_eq, Option.map_eq_map, Option.map_map]
          rfl
        · rw [List.getElem?_modify_ne _ _ hb]

/-- Reattach a nonempty replacement with the original focus's footprint. Every hypothesis
about the changed heap is local to the focus; the whole-tree conclusion is proved by the
program. The root case takes five instructions and a proper ancestor takes seven. -/
theorem reconnect_context (h : List (Record M (layout extra regs)))
    (s : State M (layout extra regs)) (cs : List (Frame M extra))
    (old new : BinaryTree (Label M extra))
    (rep : Represents h none (plug cs old)) (distinct : AddressesDistinct (plug cs old))
    (newRep : Represents s.heap (contextParent cs) new) (newDistinct : AddressesDistinct new)
    (same : addresses new = addresses old)
    (frame : ∀ a, a ∉ addresses old → s.heap[a]? = h[a]?)
    (oldNonempty : old ≠ .nil) (newNonempty : new ≠ .nil)
    (pc : s.pc = 0) (cursor : s.ptr 0 = root new) (saved : s.ptr 6 = root old)
    (rootReg : s.ptr 1 = root (plug cs old)) :
    ∃ t time, Executes reconnect s t time ∧ time ≤ 7 ∧ ReconnectResult s cs new t := by
  obtain ⟨t, ⟨time, run, bound⟩, result⟩ := reconnect_context_of_steps
    (P := fun t => ∃ time, Executes reconnect s t time ∧ time ≤ 7)
    h s cs old new rep distinct newRep newDistinct same frame oldNonempty newNonempty
    cursor saved rootReg
    (fun node read parent =>
      let ⟨t, run, rest⟩ := reconnect_root s node pc read parent
      ⟨t, ⟨5, run, by decide⟩, rest⟩)
    (fun node par a read parent lookup attached =>
      let ⟨t, field, run, rest⟩ := reconnect_child s node par a pc read parent lookup attached
      ⟨t, field, ⟨7, run, le_rfl⟩, rest⟩)
  exact ⟨t, time, run, bound, result⟩

end Cslib.DataStructure.SearchTree.PointerMachine
