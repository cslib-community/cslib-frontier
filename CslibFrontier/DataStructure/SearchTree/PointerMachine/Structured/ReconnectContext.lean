/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Reconnect
import CslibFrontier.DataStructure.SearchTree.PointerMachine.Child

/-!
# Reconnecting a changed focus inside its context, for the structured program

After a focus of a linked tree is replaced by a nonempty tree with the same addresses,
`Structured.reconnect` restores the representation of the whole tree and root register, with the
postcondition `ReconnectResult`. Separation follows from the original tree's distinct addresses
and the preserved footprint.

## Main definitions

* `ReconnectResult`: whole-tree and register guarantees after reconnecting a changed focus.

## Main results

* `Structured.reconnect_context`: reconnection takes at most eight instructions.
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

namespace Structured

/-- Reattach a nonempty replacement with the original focus's footprint. Every hypothesis
about the changed heap is local to the focus; the whole-tree conclusion is proved by the
program. The root case takes four instructions and a proper ancestor at most eight. -/
theorem reconnect_context (h : List (Record M (layout extra regs)))
    (s : State M (layout extra regs)) (cs : List (Frame M extra))
    (old new : BinaryTree (Label M extra))
    (rep : Represents h none (plug cs old)) (distinct : AddressesDistinct (plug cs old))
    (newRep : Represents s.heap (contextParent cs) new) (newDistinct : AddressesDistinct new)
    (same : addresses new = addresses old)
    (frame : ∀ a, a ∉ addresses old → s.heap[a]? = h[a]?)
    (_oldNonempty : old ≠ .nil) (newNonempty : new ≠ .nil)
    (cursor : s.ptr 0 = root new) (saved : s.ptr 6 = root old)
    (rootReg : s.ptr 1 = root (plug cs old)) :
    ∃ t, ExecWithin reconnect s t 8 ∧ ReconnectResult s cs new t := by
  cases new with
  | nil => exact (newNonempty rfl).elim
  | node a l r =>
    have read : s.deref 0 = some (record (root l) (root r) (contextParent cs) a) := by
      simpa [State.deref, cursor, root] using newRep.1
    cases cs with
    | nil =>
      obtain ⟨t, run, heap, data, rt, ptr⟩ := reconnect_root s _ read rfl
      exact ⟨t, run.mono (by omega), by simpa only [heap, plug, contextParent] using newRep,
        newDistinct, rt.trans cursor,
        ptr 0 (by simp [layout]) (by simp [layout]) (by simp [layout]),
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
      have parentRead : s.heap[label.address]? = some par :=
        (frame _ no).trans ((represents_nodeAt_iff ..).mp localRep).1
      have oldRootNe : root sibling ≠ root old := by
        cases old with
        | nil => exact (Finset.notMem_empty a.address (same.le (root_mem_addresses rfl))).elim
        | node o ol or =>
          exact fun eq =>
            Finset.disjoint_left.mp dis (root_mem_addresses rfl) (root_mem_addresses eq)
      have attached : par.ptr 0 = s.ptr 6 ∨ par.ptr 1 = s.ptr 6 := by
        cases right <;> simp [par, record, saved]
      obtain ⟨t, field, run, choice, selected, heap, data, ptr⟩ :=
        reconnect_child s _ par label.address read rfl parentRead attached
      have selectedField : field = if right then 1 else 0 := by
        rcases choice with rfl | rfl <;> cases right <;>
          first | rfl | exact (oldRootNe (by simpa [par, record, saved] using selected)).elim
      obtain ⟨parentRep, parentDistinct, exterior⟩ := replaceChild right h s.heap label old
        (.node a l r) sibling (contextParent cs) localRep localDistinct newRep newDistinct
        (by simpa only [same] using no) (by simpa only [same] using dis) frame
      refine ⟨t, run, ⟨?_,
        hplug _ ▸ distinct.plug parentDistinct (by simp only [nodeAt_addresses, same]), ?_,
        ptr 0 (by simp [layout]) (by simp [layout]) (by simp [layout]), data, by simp [heap],
        fun i _ h2 h3 h5 => ptr i h2 h3 h5, fun b f => ?_⟩⟩
      · rw [hplug, heap, selectedField, cursor]
        exact rep.plug_of_frame distinct parentRep (by simp) exterior
      · rw [ptr 1 (by simp [layout]) (by simp [layout]) (by simp [layout]), rootReg, hplug]
        exact root_plug_congr cs (by simp)
      · by_cases hb : label.address = b
        · simp [heap, hb, List.getElem?_modify_eq, Option.map_map, Function.comp_def]
        · rw [heap, List.getElem?_modify_ne _ _ hb]

end Structured

end Cslib.DataStructure.SearchTree.PointerMachine
