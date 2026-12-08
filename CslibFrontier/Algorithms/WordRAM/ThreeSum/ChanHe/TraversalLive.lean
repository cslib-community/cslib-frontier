/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalAdmitted
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalEmissionFrame
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalStackFrame
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalStep

/-!
# Complete live transitions of the native Chan–He worklist

One transition executes the seven pops, both complete modulus searches, all three actual
histogram/packing calls, output delivery and the three reversed child pushes. Its invariant
preserves exact existing-node output, live arrays, the actual prime bitmap, and the space
reservations paid for by the strictly decreasing work measure.

## Main results

* `live_transition`: complete actual native body execution and full invariant preservation.

These native composition and invariant proofs are original.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)

/-- Execute and verify the whole live native worklist transition. -/
theorem live_transition {a : Arena} {w : ℕ} {target : List Node}
    (e : Entry) (es : List Entry) (ns : List (ℕ × Node)) (x : Data 128)
    (ha : a.Separated) (hw : a.Ready w) (h2 : Fits (w + 2) 2)
    (hcap : Fits (w + 2) (a.stack + a.capacity))
    (h : (Cursor.mk (e :: es) ns).Invariant a w target x)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0) :
    ∃ (s : Cursor) (y : Data 128),
      ExecWithin (w + 2) body x y (visitTime a.n a.m a.N + 314) ∧
      s.Invariant a w target y ∧ s.work < (Cursor.mk (e :: es) ns).work := by
  obtain ⟨p, hp, hstack, hl, hframe, hpr⟩ := pop_entry x e es h2 hcap h.stack
  obtain ⟨ph, pc, hc, frame, -, oldStored, oldEnds, oldBitmap, hfloor⟩ :=
    Arena.preserved_of_stack_frame x p ha h.controls h.bitmap h.stored h.around h.ends h.floor
      hframe (fun i hi hi' => hpr i (Or.inl hi') (Or.inr hi))
  replace pc : p.regs outputCount = ns.length := pc.trans h.count
  have oldOutput : StoredNodes a.U a.N a.table ns p.mem :=
    h.output.of_arena_frame ha (fun i => (h.outputBounds i).1) hframe
  have oldBounds (i : Fin ns.length) :
      a.floor ≤ ns[i.val].1 ∧ ns[i.val].1 + 4 * a.N ≤ p.regs heap := ph ▸ h.outputBounds i
  have htable : a.table + ns.length < a.floor := by
    have hb := h.tableBudget; have := ha.2.2.1
    have : 1 ≤ (Cursor.mk (e :: es) ns).work := Nat.le_add_right_of_le (Math.work_pos e.fuel)
    change ns.length + (Cursor.mk (e :: es) ns).work ≤ a.outputCapacity at hb; omega
  have htablep : p.regs outputs + p.regs outputCount < a.floor := by
    rw [hc.2.2.2.2.2.2.1, pc]; exact htable
  obtain ⟨v, hv₀, ⟨em⟩⟩ := emit_admitted true p e ha hw hc hl (h.valid e (by simp))
    (oldStored e (by simp)) oldBitmap hfloor (ph ▸ (Nat.le_add_right _ _).trans h.heapBudget)
    (oldEnds e (by simp)) (fun _ => by omega)
  have hv : ExecWithin (w + 2) visit p v (visitTime a.n a.m a.N) := by simpa using hv₀
  let s : Cursor := ⟨em.children ++ es, ns ++ [((recordLayout p em.M).packed,
    e.task.node (Nat.primesLE a.m) a.Λ)]⟩
  obtain ⟨hdec, depth, capacity, newValid, newAround, houtputStep, hheapBudget⟩ :=
    em.worklist_step ha hc hl hf hn h.depth h.valid h.around hfloor (ph ▸ h.heapBudget)
  have vcontrols := em.controls hc
  have vstack := em.stack ha hc (hv.bounded (hp.bounded h.bounded))
    (es.flatMap Entry.words) hstack (by have := ha.2.1; have := ha.2.2.1; omega)
  obtain ⟨y, hy, hystack, hyframe, hyr⟩ := pushChildren_exec v (es.flatMap Entry.words)
    (hv.bounded (hp.bounded h.bounded)) vcontrols.2.2.2.2.2.2.2.2.2.2 h2 hcap vstack capacity
  have yreg (i : Fin 128) (hi : 71 ≤ i.val) (hi' : i.val < 96) :
      y.regs i = v.regs i := hyr i (Or.inl ⟨hi, hi'⟩)
  have ylow (q' : ℕ) (hq' : q' < a.stack) : y.mem q' = p.mem q' :=
    (a.stack_frame hyframe q' (.inl hq')).trans (em.prefix_preserved q'
      (by have := ha.2.1; have := ha.2.2.1; omega)
      (by have := ha.2.1; have := hc.2.2.2.2.2.2.1; omega))
  have hbody := body_live hp hl hc.2.2.2.2.2.2.2.2.2.1 hf hn hv hy
  have newStored : ∀ d ∈ s.pending, d.Stored v.mem := fun d hd =>
    (List.mem_append.mp hd).elim
      (em.children_stored (em.stored ha hc (oldStored e (by simp)) (h.around e (by simp))
        (oldEnds e (by simp)) htablep) d)
      fun hd => em.stored ha hc (oldStored d (.tail e hd)) (h.around d (.tail e hd))
        (oldEnds d (.tail e hd)) htablep
  have newEnds : ∀ d ∈ s.pending, ∀ j, d.source j + (d.data j).length ≤ v.regs heap :=
    fun d hd j => (List.mem_append.mp hd).elim (em.children_ends hl (oldEnds e (by simp)) d · j)
      fun hd => (oldEnds d (.tail e hd) j).trans em.heap_mono
  have yh : y.regs heap = v.regs heap := yreg _ (by decide) (by decide)
  have newBounds (i : Fin s.emitted.length) :
      a.floor ≤ s.emitted[i.val].1 ∧ s.emitted[i.val].1 + 4 * a.N ≤ y.regs heap := by
    rw [yh, em.heap_eq]
    by_cases hi : i.val < ns.length
    · simp only [s, List.getElem_append_left hi]
      exact ⟨(oldBounds ⟨i.val, hi⟩).1, (oldBounds ⟨i.val, hi⟩).2.trans (em.heap_eq ▸ em.heap_mono)⟩
    · have he : i.val = ns.length := by
        have := i.isLt; simp only [s, List.length_append, List.length_singleton] at this; omega
      simp only [s, he, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
        NodePacking.Layout.packed, NodePacking.Layout.endpoint, NodePacking.Layout.hist,
        NodePacking.Layout.scratch, recordLayout]
      have := hc.2.2.2.1; omega
  refine ⟨s, y, hbody, ?_, by dsimp [Cursor.work, s]; omega⟩
  refine ⟨hbody.bounded h.bounded, vcontrols.of_regs_71_96 yreg,
    fun q hq => (ylow _ (by have := ha.1; omega)).trans (oldBitmap q hq),
    by simpa only [s, em.children_words hl, List.flatMap_append, List.append_assoc] using hystack,
    depth, newValid, fun d hd => (newStored d hd).of_arena_frame ha (newAround d hd) hyframe,
    newAround, fun d hd j => yh.symm ▸ newEnds d hd j, yh.symm ▸ hfloor.trans em.heap_mono,
    yh.symm ▸ hheapBudget _ em.heap_eq.le,
    by rw [yreg outputCount (by decide) (by decide), em.count, pc]; simp [s],
    by have hb := h.tableBudget
       simp only [Cursor.work, s, List.length_append, List.length_singleton] at hb ⊢; omega,
    (em.output hc ns oldOutput pc oldBounds htable hfloor).of_arena_frame ha
      (fun i => (newBounds i).1) hyframe,
    newBounds,
    by change (ns ++ [(_, _)]).map Prod.snd ++ _ = target
       rw [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append,
         ← houtputStep]
       exact h.exactOutput,
    fun q hq => (ylow q hq).trans ((frame q (.inl hq)).trans (h.protectedMemory q hq))⟩

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal
