/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalEmission
public import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.StrideOmega

/-!
# Worklist transitions, bounded loop, and complete native Chan–He root traversal

This module assembles the complete execution proof for `oneRoot`: stack-only frame preservation
(`Arena.preserved_of_stack_frame`), native branch dispatch (`body_skip`, `body_live`), skipped
and live worklist transitions (`skip_transition`, `live_transition`), bounded loop termination
(`transition`, `loop_exec`), shared root initialization (`initializeRoot`,
`initializeRoot_exec`), and complete native root traversal (`RootInput`, `root_exec`).

## Main definitions

* `initializeRoot`: shared four-instruction setup and seven-word root push.
* `RootInput`: concrete native array, metadata, and disjoint-memory obligations of a root call.

## Main results

* `Arena.stack_frame`, `Entry.Stored.of_arena_frame`, `StoredNodes.of_arena_frame`,
  `Arena.preserved_of_stack_frame`: worklist facts surviving a stack-only native step.
* `body_skip`, `body_live`: actual pop and branch dispatch for skipped and live entries.
* `skip_transition`, `live_transition`, `transition`: single-step invariant preservation.
* `loop_exec`: complete actual native loop terminating with exact finite node output.
* `initializeRoot_exec`: charged root initialization and root-stack readback.
* `root_exec`: complete actual native root execution with exact output and charged bound.

These native composition, frame, and invariant proofs are original.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)

/-! ### Worklist facts surviving a stack-only native step -/

/-- A step that modifies only the reserved native stack leaves memory outside
`[a.stack, a.stack + a.capacity)` unchanged. -/
theorem Arena.stack_frame (a : Arena) {mem₁ mem₂ : ℕ → ℕ}
    (hframe : Modifies (WordStack.footprint a.stack a.capacity) mem₁ mem₂) (q : ℕ)
    (hq : q < a.stack ∨ a.stack + a.capacity ≤ q) : mem₂ q = mem₁ q := by
  apply hframe
  simp only [WordStack.footprint, Block.mem_footprint, Block.Owns]
  omega

/-- An entry whose arrays avoid `[a.stack, a.floor)` retains its readback across a stack-only
memory modification. -/
theorem Entry.Stored.of_arena_frame {a : Arena} {e : Entry} {mem₁ mem₂ : ℕ → ℕ}
    (hs : e.Stored mem₁) (ha : a.Separated) (har : e.Around a.stack (a.floor - a.stack))
    (hframe : Modifies (WordStack.footprint a.stack a.capacity) mem₁ mem₂) :
    e.Stored mem₂ :=
  hs.of_stack_frame (har.mono_capacity ha.capacity_le_gap) hframe

/-- Emitted pointer-table entries and packed node arrays above `a.floor` retain their readback
across a stack-only memory modification. -/
theorem StoredNodes.of_arena_frame {a : Arena} {ns : List (ℕ × Node)} {mem₁ mem₂ : ℕ → ℕ}
    (ho : StoredNodes a.U a.N a.table ns mem₁) (ha : a.Separated)
    (hb : ∀ i : Fin ns.length, a.floor ≤ ns[i.val].1)
    (hframe : Modifies (WordStack.footprint a.stack a.capacity) mem₁ mem₂) :
    StoredNodes a.U a.N a.table ns mem₂ := by
  refine ho.congr (fun q _ _ => a.stack_frame hframe q (Or.inr (by have := ha.2.1; omega)))
    fun i _ _ => a.stack_frame hframe _ (Or.inr ?_)
  have hi := hb i
  have ht := ha.2.1
  have hf := ha.2.2.1
  omega

/-- A step that changes memory only inside the reserved native stack and keeps the persistent
caller registers `71`–`95` preserves the worklist facts shared by the catalogue and visitor
cursors. For the entries `es`, the conclusions are, in order:

* the heap pointer and output count are unchanged;
* the caller controls still hold;
* memory below the stack and above its reserved interval is unchanged;
* the reserved stack fits inside the gap below the heap floor;
* each entry keeps its exact readback;
* each entry still lies below the fresh heap;
* the prime bitmap is still represented;
* the heap pointer stays above the floor. -/
theorem Arena.preserved_of_stack_frame {a : Arena} {es : List Entry} (x y : Data 128)
    (ha : a.Separated) (hc : a.Controls x) (hb : a.Bitmap x.mem)
    (hs : ∀ d ∈ es, d.Stored x.mem) (har : ∀ d ∈ es, d.Around a.stack (a.floor - a.stack))
    (hen : ∀ d ∈ es, ∀ j, d.source j + (d.data j).length ≤ x.regs heap)
    (hfl : a.floor ≤ x.regs heap)
    (hframe : Modifies (WordStack.footprint a.stack a.capacity) x.mem y.mem)
    (hregs : ∀ i : Fin 128, 71 ≤ i.val → i.val < 96 → y.regs i = x.regs i) :
    y.regs heap = x.regs heap ∧ y.regs outputCount = x.regs outputCount ∧ a.Controls y ∧
      (∀ q, q < a.stack ∨ a.stack + a.capacity ≤ q → y.mem q = x.mem q) ∧
      a.capacity ≤ a.floor - a.stack ∧ (∀ d ∈ es, d.Stored y.mem) ∧
      (∀ d ∈ es, ∀ j, d.source j + (d.data j).length ≤ y.regs heap) ∧
      a.Bitmap y.mem ∧ a.floor ≤ y.regs heap := by
  have hheap : y.regs heap = x.regs heap := hregs _ (by decide) (by decide)
  have hmem := a.stack_frame hframe
  exact ⟨hheap, hregs _ (by decide) (by decide), hc.of_regs_71_96 hregs, hmem,
    ha.capacity_le_gap, fun d hd => (hs d hd).of_arena_frame ha (har d hd) hframe,
    fun d hd j => hheap ▸ hen d hd j,
    fun q hq => (hmem _ (Or.inl (by have := ha.1; omega))).trans (hb q hq), hheap ▸ hfl⟩

/-! ### Native dispatch after popping a Chan–He entry -/

/-- A zero fuel or length skips the live-node continuation in at most eight instructions. -/
theorem dispatch_skip {w r : ℕ} (bank : Fin 128 → Fin r) (live : Code .standard r)
    {y : Data r} {e : Entry} (hl : e.Loaded (y.comap bank)) (hz : y.regs (bank zero) = 0)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    ExecWithin w (dispatch bank live) y y 8 := by
  have idle : Exec (B := .standard) w (.op (.copy (bank (slot 0)) (bank (slot 0)))) y y 1 :=
    Exec.copy_self
  have pos {r n} (hr : (y.comap bank).regs r = n) (hn : n = 0) :
      (Cond.eq (bank r) (bank zero)).Holds y := hr.trans (hn.trans hz.symm)
  have neg {r n} (hr : (y.comap bank).regs r = n) (hn : n ≠ 0) :
      ¬(Cond.eq (bank r) (bank zero)).Holds y := fun hc => hn (hr.symm.trans (hc.trans hz))
  by_cases hf : e.fuel = 0
  · exact (Exec.branch_pos (pos hl.1 hf) idle).within.mono (by decide)
  by_cases h₀ : (e.data 0).length = 0
  · exact (Exec.branch_neg (neg hl.1 hf) (.branch_pos (pos (hl.2.2 0) h₀) idle)).within.mono
      (by decide)
  by_cases h₁ : (e.data 1).length = 0
  · exact (Exec.branch_neg (neg hl.1 hf) (.branch_neg (neg (hl.2.2 0) h₀)
      (.branch_pos (pos (hl.2.2 1) h₁) idle))).within.mono (by decide)
  exact (Exec.branch_neg (neg hl.1 hf) (.branch_neg (neg (hl.2.2 0) h₀)
    (.branch_neg (neg (hl.2.2 1) h₁)
      (.branch_pos (pos (hl.2.2 2) (by lia)) idle)))).within.mono (by decide)

/-- A live descriptor reaches its continuation after four native negative branches. -/
theorem dispatch_live {w r T : ℕ} (bank : Fin 128 → Fin r) {live : Code .standard r}
    {x y : Data r} {e : Entry} (hl : e.Loaded (x.comap bank)) (hz : x.regs (bank zero) = 0)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0) (h : ExecWithin w live x y T) :
    ExecWithin w (dispatch bank live) x y (T + 8) := by
  have neg {r n} (hr : (x.comap bank).regs r = n) (hn : n ≠ 0) :
      ¬(Cond.eq (bank r) (bank zero)).Holds x := fun hc => hn (hr.symm.trans (hc.trans hz))
  exact (((h.branch_neg (neg (hl.2.2 2) (hn 2))).branch_neg (neg (hl.2.2 1) (hn 1))).branch_neg
    (neg (hl.2.2 0) (hn 0))).branch_neg (neg hl.1 hf)

/-- Every skipped entry executes the actual seven-word pop and the appropriate guard path.
The resulting data is exactly the pop result; the self-copy does not change it. -/
theorem body_skip {w : ℕ} {x y : Data 128} {e : Entry}
    (hp : Exec w popFrame x y 17) (hl : e.Loaded y) (hz : y.regs zero = 0)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    ExecWithin w body x y 107 :=
  (hp.within.seq (dispatch_skip id _ hl hz hskip)).mono (by decide)

/-- A live entry takes all four native negative branches before executing the supplied actual
visit and three-push executions. The bound charges the pop and eight branch/jump steps. -/
theorem body_live {w T : ℕ} {x a b y : Data 128} {e : Entry}
    (hp : Exec w popFrame x a 17) (hl : e.Loaded a) (hz : a.regs zero = 0)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0)
    (hv : ExecWithin w visit a b T) (hc : Exec w pushChildren b y 66) :
    ExecWithin w body x y (T + 314) := by
  exact (hp.within.seq (dispatch_live id hl hz hf hn (hv.seq hc.within))).mono (by lia)

/-! ### Complete skipped transitions of the native worklist -/

/-- Popping a skipped entry executes the complete native body and preserves every part of the
worklist invariant, including exact output, all live memory and concrete space reservations. -/
theorem skip_transition {a : Arena} {w : ℕ} {target : List Node}
    (e : Entry) (es : List Entry) (ns : List (ℕ × Node)) (x : Data 128)
    (ha : a.Separated)
    (hcap : Fits (w + 2) (a.stack + a.capacity))
    (h : (Cursor.mk (e :: es) ns).Invariant a w target x)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    ∃ y, ExecWithin (w + 2) body x y 107 ∧
      (Cursor.mk es ns).Invariant a w target y ∧
      (Cursor.mk es ns).work < (Cursor.mk (e :: es) ns).work := by
  obtain ⟨y, hy, hstack, hloaded, hframe, hp⟩ := pop_entry x e es hcap h.stack
  obtain ⟨hheap, hcount, hcontrols, hmem, -, hstored, hends, hbitmap, hfloor⟩ :=
    Arena.preserved_of_stack_frame x y ha h.controls h.bitmap h.stored h.around h.ends h.floor
      hframe (fun i hi hi' => hp i (Or.inl hi') (Or.inr hi))
  have hbody := body_skip hy hloaded hcontrols.2.2.2.2.2.2.2.2.2.1 hskip
  have hstep := Entry.step_of_skip (Nat.primesLE a.m) a.Λ e es hskip
  have hdec := Math.potential_step (Nat.primesLE a.m) a.Λ e.task (es.map Entry.task)
  rw [hstep] at hdec
  change (Cursor.mk es ns).work + 1 ≤ (Cursor.mk (e :: es) ns).work at hdec
  refine ⟨y, hbody, ⟨hbody.bounded h.bounded, hcontrols, hbitmap, hstack, h.depth.2,
    fun d hd => h.valid d (List.mem_cons_of_mem e hd),
    fun d hd => hstored d (List.mem_cons_of_mem e hd),
    fun d hd => h.around d (List.mem_cons_of_mem e hd),
    fun d hd => hends d (List.mem_cons_of_mem e hd), hfloor, ?_, hcount.trans h.count, ?_,
    h.output.of_arena_frame ha (fun i => (h.outputBounds i).1) hframe,
    fun i => hheap ▸ h.outputBounds i, ?_,
    fun p hp => (hmem p (Or.inl hp)).trans (h.protectedMemory p hp)⟩, by omega⟩
  · rw [hheap]
    stride_omega [h.heapBudget]
  · have hb : ns.length + (Cursor.mk (e :: es) ns).work ≤ a.outputCapacity := h.tableBudget
    change ns.length + (Cursor.mk es ns).work ≤ a.outputCapacity
    omega
  · have he := Math.output_step (Nat.primesLE a.m) a.Λ e.task (es.map Entry.task)
    rw [hstep] at he
    simp only [Option.toList_none, List.nil_append] at he
    simpa only [Cursor.pending, Cursor.emitted, List.map_cons, he] using h.exactOutput

/-! ### Complete live transitions of the native Chan–He worklist -/

/-- Execute and verify the whole live native worklist transition. -/
theorem live_transition {a : Arena} {w : ℕ} {target : List Node}
    (e : Entry) (es : List Entry) (ns : List (ℕ × Node)) (x : Data 128)
    (ha : a.Separated) (hw : a.Ready w)
    (hcap : Fits (w + 2) (a.stack + a.capacity))
    (h : (Cursor.mk (e :: es) ns).Invariant a w target x)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0) :
    ∃ (s : Cursor) (y : Data 128),
      ExecWithin (w + 2) body x y (visitTime a.n a.m a.N + 314) ∧
      s.Invariant a w target y ∧ s.work < (Cursor.mk (e :: es) ns).work := by
  obtain ⟨p, hp, hstack, hl, hframe, hpr⟩ := pop_entry x e es hcap h.stack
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
    (hv.bounded (hp.bounded h.bounded)) vcontrols.2.2.2.2.2.2.2.2.2.2 hcap vstack capacity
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

/-! ### Complete bounded native Chan–He worklist loop -/

/-- Every actual live loop header admits a native body execution with the same finite program. -/
theorem transition {a : Arena} {w : ℕ} {target : List Node}
    (ha : a.Separated) (hw : a.Ready w)
    (hcap : Fits (w + 2) (a.stack + a.capacity)) (s : Cursor) (x : Data 128)
    (h : s.Invariant a w target x) (hc : (Cond.lt zero (registers WordStack.len)).Holds x) :
    ∃ (s' : Cursor) (y : Data 128),
      ExecWithin (w + 2) body x y (visitTime a.n a.m a.N + 314) ∧
      s'.Invariant a w target y ∧ s'.work < s.work := by
  rcases s with ⟨pending, ns⟩
  cases pending with
  | nil => exact (h.nonempty hc rfl).elim
  | cons e es =>
    by_cases hs : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
        (e.data 1).length = 0 ∨ (e.data 2).length = 0
    · obtain ⟨y, hy, hi, hd⟩ := skip_transition e es ns x ha hcap h hs
      exact ⟨⟨es, ns⟩, y, hy.mono (by omega), hi, hd⟩
    · apply live_transition e es ns x ha hw hcap h
      · intro he
        exact hs (Or.inl he)
      · intro j
        fin_cases j
        · exact fun he => hs (Or.inr (Or.inl he))
        · exact fun he => hs (Or.inr (Or.inr (Or.inl he)))
        · exact fun he => hs (Or.inr (Or.inr (Or.inr he)))

/-- Execute the complete actual native loop. Every call and fit is discharged by `transition`;
the final emitted list equals the entire target, with exact pointer and packed-array readback. -/
theorem loop_exec {a : Arena} {w : ℕ} {target : List Node}
    (ha : a.Separated) (hw : a.Ready w)
    (hcap : Fits (w + 2) (a.stack + a.capacity)) (s : Cursor) (x : Data 128)
    (h : s.Invariant a w target x) :
    ∃ (ns : List (ℕ × Node)) (y : Data 128),
      ExecWithin (w + 2) loop x y (s.work * (visitTime a.n a.m a.N + 316) + 2) ∧
      (Cursor.mk [] ns).Invariant a w target y ∧ ns.map Prod.snd = target := by
  obtain ⟨s', y, he, hi, hexit⟩ := ExecWithin.loop_invariant_state
    (fun s x => s.Invariant a w target x) Cursor.work
    (transition ha hw hcap) h
  obtain ⟨hp, hout⟩ := hi.finished hexit
  refine ⟨s'.emitted, y, ?_, ?_, hout⟩
  · simpa only [loop, Nat.add_assoc, Nat.reduceAdd] using he
  · cases s' with
    | mk pending ns =>
      change pending = [] at hp
      subst pending
      exact hi

/-! ### Shared native initialization of a Chan–He root -/

/-- The common four-instruction setup and actual seven-word push. -/
@[expose] def initializeRoot : Code .standard 128 :=
  let ptr := registers WordStack.ptr
  let len := registers WordStack.len
  .seq (ram[ zero ← #0; one ← #1; ptr ← stackBase; len ← #0 ]) pushFrame

/-- Initialize the existing stack from an actual loaded descriptor, preserving every register
outside the stack dispatcher and changing memory only in its reserved footprint. -/
theorem initializeRoot_exec {a : Arena} {w : ℕ} (x : Data 128) (e : Entry)
    (hx : x.Bounded w) (hc : a.Controls x) (hl : e.Loaded x)
    (hcap : Fits w (a.stack + a.capacity)) (hcapacity : 7 ≤ a.capacity) :
    ∃ b, Exec w initializeRoot x b 21 ∧
      WordStack.Rep w a.stack a.capacity e.words (b.comap registers) ∧
      a.Controls b ∧ Modifies (WordStack.footprint a.stack a.capacity) x.mem b.mem ∧
      ∀ i, Outside i → b.regs i = x.regs i := by
  let p := (((x.set zero 0).set one 1).set (registers WordStack.ptr) (x.regs stackBase)).set
    (registers WordStack.len) 0
  let ptr := registers WordStack.ptr
  let len := registers WordStack.len
  have hp : Exec (B := .standard) w
      (ram[ zero ← #0; one ← #1; ptr ← stackBase; len ← #0 ]) x p 4 := by
    dsimp only [p, ptr, len]
    wram_exec *
  have pmeta (i : Fin 128) (hi : Outside i) : p.regs i = x.regs i := by
    have hne (j : Fin 9) : i ≠ registers j := by
      intro he
      have hv := congrArg Fin.val he
      dsimp only [registers] at hv
      rcases hi with hi | hi <;> omega
    by_cases hz : i = zero
    · subst i
      wram_simp [p, hc.2.2.2.2.2.2.2.2.2.1]
    · by_cases ho : i = one
      · subst i
        wram_simp [p, hc.2.2.2.2.2.2.2.2.2.2]
      · wram_simp [p, hne WordStack.len, hne WordStack.ptr, ho, hz]
  have ploaded : e.Loaded p := ⟨(pmeta _ (Or.inl (by decide))).trans hl.1,
    fun j => (pmeta _ (Or.inl (by dsimp [arraySource, slot]; omega))).trans (hl.2.1 j),
    fun j => (pmeta _ (Or.inl (by dsimp [arrayLength, slot]; omega))).trans (hl.2.2 j)⟩
  have pstack : WordStack.Rep w a.stack a.capacity [] (p.comap registers) :=
    ⟨⟨fun i => (hp.bounded hx).1 (registers i), (hp.bounded hx).2⟩,
      by wram_simp [p, Data.comap, Function.comp_apply, registers, WordStack.ptr, WordStack.len,
        hc.2.2.2.2.2.2.2.1],
      by wram_simp [p, Data.comap, Function.comp_apply, registers, WordStack.ptr, WordStack.len,
        List.length_nil],
      Nat.zero_le _, fun i => Fin.elim0 i⟩
  obtain ⟨b, hb, hs, hf, hr⟩ := pushFrame_exec p [] hcap pstack
    (fun i => (hp.bounded hx).1 (slot i)) (by simpa only [List.length_nil] using hcapacity)
  have bm (i : Fin 128) (hi : Outside i) : b.regs i = x.regs i :=
    (hr i hi).trans (pmeta i hi)
  refine ⟨b, hp.seq hb, ?_, hc.of_regs_71_96 (fun i _ hi => bm i (Or.inl hi)), hf, bm⟩
  simpa only [Entry.loaded_words ploaded, List.append_nil] using hs

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)

/-! ### Complete native Chan–He traversal from a supplied root -/

/-- Concrete caller obligations before the complete native root program initializes its stack. -/
structure RootInput (a : Arena) (w : ℕ) (e : Entry) (ns : List (ℕ × Node))
    (x : Data 128) : Prop where
  /-- Initial actual words fit. -/
  bounded : x.Bounded (w + 2)
  /-- Persistent caller metadata. -/
  controls : a.Controls x
  /-- Exact root register metadata. -/
  loaded : e.Loaded x
  /-- Exact root data readback. -/
  stored : e.Stored x.mem
  /-- Duplicate-free existing three-set admissibility. -/
  valid : e.Valid a.n a.U
  /-- The actual prime bitmap is ready. -/
  bitmap : a.Bitmap x.mem
  /-- Original arrays avoid the complete reserved stack and output-table gap. -/
  around : e.Around a.stack (a.floor - a.stack)
  /-- All root arrays end below the fresh allocation. -/
  ends : ∀ j, e.source j + (e.data j).length ≤ x.regs heap
  /-- The supplied fuel agrees with the fixed stack reservation. -/
  fuel : e.fuel = a.fuel
  /-- The initial fresh allocation lies above the reserved gap. -/
  floor : a.floor ≤ x.regs heap
  /-- The full tree's transitions reserve sufficient fresh memory. -/
  heapBudget : x.regs heap + Math.work e.fuel * allocationSize a.n a.m a.N ≤ a.ceiling
  /-- Actual accumulated output count. -/
  count : x.regs outputCount = ns.length
  /-- The full tree's transitions reserve sufficient output-pointer cells. -/
  tableBudget : ns.length + Math.work e.fuel ≤ a.outputCapacity
  /-- Existing output retains its exact native readback. -/
  output : StoredNodes a.U a.N a.table ns x.mem
  /-- Existing packed arrays lie above the gap and below the fresh allocation. -/
  outputBounds : ∀ i : Fin ns.length,
    a.floor ≤ ns[i.val].1 ∧ ns[i.val].1 + 4 * a.N ≤ x.regs heap
  /-- The entire frontend prefix is available. -/
  protectedMemory : ∀ p < a.stack, x.mem p = a.retained p

/-- Execute the fixed complete native root program. There are no supplied kernel executions:
all calls are proved from the actual arrays, bitmap, finite bounds and one signed envelope.
The caller chooses `m`, `Λ` and fuel. Setting `m = mPar n U`, `Λ = labelBits U` and
`e.fuel = fuel n` makes `e.task.output (Nat.primesLE a.m) a.Λ` the existing Chan–He
`reduction n U` of the root sets; the initialized-input bridge is in `PreprocessingEntries`. -/
theorem root_exec {a : Arena} {w : ℕ} (e : Entry) (ns : List (ℕ × Node)) (x : Data 128)
    (ha : a.Separated) (hw : a.Ready w) (h : RootInput a w e ns x) :
    ∃ (out : List (ℕ × Node)) (y : Data 128),
      ExecWithin (w + 2) oneRoot x y (rootTime e.fuel a.n a.m a.N) ∧
      (Cursor.mk [] out).Invariant a w
        (ns.map Prod.snd ++ e.task.output (Nat.primesLE a.m) a.Λ) y ∧
      out.map Prod.snd = ns.map Prod.snd ++ e.task.output (Nat.primesLE a.m) a.Λ ∧
      (∀ p < a.stack, y.mem p = x.mem p) ∧
      ∀ i : Fin 128, 109 ≤ i.val → y.regs i = x.regs i := by
  have hunsigned := Signed.unsigned_fits_of_signed hw.2.2
  have hsum := envelope_ge_sum a.ceiling a.n a.m a.Λ a.U a.N
  have hcap : Fits (w + 2) (a.stack + a.capacity) := hunsigned.of_le (by
    have := h.heapBudget; have := h.floor; have := ha.2.1; have := ha.2.2.1; omega)
  obtain ⟨b, hinit, hstack, bcontrols, hframe, hbr⟩ :=
    initializeRoot_exec x e h.bounded h.controls h.loaded hcap (by have := ha.2.2.2; omega)
  obtain ⟨bheap, bcount, -, bframe, -, bstored, bends, bbitmap, bfloor⟩ :=
    Arena.preserved_of_stack_frame (es := [e]) x b ha h.controls h.bitmap
      (List.forall_mem_singleton.mpr h.stored) (List.forall_mem_singleton.mpr h.around)
      (List.forall_mem_singleton.mpr h.ends) h.floor hframe (fun _ _ hi => hbr _ (Or.inl hi))
  let s : Cursor := ⟨[e], ns⟩
  have work : s.work = Math.work e.fuel := by
    simp only [s, Cursor.work, List.map_cons, List.map_nil, Math.potential, List.sum_cons,
      List.sum_nil, Nat.add_zero, Entry.task]
  have hi : s.Invariant a w
      (ns.map Prod.snd ++ e.task.output (Nat.primesLE a.m) a.Λ) b := by
    refine ⟨hinit.bounded h.bounded, bcontrols, bbitmap, ?_,
      h.fuel ▸ Math.bounded_singleton e.task, List.forall_mem_singleton.mpr h.valid, bstored,
      List.forall_mem_singleton.mpr h.around, bends, bfloor, ?_, bcount.trans h.count,
      work.symm ▸ h.tableBudget, h.output.of_arena_frame ha (fun i => (h.outputBounds i).1) hframe,
      fun i => bheap ▸ h.outputBounds i, ?_,
      fun q hq => (bframe q (Or.inl hq)).trans (h.protectedMemory q hq)⟩
    · simpa only [s, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hstack
    · rw [bheap, work]; exact h.heapBudget
    · simp only [s, List.map_cons, List.map_nil, Math.output, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  obtain ⟨out, y, he, hfinal, hout⟩ := loop_exec ha hw hcap s b hi
  have hexec : ExecWithin (w + 2) oneRoot x y (rootTime e.fuel a.n a.m a.N) := by
    have hc := ExecWithin.seq_assoc.mp (hinit.within.seq he)
    exact hc.mono (by rw [work]; dsimp only [rootTime]; omega)
  exact ⟨out, y, hexec, hfinal, hout,
    fun q hq => (hfinal.protectedMemory q hq).trans (h.protectedMemory q hq).symm,
    fun i hi => hexec.regs_eq (oneRoot_preserves i hi)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end
