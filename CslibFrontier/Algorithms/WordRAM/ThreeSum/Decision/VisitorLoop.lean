/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.VisitorInvariant
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Sequence

/-!
# Tail release, live transitions, worklist loop and root traversal for the Chan–He visitor

After the actual Convolution consumer returns, one native copy moves the committed frontier to the
packed pointer. Every live heavy child and pending ancestor column ends before this pointer, so
the packed, residue and histogram tail can be overwritten by the next native node while heavy
arrays and the shared reserved gap stay live. No total-space or touched-high-water bound for
arbitrary callee scratch is asserted here.

Each live transition executes actual popping, local node construction, the certified solver, one
packed-tail release and three child pushes. The native worklist loop executes every pending
descriptor, paying traversal work on every descriptor and solver work only for emitted nodes.
Stack initialization and the seven-word root push then enter the loop to consume one complete
root in exact preorder under a caller-supplied local allocation ceiling.

## Main definitions

* `releaseState`: the actual one-copy tail-release result in the full caller register bank.
* `RootInput`: actual descriptor, live memory and resource obligations before stack initialization.

## Main results

* `exec_releasePacked`, `release_frontier`, `release_children_ends`: packed-tail release lemmas.
* `live_transition`, `transition`, `loop_exec`: complete live step and charged worklist loop.
* `oneRoot_preserves`, `root_exec`: saved-register preservation and complete root execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)
open ChanHe.Traversal

/-- Exact full-bank state after copying the consumed packed pointer to the heap register. -/
@[expose] def releaseState {r : ℕ} (v : Data (registerCount r)) : Data (registerCount r) :=
  v.set (preprocessingRegisters r heap) (v.regs (preprocessingRegisters r packed))

/-- The released pointer is already actual metadata; copying it costs one native instruction. -/
theorem exec_releasePacked {r w : ℕ} (v : Data (registerCount r)) :
    Exec w releasePacked v (releaseState v) 1 := Exec.copy

/-- The instruction changes no memory cell. -/
theorem releaseState_mem {r : ℕ} (v : Data (registerCount r)) : (releaseState v).mem = v.mem := rfl

/-- Every register except the actual preprocessing heap is preserved. -/
theorem releaseState_regs {r : ℕ} (v : Data (registerCount r)) (i : Fin (registerCount r))
    (hi : i ≠ preprocessingRegisters r heap) : (releaseState v).regs i = v.regs i := by
  simp only [releaseState, Data.set_regs, Function.update_of_ne hi]

/-- The actual preprocessing view receives exactly the corresponding single register update. -/
theorem releaseState_pre {r : ℕ} (v : Data (registerCount r)) :
    (releaseState v).comap (preprocessingRegisters r) =
      (v.comap (preprocessingRegisters r)).set heap (v.regs (preprocessingRegisters r packed)) :=
  Data.comap_set (preprocessing_injective r) v heap _

/-- The committed allocation advances by exactly the heavy capacities and three count cells. -/
theorem release_frontier {r : ℕ} {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x q : Data 128} {v : Data (registerCount r)}
    (em : Emission Q Λ e x q false)
    (hr : ∀ i, v.regs (preprocessingRegisters r i) = q.regs i) :
    (releaseState v).regs (preprocessingRegisters r heap) = x.regs heap + 3 +
      (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) :=
  (hr packed).trans em.packedPointer

/-- Releasing a dead tail retains a monotonically advancing persistent heavy-array frontier. -/
theorem release_heap_mono {r : ℕ} {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x q : Data 128} {v : Data (registerCount r)}
    (em : Emission Q Λ e x q false)
    (hr : ∀ i, v.regs (preprocessingRegisters r i) = q.regs i) :
    x.regs heap ≤ (releaseState v).regs (preprocessingRegisters r heap) := by
  rw [release_frontier em hr]
  omega

/-- The exact discarded tail consists of the packed block, residue workspace and histogram. -/
theorem release_dead_tail {r : ℕ} {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x q : Data 128} {v : Data (registerCount r)}
    (em : Emission Q Λ e x q false)
    (hr : ∀ i, v.regs (preprocessingRegisters r i) = q.regs i) :
    v.regs (preprocessingRegisters r heap) =
      (releaseState v).regs (preprocessingRegisters r heap) +
        (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) + 4 * x.regs groups + em.M := by
  have hh : v.regs (preprocessingRegisters r heap) = (recordLayout x em.M).endpoint :=
    (hr heap).trans em.heap_eq
  rw [hh, release_frontier em hr, recordLayout_endpoint]
  omega

/-- The released frontier stays below the completed node's original allocation endpoint. -/
theorem release_heap_le {r : ℕ} {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x q : Data 128} {v : Data (registerCount r)}
    (em : Emission Q Λ e x q false)
    (hr : ∀ i, v.regs (preprocessingRegisters r i) = q.regs i) :
    (releaseState v).regs (preprocessingRegisters r heap) ≤
      v.regs (preprocessingRegisters r heap) := by
  have h := release_dead_tail em hr
  omega

/-- Every child, including unchanged parent columns, remains live below the new frontier. -/
theorem release_children_ends {r : ℕ} {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x q : Data 128} {v : Data (registerCount r)}
    (em : Emission Q Λ e x q false)
    (hr : ∀ i, v.regs (preprocessingRegisters r i) = q.regs i) (hl : e.Loaded x)
    (hend : ∀ j, e.source j + (e.data j).length ≤ x.regs heap) :
    ∀ d ∈ em.children, ∀ j, d.source j + (d.data j).length ≤
      (releaseState v).regs (preprocessingRegisters r heap) :=
  fun d hd j => (em.children_ends_packed hl hend d hd j).trans_eq
    ((hr packed).trans em.packedPointer).symm

/-- All persistent traversal controls survive; the heap is not one of those fixed parameters. -/
theorem release_controls {r : ℕ} {a : Arena} {v : Data (registerCount r)}
    (hc : a.Controls (v.comap (preprocessingRegisters r))) :
    a.Controls ((releaseState v).comap (preprocessingRegisters r)) :=
  hc.congr fun i hi => releaseState_regs v _ fun he => by
    cases preprocessing_injective r he
    norm_num [List.mem_cons, heap] at hi

/-- All child descriptor words survive the copy, including zero-length column pointers. -/
theorem release_childWords {r : ℕ} (v : Data (registerCount r)) (j : Fin 3) :
    childWords ((releaseState v).comap (preprocessingRegisters r)) j =
      childWords (v.comap (preprocessingRegisters r)) j := by
  rw [releaseState_pre]
  fin_cases j <;> rfl

/-- The entire actual stack view is unchanged, including its boundedness and concrete contents. -/
theorem release_stack {r w base capacity : ℕ} {vs : List ℕ} {v : Data (registerCount r)}
    (hs : WordStack.Rep w base capacity vs
      ((v.comap (preprocessingRegisters r)).comap registers)) :
    WordStack.Rep w base capacity vs
      (((releaseState v).comap (preprocessingRegisters r)).comap registers) := by
  rw [releaseState_pre, Data.comap_set_of_forall_ne _ _ _ (by decide)]
  exact hs

/-- Consume exactly the next preorder node and preserve the complete actual native worklist. -/
theorem live_transition {r κ n w : ℕ} {target : List Node} {a : Arena}
    (c : Host.Callee r)
    (e : Entry) (es : List Entry) (ns : List Node) (x : Data (registerCount r))
    (hw : width κ c.widthCoefficient n ≤ w + 2)
    (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w)
    (hcap : Fits (w + 2) (a.stack +
      a.capacity))
    (h : (Cursor.mk (e :: es) ns).Invariant
      a w κ n target x)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0) :
    let T := Host.callerTime (4 * a.N)
      (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
    ∃ (s : Cursor) (y : Data (registerCount r)),
      ExecWithin (w + 2) (body c.code) x y (visitTime a.n a.m a.N + 314 + T) ∧
      s.Invariant a w κ n target y ∧
      (Cursor.mk (e :: es) ns).remaining a = e.task.node (Nat.primesLE a.m) a.Λ ::
        s.remaining a ∧ s.work + 1 ≤ (Cursor.mk (e :: es) ns).work ∧
      y.regs (preprocessingRegisters r heap) = x.regs (preprocessingRegisters r heap) + 3 +
        ((e.data 0).length + (e.data 1).length + (e.data 2).length) := by
  let T := Host.callerTime (4 * a.N)
    (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
  obtain ⟨p, hp, hstack, hl, hframe, hpr, hpm⟩ := pop_entry x e es hcap h.stack
  obtain ⟨(ph : p.regs (preprocessingRegisters r heap) = x.regs (preprocessingRegisters r heap)),
      -, hc, frame, -, oldStored, oldEnds, oldBitmap, hfloor⟩ :=
    Arena.preserved_of_stack_frame _ (p.comap (preprocessingRegisters r)) ha h.controls h.bitmap
      h.stored h.around h.ends h.floor hframe (fun i hi hi' => hpr i (Or.inl hi') (Or.inr hi))
  have hbudget : p.regs (preprocessingRegisters r heap) + allocationSize a.n a.m a.N ≤
      a.ceiling := by
    have := h.heapBudget
    have hwork : 1 ≤ (Cursor.mk (e :: es) ns).work :=
      Nat.le_add_right_of_le (Math.work_pos e.fuel)
    have := Nat.mul_le_mul_right (allocationSize a.n a.m a.N) hwork
    rw [ph]; omega
  obtain ⟨q, v, hq, hv, ⟨em⟩, hvb, hva, hvr, hvm, hvf⟩ :=
    construct_consume c e p hw ha hresources hready hc hl
    (h.valid e (by simp)) (oldStored e (by simp)) oldBitmap hfloor hbudget (oldEnds e (by simp))
    ((hpr _ (Or.inr (by decide)) (Or.inr (by decide))).trans h.packedLength)
    ((hpm _).trans h.envelopeValue) ((hpm _).trans h.unit) (by rw [hpm]; exact h.boolean)
  let s : Cursor := ⟨em.children ++ es, ns ++ [e.task.node (Nat.primesLE a.m) a.Λ]⟩
  obtain ⟨hdec, depth, capacity, newValid, newAround, hremaining, hheapBudget⟩ :=
    em.worklist_step ha hc hl hf hn h.depth h.valid h.around hfloor (ph ▸ h.heapBudget)
  have qb := hq.bounded (hp.bounded h.bounded)
  have vb := hv.bounded qb
  have vc : a.Controls (v.comap (preprocessingRegisters r)) :=
    (em.controls hc).congr (fun i _ => hvr i)
  have qstack := em.stack ha hc ⟨fun i => qb.1 (preprocessingRegisters r i), qb.2⟩
    (es.flatMap Entry.words) hstack (by
      have := ha.2.1; have := ha.2.2.1; simp only [Data.comap_regs] at *; omega)
  have vstack : WordStack.Rep (w + 2) a.stack a.capacity (es.flatMap Entry.words)
      ((v.comap (preprocessingRegisters r)).comap registers) :=
    ⟨⟨fun i => vb.1 (preprocessingRegisters r (registers i)), vb.2⟩,
      (hvr _).trans qstack.pointer, (hvr _).trans qstack.length_eq, qstack.capacity_le,
      fun i => (hvf _ (by
        have := ha.2.1; have := ha.2.2.1; have := em.heap_mono
        have := i.isLt.trans_le qstack.capacity_le
        simp only [Data.comap_regs] at *; omega)).trans (qstack.contents i)⟩
  let u := releaseState v
  have hrelease : Exec (w + 2) releasePacked v u 1 := exec_releasePacked v
  have ub := hrelease.bounded vb
  have uc : a.Controls (u.comap (preprocessingRegisters r)) := release_controls vc
  have ur (i : Fin 128) (hi : i ≠ heap) :
      u.regs (preprocessingRegisters r i) = v.regs (preprocessingRegisters r i) :=
    releaseState_regs v _ (fun he => hi ((preprocessing_injective r) he))
  obtain ⟨y, hy, ⟨hystack, hyframe, hyr⟩, hyouter⟩ :=
    Exec.rename_post (preprocessing_injective r)
      (pushChildren_exec (u.comap (preprocessingRegisters r)) (es.flatMap Entry.words)
        ⟨fun i => ub.1 (preprocessingRegisters r i), ub.2⟩
        uc.2.2.2.2.2.2.2.2.2.2 hcap (release_stack vstack) capacity)
  have yreg (i : Fin 128) (hi : 71 ≤ i.val) (hi' : i.val < 96) :
      y.regs (preprocessingRegisters r i) = u.regs (preprocessingRegisters r i) :=
    hyr i (Or.inl ⟨hi, hi'⟩)
  have ym (i : Fin 16) : y.regs (controllerRegisters r i) = v.regs (controllerRegisters r i) :=
    (hyouter _ (fun j => (controller_ne_preprocessing i j).symm)).trans
      (releaseState_regs v _ (controller_ne_preprocessing i heap))
  have ylow (q' : ℕ) (hq' : q' < a.stack) : y.mem q' = p.mem q' :=
    (a.stack_frame hyframe q' (.inl hq')).trans
      ((hvf q' ((by have := ha.2.1; have := ha.2.2.1; simp only [Data.comap_regs] at *; omega :
        q' < p.regs (preprocessingRegisters r heap)).trans_le em.heap_mono)).trans
        (em.local_prefix q' (by
          have := ha.2.1; have := ha.2.2.1; simp only [Data.comap_regs] at *; omega)))
  have hvisit : ExecWithin (w + 2) (visit c.code) p y (visitTime a.n a.m a.N + T + 207) :=
    (hq.seq (hv.seq (hrelease.within.seq hy.within))).mono
      (by simp only [T, Data.comap_regs] at *; omega)
  have hbody := body_live c.code hp hl hc.2.2.2.2.2.2.2.2.2.1 hf hn hvisit
  have retainedStored (d : Entry) (hd : d ∈ e :: es) : d.Stored q.mem :=
    (oldStored d hd).of_prefix (oldEnds d hd) em.local_prefix
  have newStored : ∀ d ∈ s.pending, d.Stored q.mem := fun d hd =>
    (List.mem_append.mp hd).elim (em.children_stored (retainedStored e (by simp)) d)
      fun hd => retainedStored d (List.mem_cons_of_mem e hd)
  have newEnds : ∀ d ∈ s.pending, ∀ j,
      d.source j + (d.data j).length ≤ u.regs (preprocessingRegisters r heap) := fun d hd j =>
    (List.mem_append.mp hd).elim (release_children_ends em hvr hl (oldEnds e (by simp)) d · j)
      fun hd => (oldEnds d (.tail e hd) j).trans (release_heap_mono em hvr)
  have yh : y.regs (preprocessingRegisters r heap) =
      u.regs (preprocessingRegisters r heap) := yreg _ (by decide) (by decide)
  have bodyFrontier : y.regs (preprocessingRegisters r heap) =
      x.regs (preprocessingRegisters r heap) + 3 +
        ((e.data 0).length + (e.data 1).length + (e.data 2).length) := by
    rw [yh]; refine (release_frontier em hvr).trans ?_
    dsimp only [Data.comap_regs]; rw [ph, ← hl.2.2 0, ← hl.2.2 1, ← hl.2.2 2]; rfl
  refine ⟨s, y, hbody.mono (by simp only [T, Data.comap_regs] at *; omega), ?_,
    hremaining, hdec, bodyFrontier⟩
  refine {
    bounded := hbody.bounded h.bounded
    controls := uc.of_regs_71_96 yreg
    bitmap := fun q' hq' => (ylow _ (by have := ha.1; omega)).trans (oldBitmap q' hq')
    stack := by
      have words (j : Fin 3) : childWords (v.comap (preprocessingRegisters r)) j =
          childWords (q.comap (preprocessingRegisters r)) j := by
        simp only [childWords, Data.comap_regs, hvr]
      simpa only [s, u, release_childWords, words, em.children_words hl, List.flatMap_append,
        List.append_assoc] using hystack
    depth := depth
    valid := newValid
    stored := fun d hd =>
      ((newStored d hd).of_prefix (fun j =>
        (newEnds d hd j).trans ((release_heap_le em hvr).trans_eq (hvr heap))) hvf).of_arena_frame
          ha (newAround d hd) hyframe
    around := newAround
    ends := fun d hd j => yh.symm ▸ newEnds d hd j
    floor := yh.symm ▸ hfloor.trans (release_heap_mono em hvr)
    heapBudget := yh.symm ▸ hheapBudget _ ((release_heap_le em hvr).trans_eq
      ((hvr heap).trans em.heap_eq))
    packedLength := (hyr ChanHe.Preprocessing.packedLength (Or.inr (by decide))).trans
      ((ur _ (by decide)).trans ((hvr _).trans
        ((em.registers ChanHe.Preprocessing.packedLength (by decide) (by decide)
          (by decide) (by decide) (by decide) (Or.inr (by decide))).trans
          ((hpr _ (Or.inr (by decide)) (Or.inr (by decide))).trans h.packedLength))))
    envelopeValue := by rw [ym, hvm _ (by decide), hpm]; exact h.envelopeValue
    unit := by rw [ym, hvm _ (by decide), hpm]; exact h.unit
    boolean := ym _ ▸ hvb
    verdict := by
      rw [ym, hva, hpm, h.verdict]
      simp only [s, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    exactOutput := by
      change (ns ++ [e.task.node (Nat.primesLE a.m) a.Λ]) ++ s.remaining a = target
      rw [List.append_assoc, List.singleton_append]
      simpa only [Cursor.remaining, s, ← hremaining] using h.exactOutput
    protectedMemory := fun q' hq' =>
      (ylow q' hq').trans ((frame q' (.inl hq')).trans (h.protectedMemory q' hq')) }

/-- Every reached loop header admits an actual transition paid by the remaining native work
and exact number of mathematical nodes still awaiting a solver call. -/
theorem transition {r κ n w : ℕ} {target : List Node} {a : Arena}
    (c : Host.Callee r)
    (hw : width κ c.widthCoefficient n ≤ w + 2)
    (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w)
    (hcap : Fits (w + 2) (a.stack +
      a.capacity))
    (s : Cursor) (x : Data (registerCount r))
    (h : s.Invariant a w κ n target x)
    (hc : (Cond.lt (preprocessingRegisters r ChanHe.Traversal.zero)
      (preprocessingRegisters r (ChanHe.Traversal.registers WordStack.len))).Holds x) :
    let T := Host.callerTime (4 * a.N)
      (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
    ∃ (s' : Cursor) (y : Data (registerCount r)) (t : ℕ), ExecWithin (w + 2) (body c.code) x y t ∧
      s'.Invariant a w κ n target y ∧ t + 2 + s'.credit a T ≤ s.credit a T := by
  let T := Host.callerTime (4 * a.N)
    (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
  rcases s with ⟨_ | ⟨e, es⟩, ns⟩
  · exact (h.nonempty hc rfl).elim
  · by_cases hs : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
        (e.data 1).length = 0 ∨ (e.data 2).length = 0
    · obtain ⟨y, hy, hi, _, _, hpay, _⟩ := skip_transition c.code e es ns x ha hcap h hs
      exact ⟨⟨es, ns⟩, y, 107, hy, hi, hpay T⟩
    · obtain ⟨s', y, hy, hi, hremaining, hdec, _⟩ := live_transition c e es ns x
        hw ha hresources hready hcap h (fun he => hs (.inl he)) fun j => by
          fin_cases j
          · exact fun he => hs (.inr (.inl he))
          · exact fun he => hs (.inr (.inr (.inl he)))
          · exact fun he => hs (.inr (.inr (.inr he)))
      refine ⟨s', y, visitTime a.n a.m a.N + 314 + T, hy, hi, ?_⟩
      have hwork := Nat.mul_le_mul_right (visitTime a.n a.m a.N + 316) hdec
      simp only [Nat.add_mul, Nat.one_mul] at hwork
      change visitTime a.n a.m a.N + 314 + T + 2 +
        (s'.work * (visitTime a.n a.m a.N + 316) + (s'.remaining a).length * T) ≤
        (Cursor.mk (e :: es) ns).work * (visitTime a.n a.m a.N + 316) +
          ((Cursor.mk (e :: es) ns).remaining a).length * T
      rw [hremaining, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Execute the complete actual native loop and consume its exact target preorder.
The charge includes the final test and every live or skipped iteration's loop control. -/
theorem loop_exec {r κ n w : ℕ} {target : List Node} {a : Arena}
    (c : Host.Callee r)
    (hw : width κ c.widthCoefficient n ≤ w + 2)
    (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w)
    (hcap : Fits (w + 2) (a.stack +
      a.capacity))
    (s : Cursor) (x : Data (registerCount r))
    (h : s.Invariant a w κ n target x) :
    let T := Host.callerTime (4 * a.N)
      (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
    ∃ y, ExecWithin (w + 2)
        (.loop (.lt (preprocessingRegisters r ChanHe.Traversal.zero)
          (preprocessingRegisters r (ChanHe.Traversal.registers WordStack.len))) (body c.code))
        x y (s.credit a T + 2) ∧ (Cursor.mk [] target).Invariant a w κ n target y := by
  let T := Host.callerTime (4 * a.N)
    (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
  obtain ⟨⟨pending, ns⟩, y, he, hi, hexit⟩ := ExecWithin.loop_potential_state
    (fun (s : Cursor) (x : Data (registerCount r)) => s.Invariant a w κ n target x)
    (fun (s : Cursor) => s.credit a T) (transition c hw ha hresources hready hcap) h
  obtain ⟨rfl : pending = [], rfl : ns = target⟩ := hi.finished hexit
  exact ⟨y, he, hi⟩

/-- Every saved frontend/forest scalar survives the entire root, even for opaque solver code. -/
theorem oneRoot_preserves {r : ℕ} (solver : Code .standard (r + 7))
    (i : Fin 128) (hi : 109 ≤ i.val) :
    (oneRoot solver).Preserves (preprocessingRegisters r i) := by
  let z := ChanHe.Traversal.zero
  let o := ChanHe.Traversal.one
  let ptr := registers WordStack.ptr
  let len := registers WordStack.len
  let stack := stackBase
  have hinit : ∀ i : Fin 128, 109 ≤ i.val →
      (ram[ z ← #0; o ← #1; ptr ← stack; len ← #0 ] :
        Code .standard 128).Preserves i := by decide +kernel
  have hpush : ∀ i : Fin 128, 109 ≤ i.val → pushFrame.Preserves i := by decide +kernel
  have hpop : ∀ i : Fin 128, 109 ≤ i.val → popFrame.Preserves i := by decide +kernel
  have hlocal : ∀ i : Fin 128, 109 ≤ i.val → localVisit.Preserves i := by decide +kernel
  have hchildren : ∀ i : Fin 128, 109 ≤ i.val → pushChildren.Preserves i := by decide +kernel
  have lift {code : Code .standard 128} (hp : code.Preserves i) :
      (code.rename (preprocessingRegisters r)).Preserves (preprocessingRegisters r i) :=
    Code.preserves_rename (preprocessing_injective r) hp
  have hskip : (Code.op (B := Basis.standard) (.copy
      (preprocessingRegisters r (slot 0)) (preprocessingRegisters r (slot 0)))).Preserves
        (preprocessingRegisters r i) := by
    simp only [Code.Preserves, Op.dest, ne_eq, Option.some.injEq,
      (preprocessing_injective r).eq_iff, Fin.ext_iff, slot]
    omega
  have hprepare : (prepareHost (r := r)).Preserves (preprocessingRegisters r i) := by
    simp only [prepareHost, Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
    exact ⟨(preprocessing_ne_host i _).symm, (preprocessing_ne_host i _).symm,
      (preprocessing_ne_host i _).symm, (preprocessing_ne_host i _).symm⟩
  have hhost := (Host.bodyAt solver).preserves_rename_of_forall_ne (hostRegisters r)
    (preprocessingRegisters r i) (fun j => (preprocessing_ne_host i j).symm)
  have hreceive : (receive (r := r)).Preserves (preprocessingRegisters r i) := by
    simp only [receive, Code.Preserves, Op.dest, ne_eq, Option.some.injEq]
    exact ⟨controller_ne_preprocessing answer i, controller_ne_preprocessing answer i⟩
  have hrelease : (releasePacked (r := r)).Preserves (preprocessingRegisters r i) := by
    simp only [releasePacked, Code.Preserves, Op.dest, ne_eq, Option.some.injEq,
      (preprocessing_injective r).eq_iff, Fin.ext_iff, heap]
    omega
  exact ⟨lift (hinit i hi), lift (hpush i hi), lift (hpop i hi), hskip, hskip, hskip, hskip,
    lift (hlocal i hi), ⟨hprepare, hhost, hreceive⟩, hrelease, lift (hchildren i hi)⟩

/-- Caller obligations for an actual root descriptor and its already accumulated Boolean fold. -/
structure RootInput {r : ℕ} (a : Arena) (w κ n : ℕ) (e : Entry) (ns : List Node)
    (x : Data (registerCount r)) : Prop where
  /-- All actual words already fit. -/
  bounded : x.Bounded (w + 2)
  /-- Persistent traversal parameters. -/
  controls : a.Controls (x.comap (preprocessingRegisters r))
  /-- The actual root metadata is loaded in the native descriptor registers. -/
  loaded : e.Loaded (x.comap (preprocessingRegisters r))
  /-- The three actual source blocks retain exact signed readback. -/
  stored : e.Stored x.mem
  /-- The existing reduction's cardinality, magnitude and duplicate-free promises. -/
  valid : e.Valid a.n a.U
  /-- The actual prime bitmap is ready. -/
  bitmap : a.Bitmap x.mem
  /-- Root sources avoid the complete reserved stack gap. -/
  around : e.Around a.stack (a.floor - a.stack)
  /-- Every root source ends below the fresh allocation. -/
  ends : ∀ j, e.source j + (e.data j).length ≤
    x.regs (preprocessingRegisters r heap)
  /-- Root fuel matches the reserved stack depth. -/
  fuel : e.fuel = a.fuel
  /-- Allocation starts above the reserved gap. -/
  floor : a.floor ≤ x.regs (preprocessingRegisters r heap)
  /-- This root's complete work retains its local allocation reservation. -/
  heapBudget : x.regs (preprocessingRegisters r heap) +
    Math.work e.fuel * allocationSize a.n a.m a.N ≤ a.ceiling
  /-- The common packed length remains actual metadata. -/
  packedLength : x.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) = 4 * a.N
  /-- The value envelope was computed from the original ordinary input length. -/
  envelopeValue : x.regs (controllerRegisters r envelope) = (n + 2) ^ envelopeExponent κ
  /-- The actual Boolean accumulator constant. -/
  unit : x.regs (controllerRegisters r one) = 1
  /-- Raw Boolean accumulator. -/
  boolean : x.regs (controllerRegisters r answer) ≤ 1
  /-- The accumulator is exactly the disjunction of the previous calls. -/
  verdict : x.regs (controllerRegisters r answer) = 1 ↔
    ∃ node ∈ ns, Cslib.Algorithms.ThreeSum.Convolution (4 * a.N) (node.oneArray a.U)
  /-- The original frontend prefix is available for later roots. -/
  protectedMemory : ∀ p < a.stack, x.mem p = a.retained p

/-- Initialize the actual stack and consume every native node of this root in exact preorder. -/
theorem root_exec {r κ n w : ℕ} {a : Arena} (c : Host.Callee r)
    (e : Entry) (ns : List Node) (x : Data (registerCount r))
    (hw : width κ c.widthCoefficient n ≤ w + 2) (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w) (h : RootInput a w κ n e ns x) :
    let T := Host.callerTime (4 * a.N)
      (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
    ∃ y, ExecWithin (w + 2) (oneRoot c.code) x y
        (70 + Math.work e.fuel * (visitTime a.n a.m a.N + 316) +
          (e.task.output (Nat.primesLE a.m) a.Λ).length * T) ∧
      (Cursor.mk [] (ns ++ e.task.output (Nat.primesLE a.m) a.Λ)).Invariant a w κ n
        (ns ++ e.task.output (Nat.primesLE a.m) a.Λ) y ∧
      (∀ p < a.stack, y.mem p = x.mem p) ∧
      ∀ i : Fin 128, 109 ≤ i.val →
        y.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i) := by
  let T := Host.callerTime (4 * a.N)
    (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
  have hunsigned := Signed.unsigned_fits_of_signed hready.2.2
  have hsum := envelope_ge_sum a.ceiling a.n a.m a.Λ a.U a.N
  have hcap : Fits (w + 2) (a.stack + a.capacity) := hunsigned.of_le (by
    have := h.heapBudget; have := h.floor; have := ha.2.1; have := ha.2.2.1; omega)
  obtain ⟨b, hinit, ⟨hstack, bcontrols, hframe, hbr⟩, hbouter⟩ :=
    Exec.rename_post (preprocessing_injective r)
      (initializeRoot_exec (x.comap (preprocessingRegisters r)) e
        ⟨fun i => h.bounded.1 (preprocessingRegisters r i), h.bounded.2⟩
        h.controls h.loaded hcap (by have := ha.2.2.2; omega))
  obtain ⟨(bheap : b.regs (preprocessingRegisters r heap) =
      x.regs (preprocessingRegisters r heap)), -, -, bframe, -, bstored, bends, bbitmap, bfloor⟩ :=
    Arena.preserved_of_stack_frame (es := [e]) (x.comap (preprocessingRegisters r))
      (b.comap (preprocessingRegisters r)) ha h.controls h.bitmap
      (List.forall_mem_singleton.mpr h.stored) (List.forall_mem_singleton.mpr h.around)
      (List.forall_mem_singleton.mpr h.ends) h.floor hframe (fun _ _ hi => hbr _ (Or.inl hi))
  have bm (i : Fin 16) : b.regs (controllerRegisters r i) = x.regs (controllerRegisters r i) :=
    hbouter _ (fun j => (controller_ne_preprocessing i j).symm)
  let s : Cursor := ⟨[e], ns⟩
  have work : s.work = Math.work e.fuel := by
    simp only [s, Cursor.work, List.map_cons, List.map_nil, Math.potential, List.sum_cons,
      List.sum_nil, Nat.add_zero, Entry.task]
  have remaining : s.remaining a = e.task.output (Nat.primesLE a.m) a.Λ := by
    simp only [s, Cursor.remaining, List.map_cons, List.map_nil, Math.output,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hi : s.Invariant a w κ n (ns ++ e.task.output (Nat.primesLE a.m) a.Λ) b := by
    refine {
      bounded := hinit.bounded h.bounded
      controls := bcontrols
      bitmap := bbitmap
      stack := by simpa only [s, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hstack
      depth := h.fuel ▸ Math.bounded_singleton e.task
      valid := List.forall_mem_singleton.mpr h.valid
      stored := bstored
      around := List.forall_mem_singleton.mpr h.around
      ends := bends
      floor := bfloor
      heapBudget := by rw [bheap, work]; exact h.heapBudget
      packedLength := (hbr _ (Or.inr (by decide))).trans h.packedLength
      envelopeValue := (bm _).trans h.envelopeValue
      unit := (bm _).trans h.unit
      boolean := (bm _).symm ▸ h.boolean
      verdict := by rw [bm]; exact h.verdict
      exactOutput := by rw [remaining]
      protectedMemory := fun q hq => (bframe q (Or.inl hq)).trans (h.protectedMemory q hq) }
  obtain ⟨y, he, hfinal⟩ := loop_exec c hw ha hresources hready hcap s b hi
  have hexec : ExecWithin (w + 2) (oneRoot c.code) x y
      (70 + Math.work e.fuel * (visitTime a.n a.m a.N + 316) +
        (e.task.output (Nat.primesLE a.m) a.Λ).length * T) := by
    have hc := ExecWithin.seq_assoc.mp (hinit.within.seq he)
    exact hc.mono (by rw [Cursor.credit, work, remaining]; dsimp only [T]; omega)
  exact ⟨y, hexec, hfinal, fun q hq => (hfinal.protectedMemory q hq).trans
    (h.protectedMemory q hq).symm, fun i hi => hexec.regs_eq (oneRoot_preserves c.code i hi)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor
