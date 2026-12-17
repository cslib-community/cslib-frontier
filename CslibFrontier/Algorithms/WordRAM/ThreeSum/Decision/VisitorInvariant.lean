/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.Program
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.PreprocessingIntermediates
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Tactic.StrideOmega

/-!
# Live worklist, callbacks, popping and step transitions for the Chan–He visitor

The callback reads the current actual packed pointer and allocation endpoint. Its disjoint host
bank preserves every traversal register, while the existing callee contract protects the complete
memory prefix below that endpoint and permits arbitrary higher scratch writes.

The proof state records pending native descriptors and the ordered nodes already consumed. It does
not assert a retained pointer table or packed catalogue. Pending arrays, stack, bitmap and
frontend prefix remain live below the fresh allocation frontier. The accumulator is the
disjunction of the exact mathematical inputs already supplied to the actual solver.

The fixed arena's existing admission envelope bounds allocations, common packed length and packed
values before any standalone catalogue run is completed. Native popping, live node construction
with in-place consumption and skipped zero-fuel or empty-column transitions all preserve the
worklist invariant.

## Main definitions

* `Cursor`: pending entries and the ghost sequence of consumed nodes.
* `Cursor.Invariant`: live native readback, allocation budget and exact Boolean fold.
* `Cursor.credit`: remaining traversal work plus solver charges for emitted nodes only.

## Main results

* `exec_prepareHost`, `exec_receive`, `exec_consume`: charged in-place Convolution callback.
* `arena_resources`, `packed_values`, `exec_consume_emission`: direct solver envelopes.
* `pop_entry`, `body_skip`, `body_live`: native descriptor popping and guard dispatch.
* `construct_consume`: actual local construction and immediate solver consumption.
* `skip_transition`: actual skipped execution, cursor preservation and decreasing work.

These calling-convention proofs and worklist invariants are original.
-/

public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM

/-- Every argument is copied from the reached runtime state; no layout is supplied for free. -/
theorem exec_prepareHost {r w : ℕ} (x : Data (registerCount r)) :
    ∃ y, ExecWithin w prepareHost x y 4 ∧
      (y.comap (hostRegisters r)).regs (Host.hostRegisters Host.len) =
        x.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) ∧
      (y.comap (hostRegisters r)).regs (Host.hostRegisters Host.upper) =
        x.regs (controllerRegisters r envelope) ∧
      (y.comap (hostRegisters r)).regs (Host.hostRegisters Host.base) =
        x.regs (preprocessingRegisters r ChanHe.Traversal.packed) ∧
      (y.comap (hostRegisters r)).regs (Host.hostRegisters Host.matAB) =
        x.regs (preprocessingRegisters r ChanHe.Traversal.heap) ∧
      (∀ i, y.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i)) ∧
      (∀ i, y.regs (controllerRegisters r i) = x.regs (controllerRegisters r i)) ∧
      y.mem = x.mem := by
  have hh {i j : Fin 64} :
      hostRegisters r (Host.hostRegisters (r := r + 7) i) =
        hostRegisters r (Host.hostRegisters (r := r + 7) j) ↔ i = j :=
    ((host_injective r).comp Host.hostRegisters_injective).eq_iff
  have hph (i : Fin 128) (j : Fin 64) :
      preprocessingRegisters r i ≠ hostRegisters r (Host.hostRegisters j) :=
    preprocessing_ne_host i _
  have hmh (i : Fin 16) (j : Fin 64) :
      controllerRegisters r i ≠ hostRegisters r (Host.hostRegisters j) :=
    controller_ne_host i _
  wram_exec [prepareHost]
  simp +decide [Data.comap_regs, Data.set_regs, Data.set_mem, hh, hph, hmh]

/-- Boolean OR costs at most three native instructions and changes no other register or cell. -/
theorem exec_receive {r w b v : ℕ} (x : Data (registerCount r))
    (ho : x.regs (controllerRegisters r one) = 1)
    (hb : x.regs (controllerRegisters r answer) = b)
    (hv : x.regs (hostRegisters r (Host.hostRegisters Host.found)) = v) :
    ∃ y, ExecWithin w receive x y 3 ∧
      y.regs (controllerRegisters r answer) = (if v = 1 then 1 else b) ∧
      (∀ i, i ≠ controllerRegisters r answer → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  wram_exec [receive, ho, hb, hv] <;>
    exact ⟨by wram_simp [hc], fun i hi => by wram_simp [Function.update_of_ne hi], by wram_simp⟩

/-- Invoke the existing certified solver on the current actual packed block, preserving the
entire live prefix and traversal bank. Argument copies and Boolean accumulation are charged. -/
theorem exec_consume {r κ n w N H b : ℕ} (c : Host.Callee r)
    (x : Data (registerCount r)) (μ : ℕ → ℤ)
    (hw : width κ c.widthCoefficient n ≤ w)
    (hN : N < (n + 2) ^ envelopeExponent κ)
    (hH : H ≤ (n + 2) ^ envelopeExponent κ)
    (hlen : x.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) = N)
    (hbound : x.regs (controllerRegisters r envelope) = (n + 2) ^ envelopeExponent κ)
    (hheap : x.regs (preprocessingRegisters r ChanHe.Traversal.heap) = H)
    (hone : x.regs (controllerRegisters r one) = 1)
    (hans : x.regs (controllerRegisters r answer) = b) (hb : b ≤ 1)
    (hbelow : x.regs (preprocessingRegisters r ChanHe.Traversal.packed) + N ≤ H)
    (hvalues : ∀ i < N, |μ i| ≤ (((n + 2) ^ envelopeExponent κ : ℕ) : ℤ))
    (hmem : ∀ i < N, x.mem
      (x.regs (preprocessingRegisters r ChanHe.Traversal.packed) + i) = Signed.encode (μ i)) :
    ∃ y, ExecWithin w (consume c.code) x y
        (Host.callerTime N
          (c.time (Host.sideLength N) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 7) ∧
      y.regs (controllerRegisters r answer) ≤ 1 ∧
      (y.regs (controllerRegisters r answer) = 1 ↔
        b = 1 ∨ Cslib.Algorithms.ThreeSum.Convolution N μ) ∧
      (∀ i, y.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i)) ∧
      (∀ i, i ≠ answer →
        y.regs (controllerRegisters r i) = x.regs (controllerRegisters r i)) ∧
      ∀ p < H, y.mem p = x.mem p := by
  obtain ⟨a, ha, haN, haV, hap, haw, hapr, hac, ham⟩ := exec_prepareHost (w := w) x
  obtain ⟨hi, hF, -, hμ, hsize, hfill, hsqrt, _⟩ := caller_fits hN hH hw
  have hw2 : w - 2 + 2 = w := by
    have := (four_le_width κ c.widthCoefficient n).trans hw
    omega
  have hcall := Host.exec_at (w := w - 2) c μ (a.comap (hostRegisters r))
    (haN.trans hlen) (haV.trans hbound) hap (haw.trans hheap) hbelow hvalues
    (fun i hi => (congrFun ham _).trans (hmem i hi)) hi hF
    (fun i hi => hμ _ (hvalues i hi))
    (by simpa only [hw2] using hsize) (by simpa only [hw2] using hfill)
    (by simpa only [hw2] using hsqrt) (by simpa only [hw2] using callee_width hN hH hw)
  rw [hw2] at hcall
  rw [show ∀ t : ℕ, t + 7 = 4 + t + 3 by omega]
  unfold consume
  apply ExecWithin.call (host_injective r) ha hcall
  intro q ⟨_, hqans, hqm⟩ hframe
  have hqp (i : Fin 128) :
      q.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i) :=
    (hframe _ (fun j => (preprocessing_ne_host i j).symm)).trans (hapr i)
  have hqc (i : Fin 16) :
      q.regs (controllerRegisters r i) = x.regs (controllerRegisters r i) :=
    (hframe _ (fun j => (controller_ne_host i j).symm)).trans (hac i)
  obtain ⟨y, hy, hya, hyr, hym⟩ := exec_receive q ((hqc _).trans hone)
    ((hqc _).trans hans) rfl
  refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hya]
    split_ifs <;> omega
  · rw [hya]
    by_cases hv : q.regs (hostRegisters r (Host.hostRegisters Host.found)) = 1
    · simp only [hv, ↓reduceIte, true_iff]
      exact Or.inr (hqans.mp hv)
    · simp only [hv, ↓reduceIte]
      exact (or_iff_left (fun h => hv (hqans.mpr h))).symm
  · intro i
    exact (hyr _ (controller_ne_preprocessing answer i).symm).trans (hqp i)
  · intro i hi
    have hne : controllerRegisters r i ≠ controllerRegisters r answer :=
      fun he => hi ((controller_injective r) he)
    exact (hyr _ hne).trans (hqc i)
  · intro p hp
    exact (congrFun hym p).trans ((hqm p hp).trans (congrFun ham p))

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)

/-- Mathematical proof state for the real native worklist; consumed nodes need no retained table. -/
structure Cursor where
  /-- Top-first native records and their exact represented lists. -/
  pending : List ChanHe.Traversal.Entry
  /-- Nodes already passed to the solver, including their order and multiplicity. -/
  consumed : List Node

/-- Remaining native transitions, including empty and zero-fuel entries. -/
@[expose] def Cursor.work (s : Cursor) : ℕ :=
  ChanHe.Traversal.Math.potential (s.pending.map ChanHe.Traversal.Entry.task)

/-- Exact ordered mathematical calls still pending. -/
@[expose] def Cursor.remaining (s : Cursor) (a : ChanHe.Traversal.Arena) : List Node :=
  ChanHe.Traversal.Math.output (Nat.primesLE a.m) a.Λ
    (s.pending.map ChanHe.Traversal.Entry.task)

/-- Charge traversal work on every entry and solver work only on actual node emissions. -/
@[expose] def Cursor.credit (s : Cursor) (a : ChanHe.Traversal.Arena) (T : ℕ) : ℕ :=
  s.work * (ChanHe.Traversal.visitTime a.n a.m a.N + 316) + (s.remaining a).length * T

/-- Live readback and the ordered Boolean fold at the actual native loop header. -/
structure Cursor.Invariant {r : ℕ} (a : ChanHe.Traversal.Arena) (w κ n : ℕ)
    (target : List Node) (s : Cursor) (x : Data (registerCount r)) : Prop where
  /-- Every actual native word fits, including arbitrary used solver scratch. -/
  bounded : x.Bounded (w + 2)
  /-- Persistent traversal parameters survive. -/
  controls : a.Controls (x.comap (preprocessingRegisters r))
  /-- The actual prime bitmap remains available. -/
  bitmap : a.Bitmap x.mem
  /-- The actual stack serializes exactly the pending records. -/
  stack : ChanHe.Traversal.WordStack.Rep (w + 2) a.stack a.capacity
    (s.pending.flatMap ChanHe.Traversal.Entry.words)
    ((x.comap (preprocessingRegisters r)).comap ChanHe.Traversal.registers)
  /-- The fixed stack capacity follows from recursion depth. -/
  depth : ChanHe.Traversal.Math.Bounded a.fuel
    (s.pending.map ChanHe.Traversal.Entry.task)
  /-- Current sets satisfy the finite reduction's existing promises. -/
  valid : ∀ e ∈ s.pending, e.Valid a.n a.U
  /-- Every pending source is read back from actual current memory. -/
  stored : ∀ e ∈ s.pending, e.Stored x.mem
  /-- Live sources avoid the reserved stack gap. -/
  around : ∀ e ∈ s.pending, e.Around a.stack (a.floor - a.stack)
  /-- All pending source cells precede the fresh allocation. -/
  ends : ∀ e ∈ s.pending, ∀ j,
    e.source j + (e.data j).length ≤ x.regs (preprocessingRegisters r ChanHe.Traversal.heap)
  /-- The allocation frontier stays above the reserved gap. -/
  floor : a.floor ≤ x.regs (preprocessingRegisters r ChanHe.Traversal.heap)
  /-- Unfinished native work reserves the remaining heavy/node allocations. -/
  heapBudget : x.regs (preprocessingRegisters r ChanHe.Traversal.heap) +
    s.work * ChanHe.Traversal.allocationSize a.n a.m a.N ≤ a.ceiling
  /-- The saved common packed length is actual runtime metadata. -/
  packedLength : x.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) = 4 * a.N
  /-- The value envelope was computed from the original input length. -/
  envelopeValue : x.regs (controllerRegisters r envelope) = (n + 2) ^ envelopeExponent κ
  /-- Boolean accumulation uses the actual native constant one. -/
  unit : x.regs (controllerRegisters r one) = 1
  /-- The accumulator is a raw Boolean. -/
  boolean : x.regs (controllerRegisters r answer) ≤ 1
  /-- Exact disjunction of the calls already executed. -/
  verdict : x.regs (controllerRegisters r answer) = 1 ↔
    ∃ node ∈ s.consumed, Cslib.Algorithms.ThreeSum.Convolution (4 * a.N) (node.oneArray a.U)
  /-- Consumed prefix and pending recursion retain the complete original preorder. -/
  exactOutput : s.consumed ++ s.remaining a = target
  /-- Original frontend/source cells survive for every later root. -/
  protectedMemory : ∀ p < a.stack, x.mem p = a.retained p

/-- A live native stack condition requires a nonempty semantic worklist. -/
theorem Cursor.Invariant.nonempty {r w κ n : ℕ} {a : ChanHe.Traversal.Arena}
    {target : List Node} {s : Cursor} {x : Data (registerCount r)}
    (h : s.Invariant a w κ n target x)
    (hc : (Cond.lt (preprocessingRegisters r ChanHe.Traversal.zero)
      (preprocessingRegisters r (ChanHe.Traversal.registers
        ChanHe.Traversal.WordStack.len))).Holds x) : s.pending ≠ [] := by
  intro he
  have hz := h.controls.2.2.2.2.2.2.2.2.2.1
  have hl := h.stack.length_eq
  change x.regs (preprocessingRegisters r ChanHe.Traversal.zero) = 0 at hz
  change x.regs (preprocessingRegisters r (ChanHe.Traversal.registers
    ChanHe.Traversal.WordStack.len)) = (s.pending.flatMap ChanHe.Traversal.Entry.words).length at hl
  change x.regs (preprocessingRegisters r ChanHe.Traversal.zero) <
    x.regs (preprocessingRegisters r (ChanHe.Traversal.registers
      ChanHe.Traversal.WordStack.len)) at hc
  simp only [he, List.flatMap_nil, List.length_nil] at hl
  omega

/-- Exhausting the actual stack completes the entire ordered fold. -/
theorem Cursor.Invariant.finished {r w κ n : ℕ} {a : ChanHe.Traversal.Arena}
    {target : List Node} {s : Cursor} {x : Data (registerCount r)}
    (h : s.Invariant a w κ n target x)
    (hc : ¬(Cond.lt (preprocessingRegisters r ChanHe.Traversal.zero)
      (preprocessingRegisters r (ChanHe.Traversal.registers
        ChanHe.Traversal.WordStack.len))).Holds x) :
    s.pending = [] ∧ s.consumed = target := by
  have hz := h.controls.2.2.2.2.2.2.2.2.2.1
  have hl := h.stack.length_eq
  change x.regs (preprocessingRegisters r ChanHe.Traversal.zero) = 0 at hz
  change x.regs (preprocessingRegisters r (ChanHe.Traversal.registers
    ChanHe.Traversal.WordStack.len)) = (s.pending.flatMap ChanHe.Traversal.Entry.words).length at hl
  rw [ChanHe.Traversal.length_serialized] at hl
  change ¬x.regs (preprocessingRegisters r ChanHe.Traversal.zero) <
    x.regs (preprocessingRegisters r (ChanHe.Traversal.registers
      ChanHe.Traversal.WordStack.len)) at hc
  have he : s.pending = [] := List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨he, ?_⟩
  simpa only [Cursor.remaining, he, List.map_nil, ChanHe.Traversal.Math.output,
    List.flatMap_nil, List.append_nil] using h.exactOutput

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM

/-- Pure layout and admission bounds, independent of any completed preprocessing execution. -/
theorem arena_resources (κ n : ℕ) (retained : ℕ → ℕ) :
    let a := ChanHe.Preprocessing.arena κ n retained
    a.ceiling < (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ := by
  let a := ChanHe.Preprocessing.arena κ n retained
  let S := a.ceiling + a.n + a.m ^ 2 + a.Λ + a.m + a.U + a.N + 100
  have hS : S ≤ S ^ 4 := Nat.le_self_pow (by decide) S
  have hready := ChanHe.Preprocessing.arena_ready (κ := κ) (n := n) le_rfl retained
  have hfit := Signed.unsigned_fits_of_signed hready.2.2
  have hw := ChanHe.Preprocessing.three_le_width κ n
  rw [show ChanHe.Preprocessing.width κ n - 2 + 2 =
    ChanHe.Preprocessing.width κ n by omega] at hfit
  have henv : ChanHe.Traversal.envelope a.ceiling a.n a.m a.Λ a.U a.N <
      (n + 2) ^ envelopeExponent κ :=
    hfit.trans_le (ChanHe.Preprocessing.two_pow_width_le κ n)
  change 65536 * S ^ 4 < (n + 2) ^ envelopeExponent κ at henv
  dsimp only [S, a] at hS henv ⊢
  omega

/-- Every actual packed value follows from the pending entry's finite input promises. -/
theorem packed_values {κ n : ℕ} {retained : ℕ → ℕ} {e : ChanHe.Traversal.Entry}
    (h : e.Valid (ChanHe.Preprocessing.arena κ n retained).n
      (ChanHe.Preprocessing.arena κ n retained).U) (i : ℕ) :
    |(e.task.node (Nat.primesLE (ChanHe.Preprocessing.arena κ n retained).m)
      (ChanHe.Preprocessing.arena κ n retained).Λ).oneArray
        (ChanHe.Preprocessing.arena κ n retained).U i| ≤
      (((n + 2) ^ envelopeExponent κ : ℕ) : ℤ) := by
  exact (h.abs_oneArray_le _ _ i).trans (Nat.cast_le.mpr (arena_resources κ n retained).2.2)

/-- The concrete emitted pointer, readback and arena bounds discharge the actual host contract. -/
theorem exec_consume_emission {r κ n w : ℕ} {a : ChanHe.Traversal.Arena}
    (c : Host.Callee r) (e : ChanHe.Traversal.Entry) (x : Data 128)
    (v : Data (registerCount r))
    (em : ChanHe.Traversal.Emission
      (Nat.primesLE a.m)
      a.Λ e x
      (v.comap (preprocessingRegisters r)) false)
    (hc : a.Controls x)
    (hv : e.Valid a.n
      a.U)
    (hw : width κ c.widthCoefficient n ≤ w)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hheap : v.regs (preprocessingRegisters r ChanHe.Traversal.heap) ≤
      a.ceiling)
    (hlen : v.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) =
      4 * a.N)
    (hbound : v.regs (controllerRegisters r envelope) = (n + 2) ^ envelopeExponent κ)
    (hone : v.regs (controllerRegisters r one) = 1)
    (hb : v.regs (controllerRegisters r answer) ≤ 1) :
    ∃ y, ExecWithin w (consume c.code) v y
        (Host.callerTime (4 * a.N)
          (c.time (Host.sideLength (4 * a.N))
            (2 * (n + 2) ^ envelopeExponent κ + 1)) + 7) ∧
      y.regs (controllerRegisters r answer) ≤ 1 ∧
      (y.regs (controllerRegisters r answer) = 1 ↔
        v.regs (controllerRegisters r answer) = 1 ∨
          Cslib.Algorithms.ThreeSum.Convolution
            (4 * a.N)
            ((e.task.node (Nat.primesLE a.m)
              a.Λ).oneArray
                a.U)) ∧
      (∀ i, y.regs (preprocessingRegisters r i) = v.regs (preprocessingRegisters r i)) ∧
      (∀ i, i ≠ answer →
        y.regs (controllerRegisters r i) = v.regs (controllerRegisters r i)) ∧
      ∀ p < v.regs (preprocessingRegisters r ChanHe.Traversal.heap), y.mem p = v.mem p := by
  have hN : x.regs ChanHe.Traversal.groups = a.N := hc.2.2.2.1
  have hU : x.regs ChanHe.Traversal.magnitude = a.U := hc.2.2.1
  have hp : v.regs (preprocessingRegisters r ChanHe.Traversal.packed) =
      (ChanHe.Traversal.recordLayout x em.M).packed := em.packedPointer
  have he : v.regs (preprocessingRegisters r ChanHe.Traversal.heap) =
      (ChanHe.Traversal.recordLayout x em.M).endpoint := em.heap_eq
  apply exec_consume c v _ hw hresources.2.1
    (hheap.trans hresources.1) hlen hbound rfl hone rfl hb
  · rw [hp, he]
    dsimp only [ChanHe.NodePacking.Layout.endpoint, ChanHe.NodePacking.Layout.hist,
      ChanHe.NodePacking.Layout.scratch, ChanHe.Traversal.recordLayout]
    omega
  · intro i _
    exact (hv.abs_oneArray_le _ _ i).trans (by exact_mod_cast hresources.2.2)
  · intro i hi
    rw [hp]
    simpa only [Block.read, Data.comap_mem, hU] using em.packed ⟨i, hN.symm ▸ hi⟩

/-- Lift the actual record load and all its readback/frame facts into the visitor. -/
theorem pop_entry {r w base capacity : ℕ} (x : Data (registerCount r))
    (e : ChanHe.Traversal.Entry) (es : List ChanHe.Traversal.Entry)
    (hcap : Fits w (base + capacity))
    (hr : ChanHe.Traversal.WordStack.Rep w base capacity
      ((e :: es).flatMap ChanHe.Traversal.Entry.words)
      ((x.comap (preprocessingRegisters r)).comap ChanHe.Traversal.registers)) :
    ∃ y, Exec w (ChanHe.Traversal.popFrame.rename (preprocessingRegisters r)) x y 17 ∧
      ChanHe.Traversal.WordStack.Rep w base capacity
        (es.flatMap ChanHe.Traversal.Entry.words)
        ((y.comap (preprocessingRegisters r)).comap ChanHe.Traversal.registers) ∧
      e.Loaded (y.comap (preprocessingRegisters r)) ∧
      Modifies (ChanHe.Traversal.WordStack.footprint base capacity) x.mem y.mem ∧
      (∀ j, ChanHe.Traversal.Outside j → (j.val < 64 ∨ 71 ≤ j.val) →
        y.regs (preprocessingRegisters r j) = x.regs (preprocessingRegisters r j)) ∧
      ∀ j, y.regs (controllerRegisters r j) = x.regs (controllerRegisters r j) := by
  obtain ⟨y, hy, ⟨hs, hl, hm, hf⟩, hframe⟩ := Exec.rename_post (preprocessing_injective r)
    (Q := fun p => ChanHe.Traversal.WordStack.Rep w base capacity
      (es.flatMap ChanHe.Traversal.Entry.words) (p.comap ChanHe.Traversal.registers) ∧
      e.Loaded p ∧ Modifies (ChanHe.Traversal.WordStack.footprint base capacity) x.mem p.mem ∧
      ∀ j, ChanHe.Traversal.Outside j → (j.val < 64 ∨ 71 ≤ j.val) →
        p.regs j = x.regs (preprocessingRegisters r j))
    (ChanHe.Traversal.pop_entry (x.comap (preprocessingRegisters r)) e es hcap hr)
  exact ⟨y, hy, hs, hl, hm, hf,
    fun j => hframe _ (fun i => (controller_ne_preprocessing j i).symm)⟩

/-- The actual dispatch preserves the pop result when fuel or any source column is empty. -/
theorem body_skip {r w : ℕ} {x y : Data (registerCount r)} {e : ChanHe.Traversal.Entry}
    (solver : Code .standard (r + 7))
    (hp : Exec w (ChanHe.Traversal.popFrame.rename (preprocessingRegisters r)) x y 17)
    (hl : e.Loaded (y.comap (preprocessingRegisters r)))
    (hz : y.regs (preprocessingRegisters r ChanHe.Traversal.zero) = 0)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    ExecWithin w (body solver) x y 107 :=
  (hp.within.seq (ChanHe.Traversal.dispatch_skip _ _ hl hz hskip)).mono (by decide)

/-- A live descriptor takes all four actual negative guards before its complete visit. -/
theorem body_live {r w T : ℕ} {x a y : Data (registerCount r)}
    {e : ChanHe.Traversal.Entry} (solver : Code .standard (r + 7))
    (hp : Exec w (ChanHe.Traversal.popFrame.rename (preprocessingRegisters r)) x a 17)
    (hl : e.Loaded (a.comap (preprocessingRegisters r)))
    (hz : a.regs (preprocessingRegisters r ChanHe.Traversal.zero) = 0)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0)
    (hv : ExecWithin w (visit solver) a y T) :
    ExecWithin w (body solver) x y (T + 107) :=
  (hp.within.seq (ChanHe.Traversal.dispatch_live _ hl hz hf hn hv)).mono (by lia)

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)
open ChanHe.Traversal (Entry Arena)
open ChanHe.Traversal

/-- Construct the actual current node and consume it before modifying the pending worklist.
The construction witness stays at the pre-call state; the actual return frame retains live data. -/
theorem construct_consume {r κ n w : ℕ} {a : Arena} (c : Host.Callee r)
    (e : Entry) (x : Data (registerCount r))
    (hw : width κ c.widthCoefficient n ≤ w + 2)
    (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w)
    (hc : a.Controls
      (x.comap (preprocessingRegisters r)))
    (hl : e.Loaded (x.comap (preprocessingRegisters r)))
    (hv : e.Valid a.n
      a.U)
    (hs : e.Stored x.mem)
    (hbitmap : a.Bitmap x.mem)
    (hfloor : a.floor ≤
      x.regs (preprocessingRegisters r ChanHe.Traversal.heap))
    (hbudget : x.regs (preprocessingRegisters r ChanHe.Traversal.heap) +
      ChanHe.Traversal.allocationSize a.n
        a.m
        a.N ≤
      a.ceiling)
    (hsrc : ∀ j, e.source j + (e.data j).length ≤
      x.regs (preprocessingRegisters r ChanHe.Traversal.heap))
    (hlen : x.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) =
      4 * a.N)
    (henv : x.regs (controllerRegisters r envelope) = (n + 2) ^ envelopeExponent κ)
    (hone : x.regs (controllerRegisters r one) = 1)
    (hb : x.regs (controllerRegisters r answer) ≤ 1) :
    ∃ q y, ExecWithin (w + 2)
        (ChanHe.Traversal.localVisit.rename (preprocessingRegisters r)) x q
        (ChanHe.Traversal.visitTime a.n a.m a.N) ∧
      ExecWithin (w + 2) (consume c.code) q y
        (Host.callerTime (4 * a.N)
          (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 7) ∧
      Nonempty (ChanHe.Traversal.Emission (Nat.primesLE a.m) a.Λ e
        (x.comap (preprocessingRegisters r)) (q.comap (preprocessingRegisters r)) false) ∧
      y.regs (controllerRegisters r answer) ≤ 1 ∧
      (y.regs (controllerRegisters r answer) = 1 ↔
        x.regs (controllerRegisters r answer) = 1 ∨
          Cslib.Algorithms.ThreeSum.Convolution
            (4 * a.N)
            ((e.task.node (Nat.primesLE a.m)
              a.Λ).oneArray
                a.U)) ∧
      (∀ i, y.regs (preprocessingRegisters r i) = q.regs (preprocessingRegisters r i)) ∧
      (∀ i, i ≠ answer →
        y.regs (controllerRegisters r i) = x.regs (controllerRegisters r i)) ∧
      ∀ p < q.regs (preprocessingRegisters r ChanHe.Traversal.heap), y.mem p = q.mem p := by
  have hlocal := ChanHe.Traversal.emit_admitted false (x.comap (preprocessingRegisters r)) e
    ha hready hc hl hv hs hbitmap hfloor (Nat.le_of_add_right_le hbudget) hsrc nofun
  obtain ⟨v, he, ⟨em⟩, hf⟩ := ExecWithin.rename_post (preprocessing_injective r) hlocal
  have hframe (i : Fin 16) :
      v.regs (controllerRegisters r i) = x.regs (controllerRegisters r i) :=
    hf _ (fun j => (controller_ne_preprocessing i j).symm)
  have halloc : v.regs (preprocessingRegisters r ChanHe.Traversal.heap) ≤
      x.regs (preprocessingRegisters r ChanHe.Traversal.heap) +
        ChanHe.Traversal.allocationSize a.n a.m a.N := by
    have heh := em.heap_eq
    simp only [Data.comap_regs] at heh
    rw [heh]
    apply ChanHe.Traversal.allocation_le
    · exact fun j => (hl.2.2 j).trans_le (hv.length_le j)
    · exact hc.2.2.2.1.le
    · simpa only [hc.1] using em.upper
  have hlenv : v.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) = 4 * a.N :=
    (em.registers _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (by decide))).trans hlen
  obtain ⟨y, hy, hyb, hya, hyp, hym, hyf⟩ := exec_consume_emission c e
    (x.comap (preprocessingRegisters r)) v em hc hv hw hresources (by omega) hlenv
    ((hframe _).trans henv) ((hframe _).trans hone) (by rw [hframe]; exact hb)
  exact ⟨v, y, he, hy, ⟨em⟩, hyb, by rw [hya, hframe], hyp,
    fun i hi => (hym i hi).trans (hframe i), hyf⟩

/-- A skipped native descriptor leaves the Boolean fold unchanged and reduces traversal credit. -/
theorem skip_transition {r w κ n : ℕ} {a : Arena} {target : List Node}
    (solver : Code .standard (r + 7)) (e : Entry) (es : List Entry) (ns : List Node)
    (x : Data (registerCount r)) (ha : a.Separated)
    (hcap : Fits (w + 2) (a.stack + a.capacity))
    (h : (Cursor.mk (e :: es) ns).Invariant a w κ n target x)
    (hskip : e.fuel = 0 ∨ (e.data 0).length = 0 ∨
      (e.data 1).length = 0 ∨ (e.data 2).length = 0) :
    ∃ y, ExecWithin (w + 2) (body solver) x y 107 ∧
      (Cursor.mk es ns).Invariant a w κ n target y ∧
      (Cursor.mk es ns).remaining a = (Cursor.mk (e :: es) ns).remaining a ∧
      (Cursor.mk es ns).work + 1 ≤ (Cursor.mk (e :: es) ns).work ∧
      (∀ T, 109 + (Cursor.mk es ns).credit a T ≤ (Cursor.mk (e :: es) ns).credit a T) ∧
      y.regs (preprocessingRegisters r heap) = x.regs (preprocessingRegisters r heap) := by
  obtain ⟨y, hy, hstack, hloaded, hframe, hp, hm⟩ := pop_entry x e es hcap h.stack
  obtain ⟨(hheap : y.regs (preprocessingRegisters r ChanHe.Traversal.heap) =
      x.regs (preprocessingRegisters r ChanHe.Traversal.heap)), -, hcontrols, hmem, -, hstored,
      hends, hbitmap, hfloor⟩ :=
    Arena.preserved_of_stack_frame _ (y.comap (preprocessingRegisters r)) ha h.controls h.bitmap
      h.stored h.around h.ends h.floor hframe (fun i hi hi' => hp i (Or.inl hi') (Or.inr hi))
  have hbody := body_skip solver hy hloaded hcontrols.2.2.2.2.2.2.2.2.2.1 hskip
  have hstep := Entry.step_of_skip (Nat.primesLE a.m) a.Λ e es hskip
  have hdec := Math.potential_step (Nat.primesLE a.m) a.Λ e.task (es.map Entry.task)
  rw [hstep] at hdec
  change (Cursor.mk es ns).work + 1 ≤ (Cursor.mk (e :: es) ns).work at hdec
  have hremaining : (Cursor.mk es ns).remaining a =
      (Cursor.mk (e :: es) ns).remaining a := by
    have he := Math.output_step (Nat.primesLE a.m) a.Λ e.task (es.map Entry.task)
    simp only [hstep, Option.toList_none, List.nil_append] at he
    exact he.symm
  have hcredit (T : ℕ) :
      109 + (Cursor.mk es ns).credit a T ≤ (Cursor.mk (e :: es) ns).credit a T := by
    simp only [Cursor.credit, hremaining]
    stride_omega
  refine ⟨y, hbody, ?_, hremaining, hdec, hcredit, hheap⟩
  refine {
    bounded := hbody.bounded h.bounded
    controls := hcontrols
    bitmap := hbitmap
    stack := hstack
    depth := h.depth.2
    valid := fun d hd => h.valid d (List.mem_cons_of_mem e hd)
    stored := fun d hd => hstored d (List.mem_cons_of_mem e hd)
    around := fun d hd => h.around d (List.mem_cons_of_mem e hd)
    ends := fun d hd => hends d (List.mem_cons_of_mem e hd)
    floor := hfloor
    heapBudget := ?_
    packedLength := (hp _ (Or.inr (by decide)) (Or.inr (by decide))).trans h.packedLength
    envelopeValue := (hm _).trans h.envelopeValue
    unit := (hm _).trans h.unit
    boolean := (hm _).symm ▸ h.boolean
    verdict := by rw [hm]; exact h.verdict
    exactOutput := by rw [hremaining]; exact h.exactOutput
    protectedMemory := fun p hp => (hmem p (Or.inl hp)).trans (h.protectedMemory p hp) }
  rw [hheap]
  stride_omega [h.heapBudget]

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end
