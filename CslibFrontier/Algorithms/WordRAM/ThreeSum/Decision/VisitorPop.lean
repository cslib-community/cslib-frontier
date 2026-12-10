/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.VisitorInvariant
import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.Registers
import CslibFrontier.Computability.WordRAM.Call

/-!
# Native descriptor popping in the fused visitor

The seven-word record load executes in the preprocessing register bank with the same
exact clock. Its stack frame, actual descriptor readback and outer register frame are retained.

## Main results

* `pop_entry`: the native pop in the complete visitor register file.
* `body_skip`, `body_live`: charged native dispatch on the actual descriptor guards.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM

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
