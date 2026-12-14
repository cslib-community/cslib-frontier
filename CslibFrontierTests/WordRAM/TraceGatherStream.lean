/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Trace.ProcessorPinBaseline
import CslibFrontier.Computability.WordRAM.Trace.RectangularWireGather
import CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
import CslibFrontier.Computability.WordRAM.Trace.StreamFinalRead
import CslibFrontier.Computability.WordRAM.Trace.StreamWriter

set_option linter.privateModule false

/-!
# Word-size bounds for trace gather, pin-baseline, slot-installer, and stream routines

Non-vacuous execution witnesses and concrete boundary counterexamples for:

* `Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline.code_exec` and
  `Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline.code_rows`,
* `Cslib.WordRAM.RegisterTrace.Jobs.Writer.SlotInstaller.code_exec`,
* `Cslib.WordRAM.RectangularWireGather.code_exec`,
* `Cslib.WordRAM.RegisterTrace.Jobs.Writer.FinalRead.code_exec` and
  `Cslib.WordRAM.RegisterTrace.Jobs.Writer.FinalRead.load_at`,
* `Cslib.WordRAM.RegisterTrace.Jobs.Writer.beginCode_exec`,
  `Cslib.WordRAM.RegisterTrace.Jobs.Writer.appendCode_exec`, and
  `Cslib.WordRAM.RegisterTrace.Jobs.Writer.closeCode_exec`.
-/

namespace CslibFrontierTests.WordRAMTraceGatherStream

open Cslib.WordRAM

/-! ## ProcessorPinBaseline -/

private def pinLayout : RegisterTrace.Jobs.PinBaseline.Layout :=
  ⟨0, 1, 2, 3, 1, 1⟩

private def pinMem (a : ℕ) : ℕ := if a = 0 then 1 else 0

example :
    ∃ y, ExecWithin 4 RegisterTrace.Jobs.PinBaseline.code
      (RegisterTrace.Jobs.PinBaseline.initial pinLayout pinMem) y 41 ∧
      y.mem 2 = 1 ∧ y.mem 3 = 1 ∧ y.mem 4 = 0 ∧
      (∀ r, Fits 4 (y.regs r)) ∧
      (∀ p < 3, Fits 4 (y.mem (2 + p))) := by
  obtain ⟨y, he, hslots, _, hregs, _, hdst⟩ :=
    RegisterTrace.Jobs.PinBaseline.code_exec 4 pinLayout pinMem
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j hj => by
        dsimp [pinLayout] at hj
        obtain rfl : j = 0 := by omega
        decide)
  refine ⟨y, he, ?_, ?_, ?_, hregs, hdst⟩
  · simpa [pinLayout, pinMem, RegisterTrace.Jobs.PinBaseline.Layout.field] using
      hslots 0 (by decide)
  · simpa [pinLayout, pinMem, RegisterTrace.Jobs.PinBaseline.Layout.field] using
      hslots 1 (by decide)
  · simpa [pinLayout, pinMem, RegisterTrace.Jobs.PinBaseline.Layout.field] using
      hslots 2 (by decide)

example :
    ∃ y, ExecWithin 4 RegisterTrace.Jobs.PinBaseline.code
      (RegisterTrace.Jobs.PinBaseline.initial ⟨0, 1, 2, 2, 2, 0⟩ pinMem) y 54 ∧
      (∀ r, Fits 4 (y.regs r)) ∧
      ∀ (p : Fin 2) (j : Fin 2), Fits 4 (y.mem (2 + p.val * 2 + j.val)) := by
  obtain ⟨y, he, _, _, hregs, _, hdst⟩ :=
    RegisterTrace.Jobs.PinBaseline.code_rows 4 ⟨0, 1, 2, 2, 2, 0⟩ pinMem
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j hj => by
        dsimp [pinLayout] at hj
        obtain rfl : j = 0 := by omega
        decide)
  exact ⟨y, he, hregs, hdst⟩

-- Boundary controls: width drops when `count = 0`, `data` is independent of `cells`, and
-- an oversized prefix cell overflows at `w = 2`.
example :
    let L0 : RegisterTrace.Jobs.PinBaseline.Layout := ⟨0, 0, 0, 4, 0, 0⟩
    let L1 : RegisterTrace.Jobs.PinBaseline.Layout := ⟨0, 0, 0, 1, 1, 2⟩
    (0 < L0.width ∧ Fits 2 2 ∧ L0.source + L0.prefixLen ≤ L0.target ∧
      Fits 2 (L0.target + L0.cells) ∧ ¬Fits 2 L0.width) ∧
    (0 < L1.width ∧ Fits 2 2 ∧ Fits 2 L1.width ∧ L1.source + L1.prefixLen ≤ L1.target ∧
      Fits 2 (L1.target + L1.cells) ∧ ¬Fits 2 (L1.prefixLen + 2 * L1.data)) ∧
    ¬Fits 2 ((fun _ => 4) 0) := by
  decide

/-! ## SlotInstaller -/

private def slotMem (a : ℕ) : ℕ :=
  match a with
  | 0 => 5
  | 1 => 1
  | 2 => 0
  | _ => 0

example :
    let y := RegisterTrace.Jobs.Writer.SlotInstaller.afterSlots 2
      (RegisterTrace.Jobs.Writer.SlotInstaller.initial 0 6 2 3 slotMem)
    ExecWithin 4 RegisterTrace.Jobs.Writer.SlotInstaller.code
      (RegisterTrace.Jobs.Writer.SlotInstaller.initial 0 6 2 3 slotMem) y 44 ∧
      (∀ r, Fits 4 (y.regs r)) ∧
      (∀ i < 2, ∀ j < 3, Fits 4 (y.mem (0 + i * 3 + j))) ∧
      ∀ k < 4, Fits 4 (y.mem (6 + k)) :=
  RegisterTrace.Jobs.Writer.SlotInstaller.code_exec 4 0 6 2 3 slotMem
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i hi j hj => by
      match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 => decide
      | _ + 2, _ | _, _ + 3 => omega)

-- Boundary controls: `step` drops when `count = 0`, and an oversized command cell fails `Fits 2`.
example :
    (Fits 2 3 ∧ 3 ≤ 4 ∧ Fits 2 (0 + 0 * 4) ∧ Fits 2 (0 + 2 * 0) ∧ ¬Fits 2 4) ∧
    ¬Fits 2 ((fun _ => 4) (0 + 0 * 3 + 0)) := by
  decide

/-! ## RectangularWireGather -/

private def gatherLayout : RectangularWireGather.Layout :=
  ⟨0, 3, 2, 2, 8⟩

private def gatherMem (a : ℕ) : ℕ := a % 5

example :
    ∃ y, Exec 4 RectangularWireGather.code
      (RectangularWireGather.initial gatherLayout gatherMem) y 46 ∧
      y.mem 8 = 0 ∧ y.mem 9 = 1 ∧ y.mem 10 = 3 ∧ y.mem 11 = 4 ∧
      (∀ r, Fits 4 (y.regs r)) ∧
      ∀ i < 4, Fits 4 (y.mem (8 + i)) := by
  obtain ⟨y, he, hImg, _, hRegs, hOut⟩ :=
    RectangularWireGather.code_exec 4 gatherLayout gatherMem
      (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
      (fun i hi => by
        dsimp [gatherLayout, RectangularWireGather.count] at hi
        match i with
        | 0 | 1 | 2 | 3 => decide
        | _ + 4 => omega)
  refine ⟨y, he, ?_, ?_, ?_, ?_, hRegs, hOut⟩
  · simpa [gatherLayout, gatherMem, RectangularWireGather.sourceAt] using hImg 0 (by decide)
  · simpa [gatherLayout, gatherMem, RectangularWireGather.sourceAt] using hImg 1 (by decide)
  · simpa [gatherLayout, gatherMem, RectangularWireGather.sourceAt] using hImg 2 (by decide)
  · simpa [gatherLayout, gatherMem, RectangularWireGather.sourceAt] using hImg 3 (by decide)

-- Boundary controls: `pitch` drops when `rows = 0`, `Fits w 1` fails at `w = 0`, and
-- an oversized gathered source cell fails `Fits 2`.
example :
    let L0 : RectangularWireGather.Layout := ⟨0, 4, 0, 0, 0⟩
    let Lz : RectangularWireGather.Layout := ⟨0, 0, 0, 0, 0⟩
    (RectangularWireGather.Separated L0 ∧ Fits 2 (RectangularWireGather.sourceEnd L0) ∧
      Fits 2 (L0.target + RectangularWireGather.count L0) ∧ Fits 2 1 ∧ ¬Fits 2 L0.pitch) ∧
    (RectangularWireGather.Separated Lz ∧ Fits 0 (RectangularWireGather.sourceEnd Lz) ∧
      Fits 0 (Lz.target + RectangularWireGather.count Lz) ∧ Fits 0 Lz.pitch ∧ ¬Fits 0 1) ∧
    ¬Fits 2 ((fun _ => 4) (RectangularWireGather.sourceAt ⟨0, 1, 1, 1, 2⟩ 0)) := by
  refine ⟨⟨Or.inl (by decide), by decide, by decide, by decide, by decide⟩,
    ⟨Or.inl (by decide), by decide, by decide, by decide, by decide⟩, by decide⟩

/-! ## StreamFinalRead -/

private def readMem (a : ℕ) : ℕ := a % 7

example :
    let y := RegisterTrace.Jobs.Writer.FinalRead.afterReads 3
      (RegisterTrace.Jobs.Writer.FinalRead.initial 2 3 readMem)
    Exec 4 RegisterTrace.Jobs.Writer.FinalRead.code
      (RegisterTrace.Jobs.Writer.FinalRead.initial 2 3 readMem) y 17 ∧
      (∀ k ≤ 3, ∀ r, Fits 4
        ((RegisterTrace.Jobs.Writer.FinalRead.afterReads k
          (RegisterTrace.Jobs.Writer.FinalRead.initial 2 3 readMem)).regs r)) ∧
      ∀ i < 3, Fits 4 (y.mem (2 + i)) :=
  RegisterTrace.Jobs.Writer.FinalRead.code_exec 4 2 3 readMem (by decide) (by decide)
    (fun i hi => by
      match i with
      | 0 | 1 | 2 => decide
      | _ + 3 => omega)

-- Tight boundary for `load_at`: at `w = 2`, `base = 2, count = 2, i = 1` has `base + i = 3 < 4`
-- and `count - i = 1 < 4` even though `base + count = 4` exceeds `2 ^ 2 - 1`.
example :
    ¬Fits 2 (2 + 2) ∧
      ∃ y, Exec 2 (.op (.load RegisterTrace.Jobs.Writer.FinalRead.ReadReg.word
        RegisterTrace.Jobs.Writer.FinalRead.ReadReg.cursor) : Code .exact 5)
        (RegisterTrace.Jobs.Writer.FinalRead.afterReads 1
          (RegisterTrace.Jobs.Writer.FinalRead.initial 2 2 (fun a => a % 4))) y 1 ∧
        y.regs RegisterTrace.Jobs.Writer.FinalRead.ReadReg.word = 3 ∧
        ∀ r, Fits 2 (y.regs r) := by
  refine ⟨by decide, ?_⟩
  exact RegisterTrace.Jobs.Writer.FinalRead.load_at 2 2 2 (fun a => a % 4) ⟨1, by decide⟩
    (by decide) (by decide) (by decide)

-- Boundary controls: `w = 0` at `base = count = 0` and oversized stream cell at `w = 2`.
example :
    (Fits 0 (0 + 0) ∧ ¬Fits 0 1) ∧ ¬Fits 2 ((fun _ => 4) (2 + 0)) := by
  decide

/-! ## StreamWriter -/

private def writerState (payloadVal : ℕ) : Data 12 :=
  ⟨![0, 4, 4, 4, 3, 5, 1, payloadVal, 0, 1, 0, 0], fun _ => 0⟩

example :
    Exec 4 RegisterTrace.Jobs.Writer.beginCode (writerState 1)
      (RegisterTrace.Jobs.Writer.beginData (writerState 1)) 8 :=
  RegisterTrace.Jobs.Writer.beginCode_exec 4 (writerState 1)
    (by decide) (by decide) (by decide) (by decide) rfl

example :
    Exec 3 RegisterTrace.Jobs.Writer.appendCode (writerState 1)
      (RegisterTrace.Jobs.Writer.appendData (writerState 1)) 3 ∧
      Fits 3 ((RegisterTrace.Jobs.Writer.appendData (writerState 1)).mem 0) :=
  RegisterTrace.Jobs.Writer.appendCode_exec 3 (writerState 1) rfl
    (by decide) (by decide) (by decide)

example :
    Exec 3 RegisterTrace.Jobs.Writer.closeCode (writerState 1)
      (RegisterTrace.Jobs.Writer.closeData (writerState 1)) 22 ∧
      Fits 3 ((RegisterTrace.Jobs.Writer.closeData (writerState 1)).regs
        RegisterTrace.Jobs.Writer.Reg.one) ∧
      ∀ j < 3, Fits 3 ((RegisterTrace.Jobs.Writer.closeData (writerState 1)).mem (1 + j)) :=
  RegisterTrace.Jobs.Writer.closeCode_exec 3 (writerState 1) rfl
    (by decide) (by decide) (by decide)

-- Boundary controls: oversized payload in `appendCode_exec` at `w = 2`, and `w = 0` with
-- `header = width = len = 0` in `closeCode_exec`.
example :
    let xApp : Data 12 := ⟨![0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0], fun _ => 0⟩
    let xZero : Data 12 := ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], fun _ => 0⟩
    (Fits 2 (xApp.regs RegisterTrace.Jobs.Writer.Reg.cursor + 1) ∧
      Fits 2 (xApp.regs RegisterTrace.Jobs.Writer.Reg.len + 1) ∧
      ¬Fits 2 (xApp.regs RegisterTrace.Jobs.Writer.Reg.payload)) ∧
    (Fits 0 (xZero.regs RegisterTrace.Jobs.Writer.Reg.header +
        xZero.regs RegisterTrace.Jobs.Writer.Reg.width) ∧
      Fits 0 (xZero.regs RegisterTrace.Jobs.Writer.Reg.len) ∧ ¬Fits 0 1) := by
  decide

end CslibFrontierTests.WordRAMTraceGatherStream
