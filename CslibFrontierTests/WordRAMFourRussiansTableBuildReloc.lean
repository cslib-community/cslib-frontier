/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.BoundedAllocation
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildReloc

/-!
# Four-Russians `TableBuildReloc` & `BoundedAllocation` Regression Tests

Non-vacuous unit tests exercising `zeroFillSliceCode` (clearing nonzero memory while preserving
outside addresses and live registers, including top-of-memory boundary `base + len = 2 ^ w` and
aliased `rBase = rLen` with word-valid width-`3` data), `ofProgramCode_execBounded`, and
`relocateEvalCode` (relocating both `.store` and `.load` by a nonzero `rScrBase` offset while
preserving memory outside `[scrBase, scrBase + 2 ^ w₀)` and resetting `rAddr`, including
top-of-memory boundary `scrBase + 2 ^ w₀ = 2 ^ w`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansTableBuildReloc

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## `zeroFillSliceCode` -/

example :
    let x : Data 6 := ⟨![4, 3, 9, 8, 7, 77], fun a => a + 10⟩
    (∃ y, ExecBounded 8 100 (zeroFillSliceCode 0 1 2 3 4) x y 23 ∧
        y.mem 4 = 0 ∧ y.mem 5 = 0 ∧ y.mem 6 = 0 ∧
        y.mem 3 = 13 ∧ y.mem 7 = 17 ∧ y.mem ≠ x.mem ∧
        y.regs 0 = 4 ∧ y.regs 1 = 3 ∧ y.regs 4 = 1 ∧ y.regs 5 = 77) ∧
      ¬(zeroFillSliceCode (r := 6) 0 1 2 3 4).ReadsWidth := by
  intro x
  obtain ⟨y, hy, hout, hin, hr0, hr1, hr4, hother⟩ :=
    zeroFillSliceCode_execBounded (w := 8) (L := 100) (x := x) 0 1 2 3 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨y, hy, hin 4 (by decide) (by decide), hin 5 (by decide) (by decide),
      hin 6 (by decide) (by decide), hout 3 (by decide), hout 7 (by decide), ?_,
      hr0, hr1, hr4, hother 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    zeroFillSliceCode_not_readsWidth 0 1 2 3 4⟩
  intro hmem
  have h4 := congrFun hmem 4
  rw [hin 4 (by decide) (by decide)] at h4
  exact absurd h4 (by decide)

example :
    let x : Data 4 := ⟨![4, 5, 6, 7], fun a => a % 7 + 1⟩
    ∃ y, ExecBounded 3 8 (zeroFillSliceCode 0 0 1 2 3) x y 29 ∧
      y.mem 3 = 4 ∧ y.mem 4 = 0 ∧ y.mem 7 = 0 ∧ y.mem 8 = 2 ∧
      y.regs 0 = 4 ∧ y.regs 3 = 1 := by
  intro x
  obtain ⟨y, hy, hout, hin, hr0, _, hr3, _⟩ :=
    zeroFillSliceCode_execBounded (w := 3) (L := 8) (x := x) 0 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, hy, hout 3 (by decide), hin 4 (by decide) (by decide),
    hin 7 (by decide) (by decide), hout 8 (by decide), hr0, hr3⟩

/-! ## `ofProgramCode` & `relocateEvalCode` -/

private def memRelocProg : Program .standard 2 :=
  [.op (.const 0 3), .op (.const 1 5), .op (.store 0 1), .op (.const 1 0),
    .op (.load 1 0), .halt 1]

private theorem memRelocProg_executes :
    let d0 : Data 2 := ⟨![0, 0], fun _ => 0⟩
    ¬memRelocProg.ReadsWidth ∧ d0.Bounded 3 ∧ Executes 3 memRelocProg ⟨0, d0⟩ 5 6 :=
  ⟨by decide, ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 3⟩,
    Executes.of_run (fuel := 6) (by
      simp [run, step, memRelocProg, Op.eval, Data.put, Data.set, Data.write, Fits])⟩

example :
    let d0 : Data 2 := ⟨![0, 0], fun _ => 0⟩
    let baseMem : ℕ → ℕ := fun a => if 20 ≤ a ∧ a < 28 then d0.mem (a - 20) else a + 100
    (∃ u, ExecBounded 8 8 (ofProgramCode memRelocProg) (embedData ![0, 0, 0] d0) u 108 ∧
        u.mem 8 = 0 ∧ u.regs ⟨4, by decide⟩ = 5) ∧
      (∃ y, ExecBounded 8 100 (relocateEvalCode memRelocProg)
          { embedData ![20, 0] (embedData ![0, 0, 0] d0) with mem := baseMem } y 324 ∧
          y.regs ⟨4, by decide⟩ = 5 ∧ y.regs ⟨5, by decide⟩ = 20 ∧ y.regs ⟨6, by decide⟩ = 0 ∧
          y.mem 3 = 103 ∧ y.mem 19 = 119 ∧ y.mem 28 = 128) ∧
      ¬(relocateEvalCode memRelocProg).ReadsWidth := by
  intro d0 baseMem
  obtain ⟨hnw, hbd, he⟩ := memRelocProg_executes
  obtain ⟨u, hu, humem, hur, _⟩ :=
    ofProgramCode_execBounded (w := 8) hnw (by decide) (by decide) (by decide) hbd he
  obtain ⟨y, hy, hymem, hyr4, hyr5, hyr6, _⟩ :=
    relocateEvalCode_execBounded (w := 8) (L := 100) (scrBase := 20) hnw
      (by decide) (by decide) (by decide) (by decide) hbd baseMem
      (fun a ha => by
        simp only [baseMem]
        split_ifs with h
        · rw [Nat.add_sub_cancel_left]
        · omega) he
  refine ⟨⟨u, hu, humem 8 (by decide), hur⟩,
    ⟨y, hy, hyr4, hyr5, hyr6, hymem 3 (by decide), hymem 19 (by decide), hymem 28 (by decide)⟩,
    relocateEvalCode_not_readsWidth hnw⟩

example :
    let d0 : Data 2 := ⟨![0, 0], fun _ => 0⟩
    let baseMem : ℕ → ℕ := fun a => if 8 ≤ a ∧ a < 16 then d0.mem (a - 8) else a + 10
    ∃ y, ExecBounded 4 16 (relocateEvalCode memRelocProg)
        { embedData ![8, 0] (embedData ![0, 0, 0] d0) with mem := baseMem } y 324 ∧
      y.regs ⟨4, by decide⟩ = 5 ∧ y.regs ⟨5, by decide⟩ = 8 ∧ y.regs ⟨6, by decide⟩ = 0 ∧
      y.mem 7 = 17 ∧ y.mem 16 = 26 := by
  intro d0 baseMem
  obtain ⟨hnw, hbd, he⟩ := memRelocProg_executes
  obtain ⟨y, hy, hymem, hyr4, hyr5, hyr6, _⟩ :=
    relocateEvalCode_execBounded (w := 4) (L := 16) (scrBase := 8) hnw
      (by decide) (by decide) (by decide) (by decide) hbd baseMem
      (fun a ha => by
        simp only [baseMem]
        split_ifs with h
        · rw [Nat.add_sub_cancel_left]
        · omega) he
  exact ⟨y, hy, hyr4, hyr5, hyr6, hymem 7 (by decide), hymem 16 (by decide)⟩

end CslibFrontierTests.WordRAMFourRussiansTableBuildReloc
