/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildReloc

/-!
# Four-Russians `TableBuildReloc` Regression & Concrete Execution Tests

Non-vacuous unit tests exercising `zeroFillSliceCode` (clearing nonzero memory while preserving
outside addresses and live registers), `ofProgramCode_execBounded`, and `relocateEvalCode`
(relocating both `.store` and `.load` by a nonzero `rScrBase` offset while preserving memory
outside `[scrBase, scrBase + 2 ^ w₀)` and resetting `rAddr`).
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
  have hinj : Function.Injective ![(0 : Fin 6), 1, 2, 3, 4] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  obtain ⟨y, hy, hout, hin, hr0, hr1, hr4, hother⟩ :=
    zeroFillSliceCode_execBounded (w := 8) (L := 100) (x := x) 0 1 2 3 4
      (by decide) hinj (by decide) (by decide)
  refine ⟨⟨y, hy, hin 4 (by decide) (by decide), hin 5 (by decide) (by decide),
      hin 6 (by decide) (by decide), hout 3 (by decide), hout 7 (by decide), ?_,
      hr0, hr1, hr4, hother 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    zeroFillSliceCode_not_readsWidth 0 1 2 3 4⟩
  intro hmem
  have h4 := congrFun hmem 4
  rw [hin 4 (by decide) (by decide)] at h4
  exact absurd h4 (by decide)

/-! ## `ofProgramCode` & `relocateEvalCode` -/

private def memRelocProg : Program .standard 2 :=
  [.op (.const 0 3), .op (.const 1 5), .op (.store 0 1), .op (.const 1 0),
    .op (.load 1 0), .halt 1]

example :
    let d0 : Data 2 := ⟨![0, 0], fun _ => 0⟩
    let baseMem : ℕ → ℕ := fun a => if 20 ≤ a ∧ a < 28 then d0.mem (a - 20) else a + 100
    (∃ u, ExecBounded 8 8 (ofProgramCode memRelocProg) (embedData ![0, 0, 0] d0) u 116 ∧
        u.mem 8 = 0 ∧ u.regs ⟨4, by decide⟩ = 5) ∧
      (∃ y, ExecBounded 8 100 (relocateEvalCode memRelocProg)
          { embedData ![20, 0] (embedData ![0, 0, 0] d0) with mem := baseMem } y 348 ∧
          y.regs ⟨4, by decide⟩ = 5 ∧ y.regs ⟨5, by decide⟩ = 20 ∧ y.regs ⟨6, by decide⟩ = 0 ∧
          y.mem 3 = 103 ∧ y.mem 19 = 119 ∧ y.mem 28 = 128) ∧
      ¬(relocateEvalCode memRelocProg).ReadsWidth := by
  intro d0 baseMem
  let d1 : Data 2 := d0.set 0 3
  let d2 : Data 2 := d1.set 1 5
  let d3 : Data 2 := d2.write 3 5
  let d4 : Data 2 := d3.set 1 0
  let d5 : Data 2 := d4.set 1 5
  have h0 : Next 3 memRelocProg ⟨0, d0⟩ ⟨1, d1⟩ := by
    simp [Next, step, memRelocProg, Op.eval, Data.put, Fits, d0, d1]
  have h1 : Next 3 memRelocProg ⟨1, d1⟩ ⟨2, d2⟩ := by
    simp [Next, step, memRelocProg, Op.eval, Data.put, Fits, d1, d2]
  have h2 : Next 3 memRelocProg ⟨2, d2⟩ ⟨3, d3⟩ := by
    simp [Next, step, memRelocProg, Op.eval, Data.set, d1, d2, d3]
  have h3 : Next 3 memRelocProg ⟨3, d3⟩ ⟨4, d4⟩ := by
    simp [Next, step, memRelocProg, Op.eval, Data.put, Fits, d3, d4]
  have h4 : Next 3 memRelocProg ⟨4, d4⟩ ⟨5, d5⟩ := by
    simp [Next, step, memRelocProg, Op.eval, Data.set, Data.write, d1, d2, d3, d4, d5]
  have h5 : step 3 memRelocProg ⟨5, d5⟩ = .halt 5 := by
    simp [step, memRelocProg, Data.set, Data.write, d0, d1, d2, d3, d4, d5]
  have hr : Runs 3 memRelocProg ⟨0, d0⟩ ⟨5, d5⟩ 5 :=
    .head _ _ _ _ h0 (.head _ _ _ _ h1 (.head _ _ _ _ h2
      (.head _ _ _ _ h3 (.head _ _ _ _ h4 (.refl _)))))
  have he : Executes 3 memRelocProg ⟨0, d0⟩ 5 6 := ⟨⟨5, d5⟩, 5, hr, h5, rfl⟩
  have hbd : d0.Bounded 3 := ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 3⟩
  have hnw : ¬memRelocProg.ReadsWidth := by decide
  obtain ⟨u, hu, humem, hur, _⟩ :=
    ofProgramCode_execBounded (w := 8) hnw (by decide) (by decide) hbd he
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

end CslibFrontierTests.WordRAMFourRussiansTableBuildReloc
