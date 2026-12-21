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
# Four-Russians `TableBuildReloc` Regression Tests

Non-vacuous unit tests exercising `relocateEvalCode` on `memRelocProg`: relocating both `.store`
and `.load` by a nonzero `rScrBase` offset while preserving memory outside
`[scrBase, scrBase + 2 ^ w₀)`, resetting `rAddr`, and yielding `y ≠ x` and `¬ReadsWidth`
(`w = 8, L = 100, scrBase = 20`), plus the top-of-memory boundary
(`w = 4, w₀ = 3, scrBase = 8, L = 16`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansTableBuildReloc

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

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
    let x : Data 7 := { embedData ![20, 0] (embedData ![0, 0, 0] d0) with mem := baseMem }
    (∃ y, ExecBounded 8 100 (relocateEvalCode memRelocProg) x y 324 ∧ y ≠ x ∧
        y.regs ⟨4, by decide⟩ = 5 ∧ y.regs ⟨5, by decide⟩ = 20 ∧ y.regs ⟨6, by decide⟩ = 0 ∧
        y.mem 3 = 103 ∧ y.mem 19 = 119 ∧ y.mem 28 = 128) ∧
      ¬(relocateEvalCode memRelocProg).ReadsWidth := by
  intro d0 baseMem x
  obtain ⟨hnw, hbd, he⟩ := memRelocProg_executes
  obtain ⟨y, hy, hymem, hyr4, hyr5, hyr6, _⟩ :=
    relocateEvalCode_execBounded (w := 8) (L := 100) (scrBase := 20) hnw
      (by decide) (by decide) (by decide) (by decide) hbd baseMem
      (fun a ha => by
        simp only [baseMem]
        split_ifs with h
        · rw [Nat.add_sub_cancel_left]
        · omega) he
  have hne : y ≠ x := fun hxy => by
    have h4 : y.regs ⟨4, by decide⟩ = x.regs ⟨4, by decide⟩ :=
      congrArg (fun d => d.regs ⟨4, by decide⟩) hxy
    have hx4 : x.regs ⟨4, by decide⟩ = 0 := by
      simp [x, embedData, Fin.append, Fin.addCases]
    rw [hyr4, hx4] at h4
    exact absurd h4 (by decide)
  refine ⟨⟨y, hy, hne, hyr4, hyr5, hyr6, hymem 3 (by decide), hymem 19 (by decide),
    hymem 28 (by decide)⟩, relocateEvalCode_not_readsWidth hnw⟩

example :
    let d0 : Data 2 := ⟨![0, 0], fun _ => 0⟩
    let baseMem : ℕ → ℕ := fun a => if 8 ≤ a ∧ a < 16 then d0.mem (a - 8) else a + 10
    let x : Data 7 := { embedData ![8, 0] (embedData ![0, 0, 0] d0) with mem := baseMem }
    ∃ y, ExecBounded 4 16 (relocateEvalCode memRelocProg) x y 324 ∧ y ≠ x ∧
      y.regs ⟨4, by decide⟩ = 5 ∧ y.regs ⟨5, by decide⟩ = 8 ∧ y.regs ⟨6, by decide⟩ = 0 ∧
      y.mem 7 = 17 ∧ y.mem 16 = 26 := by
  intro d0 baseMem x
  obtain ⟨hnw, hbd, he⟩ := memRelocProg_executes
  obtain ⟨y, hy, hymem, hyr4, hyr5, hyr6, _⟩ :=
    relocateEvalCode_execBounded (w := 4) (L := 16) (scrBase := 8) hnw
      (by decide) (by decide) (by decide) (by decide) hbd baseMem
      (fun a ha => by
        simp only [baseMem]
        split_ifs with h
        · rw [Nat.add_sub_cancel_left]
        · omega) he
  have hne : y ≠ x := fun hxy => by
    have h4 : y.regs ⟨4, by decide⟩ = x.regs ⟨4, by decide⟩ :=
      congrArg (fun d => d.regs ⟨4, by decide⟩) hxy
    have hx4 : x.regs ⟨4, by decide⟩ = 0 := by
      simp [x, embedData, Fin.append, Fin.addCases]
    rw [hyr4, hx4] at h4
    exact absurd h4 (by decide)
  exact ⟨y, hy, hne, hyr4, hyr5, hyr6, hymem 7 (by decide), hymem 16 (by decide)⟩

end CslibFrontierTests.WordRAMFourRussiansTableBuildReloc
