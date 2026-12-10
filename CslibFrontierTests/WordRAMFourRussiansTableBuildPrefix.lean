/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildPrefix

/-!
# Four-Russians `TableBuildPrefix` Regression Tests

Non-vacuous unit test exercising `buildPrefixTableCode`:
* fills a runtime lookup table up to top-of-memory (`tabBase + 2 ^ 2 = 2 ^ 6`) for `kMax = 1`
  (`0` at unused offset `0` and `k = 0, 1` at `prefixIndex` offsets `1, 2, 3`);
* computes nontrivial entries via `relocateEvalCode`, re-zeros scratch and `r_p + 4` from a
  nonzero initial value, preserves disjoint memory and base registers, leaves `y.mem ≠ x.mem`, and
  does not read word width.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansTableBuildPrefix

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## `buildPrefixTableCode` -/

private def doubleMemProg : Program .standard 2 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.bin .add 1 1 1), .halt 1]

private theorem doubleMemProg_eval (k : ℕ) (x : Fin (2 ^ k)) (hk : k ≤ 1) :
    ∃ t ≤ 2 ^ (2 * (k + 1)),
      Executes (2 * (k + 1)) doubleMemProg (.init [k, x.val]) (2 * x.val) t := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · fin_cases x
    exact ⟨4, by decide, Executes.of_run (fuel := 4) (by
      simp [run, step, State.init, Data.init, doubleMemProg, Op.eval, Op.bin, StandardOp.eval,
        BinOp.eval, Data.put, Data.set, Fits])⟩
  · fin_cases x <;>
      exact ⟨4, by decide, Executes.of_run (fuel := 4) (by
        simp [run, step, State.init, Data.init, doubleMemProg, Op.eval, Op.bin, StandardOp.eval,
          BinOp.eval, Data.put, Data.set, Fits])⟩

example :
    let x : Data 18 :=
      { regs := fun i =>
          if i.val = 5 then 32
          else if i.val = 6 then 7
          else if i.val = 7 then 60
          else if i.val = 8 then 1
          else 0
        mem := fun a => if 32 ≤ a ∧ a < 48 then 0 else if a = 60 then 99 else a + 1 }
    (∃ y, ExecBounded 6 64 (buildPrefixTableCode doubleMemProg 2) x y 3948 ∧
        y.mem 60 = 0 ∧ y.mem 61 = 0 ∧ y.mem 62 = 0 ∧ y.mem 63 = 2 ∧
        y.mem 35 = 0 ∧ y.mem 10 = 11 ∧ y.mem 59 = 60 ∧ y.mem 64 = 65 ∧
        y.mem ≠ x.mem ∧ y.regs 5 = 32 ∧ y.regs 6 = 0 ∧ y.regs 7 = 60 ∧ y.regs 8 = 1) ∧
      ¬(buildPrefixTableCode doubleMemProg 2).ReadsWidth := by
  intro x
  have hnw : ¬doubleMemProg.ReadsWidth := by decide
  obtain ⟨y, hy, htab, hy60, hscr, hout, hr5, hr6, hr7, hr8⟩ :=
    buildPrefixTableCode_execBounded (r_p := 2) (w := 6) (L := 64)
      (tabBase := 60) (scrBase := 32) (kMax := 1) (cMax := 2)
      (f := fun _ x₀ => 2 * x₀.val) hnw (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (by decide))
      doubleMemProg_eval (x := x) rfl rfl rfl fun a ha1 ha2 => by
        simp [x, ha1, show a < 48 by omega]
  have hy61 : y.mem 61 = 0 := htab 0 ⟨0, by decide⟩ (by decide)
  have hy62 : y.mem 62 = 0 := htab 1 ⟨0, by decide⟩ (by decide)
  have hy63 : y.mem 63 = 2 := htab 1 ⟨1, by decide⟩ (by decide)
  refine ⟨⟨y, hy, hy60, hy61, hy62, hy63, hscr 35 (by decide) (by decide),
      hout 10 (by decide) (by decide), hout 59 (by decide) (by decide),
      hout 64 (by decide) (by decide), ?_, hr5, hr6, hr7, hr8⟩,
    buildPrefixTableCode_not_readsWidth 2 hnw⟩
  intro hmem
  have h60 := congrFun hmem 60
  rw [hy60] at h60
  exact absurd h60 (by decide)

end CslibFrontierTests.WordRAMFourRussiansTableBuildPrefix
