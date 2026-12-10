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

Non-vacuous unit tests exercising `decodeKXCode`, `liftCode`, and `buildPrefixTableCode`:
* `decodeKXCode` decodes a positive index into `(k, x)` while preserving lower registers and
  memory;
* `liftCode` relocates a memory-mutating program along an embedding while preserving untouched
  registers and memory (`y.mem ≠ x.mem`);
* `buildPrefixTableCode` builds a runtime lookup table up to top-of-memory (`tabBase + 2 ^ 2 =
  2 ^ 6`), computes nontrivial entries via `relocateEvalCode`, re-zeros scratch, preserves disjoint
  memory, and leaves `y.mem ≠ x.mem`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansTableBuildPrefix

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## `decodeKXCode` -/

example :
    let x : Data 17 :=
      { regs := fun i =>
          if i.val = 0 then 7
          else if i.val = 10 then 6
          else if i.val = 14 then 1
          else if i.val = 16 then 2
          else 0
        mem := fun a => a + 5 }
    (∃ y, ExecBounded 8 10 (decodeKXCode 1) x y 22 ∧
        y.regs 11 = 2 ∧ y.regs 12 = 2 ∧ y.regs 0 = 7 ∧ y.mem = x.mem) ∧
      ¬(decodeKXCode 1).ReadsWidth := by
  intro x
  obtain ⟨y, hy, _, _, _, hr10, hr11, hmem, hpres⟩ :=
    decodeKXCode_execBounded (r_p := 1) (w := 8) (L := 10) (idx := 6) (kMax := 2)
      (by decide) (by decide) (by decide) rfl rfl rfl (x := x)
  exact ⟨⟨y, hy, hr10, hr11, hpres 0 (Or.inl (by decide)), hmem⟩, decodeKXCode_not_readsWidth 1⟩

/-! ## `liftCode` -/

example :
    let c : Code .standard 2 := .seq (.op (.const 0 5)) (.op (.store 0 1))
    let emb : Fin 2 → Fin 4 := ![1, 3]
    let x₂ : Data 4 := ⟨![10, 0, 20, 42], fun _ => 9⟩
    (∃ y₂, ExecBounded 8 10 (liftCode emb c) x₂ y₂ 2 ∧
        y₂.mem 5 = 42 ∧ y₂.mem 0 = 9 ∧ y₂.mem ≠ x₂.mem ∧
        y₂.regs 0 = 10 ∧ y₂.regs 2 = 20) ∧
      ¬(liftCode emb c).ReadsWidth := by
  intro c emb x₂
  let x₁ : Data 2 := ⟨![0, 42], fun _ => 9⟩
  have hc : ExecBounded (B := .standard) 8 10 c x₁ ((x₁.set 0 5).write 5 42) 2 :=
    (ExecBounded.const (by decide)).seq (ExecBounded.store (by decide))
  have hinj : Function.Injective emb := fun a b h => by
    fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢
  obtain ⟨y₂, hy₂, _, hmem, hpres⟩ :=
    liftCode_execBounded emb hinj (x₂ := x₂)
      (funext fun i => by fin_cases i <;> rfl) rfl hc
  refine ⟨⟨y₂, hy₂, ?_, ?_, ?_, hpres 0 fun i => by fin_cases i <;> decide,
      hpres 2 fun i => by fin_cases i <;> decide⟩,
    liftCode_not_readsWidth emb (by simp [c, Code.ReadsWidth, Op.ReadsWidth])⟩
  · simp [hmem, Data.write, x₁]
  · simp [hmem, Data.write, x₁]
  · intro h
    have h5 := congrFun h 5
    simp [hmem, Data.write, x₂] at h5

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
          else if i.val = 7 then 60
          else if i.val = 8 then 1
          else 0
        mem := fun a => if 32 ≤ a ∧ a < 48 then 0 else a + 1 }
    (∃ y, ExecBounded 6 64 (buildPrefixTableCode doubleMemProg 2) x y 5450 ∧
        y.mem 61 = 0 ∧ y.mem 62 = 0 ∧ y.mem 63 = 2 ∧
        y.mem 35 = 0 ∧ y.mem 10 = 11 ∧ y.mem 59 = 60 ∧ y.mem 64 = 65 ∧
        y.mem ≠ x.mem ∧ y.regs 5 = 32 ∧ y.regs 6 = 0 ∧ y.regs 7 = 60 ∧ y.regs 8 = 1) ∧
      ¬(buildPrefixTableCode doubleMemProg 2).ReadsWidth := by
  intro x
  have hnw : ¬doubleMemProg.ReadsWidth := by decide
  obtain ⟨y, hy, htab, hscr, hout, hr5, hr6, hr7, hr8⟩ :=
    buildPrefixTableCode_execBounded (r_p := 2) (w := 6) (L := 64)
      (tabBase := 60) (scrBase := 32) (kMax := 1) (cMax := 2)
      (f := fun _ x₀ => 2 * x₀.val) hnw (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
      doubleMemProg_eval (x := x) rfl rfl rfl rfl fun a ha1 ha2 => by
        simp [x, ha1, show a < 48 by omega]
  have hy61 : y.mem 61 = 0 := htab 0 ⟨0, by decide⟩ (by decide)
  have hy62 : y.mem 62 = 0 := htab 1 ⟨0, by decide⟩ (by decide)
  have hy63 : y.mem 63 = 2 := htab 1 ⟨1, by decide⟩ (by decide)
  refine ⟨⟨y, hy, hy61, hy62, hy63, hscr 35 (by decide) (by decide),
      hout 10 (by decide) (by decide), hout 59 (by decide) (by decide),
      hout 64 (by decide) (by decide), ?_, hr5, hr6, hr7, hr8⟩,
    buildPrefixTableCode_not_readsWidth 2 hnw⟩
  intro hmem
  have h61 := congrFun hmem 61
  rw [hy61] at h61
  exact absurd h61 (by decide)

end CslibFrontierTests.WordRAMFourRussiansTableBuildPrefix
