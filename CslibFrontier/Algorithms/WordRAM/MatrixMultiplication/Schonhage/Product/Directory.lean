/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Transfer

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# One charged timestamp initialization for all product tiles

## Main results

* `QueriedProduct.exec_initializeDirectory`: clear the actual shared directory once and set
  the initial epoch and tile index, with a complete outside frame.

Subsequent kernel calls propagate their returned epoch. This initialization is not repeated
per tile or request.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM

/-- Actual directory stores and loop control, followed by the epoch/index setup. -/
public theorem exec_initializeDirectory {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w initializeDirectory x y (5 * 10 ^ L + 5) ∧
      Parameters L m N Q y ∧ y.regs Reg.epoch = 0 ∧ y.regs Reg.index = 0 ∧
      (∀ j < 10 ^ L, y.mem (stampBase L m N Q + j) = 0) ∧
      (∀ a, a < stampBase L m N Q ∨ memoryEnd L m N Q ≤ a → y.mem a = x.mem a) := by
  let H := 10 ^ L
  let P (k : ℕ) (z : Data 160) : Prop :=
    (∀ j < k, z.mem (stampBase L m N Q + j) = 0) ∧
    (∀ a, a < stampBase L m N Q ∨ memoryEnd L m N Q ≤ a → z.mem a = x.mem a)
  wram_exec [initializeDirectory]
  wram_loop_count P limit H cost 3 [hp.leaves]
  · wram_simp
    exact Nat.zero_le _
  · intro k hi v m' hk ⟨hzj, hza⟩
    have ha : Fits w (stampBase L m N Q + k) := allocated_fits hfit (by
      unfold memoryEnd
      dsimp only [H] at hi
      omega)
    have hn : Fits w (k + 1) := allocated_fits hfit (by
      unfold memoryEnd
      dsimp only [H] at hi
      omega)
    wram_exec * [hp.stamps, hp.zero, hp.one, hk, ha, hn]
    refine ⟨by wram_simp [hk], fun j hj => ?_, fun a ha' => ?_⟩
    · by_cases h : j = k
      · subst h
        wram_simp
      · wram_simp
        exact hzj j (by omega)
    · have hne : a ≠ stampBase L m N Q + k := by
        unfold memoryEnd at ha'
        dsimp only [H] at hi
        rcases ha' with ha' | ha' <;> omega
      wram_simp [hne]
      exact hza a ha'
  · rintro v m' - ⟨hyj, hya⟩
    wram_exec
    refine ⟨by regs_frame, by wram_simp, by wram_simp, ?_, ?_⟩
    · simpa only [Data.set_mem, Data.havoc_mem] using hyj
    · simpa only [Data.set_mem, Data.havoc_mem] using hya

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
