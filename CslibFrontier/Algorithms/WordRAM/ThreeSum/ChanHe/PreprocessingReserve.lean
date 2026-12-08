/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.PreprocessingProgram
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Executing the native ternary reservation

The forest controller computes its output reservation by actual multiplications and a native
countdown. The loop has no supplied exponentiation instruction or resource oracle.

## Main results

* `reserve_exec`: exact native power, loop count, memory frame and register frame.

The controller proof and its charged bound are original.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Preprocessing

open Cslib.WordRAM

/-- The power loop changes only its accumulator and countdown. -/
theorem reserve_preserves : ∀ i : Fin 128, i ≠ power → i ≠ remaining → reserve.Preserves i :=
  by decide

/-- Actual multiplication and subtraction compute the complete ternary-tree reservation. -/
theorem reserve_exec {w F : ℕ} (x : Data 128)
    (hp : x.regs power = 1) (hr : x.regs remaining = F + 1)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hs : x.regs scalar = 3)
    (hfit : Fits w (3 ^ (F + 1))) :
    ∃ y, ExecWithin w reserve x y (4 * (F + 1) + 2) ∧
      y.regs power = 3 ^ (F + 1) ∧ y.regs remaining = 0 ∧ y.mem = x.mem ∧
      ∀ i : Fin 128, i ≠ power → i ≠ remaining → y.regs i = x.regs i := by
  have hF : F + 1 < 3 ^ (F + 1) := Nat.lt_pow_self (by decide)
  refine WP.exists_execWithin ?_
  unfold reserve
  refine WP.loop_invariant
    (fun y => y.regs remaining ≤ F + 1 ∧ y.regs power = 3 ^ (F + 1 - y.regs remaining) ∧
      y.mem = x.mem)
    (fun y => y.regs remaining) (T := 2)
    ⟨by omega, by simp only [hp, hr, Nat.sub_self, pow_zero], rfl⟩
    (fun v m ⟨hle, hpow, hmem⟩ hc => by
      wram_simp at hle hpow
      have hpos : 0 < v remaining := by
        have hzero : (x.havoc powerBody v m).regs zero = 0 := by regs_frame
        wram_simp [Cond.holds_lt, hzero] at hc
        exact hc
      have hmul : Fits w (3 ^ (F + 1 - v remaining) * 3) := by
        rw [← pow_succ]
        exact hfit.of_le (Nat.pow_le_pow_right (by decide) (by omega))
      wram_exec * [powerBody, hpow, hmul]
      refine ⟨⟨by wram_simp; omega, ?_, by wram_simp [hmem]⟩, by wram_simp; omega⟩
      wram_simp [hpow]
      rw [← pow_succ]
      congr 1
      omega)
    (fun v m ⟨hle, hpow, hmem⟩ hc => by
      have hzero : (x.havoc powerBody v m).regs zero = 0 := by regs_frame
      have hend : (x.havoc powerBody v m).regs remaining = 0 := by
        simpa only [Cond.holds_lt, hzero, not_lt, Nat.le_zero] using hc
      exact ⟨by omega, by simpa only [hend, Nat.sub_zero] using hpow, hend, hmem,
        fun i hi hj =>
          Data.havoc_regs_of_preserves (c := powerBody) (reserve_preserves i hi hj) x v m⟩)

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Preprocessing
