/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.DyadicParameters.Input
import CslibFrontier.Tactic.NatLog

/-!
# Logarithmic admission and polynomial prefixes for parameter preparation

These original-scalar bounds include all fixed constants, the input header and both actual
power calls. They hold for every n, including zero and the small regime.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.DyadicParameters

open Cslib.WordRAM

private theorem budget_le_pow (n : ℕ) : wordBudget n + 1 ≤ (n + 2) ^ 13 := by
  have : 2 ^ 1 ≤ n + 2 := by omega
  have : 2427 ≤ (n + 2) ^ 12 := by nat_log
  have : n + 2 ≤ (n + 2) ^ 1 := (pow_one _).symm.le
  have : wordBudget n + 1 ≤ 2427 * (n + 2) := by unfold wordBudget; omega
  nat_log

/-- A fixed multiple of the original input-size logarithm suffices at every dimension. -/
theorem admissionWidth_le_log (n : ℕ) : admissionWidth n ≤ 13 * Nat.clog 2 (n + 2) := by
  have := budget_le_pow n
  unfold admissionWidth
  nat_log

private theorem threshold_pow_le (n : ℕ) : 2 ^ admissionWidth n ≤ (n + 2) ^ 14 := by
  have : 2 ≤ (n + 2) ^ 1 := (pow_one (n + 2)).symm ▸ by omega
  unfold admissionWidth
  exact (by nat_log : 2 ^ Nat.clog 2 (wordBudget n + 1) ≤ 2 * (wordBudget n + 1)).trans
    ((Nat.mul_le_mul_left 2 (budget_le_pow n)).trans (by nat_log))

/-- All successful prefixes at every sufficiently wide physical width have polynomial words
and support independent of that width. The input is just the original raw dimension. -/
theorem bounded_reachable_polynomial {W n : ℕ}
    (hW : 13 * Nat.clog 2 (n + 2) ≤ W) (s : State 16) (t : ℕ)
    (hr : Runs W (entryProgram.program Reg.fast) (State.init [n]) s t) :
    (∀ i, s.data.regs i < (n + 2) ^ 14) ∧ (∀ a, s.data.mem a < (n + 2) ^ 14) ∧
      ∀ a, (n + 2) ^ 14 ≤ a → s.data.mem a = 0 := by
  obtain ⟨regs, mem, support⟩ := bounded_reachable ((admissionWidth_le_log n).trans hW) s t hr
  have hb := threshold_pow_le n
  exact ⟨fun i => (regs i).trans_le hb, fun a => (mem a).trans_le hb,
    fun a ha => support a (hb.trans ha)⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.DyadicParameters
