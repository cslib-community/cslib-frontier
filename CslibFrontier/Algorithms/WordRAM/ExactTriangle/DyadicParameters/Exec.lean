/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.DyadicParameters.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall

/-!
# Actual native parameter computation from the original dimension

The original scalar n derives every logarithm, power and arithmetic fit. The actual calls
and all setup/copy/branch instructions are charged. No exponent, logarithm, power, parameter
table or execution certificate is an input to the public rule.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.DyadicParameters

open Cslib.WordRAM
open Cslib.Algorithms.ExactTriangle

/-- Original-scalar word envelope, including all fixed constants and both power calls. -/
@[expose] def wordBudget (n : ℕ) : ℕ := 2394 + 32 * (n + 1)

/-- Charged complete caller computation, before the final halt. -/
@[expose] def timeBound (n : ℕ) : ℕ :=
  4 * Nat.log 2 n + 8 * ParameterChoice.blocks n + 4 * ParameterChoice.level n + 33

/-- Computed dyadic parameters, original dimension and unchanged memory. -/
@[expose] def Post (n : ℕ) (x y : Data 16) : Prop :=
  y.regs Reg.side = n ∧ y.regs Reg.blocks = ParameterChoice.blocks n ∧
  y.regs Reg.level = ParameterChoice.level n ∧ y.regs Reg.window =
    ParameterChoice.window n ∧
  y.regs Reg.groups = ParameterChoice.groups n ∧
  y.regs Reg.tensorDepth = ParameterChoice.tensorDepth n ∧
  y.regs Reg.fast = (if 0 < ParameterChoice.blocks n then 1 else 0) ∧ y.mem = x.mem

/-- Execute the logarithm, rounded exponent arithmetic, two real powers and regime flag.
Memory and the original n are preserved. All fits follow from one original-scalar envelope. -/
theorem exec {w n : ℕ} (x : Data 16) (hn : x.regs Reg.side = n)
    (hfit : Fits w (wordBudget n)) :
    ∃ y, ExecWithin w program x y (timeBound n) ∧ Post n x y := by
  have ht : ParameterChoice.blocks n ≤ n :=
    (ParameterChoice.blocks_le_log n).trans (Nat.log_le_self 2 n)
  have hm : ParameterChoice.level n ≤ n :=
    (ParameterChoice.level_le_log n).trans (Nat.log_le_self 2 n)
  have hL : ParameterChoice.tensorDepth n ≤ 21 * n := Nat.mul_le_mul_left 21 hm
  have hg := (ParameterChoice.powers_le n).1
  have hD := (ParameterChoice.powers_le n).2
  have hlog := Nat.log_le_self 2 n
  have hblocks_eq : Nat.log 2 n / 2394 = ParameterChoice.blocks n := rfl
  have hlevel_eq : 63 * ParameterChoice.blocks n = ParameterChoice.level n := rfl
  have hdepth_eq : 21 * ParameterChoice.level n = ParameterChoice.tensorDepth n := rfl
  have hgroup_eq : 4 ^ (2 * ParameterChoice.blocks n) = ParameterChoice.groups n := rfl
  have hwin_eq : 4 ^ ParameterChoice.level n = ParameterChoice.window n := rfl
  dsimp only [wordBudget] at hfit
  refine WP.exists_execWithin ?_
  unfold Post program
  wram_exec [hn]
  wram_call (NatLog.exec _ ..) canonical with b ⟨blog, bmem, -, -⟩
  wram_exec [prepare, blog, hblocks_eq, hlevel_eq, hdepth_eq]
  wram_call (Power.exec 4 (2 * ParameterChoice.blocks n) (by decide) _ ..) canonical
    [hgroup_eq] with d ⟨dg, -, -, dmem, -, -⟩
  wram_exec [nextPower, dg, hgroup_eq]
  wram_call (Power.exec 4 (ParameterChoice.level n) (by decide) _ ..) canonical
    [hwin_eq] with f ⟨fD, -, -, fmem, -, -⟩
  wram_exec [finish, fD, hwin_eq]
  all_goals exact ⟨by wram_simp [timeBound]; omega, by wram_simp [hn], by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc], by wram_simp [fmem, dmem, bmem]⟩

/-- Actual execution is logarithmic, even using conservative bounds for both power calls. -/
theorem timeBound_le (n : ℕ) : timeBound n ≤ 16 * Nat.log 2 n + 33 := by
  have ht := ParameterChoice.blocks_le_log n
  have hm := ParameterChoice.level_le_log n
  unfold timeBound
  omega

end Cslib.Algorithms.WordRAM.ExactTriangle.DyadicParameters
