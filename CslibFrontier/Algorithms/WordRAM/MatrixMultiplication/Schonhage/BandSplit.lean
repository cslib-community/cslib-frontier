/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandMeaning
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Charged native splitting of tensor-string digits

## Main results

* `BandPreparation.exec_split`: the actual base-seven digit loop computes the binary mask
  and both compressed offsets with every native arithmetic operation charged.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open BandDigits

/-- Fixed scalar inputs to a digit loop, without execution or fit assumptions. -/
structure SplitParameters (L : ℕ) (x : Data 96) : Prop where
  /-- Original depth. -/
  levels : x.regs levels = L
  /-- Constant one. -/
  one : x.regs one = 1
  /-- Constant two. -/
  two : x.regs two = 2
  /-- Constant three. -/
  three : x.regs three = 3
  /-- Constant four. -/
  four : x.regs four = 4
  /-- Constant seven. -/
  seven : x.regs seven = 7

/-- Remaining-digit equations and elementary counter bounds during the native scan. -/
structure SplitProgress (L a : ℕ) (x : Data 96) : Prop where
  /-- Parameters are retained. -/
  fixed : SplitParameters L x
  /-- Number of consumed levels. -/
  level_le : x.regs level ≤ L
  /-- Division only decreases the residual index. -/
  residue_le : x.regs residue ≤ a
  /-- Binary place weight. -/
  mask_power : x.regs maskPower = 2 ^ x.regs level
  /-- At most one outer place is consumed per level. -/
  outer_power : x.regs outerPower ≤ 3 ^ x.regs level
  /-- At most one inner place is consumed per level. -/
  inner_power : x.regs innerPower ≤ 4 ^ x.regs level
  /-- Partial binary value is below its next place. -/
  mask_acc : x.regs maskAcc < x.regs maskPower
  /-- Partial base-three value is below its next place. -/
  outer_acc : x.regs outerAcc < x.regs outerPower
  /-- Partial base-four value is below its next place. -/
  inner_acc : x.regs innerAcc < x.regs innerPower
  /-- The binary accumulator and remaining digits give the complete mask. -/
  mask_value : x.regs maskAcc + x.regs maskPower *
    (parts (L - x.regs level) (x.regs residue)).mask = (parts L a).mask
  /-- The outer accumulator and remaining digits give the complete outer offset. -/
  outer_value : x.regs outerAcc + x.regs outerPower *
    (parts (L - x.regs level) (x.regs residue)).outer = (parts L a).outer
  /-- The inner accumulator and remaining digits give the complete inner offset. -/
  inner_value : x.regs innerAcc + x.regs innerPower *
    (parts (L - x.regs level) (x.regs residue)).inner = (parts L a).inner

/-- One native digit iteration, using only bounds derived from the original index/depth. -/
theorem exec_splitBody {w : ℕ} (L a : ℕ) (x : Data 96) (hx : SplitProgress L a x)
    (hc : (Cond.lt level levels).Holds x) (hfit : Fits w (a + L + 16 * 10 ^ L + 16)) :
    ∃ y, ExecWithin w splitBody x y 11 ∧ SplitProgress L a y ∧ y.mem = x.mem ∧
      L - y.regs level < L - x.regs level := by
  have hj : x.regs level < L := by simpa only [Cond.holds_lt, hx.fixed.levels] using hc
  have hd : x.regs residue % 7 < 7 := Nat.mod_lt _ (by decide)
  have hpow (b : ℕ) (hb : b ≤ 10) : b ^ x.regs level ≤ 10 ^ L :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) hx.level_le)
  have h2pow : 2 ^ x.regs level ≤ 10 ^ L := hpow 2 (by decide)
  have hop : x.regs outerPower ≤ 10 ^ L := hx.outer_power.trans (hpow 3 (by decide))
  have hip : x.regs innerPower ≤ 10 ^ L := hx.inner_power.trans (hpow 4 (by decide))
  have hdiv : x.regs residue / 7 ≤ a := (Nat.div_le_self _ _).trans hx.residue_le
  have hsuble : x.regs residue % 7 - 3 < 4 := by omega
  have hmulO : x.regs residue % 7 * x.regs outerPower ≤ 6 * 10 ^ L := by nlinarith
  have hmulI : (x.regs residue % 7 - 3) * x.regs innerPower ≤ 4 * 10 ^ L := by
    nlinarith only [hip, hsuble]
  have haccO := hx.outer_acc
  have haccI := hx.inner_acc
  have haccM : x.regs maskAcc < 2 ^ x.regs level := hx.mask_power ▸ hx.mask_acc
  have hrest : L - x.regs level = L - (x.regs level + 1) + 1 := by omega
  wram_exec * [splitBody]
  · have hmval := hx.mask_value
    have hoval := hx.outer_value
    have hival := hx.inner_value
    rw [hrest, parts, ite_eq_left hc] at hmval hoval hival
    dsimp only at hmval hoval hival
    rw [hx.mask_power] at hmval
    refine ⟨?_, rfl, by wram_simp; omega⟩
    refine ⟨by regs_frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals wram_simp
    · omega
    · exact hdiv
    · rw [pow_succ]
    · rw [pow_succ]; exact Nat.mul_le_mul_right 3 hx.outer_power
    · exact hx.inner_power.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · omega
    · nlinarith only [haccO, hc]
    · exact haccI
    · nlinarith only [hmval]
    · nlinarith only [hoval]
    · exact hival
  · have hmval := hx.mask_value
    have hoval := hx.outer_value
    have hival := hx.inner_value
    rw [hrest, parts, ite_eq_right hc] at hmval hoval hival
    dsimp only at hmval hoval hival
    rw [hx.mask_power] at hmval
    refine ⟨?_, rfl, by wram_simp; omega⟩
    refine ⟨by regs_frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals wram_simp
    · omega
    · exact hdiv
    · rw [pow_succ]
    · exact hx.outer_power.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [pow_succ]; exact Nat.mul_le_mul_right 4 hx.inner_power
    · omega
    · exact haccO
    · nlinarith only [haccI, hsuble]
    · nlinarith only [hmval]
    · exact hoval
    · nlinarith only [hival]

/-- All digits are split by the fixed native loop. Scratch need not start at zero: every
accumulator and place weight is explicitly initialized and its initialization is charged. -/
theorem exec_split {w : ℕ} (L a : ℕ) (x : Data 96) (hx : SplitParameters L x)
    (ha : x.regs index = a) (hfit : Fits w (a + L + 16 * 10 ^ L + 16)) :
    ∃ y, ExecWithin w splitCode x y (13 * L + 10) ∧ SplitParameters L y ∧
      y.regs maskAcc = (parts L a).mask ∧ y.regs outerAcc = (parts L a).outer ∧
      y.regs innerAcc = (parts L a).inner ∧ y.mem = x.mem := by
  wram_exec * [splitCode, splitHead]
  wram_loop_invariant (fun y => SplitProgress L a y ∧ y.mem = x.mem)
    measure (fun y => L - y.regs level) cost 11 [hx.levels]
  · refine ⟨by regs_frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals wram_simp [ha, pow_zero, Nat.one_mul]
    all_goals omega
  · intro v m ⟨hy, hym⟩ hc
    wram_call (exec_splitBody L a _ hy (by wram_simp [Cond.holds_lt, hx.levels]; omega) hfit)
      with z ⟨hz, hm, ht⟩
    exact ⟨le_rfl, ⟨hz, by wram_simp [hm, hym]⟩, by wram_simp at ht; exact ht⟩
  · intro v m ⟨hy, hym⟩ hc
    have hlevel : v level = L := by
      have := hy.level_le
      wram_simp at this
      omega
    refine ⟨by omega, hy.fixed, ?_, ?_, ?_, hym⟩
    · have hmv := hy.mask_value
      wram_simp [hlevel, parts] at hmv
      exact hmv
    · have hov := hy.outer_value
      wram_simp [hlevel, parts] at hov
      exact hov
    · have hiv := hy.inner_value
      wram_simp [hlevel, parts] at hiv
      exact hiv

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandPreparation
