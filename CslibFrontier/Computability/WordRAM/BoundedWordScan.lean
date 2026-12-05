/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.CopySum
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Fixed native checks of word arrays

One scan checks an inclusive bound on each word in a memory interval. The other checks
the sum against a supplied budget by decrementing the remaining budget and recording
rejection if a subtraction would underflow. Neither scan writes to memory.

## Main definitions

* `Cslib.WordRAM.BoundedWordScan.boundCode`: check a bound separately for each word.
* `Cslib.WordRAM.BoundedWordScan.sumCode`: check one total budget for the interval.
* `Cslib.WordRAM.BoundedWordScan.initial`: supply the array base, length, and limit.

## Main results

* `Cslib.WordRAM.BoundedWordScan.bound_exec`: the per-word scan takes at most `8 * count + 5` ticks.
* `Cslib.WordRAM.BoundedWordScan.sum_exec_remaining`: the budget scan takes at most
  `9 * count + 5` ticks and returns the exact remaining budget as truncated subtraction.
-/

@[expose] public section

namespace Cslib.WordRAM.BoundedWordScan

open ArrayCopySum (wordSum)

namespace Reg

/-- Base of the source interval. -/
abbrev src : Fin 8 := 0
/-- Number of words to test. -/
abbrev len : Fin 8 := 1
/-- Current offset. -/
abbrev idx : Fin 8 := 2
/-- Address temporary. -/
abbrev addr : Fin 8 := 3
/-- Loaded source word. -/
abbrev value : Fin 8 := 4
/-- Constant one. -/
abbrev one : Fin 8 := 5
/-- Inclusive limit or remaining budget. -/
abbrev cap : Fin 8 := 6
/-- Boolean verdict. -/
abbrev verdict : Fin 8 := 7

end Reg

open Reg

/-- Check each word individually against an inclusive constant bound. -/
def boundCode : Code .exact 8 := ram_exact[
  idx ← #0; one ← #1; verdict ← #1;
  while idx < len do [
    addr ← src + idx; value ← *addr;
    if cap < value then [ verdict ← #0 ] else [ verdict ← verdict ];
    idx ← idx + one ] ]

/-- Check the total against a supplied budget with guarded subtraction. -/
def sumCode : Code .exact 8 := ram_exact[
  idx ← #0; one ← #1; verdict ← #1;
  while idx < len do [
    addr ← src + idx; value ← *addr;
    if cap < value then [ verdict ← #0; cap ← #0 ] else [ cap ← cap - value ];
    idx ← idx + one ] ]

/-- Initialize the base, length and bound or initial budget. -/
def initial (base count limit : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![base, count, 0, 0, 0, 0, limit, 0], mem⟩

/-- The scan has a bounded initial state whenever its interval and limit fit. -/
theorem initial_bounded {w base count limit : ℕ} (mem : ℕ → ℕ)
    (hspan : Fits w (base + count)) (hlimit : Fits w limit) (hmem : ∀ j, Fits w (mem j)) :
    (initial base count limit mem).Bounded w := by
  have hBase := hspan.of_le (Nat.le_add_right base count)
  have hCount := hspan.of_le (Nat.le_add_left count base)
  have hZero := fits_zero w
  refine ⟨fun j => ?_, hmem⟩
  fin_cases j <;> first | exact hBase | exact hCount | exact hlimit | exact hZero

open Classical in
/-- The first scan accepts exactly when each addressed word meets the individual bound. -/
theorem bound_exec {w base count limit : ℕ} (mem : ℕ → ℕ)
    (hspan : Fits w (base + count)) (h1 : Fits w 1) :
    ∃ y, ExecWithin w boundCode (initial base count limit mem) y (8 * count + 5) ∧
      y.mem = mem ∧
      y.regs verdict = (decide (∀ j < count, mem (base + j) ≤ limit)).toNat := by
  wram_exec [boundCode, initial]
  let P (j : ℕ) (y : Data 8) : Prop :=
    y.regs src = base ∧ y.regs len = count ∧ y.regs one = 1 ∧
    y.regs cap = limit ∧ y.mem = mem ∧
    y.regs verdict = (decide (∀ i < j, mem (base + i) ≤ limit)).toNat
  refine WP.of_spec (ExecWithin.loop_count (N := count) (T := 6) P
    (fun _ hy => hy.2.1) ?_ ?_ ?_) ?_
  · rintro y ⟨hs, hl, ho, hc, hm, hv⟩ hi
    have hall : (∀ i < y.regs idx + 1, mem (base + i) ≤ limit) ↔
        (∀ i < y.regs idx, mem (base + i) ≤ limit) ∧
          mem (base + y.regs idx) ≤ limit := Nat.forall_lt_succ_right
    have hread : y.mem (base + y.regs idx) = mem (base + y.regs idx) := congrFun hm _
    by_cases hbad : limit < mem (base + y.regs idx)
    · wram_exec [hs, ho, hc, hread, hbad]
      dsimp only [P]
      wram_simp [hs, hl, ho, hc, hm, hall, Nat.not_le_of_gt hbad]
      simp
    · wram_exec [hs, ho, hc, hread, hbad]
      dsimp only [P]
      wram_simp [hs, hl, ho, hc, hm, hv, hall, Nat.le_of_not_gt hbad]
  · wram_simp [Nat.zero_le]
  · dsimp only [P]
    wram_simp [initial]
    exact ⟨rfl, by simp⟩
  · rintro y ⟨⟨_, _, _, _, hm, hv⟩, _⟩
    exact ⟨by wram_simp; omega, hm, hv⟩

open Classical in
/-- Starting with arbitrary scratch registers, the scan preserves its input interval and
returns the remaining budget as well as the acceptance bit. -/
theorem sum_exec_remaining {w base count limit : ℕ} (x₀ : Data 8)
    (hs₀ : x₀.regs src = base) (hl₀ : x₀.regs len = count) (hc₀ : x₀.regs cap = limit)
    (hspan : Fits w (base + count)) (hLimit : Fits w limit) (h1 : Fits w 1) :
    ∃ y, ExecWithin w sumCode x₀ y (9 * count + 5) ∧ y.mem = x₀.mem ∧
      y.regs src = base ∧ y.regs len = count ∧
      y.regs cap = limit - wordSum x₀.mem base count ∧
      y.regs verdict = (decide (wordSum x₀.mem base count ≤ limit)).toNat := by
  let mem := x₀.mem
  wram_exec [sumCode]
  let P (j : ℕ) (y : Data 8) : Prop :=
    y.regs src = base ∧ y.regs len = count ∧ y.regs one = 1 ∧
    y.mem = mem ∧ y.regs cap = limit - wordSum mem base j ∧
    y.regs verdict = (decide (wordSum mem base j ≤ limit)).toNat
  refine WP.of_spec (ExecWithin.loop_count (N := count) (T := 7) P
    (fun _ hy => hy.2.1) ?_ ?_ ?_) ?_
  · rintro y ⟨hs, hl, ho, hm, hc, hv⟩ hi
    let j := y.regs idx
    let x := mem (base + j)
    have hj : y.regs idx = j := rfl
    have hread : y.mem (base + j) = x := congrFun hm _
    have hsum : wordSum mem base (j + 1) = wordSum mem base j + x := by
      rw [wordSum, Finset.sum_range_succ, ← wordSum]
    by_cases hbad : limit - wordSum mem base j < x
    · have hNo : ¬ wordSum mem base (j + 1) ≤ limit := by rw [hsum]; omega
      have hZero : limit - wordSum mem base (j + 1) = 0 := by omega
      wram_exec [hs, ho, hc, hread, hj, hbad]
      dsimp only [P]
      wram_simp [hs, hl, ho, hm, hj, hZero, hNo]
      simp
    · have hLe : x ≤ limit - wordSum mem base j := Nat.le_of_not_gt hbad
      have hFit : Fits w (limit - wordSum mem base j - x) := hLimit.of_le
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
      have hAdd : wordSum mem base (j + 1) ≤ limit ↔ wordSum mem base j ≤ limit := by
        rw [hsum]
        omega
      have hSub : limit - wordSum mem base j - x = limit - wordSum mem base (j + 1) := by
        rw [hsum, Nat.sub_sub]
      wram_exec [hs, ho, hc, hread, hj, hbad, hLe, hFit]
      dsimp only [P]
      wram_simp [hs, hl, ho, hm, hv, hj, hSub, hAdd]
  · wram_simp [Nat.zero_le]
  · dsimp only [P, wordSum]
    wram_simp [hs₀, hl₀, hc₀, Finset.sum_range_zero, Nat.sub_zero, Nat.zero_le, mem]
    rfl
  · rintro y ⟨⟨hs, hl, _, hm, hc, hv⟩, _⟩
    exact ⟨by wram_simp; omega, hm, hs, hl, hc, hv⟩

/-- The second scan accepts exactly when the sum of the physical words fits the budget. -/
theorem sum_exec {w base count limit : ℕ} (mem : ℕ → ℕ)
    (hspan : Fits w (base + count)) (hLimit : Fits w limit) (h1 : Fits w 1) :
    ∃ y, ExecWithin w sumCode (initial base count limit mem) y (9 * count + 5) ∧
      y.mem = mem ∧ y.regs verdict = (decide (wordSum mem base count ≤ limit)).toNat := by
  obtain ⟨y, he, hm, _, _, _, hv⟩ := sum_exec_remaining (initial base count limit mem)
    rfl rfl rfl hspan hLimit h1
  exact ⟨y, he, hm, hv⟩

end Cslib.WordRAM.BoundedWordScan

end
