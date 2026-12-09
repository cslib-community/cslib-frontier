/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.LookupStep
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.LookupDigits

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native cube-digit lookup scan

The actual loop reads every original cube word once and returns the existing completed
leaf index, exact star/P0 counts and a valid order flag. Its invariant counts fixed P0
occurrences with Mathlib's count, so no precomputed order or index certificate is needed.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Persistent actual register contents used by a raw cube lookup scan. -/
structure LookupParameters (L C : ℕ) (x : Data registers) : Prop where
  /-- Original depth. -/
  levels : x.regs Reg.levels = L
  /-- Real input cube pointer. -/
  cube : x.regs Reg.cube = C
  /-- Constant zero. -/
  nil : x.regs Reg.nil = 0
  /-- Constant one. -/
  one : x.regs Reg.one = 1
  /-- Constant P0 digit. -/
  nine : x.regs Reg.nine = 9
  /-- Constant radix and star digit. -/
  ten : x.regs Reg.ten = 10

/-- The native loop computes every final lookup scalar from the actual cube words. -/
theorem exec_lookupLoop {w L m t C : ℕ} (x : Data registers) (π : Cube L)
    (hπ : IsBox m t π) (hx : LookupParameters L C x)
    (hread : ∀ i < L, x.mem (C + i) = rawCubeDigit π i)
    (hlevel : x.regs Reg.level = 0) (hpow : x.regs Reg.power = 1)
    (hcode : x.regs Reg.completion = 0) (hstars : x.regs Reg.stars = 0)
    (hpop : x.regs Reg.population = 0) (hseen : x.regs Reg.fixedSeen = 0)
    (hinvalid : x.regs Reg.invalid = 0)
    (hfit : Fits w (C + 10 ^ L + L + 20)) :
    ∃ y, ExecWithin w (.loop (.lt Reg.level Reg.levels) lookupDigit) x y (18 * L + 2) ∧
      y.mem = x.mem ∧ LookupParameters L C y ∧ y.regs Reg.level = L ∧
      y.regs Reg.power = 10 ^ L ∧
      y.regs Reg.completion = (Encoding.leafIndex π.starsToP0).val ∧
      y.regs Reg.stars = π.starLevels.card ∧
      y.regs Reg.population = π.starLevels.card + π.P0Levels.card ∧
      y.regs Reg.invalid = 0 ∧
      (∀ i, ¬LookupLocal i → y.regs i = x.regs i) := by
  let raw := rawCubeDigit π
  let P (j : ℕ) (y : Data registers) : Prop :=
    y.mem = x.mem ∧ y.regs Reg.power = 10 ^ j ∧
      y.regs Reg.completion = lookupCompletion raw j ∧
      y.regs Reg.stars = Nat.count (fun i => raw i = 10) j ∧
      y.regs Reg.population = Nat.count (fun i => raw i = 9 ∨ raw i = 10) j ∧
      y.regs Reg.fixedSeen = (if Nat.count (fun i => raw i = 9) j = 0 then 0 else 1) ∧
      y.regs Reg.invalid = 0
  wram_loop_count P limit L cost 16 [hlevel, hx.levels]
  · refine ⟨by simp [hpow], by simp [hcode, lookupCompletion], by simp [hstars],
      by simp [hpop], by simp [hseen], hinvalid⟩
  · intro k hk v m' hkl ⟨hm, hpower, hc, hs, hf, hv, hinv⟩
    wram_call (exec_lookupDigit (v := if Nat.count (fun i => raw i = 9) k = 0 then 0 else 1)
      _ hk (rawCubeDigit_le_ten π _) (Nat.count_le _)
      (Nat.count_le _) (lookupCompletion_lt fun i _ => rawCubeDigit_le_ten π i)
      (by split <;> omega)
      (fun hstar => ite_eq_left (Nat.count_of_forall_not fun i hi hh =>
        rawCubeDigit_no_fixed_before_star hπ hk hstar ⟨i, hi, hh⟩))
      _ _ _ _ _ _ _ _ _ _ _ _ _ hfit)
      [hx.cube, hm, hread _ hk, hkl, hs, hf, hc, hv, hinv, hpower, hx.nil, hx.one, hx.nine, hx.ten]
      with z ⟨hzm, hzl, hzp, hzc, hzs, hzf, hzv, hzi, -⟩
    refine ⟨le_rfl, hzl, hzm.trans (by wram_simp [hm]), hzp,
      by simpa only [lookupCompletion] using hzc, by simpa only [Nat.count_succ] using hzs,
      by simpa only [Nat.count_succ] using hzf, ?_, hzi⟩
    rw [hzv, Nat.count_succ]
    by_cases hd : raw k = 9 <;> simp [raw, hd]
  · rintro v m' hdone ⟨hm, hpower, hc, hs, hf, -, hinv⟩
    refine ⟨by omega, hm, ⟨by wram_simp [hx.levels], by wram_simp [hx.cube],
      by wram_simp [hx.nil], by wram_simp [hx.one], by wram_simp [hx.nine],
      by wram_simp [hx.ten]⟩, hdone, hpower,
      by simpa only [raw, lookupCompletion_rawCubeDigit] using hc,
      by simpa only [raw, count_rawCubeDigit_stars] using hs,
      by simpa only [raw, count_rawCubeDigit_population] using hf, hinv,
      fun i hi => Data.havoc_regs_of_preserves (by decide +kernel +revert) _ _ _⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
