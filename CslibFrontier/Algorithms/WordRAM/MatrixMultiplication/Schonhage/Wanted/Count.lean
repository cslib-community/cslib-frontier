/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.CountStep

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native count pass for wanted positions

## Main results

* `Wanted.exec_clearCounts`: initialize exactly the actual tile-count cells.
* `Wanted.exec_countQueries`: all original occurrences, including repetitions, are counted
  by the actual coordinate-loading and tile-index code in linear charged time.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

attribute [local wram_arith] countAddress tableAddress inputLimit

/-- Actual dense initialization of tile counts. It touches no query or computed table. -/
theorem exec_clearCounts {w L m N Q : ℕ} (x : Data 96) (hx : Parameters L m N Q x)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w clearCounts x y (5 * numBands L m N ^ 2 + 3) ∧
      Parameters L m N Q y ∧
      (∀ t < numBands L m N ^ 2, y.mem (countAddress L Q + t) = 0) ∧
      (∀ a, a < countAddress L Q ∨ countAddress L Q + numBands L m N ^ 2 ≤ a →
        y.mem a = x.mem a) := by
  let T := numBands L m N ^ 2
  let P (k : ℕ) (z : Data 96) : Prop :=
    (∀ t < k, z.mem (countAddress L Q + t) = 0) ∧
    (∀ a, a < countAddress L Q ∨ countAddress L Q + T ≤ a → z.mem a = x.mem a)
  wram_exec [clearCounts]
  wram_loop_count P limit T cost 3 [hx.tileCount]
  · intro k hn v m' hk ⟨hzt, hza⟩
    have hl := local_fits hfit
    have hend := memoryLimit_eq L m N Q
    have h10 := Nat.zero_le (10 ^ L)
    have hfaddr : Fits w (countAddress L Q + k) := hl.of_le (by wram_omega)
    have hnext : Fits w (k + 1) := hl.of_le (by dsimp [T] at hn; omega)
    wram_exec * [hk, hfaddr, hnext]
    refine ⟨by wram_simp [hk], fun t ht => ?_, fun a ha => ?_⟩
    · by_cases h : t = k
      · subst h
        wram_simp
      · wram_simp
        exact hzt t (by omega)
    · have hne : a ≠ countAddress L Q + k := by rcases ha with ha | ha <;> omega
      wram_simp [hne]
      exact hza a ha
  · rintro v m' - ⟨hyzero, hyframe⟩
    exact ⟨by omega, by regs_frame, hyzero, hyframe⟩

/-- Every original query is loaded and its actual tile computed. Duplicate input pairs
increase counts independently; the readonly input and both computed tables are preserved. -/
theorem exec_countQueries {w L m N Q : ℕ} (hm : m ≤ L) (pairs : ℕ → ℕ × ℕ)
    (hpairs : ∀ i < Q, (pairs i).1 < N ∧ (pairs i).2 < N) (x : Data 96)
    (hx : Parameters L m N Q x)
    (hinput : ∀ i < Q, x.mem (5 + 2 * i) = (pairs i).1 ∧
      x.mem (5 + 2 * i + 1) = (pairs i).2)
    (hzero : ∀ t < numBands L m N ^ 2, x.mem (countAddress L Q + t) = 0)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w countQueries x y (16 * Q + 3) ∧ Parameters L m N Q y ∧
      (∀ t < numBands L m N ^ 2,
        y.mem (countAddress L Q + t) = Nat.count (fun k => (tileKey L m N ∘ pairs) k = t) Q) ∧
      (∀ a, a < countAddress L Q ∨ countAddress L Q + numBands L m N ^ 2 ≤ a →
        y.mem a = x.mem a) := by
  let key := tileKey L m N ∘ pairs
  let T := numBands L m N ^ 2
  let P (k : ℕ) (z : Data 96) : Prop := Parameters L m N Q z ∧
    (∀ i < Q, z.mem (5 + 2 * i) = (pairs i).1 ∧ z.mem (5 + 2 * i + 1) = (pairs i).2) ∧
    (∀ t < T, z.mem (countAddress L Q + t) = Nat.count (fun k => key k = t) k) ∧
    (∀ a, a < countAddress L Q ∨ countAddress L Q + T ≤ a → z.mem a = x.mem a)
  wram_exec [countQueries]
  wram_loop_count P limit Q cost 14 [hx.queryCount]
  · exact ⟨by regs_frame, hinput, fun t ht => by simpa [Nat.count_zero] using hzero t ht⟩
  · intro k hn v m hk ⟨hzp, hzi, hzc, hzf⟩
    refine WP.of_spec (exec_countStep hm pairs hn (hpairs _ hn) _ hzp (by wram_simp [hk])
      (by wram_simp; exact hzi _ hn) (by wram_simp; exact hzc) hfit) ?_
    rintro u ⟨hu, hidx, hcounts, hf⟩
    refine ⟨le_rfl, hidx, hu, fun i hi => ?_, hcounts,
      fun a ha => (hf a ha).trans (by wram_simp [hzf a ha])⟩
    have ha : 5 + 2 * i + 1 < countAddress L Q := by wram_omega
    rw [hf _ (Or.inl (by omega)), hf _ (Or.inl ha)]
    wram_simp [hzi i hi]
  · rintro v m - ⟨hyp, -, hycounts, hyframe⟩
    exact ⟨by omega, hyp, hycounts, hyframe⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted
