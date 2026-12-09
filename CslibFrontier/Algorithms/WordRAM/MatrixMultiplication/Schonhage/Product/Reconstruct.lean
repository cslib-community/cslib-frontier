/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.SavedGroups

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Actual reconstruction in original request order

## Main results

* `QueriedProduct.exec_reconstruct`: read the stored original indices and grouped answers,
  then scatter every answer to its original request position, charging every instruction.

The existing stable-position bijection proves that no earlier answer is overwritten.
Neither an inverse permutation nor a scatter execution is supplied to the program.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Actual reconstruction retains repeated input occurrences, input words and outside memory.
Only the designated original-order answer block is written. -/
public theorem exec_reconstruct {w L m N : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : Parameters L m N qs.length x) (hg : SavedGroups L m N qs.length old x.mem)
    (horiginals : ∀ i : Fin qs.length,
      old (Wanted.originalAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) = i.val)
    (hanswers : ∀ i : Fin qs.length,
      x.mem (groupedBase L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2))
    (hfit : Fits w (wordBudget L m N qs.length)) :
    ∃ y, ExecWithin w reconstruct x y (9 * qs.length + 3) ∧
      Parameters L m N qs.length y ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < outputBase L m N qs.length ∨ scratchBase L m N qs.length ≤ a →
        y.mem a = x.mem a) := by
  let key := Wanted.tileKey L m N ∘ Wanted.inputPairs qs
  let pos := CountingSort.position key qs.length
  let P (k : ℕ) (z : Data 160) : Prop :=
    (∀ i : Fin qs.length, pos i.val < k →
      z.mem (outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
    (∀ a, a < outputBase L m N qs.length ∨ scratchBase L m N qs.length ≤ a → z.mem a = x.mem a)
  have hout : outputBase L m N qs.length + qs.length = scratchBase L m N qs.length := rfl
  have hgroup : groupedBase L m N qs.length + qs.length = outputBase L m N qs.length := rfl
  have horig : originalBase L m N qs.length + qs.length = groupedBase L m N qs.length := rfl
  have hfree : scratchBase L m N qs.length ≤ memoryEnd L m N qs.length := by
    unfold memoryEnd stampBase
    have h10 := Nat.zero_le (10 ^ L)
    omega
  wram_exec [reconstruct]
  wram_loop_count P limit qs.length cost 7 [hp.queryCount]
  · intro k hi v m' hk ⟨hzj, hza⟩
    obtain ⟨i, hip⟩ := (CountingSort.position_bijective key qs.length).surjective ⟨k, hi⟩
    have hpos := congrArg (fun j : Fin qs.length => j.val) hip
    change pos i.val = k at hpos
    have hreadIndex : m' (originalBase L m N qs.length + k) = i.val := by
      rw [hza _ (Or.inl (by omega)), hg.originals _ hi, ← hpos]
      exact horiginals i
    have hreadValue : m' (groupedBase L m N qs.length + k) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2) := by
      rw [hza _ (Or.inl (by omega)), ← hpos]
      exact hanswers i
    have fo : Fits w (originalBase L m N qs.length + k) := allocated_fits hfit (by omega)
    have fg : Fits w (groupedBase L m N qs.length + k) := allocated_fits hfit (by omega)
    have fy : Fits w (outputBase L m N qs.length + i.val) := allocated_fits hfit (by
      have h := i.isLt
      omega)
    have fn : Fits w (k + 1) := allocated_fits hfit (by omega)
    wram_exec * [reconstructStep, hp.originals, hp.grouped, hp.output, hp.one, hk,
      hreadIndex, hreadValue, fo, fg, fy, fn]
    refine ⟨by wram_simp [hk], fun j hj => ?_, fun a ha => ?_⟩
    · by_cases hij : j = i
      · subst hij
        wram_simp
      · have hne : j.val ≠ i.val := fun heq => hij (Fin.ext heq)
        wram_simp [hne]
        have hpne : pos j.val ≠ pos i.val := fun heq => hij
          (CountingSort.position_injective key qs.length heq)
        exact hzj j (by omega)
    · have hne : a ≠ outputBase L m N qs.length + i.val := by
        have h := i.isLt
        rcases ha with ha | ha <;> omega
      wram_simp [hne]
      exact hza a ha
  · rintro v m' - ⟨hyj, hya⟩
    exact ⟨by omega, by regs_frame, fun i => hyj i (CountingSort.position_lt key i.isLt), hya⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
