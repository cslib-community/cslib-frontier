/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.CountStep

import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.ScatterStep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Complete native wanted-query scatter

## Main results

* `Wanted.exec_scatter`: compute every original position's output code and stable destination,
  retaining repetitions and writing the original-position permutation with a charged bound.

This internal implementation API composes the actual router and stores. The finite scatter
permutation is proved from occurrence counts; it is neither supplied nor checked by an oracle.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

attribute [local wram_arith] cursorAddressBase offsetAddress countAddress tableAddress inputLimit

/-- The actual original-order scan fills all grouped codes and the original-position
permutation. Its only writes are scatter cursors and the two grouped output arrays. -/
theorem exec_scatter {w L m N Q : ℕ} (hm : m ≤ L) (pairs : ℕ → ℕ × ℕ)
    (hpairs : ∀ i < Q, (pairs i).1 < N ∧ (pairs i).2 < N) (x : Data 96)
    (hx : Parameters L m N Q x)
    (hinput : ∀ i < Q, x.mem (5 + 2 * i) = (pairs i).1 ∧
      x.mem (5 + 2 * i + 1) = (pairs i).2)
    (htable : ∀ gh : Fin (K0 L m) × Fin (K0 L m),
      x.mem (tableAddress L Q + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val)
    (hcursors : ∀ t < numBands L m N ^ 2,
      x.mem (cursorAddressBase L m N Q + t) = Nat.count (fun k => (tileKey L m N ∘ pairs) k < t) Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w scatter x y ((15 * L + 41) * Q + 3) ∧ Parameters L m N Q y ∧
      (∀ i < Q,
        y.mem (codeAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q i) =
            (PrunedQuery.queryIndex
              (outStrOfPos (MaskTable.layout hm) (pairs i).1 (pairs i).2)).val ∧
          y.mem (originalAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q i) = i) ∧
      (∀ t < numBands L m N ^ 2, y.mem (cursorAddressBase L m N Q + t) =
        Nat.count (fun k => (tileKey L m N ∘ pairs) k < (t + 1)) Q) ∧
      (∀ a, a < cursorAddressBase L m N Q ∨ memoryLimit L m N Q ≤ a →
        y.mem a = x.mem a) := by
  let key := tileKey L m N ∘ pairs
  wram_exec [scatter]
  wram_loop_count
    (fun j z => Parameters L m N Q z ∧
      (∀ i < Q, z.mem (5 + 2 * i) = (pairs i).1 ∧
        z.mem (5 + 2 * i + 1) = (pairs i).2) ∧
      (∀ gh : Fin (K0 L m) × Fin (K0 L m),
        z.mem (tableAddress L Q + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val) ∧
      (∀ t < numBands L m N ^ 2, z.mem (cursorAddressBase L m N Q + t) =
        Nat.count (fun k => key k < t) Q + Nat.count (fun k => key k = t) j) ∧
      (∀ i < j,
        z.mem (codeAddress L m N Q + CountingSort.position key Q i) =
            (PrunedQuery.queryIndex
              (outStrOfPos (MaskTable.layout hm) (pairs i).1 (pairs i).2)).val ∧
          z.mem (originalAddress L m N Q + CountingSort.position key Q i) = i) ∧
      (∀ a, a < cursorAddressBase L m N Q ∨ memoryLimit L m N Q ≤ a → z.mem a = x.mem a))
    limit Q cost (15 * L + 39) [hx.queryCount, Nat.count_zero]
  · exact ⟨by regs_frame, hinput, htable, fun t ht => by simpa [key] using hcursors t ht⟩
  · intro idx hn v mem hidx ⟨hp, hin, htab, hcur', hpos', hfr⟩
    wram_call (exec_scatterStep hm pairs hn (hpairs _ hn) _ hp (by wram_simp [hidx])
        (by wram_simp [hin _ hn]) (fun gh => by wram_simp [htab gh])
        (fun t ht => by wram_simp [key, hcur' t ht]) hfit)
      with u ⟨hu, hidx', hcur, hcode, horig, hf⟩
    wram_simp at hf
    change ∀ a, a ≠ cursorAddressBase L m N Q + key idx →
      a ≠ codeAddress L m N Q + CountingSort.position key Q idx →
      a ≠ originalAddress L m N Q + CountingSort.position key Q idx → u.mem a = mem a at hf
    have hk : key idx < numBands L m N ^ 2 := tileKey_lt hm _ (hpairs _ hn).1 (hpairs _ hn).2
    have hpos : CountingSort.position key Q idx < Q := CountingSort.position_lt key hn
    have hcode_eq : codeAddress L m N Q = cursorAddressBase L m N Q + numBands L m N ^ 2 := rfl
    have horig_eq : originalAddress L m N Q = codeAddress L m N Q + Q := rfl
    have hlim_eq : memoryLimit L m N Q = originalAddress L m N Q + Q := rfl
    have hlow (a : ℕ) (ha : a < cursorAddressBase L m N Q) : u.mem a = mem a :=
      hf a (by omega) (by omega) (by omega)
    refine ⟨le_rfl, hidx', hu, ?_, ?_, hcur, ?_, ?_⟩
    · intro i hi
      have ha : 5 + 2 * i + 1 < cursorAddressBase L m N Q := by wram_omega
      rw [hlow _ (by omega), hlow _ ha]
      exact hin i hi
    · intro gh
      have hr : (MaskTable.pairRank gh).val < 2 ^ L :=
        (MaskTable.pairRank gh).isLt.trans_le (Nat.choose_le_two_pow L m)
      have ha : tableAddress L Q + (MaskTable.pairRank gh).val < cursorAddressBase L m N Q := by
        wram_omega
      rw [hlow _ ha]
      exact htab gh
    · intro i hi
      by_cases h : i = idx
      · subst i
        exact ⟨hcode, horig⟩
      · have hip : i < idx := by omega
        have hiQ : i < Q := hip.trans hn
        have hp' : CountingSort.position key Q i < Q := CountingSort.position_lt key hiQ
        have hne : CountingSort.position key Q i ≠ CountingSort.position key Q idx :=
          fun heq => h (congrArg Fin.val (CountingSort.position_injective key Q
            (a₁ := ⟨i, hiQ⟩) (a₂ := ⟨idx, hn⟩) heq))
        rw [hf _ (by omega) (by omega) (by omega), hf _ (by omega) (by omega) (by omega)]
        exact hpos' i hip
    · intro a ha
      rw [hf _ (by omega) (by omega) (by omega)]
      exact hfr a ha
  · intro v mem _ ⟨hp, _, _, hcur', hpos', hfr⟩
    refine ⟨?_, hp, hpos', fun t ht =>
      (hcur' t ht).trans (CountingSort.count_lt_succ key Q t).symm, hfr⟩
    rw [show 15 * L + 39 + 2 = 15 * L + 41 by omega, Nat.mul_comm]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted
