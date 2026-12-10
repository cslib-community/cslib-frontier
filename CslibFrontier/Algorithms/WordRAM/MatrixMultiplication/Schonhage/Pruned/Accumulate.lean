/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.AccumulateStep
public import CslibFrontier.Computability.WordRAM.Heap

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete native accumulation over a distinct parent list

## Main results

* `PrunedQuery.exec_accumulateLoop`: the native loop adds a returned child exactly once at
  each contributing listed parent query, within `31 N + 3` instructions.

The loop invariant uses Mathlib's existing `Finset.piecewise` for the updated memory cells.
The source list and child values are preserved by the concrete block separations.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery

open Cslib.WordRAM Cslib.WordRAM.Signed Finset

/-- This is the real indexed signed-add loop. The list's distinctness is its ordinary memory
property, established by the preceding native timestamp scan, not a query-decision oracle. -/
theorem exec_accumulateLoop {w N capacity : ℕ} (x : Data registers) (input : ℕ → ℕ)
    (V B : ℕ → ℤ) (hN : x.regs count = N)
    (hinput : ∀ i < N, x.mem (x.regs listBase + i) = input i)
    (hcode : ∀ i < N, input i < capacity)
    (hinj : Set.InjOn input {i | i < N})
    (hparent : ∀ i < N, x.mem (x.regs valueBase + input i) = encode (V (input i)))
    (hchild : ∀ i < N, selected true (x.regs term) (input i) →
      x.mem (x.regs childValues + input i / 10) = encode (B (input i / 10)))
    (hV : ∀ i < N, GenericRAM.Signed.Fits w (V (input i)))
    (hB : ∀ i < N, GenericRAM.Signed.Fits w (B (input i / 10)))
    (hsepSource : x.regs listBase + N ≤ x.regs valueBase ∨
      x.regs valueBase + capacity ≤ x.regs listBase)
    (hsepChild : x.regs valueBase + capacity ≤ x.regs childValues ∨
      x.regs childValues + capacity ≤ x.regs valueBase)
    (h1 : x.regs one = 1) (h9 : x.regs nine = 9) (h10 : x.regs ten = 10)
    (hw : Fits (w + 2) (x.regs listBase + N + x.regs valueBase + capacity +
      x.regs childValues + capacity + N + 16)) :
    ∃ y, ExecWithin (w + 2) accumulateLoop x y (31 * N + 3) ∧ y.regs index = N ∧
      y.mem = (((range N).filter fun i => selected true (x.regs term) (input i)).image
        fun i => x.regs valueBase + input i).piecewise
          (fun a => encode (V (a - x.regs valueBase) + B ((a - x.regs valueBase) / 10))) x.mem ∧
      Modifies (Block.mk (x.regs valueBase) capacity).footprint x.mem y.mem ∧
      (∀ i < N, y.mem (x.regs listBase + i) = input i) ∧
      (∀ i, ¬AccumulateStepLocal i → y.regs i = x.regs i) := by
  let written (k : ℕ) := (((range k).filter fun i =>
    selected true (x.regs term) (input i)).image fun i => x.regs valueBase + input i)
  let newValue (a : ℕ) :=
    encode (V (a - x.regs valueBase) + B ((a - x.regs valueBase) / 10))
  have houtside (j : ℕ) (m : ℕ → ℕ) (hj : j ≤ N)
      (hm : m = (written j).piecewise newValue x.mem) (a : ℕ)
      (ha : ¬(Block.mk (x.regs valueBase) capacity).Owns a) : m a = x.mem a := by
    have hnot : a ∉ written j := by
      rintro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hcode i ((mem_range.mp (mem_filter.mp hi).1).trans_le hj)
      exact ha (show x.regs valueBase ≤ _ ∧ _ < x.regs valueBase + capacity by omega)
    simp only [hm, Finset.piecewise, hnot, ↓reduceIte]
  have hread (j : ℕ) (m : ℕ → ℕ) (hj : j ≤ N)
      (hm : m = (written j).piecewise newValue x.mem) (i : ℕ) (hi : i < N) :
      m (x.regs listBase + i) = input i := by
    refine (houtside j m hj hm _ fun h => ?_).trans (hinput i hi)
    dsimp only [Block.Owns] at h
    rcases hsepSource with hs | hs <;> omega
  wram_exec [accumulateLoop]
  wram_loop_count (fun j y => y.mem = (written j).piecewise newValue x.mem)
    limit N cost 29 [hN]
  · funext a; simp [written, Finset.piecewise]
  · intro k hk v m hidx hmem
    have hq := hcode k hk
    have hquot : input k / 10 < capacity := (Nat.div_le_self _ _).trans_lt hq
    have hnot : x.regs valueBase + input k ∉ written k := by
      rintro h
      obtain ⟨j, hj, he⟩ := mem_image.mp h
      have hjk := mem_range.mp (mem_filter.mp hj).1
      exact absurd (hinj (hjk.trans_le hk.le) hk (Nat.add_left_cancel he)) (by omega)
    have hleft : m (x.regs valueBase + input k) = encode (V (input k)) := by
      simp only [hmem, Finset.piecewise, hnot, ↓reduceIte, hparent _ hk]
    have hright (hs : selected true (x.regs term) (input k)) :
        m (x.regs childValues + input k / 10) = encode (B (input k / 10)) := by
      rw [houtside k m hk.le hmem]
      · exact hchild _ hk hs
      · intro h
        dsimp only [Block.Owns] at h
        rcases hsepChild with hc | hc <;> omega
    refine WP.of_spec (exec_accumulateStep (hV _ hk) (hB _ hk) _ (input k)
      (by wram_simp [hidx]; exact hread k m hk.le hmem _ hk)
      (by wram_simp [h1]) (by wram_simp [h9]) (by wram_simp [h10])
      (fun _ => by wram_simp [hleft]) (fun hs => by wram_simp at hs ⊢; exact hright hs)
      (by fits) (by wram_simp [hidx]; fits)
      (by wram_simp; fits) (by wram_simp; fits)
      (by wram_simp [hidx]; fits)) ?_
    rintro z ⟨hi, hm, -⟩
    have hnext : written (k + 1) =
        if selected true (x.regs term) (input k) then
          insert (x.regs valueBase + input k) (written k)
        else written k := by
      by_cases hs : selected true (x.regs term) (input k) <;>
        simp [written, range_add_one, filter_insert, hs]
    refine ⟨le_rfl, by wram_simp [hi, hidx], ?_⟩
    wram_simp at hm
    rw [hm, hmem, hnext]
    funext a
    by_cases hs : selected true (x.regs term) (input k) <;>
      by_cases he : a = x.regs valueBase + input k <;>
      simp [hs, he, Finset.piecewise, newValue]
  · rintro v m hidx hm
    refine ⟨by omega, hidx, hm,
      fun a ha => houtside N m le_rfl hm a (by simpa only [Block.mem_footprint] using ha),
      hread N m le_rfl hm, fun i hi => ?_⟩
    rw [Data.havoc_regs_of_preserves (by decide +kernel +revert)]
    have hne : i ≠ index := fun h => by subst h; exact hi (by decide)
    wram_simp [hne]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery
