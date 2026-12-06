/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Tile
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Actual all-tile execution with shared encodings and epochs

## Main definitions

* `QueriedProduct.tileCharge`: the charge of one actual tile call and its outer loop control.

## Main results

* `QueriedProduct.exec_evaluateTiles`: every original request receives its exact matrix-product
  value in grouped order, while actual returned epochs retain one shared timestamp directory.

The finite charge uses original coordinate occurrences and the existing pruned trace count.
The proof derives it from executed spans and calls. No sparse bound is assumed.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-- Per-tile analysis of the actual program, including call setup, returned epoch/index
updates and two outer-loop instructions. Duplicate coordinate occurrences remain charged. -/
@[expose] public def tileCharge {L m N : ℕ} (hm : m ≤ L)
    (qs : List (Fin N × Fin N)) (t : ℕ) : ℕ :=
  4 * L + 29 * Nat.count (fun i => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i = t)
    qs.length + PrunedQuery.traceWeight
      (wantedStrings (MaskTable.layout hm) qs.toFinset (t / numBands L m N)
        (t % numBands L m N)) + 66

private structure Progress {L m N : ℕ} (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old initial : ℕ → ℕ)
    (Extra : Data 160 → Prop) (scratchLo scratchHi : ℕ) (z : Data 160) : Prop where
  fixed : Parameters L m N qs.length z
  index_le : z.regs Reg.index ≤ numBands L m N ^ 2
  groups : SavedGroups L m N qs.length old z.mem
  catalogue : EncodedBands hm X Y z.mem
  extra : Extra z
  answers : ∀ i : Fin qs.length,
    (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i.val < z.regs Reg.index →
      z.mem (groupedBase L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)
  frame : ∀ p, ¬(groupedBase L m N qs.length ≤ p ∧ p < outputBase L m N qs.length) →
    ¬(scratchLo ≤ p ∧ p < scratchHi) → z.mem p = initial p

/-- Generic loop driver for evaluating all `numBands L m N ^ 2` routed tiles over `Reg.index`,
threading an extra invariant `Extra` and scratch interval `[scratchLo, scratchHi)`. -/
public theorem exec_evaluateTiles_of_step {w L m N : ℕ} (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (step : Code .standard 160) (charge : ℕ → ℕ) (Extra : Data 160 → Prop)
    (scratchLo scratchHi : ℕ) (hfree : outputBase L m N qs.length ≤ scratchLo)
    (hp : Parameters L m N qs.length x) (hi : x.regs Reg.index = 0)
    (hg : SavedGroups L m N qs.length old x.mem) (he : EncodedBands hm X Y x.mem)
    (hExtra : Extra x)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + t) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length)
    (hstep : ∀ z : Data 160,
      Parameters L m N qs.length z → z.regs Reg.index < numBands L m N ^ 2 →
      SavedGroups L m N qs.length old z.mem → EncodedBands hm X Y z.mem → Extra z →
      let t := z.regs Reg.index
      let a := z.mem (offsetBase L m N qs.length + t)
      let b := z.mem (offsetBase L m N qs.length + t + 1)
      ∃ y C, ExecWithin (w + 2) step z y C ∧ C + 2 ≤ charge t ∧
        Parameters L m N qs.length y ∧ y.regs Reg.index = t + 1 ∧
        SavedGroups L m N qs.length old y.mem ∧ EncodedBands hm X Y y.mem ∧ Extra y ∧
        (∀ i : Fin qs.length,
          (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i.val = t →
            y.mem (groupedBase L m N qs.length +
                CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
              Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
        (∀ p, ¬(groupedBase L m N qs.length + a ≤ p ∧ p < groupedBase L m N qs.length + b) →
          ¬(scratchLo ≤ p ∧ p < scratchHi) → y.mem p = z.mem p)) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt Reg.index Reg.tiles) step) x y
        ((∑ t ∈ Finset.range (numBands L m N ^ 2), charge t) + 2) ∧
      Parameters L m N qs.length y ∧ SavedGroups L m N qs.length old y.mem ∧
      EncodedBands hm X Y y.mem ∧ Extra y ∧
      (∀ i : Fin qs.length,
        y.mem (groupedBase L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(groupedBase L m N qs.length ≤ p ∧ p < outputBase L m N qs.length) →
        ¬(scratchLo ≤ p ∧ p < scratchHi) → y.mem p = x.mem p) := by
  let key := Wanted.tileKey L m N ∘ Wanted.inputPairs qs
  let T := numBands L m N ^ 2
  let I := Progress hm X Y qs old x.mem Extra scratchLo scratchHi
  let Φ (z : Data 160) := ∑ t ∈ Finset.Ico (z.regs Reg.index) T, charge t
  have hout : groupedBase L m N qs.length + qs.length = outputBase L m N qs.length := rfl
  have hstart : I x := ⟨hp, by rw [hi]; omega, hg, he, hExtra,
    by intro i hk; rw [hi] at hk; omega, by intro p _ _; rfl⟩
  have hbody (z : Data 160) (hz : I z) (hc : (Cond.lt Reg.index Reg.tiles).Holds z) :
      ∃ y C, ExecWithin (w + 2) step z y C ∧ I y ∧ C + 2 + Φ y ≤ Φ z := by
    have ht : z.regs Reg.index < T := by simpa only [Cond.holds_lt, hz.fixed.tiles, T] using hc
    obtain ⟨y, C, hr, hC, yp, yi, yg, ye, yex, yvalues, yf⟩ :=
      hstep z hz.fixed ht hz.groups hz.catalogue hz.extra
    refine ⟨y, C, hr, ⟨yp, by rw [yi]; omega, yg, ye, yex, ?_, ?_⟩, ?_⟩
    · intro i hik
      change key i.val < y.regs Reg.index at hik
      by_cases hki : key i.val = z.regs Reg.index
      · exact yvalues i hki
      · have hold : key i.val < z.regs Reg.index := by rw [yi] at hik; omega
        have hpos := hz.groups.position_lt_span key hoffsets ht.le i.isLt hold
        have hposQ := CountingSort.position_lt key i.isLt
        dsimp only [key] at hpos hposQ
        exact (yf _ (by omega) (by omega)).trans (hz.answers i hold)
    · intro p ho hf
      have hbQ := (hz.groups.span_bounds key hoffsets ht).2
      exact (yf p (by omega) hf).trans (hz.frame p ho hf)
    · have hsplit := Finset.sum_eq_sum_Ico_succ_bot ht charge
      dsimp only [Φ]
      rw [yi, hsplit]
      omega
  obtain ⟨y, hr, hy, hc⟩ := ExecWithin.loop_potential I Φ hbody hstart
  have hlast : y.regs Reg.index = T := by
    have h := hy.index_le
    simp only [Cond.holds_lt, hy.fixed.tiles] at hc
    dsimp only [T] at *
    omega
  refine ⟨y, by simpa only [Φ, hi, Nat.Ico_zero_eq_range, T] using hr,
    hy.fixed, hy.groups, hy.catalogue, hy.extra, fun i => hy.answers i ?_, hy.frame⟩
  obtain ⟨h1, h2⟩ := Wanted.inputPairs_lt qs i i.isLt
  exact hlast ▸ Wanted.tileKey_lt hm _ h1 h2

/-- Every real tile is evaluated by the same fixed program. The zero-band case exits without
division, and repeated requested coordinates retain their distinct grouped positions. -/
public theorem exec_evaluateTiles {w L m N A : ℕ} (hw : 0 < w) (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : Parameters L m N qs.length x) (hi : x.regs Reg.index = 0) (hE : x.regs Reg.epoch = 0)
    (hg : SavedGroups L m N qs.length old x.mem) (he : EncodedBands hm X Y x.mem)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + t) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length)
    (hmarks : ∀ j < 10 ^ L, x.mem (stampBase L m N qs.length + j) = 0)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) :
    ∃ y, ExecWithin (w + 2) evaluateTiles x y
        ((∑ t ∈ Finset.range (numBands L m N ^ 2), tileCharge hm qs t) + 2) ∧
      Parameters L m N qs.length y ∧ SavedGroups L m N qs.length old y.mem ∧
      EncodedBands hm X Y y.mem ∧
      (∀ i : Fin qs.length,
        y.mem (groupedBase L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(groupedBase L m N qs.length ≤ p ∧ p < outputBase L m N qs.length) →
        ¬(scratchBase L m N qs.length ≤ p ∧ p < memoryEnd L m N qs.length) →
          y.mem p = x.mem p) := by
  obtain ⟨y, hr, yp, yg, ye, -, yans, yfr⟩ := exec_evaluateTiles_of_step hm X Y qs old x tileStep
    (tileCharge hm qs)
    (fun z => z.regs Reg.epoch ≤ z.regs Reg.index * (1 + PrunedQuery.epochAllowance L) ∧
      ∀ j < 10 ^ L, z.mem (stampBase L m N qs.length + j) ≤ z.regs Reg.epoch)
    (scratchBase L m N qs.length) (memoryEnd L m N qs.length) (by unfold scratchBase; omega)
    hp hi hg he ⟨by rw [hi, hE]; simp, fun j hj => by rw [hmarks j hj, hE]⟩ hoffsets
    fun z zp ht zg ze ⟨hepoch_le, hzm⟩ => by
      have hepoch : z.regs Reg.epoch ≤ epochBound L m N := by
        simpa only [epochBound] using hepoch_le.trans (Nat.mul_le_mul_right _ ht.le)
      obtain ⟨y, hr, yp, yi, _, yeu, yg, ye, ym, yvalues, yf⟩ := exec_tileStep hw hm X Y qs old z
        zp rfl ht rfl hepoch zg ze hvalues hoffsets hzm hX hY hmag hfit
      rw [zg.span_length (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) hoffsets ht] at hr
      refine ⟨y, _, hr, by dsimp only [tileCharge]; omega, yp, yi, yg, ye, ⟨?_, ym⟩, yvalues, yf⟩
      rw [yi, Nat.add_mul, Nat.one_mul]
      omega
  exact ⟨y, hr, yp, yg, ye, yans, yfr⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
