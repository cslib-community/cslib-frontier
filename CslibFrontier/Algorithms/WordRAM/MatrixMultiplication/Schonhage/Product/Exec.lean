/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Input
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Routing
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Magnitude
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Kernel
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Tile execution, instruction ledger and complete queried-product execution

Initializes the shared timestamp directory, executes single and all-tile pruned kernel loops,
sums the exact occurrence-sensitive instruction ledger, and proves complete end-to-end execution
of `QueriedProduct.program`.

## Main definitions

* `QueriedProduct.tileCharge`: charge of one tile call and its outer loop control.
* `QueriedProduct.timeBound`: complete instruction ledger across routing, bands, tiles,
  reconstruction and original-input restoration.

## Main results

* `QueriedProduct.exec_initializeDirectory`: timestamp directory initialization.
* `QueriedProduct.exec_tileStep`, `QueriedProduct.exec_evaluateTiles`: single-tile and all-tile
  execution with shared encodings and propagating epochs.
* `QueriedProduct.sum_tileCharge`, `QueriedProduct.timeBound_le`: exact tile-charge sum and
  contributing-leaf work bound.
* `QueriedProduct.exec`: complete native queried-product execution from original words.
-/

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### Shared timestamp directory initialization -/

/-- Actual directory stores and loop control, followed by the epoch/index setup. -/
public theorem exec_initializeDirectory {w L m N Q : ℕ} (x : Data 160)
    (hp : Parameters L m N Q x) (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w initializeDirectory x y (5 * 10 ^ L + 5) ∧
      Parameters L m N Q y ∧ y.regs Reg.epoch = 0 ∧ y.regs Reg.index = 0 ∧
      (∀ j < 10 ^ L, y.mem (stampBase L m N Q + j) = 0) ∧
      (∀ a, a < stampBase L m N Q ∨ memoryEnd L m N Q ≤ a → y.mem a = x.mem a) := by
  let H := 10 ^ L
  let P (k : ℕ) (z : Data 160) : Prop :=
    (∀ j < k, z.mem (stampBase L m N Q + j) = 0) ∧
    (∀ a, a < stampBase L m N Q ∨ memoryEnd L m N Q ≤ a → z.mem a = x.mem a)
  wram_exec [initializeDirectory]
  wram_loop_count P limit H cost 3 [hp.leaves]
  · wram_simp
    exact Nat.zero_le _
  · intro k hi v m' hk ⟨hzj, hza⟩
    have ha : Fits w (stampBase L m N Q + k) := allocated_fits hfit (by
      unfold memoryEnd
      dsimp only [H] at hi
      omega)
    have hn : Fits w (k + 1) := allocated_fits hfit (by
      unfold memoryEnd
      dsimp only [H] at hi
      omega)
    wram_exec * [hp.stamps, hp.zero, hp.one, hk, ha, hn]
    refine ⟨by wram_simp [hk], fun j hj => ?_, fun a ha' => ?_⟩
    · by_cases h : j = k
      · subst h
        wram_simp
      · wram_simp
        exact hzj j (by omega)
    · have hne : a ≠ stampBase L m N Q + k := by
        unfold memoryEnd at ha'
        dsimp only [H] at hi
        rcases ha' with ha' | ha' <;> omega
      wram_simp [hne]
      exact hza a ha'
  · rintro v m' - ⟨hyj, hya⟩
    wram_exec
    refine ⟨by regs_frame, by wram_simp, by wram_simp, ?_, ?_⟩
    · simpa only [Data.set_mem, Data.havoc_mem] using hyj
    · simpa only [Data.set_mem, Data.havoc_mem] using hya

/-! ### One tile call on produced arrays and routing words -/

section

attribute [local wram_arith] offsetBase groupedBase originalBase codeBase scratchBase outputBase
  stampBase memoryEnd

/-- One charged native tile, with the actual query set and a reusable timestamp directory.
The final memory witness contains every reported pruned value and is the same state whose
epoch is passed to the next tile. Its answers are the original signed matrix product. -/
public theorem exec_tileStep {w L m N A t E : ℕ} (hw : 0 < w) (hm : m ≤ L)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : Parameters L m N qs.length x) (hx : x.regs Reg.index = t)
    (ht : t < numBands L m N ^ 2) (hE : x.regs Reg.epoch = E) (hEbound : E ≤ epochBound L m N)
    (hg : SavedGroups L m N qs.length old x.mem) (he : EncodedBands hm X Y x.mem)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (hoffsets : ∀ t ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + t) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < t) qs.length)
    (hmarks : ∀ j < 10 ^ L, x.mem (stampBase L m N qs.length + j) ≤ E)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) :
    let a := x.mem (offsetBase L m N qs.length + t)
    let b := x.mem (offsetBase L m N qs.length + t + 1)
    let β := t / numBands L m N
    let γ := t % numBands L m N
    ∃ y,
      ExecWithin (w + 2) tileStep x y
        (4 * L + 29 * (b - a) +
          PrunedQuery.traceWeight (wantedStrings (MaskTable.layout hm) qs.toFinset β γ) + 64) ∧
      Parameters L m N qs.length y ∧ y.regs Reg.index = t + 1 ∧
      E + 1 ≤ y.regs Reg.epoch ∧ y.regs Reg.epoch ≤ E + 1 + PrunedQuery.epochAllowance L ∧
      SavedGroups L m N qs.length old y.mem ∧ EncodedBands hm X Y y.mem ∧
      (∀ j < 10 ^ L, y.mem (stampBase L m N qs.length + j) ≤ y.regs Reg.epoch) ∧
      (∀ i : Fin qs.length,
        (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i.val = t →
          y.mem (groupedBase L m N qs.length +
              CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(groupedBase L m N qs.length + a ≤ p ∧
          p < groupedBase L m N qs.length + b) →
        ¬(scratchBase L m N qs.length ≤ p ∧ p < memoryEnd L m N qs.length) →
          y.mem p = x.mem p) := by
  dsimp only
  let B := numBands L m N
  let a := x.mem (offsetBase L m N qs.length + t)
  let b := x.mem (offsetBase L m N qs.length + t + 1)
  let β := t / B
  let γ := t % B
  let pa := BandPreparation.catalogueBase L m N + β * 10 ^ L
  let pb := BandPreparation.catalogueBase L m N + (B + γ) * 10 ^ L
  obtain ⟨hT, -, habQ, queries, hinput, hset, hmember⟩ := hg.decode_span hm qs hvalues hoffsets ht
  change (Fin (b - a) → OutStr L) at queries
  change Finset.univ.image queries = wantedStrings (MaskTable.layout hm) qs.toFinset β γ at hset
  have ⟨hβ, hγ⟩ : β < B ∧ γ < B := by
    simpa only [tiles, Finset.mem_product, Finset.mem_range] using hT
  have hpab : pa + 10 ^ L ≤ BandPreparation.memoryEnd L m N ∧
      pb + 10 ^ L ≤ BandPreparation.memoryEnd L m N := BandPreparation.tile_blocks_le hβ hγ
  have hlow : BandPreparation.memoryEnd L m N ≤ snapshotBase L m N qs.length ∧
      snapshotBase L m N qs.length ≤ offsetBase L m N qs.length ∧
      offsetBase L m N qs.length ≤ groupedBase L m N qs.length :=
    ⟨(producers_le_snapshot L m N qs.length).1, by wram_omega, by wram_omega⟩
  have hout : groupedBase L m N qs.length + qs.length = outputBase L m N qs.length := rfl
  have hqueries : codeBase L m N qs.length + qs.length ≤ groupedBase L m N qs.length := by
    wram_omega
  have hfree : outputBase L m N qs.length ≤ scratchBase L m N qs.length := by wram_omega
  have hbefore : BandPreparation.memoryEnd L m N ≤ scratchBase L m N qs.length := by omega
  have habsL (τ : Leaf L) : |encodingL (bandArrayL (MaskTable.layout hm) X β) τ| ≤
      ((7 ^ L * A : ℕ) : ℤ) := by
    exact_mod_cast abs_encodingL_le
      (abs_bandArrayL_le (MaskTable.layout hm) (by positivity) hX β) τ
  have habsR (τ : Leaf L) : |encodingR (bandArrayR (MaskTable.layout hm) Y γ) τ| ≤
      ((7 ^ L * A : ℕ) : ℤ) := by
    exact_mod_cast abs_encodingR_le
      (abs_bandArrayR_le (MaskTable.layout hm) (by positivity) hY γ) τ
  have hkernel := kernel_fits hfit ((Nat.le_add_right pa (10 ^ L)).trans hpab.1)
    ((Nat.le_add_right pb (10 ^ L)).trans hpab.2)
    (show codeBase L m N qs.length + a ≤ codeBase L m N qs.length + qs.length by omega)
    (show groupedBase L m N qs.length + a ≤ outputBase L m N qs.length by omega)
    (show b - a ≤ qs.length by omega) hEbound
  have hnext : Fits (w + 2) (t + 1) := allocated_fits hfit (by wram_omega [Nat.zero_le (10 ^ L)])
  refine WP.exists_execWithin ?_
  unfold tileStep
  wram_call (exec_tileArguments x hp hx ht (rfl : x.mem (offsetBase L m N qs.length + t) = a)
      (rfl : x.mem (offsetBase L m N qs.length + t + 1) = b) habQ.1 habQ.2 hfit)
    with arg ⟨arp, arm, ari, -, arL, arA, arB, arq, arQ, aro, arf, arE⟩
  have hk := PrunedQuery.exec_kernel (L := L) (f := scratchBase L m N qs.length)
    (a0 := pa) (b0 := pb) (q0 := codeBase L m N qs.length + a)
    (o0 := groupedBase L m N qs.length + a) (Q := b - a) (E := E)
    (encodingL (bandArrayL (MaskTable.layout hm) X β))
    (encodingR (bandArrayR (MaskTable.layout hm) Y γ)) queries (arg.comap bank)
    arL arA arB arQ arq aro arf (arE.trans hE)
    (by intro i; simpa only [Data.comap_mem, arm, Nat.add_assoc] using hinput i)
    (fun τ => arm ▸ he.read_left hβ τ) (fun τ => arm ▸ he.read_right hγ τ)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [Data.comap_mem, arm, stampBase] using hmarks)
    habsL habsR hw (magnitude_admissions hw hmag).2.1 hkernel
  wram_call hk canonical with k ⟨kv, kf, -, kel, keu, km⟩
  rw [hset] at kv ⊢
  have hhigh (i : Fin 160) (hi : 96 ≤ i.val) : (k.extend bank arg).regs i = arg.regs i :=
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => by
      have hv : j.val = i.val := congrArg Fin.val hj
      omega
  have kp : Parameters L m N qs.length (k.extend bank arg) := by regs_frame
  have ki : (k.extend bank arg).regs Reg.index = t := by regs_frame
  wram_exec [kp.one, ki, hnext]
  have frame (p : ℕ) (ho : ¬(groupedBase L m N qs.length + a ≤ p ∧
        p < groupedBase L m N qs.length + b))
      (hf : ¬(scratchBase L m N qs.length ≤ p ∧ p < memoryEnd L m N qs.length)) :
      k.mem p = x.mem p := by
    rw [kf p (by omega) (by simpa only [memoryEnd, stampBase] using hf), arm]
  refine ⟨?_, by regs_frame, by wram_simp, by wram_simp; exact kel, by wram_simp; exact keu,
    ?_, ?_, ?_, ?_, frame⟩
  · wram_omega
  · exact hg.reframe (fun p hp hbefore => frame p (by omega) (by omega))
  · exact he.reframe (fun p hp => frame p (by omega) (by omega))
  · intro j hj
    wram_simp
    simpa only [stampBase] using km j hj
  · intro i hkey
    obtain ⟨j, hap, hquery, hrow, hcol⟩ := hmember i hkey
    have hr := kv j
    rwa [Nat.add_assoc, hap, hquery, show β = _ from hrow.symm, show γ = _ from hcol.symm,
      thin_product_spec (MaskTable.layout hm) X Y qs.toFinset (qs.get i).1 (qs.get i).2
        (List.mem_toFinset.mpr (List.get_mem _ _))] at hr

end

/-! ### All-tile execution with shared encodings and epochs -/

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

/-! ### Complete queried-product instruction ledger -/

/-- A uniform instruction bound for either original signed inputs or raw nonnegative inputs.
The raw-conversion envelope charges a multiplication for every original matrix entry. -/
@[expose] public def timeBound {L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N)) : ℕ :=
  routingTimeBound L m N qs.length + (8 * (2 * (N * D m)) + 10) +
    BandPreparation.timeBound L m N + (5 * 10 ^ L + 5) +
    ((∑ t ∈ Finset.range (numBands L m N ^ 2), tileCharge hm qs t) + 2) +
    (9 * qs.length + 3) + (7 * inputEnd m N qs.length + 10)

private theorem sum_tile_indices (B : ℕ) (f : ℕ × ℕ → ℕ) :
    (∑ t ∈ Finset.range (B ^ 2), f (t / B, t % B)) =
      ∑ p ∈ Finset.range B ×ˢ Finset.range B, f p := by
  have he : (∑ t : Fin (B * B), f (t.val / B, t.val % B)) =
      ∑ p : Fin B × Fin B, f (p.1.val, p.2.val) :=
    (finProdFinEquiv : Fin B × Fin B ≃ Fin (B * B)).symm.sum_comp (fun p => f (p.1.val, p.2.val))
  rw [pow_two, Finset.sum_product,
    ← Fin.sum_univ_eq_sum_range (fun t => f (t / B, t % B)) (B * B), he,
    Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin B, f (i, j.val)) B]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => f (i, j)) B

/-- The exact sum of occurrence-dependent call charges uses every original request once.
It uses no distinct-set bound on list multiplicity. -/
public theorem sum_tileCharge {L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N)) :
    (∑ t ∈ Finset.range (numBands L m N ^ 2), tileCharge hm qs t) =
      (4 * L + 66) * numBands L m N ^ 2 + 29 * qs.length +
        ∑ T ∈ tiles L m N,
          PrunedQuery.traceWeight (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2) := by
  have hcount := CountingSort.sum_count_eq_count_lt
    (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length (numBands L m N ^ 2)
  rw [Nat.count_of_forall (p := fun i => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i <
    numBands L m N ^ 2) fun i hi =>
      Wanted.tileKey_lt hm _ (Wanted.inputPairs_lt qs i hi).1 (Wanted.inputPairs_lt qs i hi).2]
    at hcount
  simp only [tileCharge, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum, hcount, sum_tile_indices (numBands L m N) fun T =>
      PrunedQuery.traceWeight (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2), tiles]
  ring

/-- Sum the actual native kernel trace charges using the existing contributing-leaf bound. -/
public theorem sum_traceWeight_le {L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N)) :
    (∑ T ∈ tiles L m N,
      PrunedQuery.traceWeight (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)) ≤
      8192 * (L + 1) *
        (∑ T ∈ tiles L m N,
          (leaves (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)).card) +
        4096 * numBands L m N ^ 2 := by
  have h := Finset.sum_le_sum (s := tiles L m N) fun T _ => PrunedQuery.traceWeight_le
    (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)
  have heq (v : ℕ) : 4096 * (2 * (L + 1) * v + 1) = 8192 * (L + 1) * v + 4096 := by ring
  simp_rw [heq] at h
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    tiles, Finset.card_product, Finset.card_range, pow_two, Nat.mul_comm _ 4096] using h

/-- Every actual phase, including halt, is bounded by original input size, shared encodings,
tile count and contributing leaves. In particular, repeated requests retain a charged term. -/
public theorem timeBound_le {L m N : ℕ} (hm : m ≤ L) (qs : List (Fin N × Fin N)) :
    timeBound hm qs + 1 ≤ 65536 * (L + 1) *
      (1 + N * D m + qs.length + 2 ^ L + (numBands L m N + 1) * 10 ^ L +
        numBands L m N ^ 2 +
        ∑ T ∈ tiles L m N,
          (leaves (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)).card) := by
  have htrace := sum_traceWeight_le hm qs
  set S := ∑ T ∈ tiles L m N,
    (leaves (wantedStrings (MaskTable.layout hm) qs.toFinset T.1 T.2)).card
  rw [timeBound, sum_tileCharge]
  unfold routingTimeBound Wanted.timeBound BandPreparation.timeBound inputEnd
  nlinarith only [htrace, Nat.zero_le S, Nat.zero_le (L * S), Nat.zero_le L, Nat.zero_le (2 ^ L),
    Nat.zero_le (10 ^ L), Nat.zero_le (L * 10 ^ L), Nat.zero_le (N * D m),
    Nat.zero_le (L * (N * D m)), Nat.zero_le qs.length, Nat.zero_le (L * qs.length),
    Nat.zero_le (L * 2 ^ L), Nat.zero_le (numBands L m N * 10 ^ L),
    Nat.zero_le (L * (numBands L m N * 10 ^ L)), Nat.zero_le (numBands L m N ^ 2),
    Nat.zero_le (L * numBands L m N ^ 2)]

/-! ### Complete queried-product execution -/

/-- Actual composed execution from only ordinary original words, with every phase charged.
No table/layout/query/producer/run/time certificate or fast-solver assumption is an input. -/
public theorem exec {w L m N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 160)
    (hinput : ∀ a, 0 < a → a < inputEnd m N qs.length → x.mem a =
      (State.init (input bits L X Y qs) : State 160).data.mem a)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m N qs.length)) :
    ∃ y, ExecWithin (w + 2) (program bits) x y (timeBound hm qs) ∧
      Parameters L m N qs.length y ∧
      (∀ i : Fin qs.length, y.mem (outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, ¬(inputEnd m N qs.length ≤ a ∧ a < memoryEnd L m N qs.length) →
        y.mem a = x.mem a) := by
  have h10 := Nat.zero_le (10 ^ L)
  have hI : 5 + 2 * (N * D m) + 2 * qs.length = inputEnd m N qs.length := rfl
  have hS := producers_le_snapshot L m N qs.length
  have hOff : snapshotBase L m N qs.length + inputEnd m N qs.length =
      offsetBase L m N qs.length := rfl
  have hCode : offsetBase L m N qs.length + numBands L m N ^ 2 + 1 =
      codeBase L m N qs.length := rfl
  have hOrig : codeBase L m N qs.length + qs.length = originalBase L m N qs.length := rfl
  have hGroup : originalBase L m N qs.length + qs.length = groupedBase L m N qs.length := rfl
  have hOut : groupedBase L m N qs.length + qs.length = outputBase L m N qs.length := rfl
  have hFree : outputBase L m N qs.length + qs.length = scratchBase L m N qs.length := rfl
  have hStamp : scratchBase L m N qs.length + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L =
      stampBase L m N qs.length := rfl
  have hEnd : stampBase L m N qs.length + 10 ^ L = memoryEnd L m N qs.length := rfl
  obtain ⟨hL, hm', hN, hQ⟩ : x.mem 1 = L ∧ x.mem 2 = m ∧ x.mem 3 = N ∧ x.mem 4 = qs.length := by
    refine ⟨(hinput 1 ?_ ?_).trans ?_, (hinput 2 ?_ ?_).trans ?_, (hinput 3 ?_ ?_).trans ?_,
      (hinput 4 ?_ ?_).trans ?_⟩ <;> first | omega | simp [State.init, Data.init, input]
  have hqueries (i : ℕ) (hi : i < qs.length) :
      x.mem (queryInputBase m N + 2 * i) = (Wanted.inputPairs qs i).1 ∧
        x.mem (queryInputBase m N + 2 * i + 1) = (Wanted.inputPairs qs i).2 := by
    have hr := input_query_word bits L X Y qs ⟨i, hi⟩ 0
    have hc := input_query_word bits L X Y qs ⟨i, hi⟩ 1
    rw [hinput _ (by unfold queryInputBase; omega) (by
        simpa only [Nat.add_zero] using query_address_lt hi (by decide : 0 < 2)),
      hinput _ (by unfold queryInputBase; omega) (query_address_lt hi (by decide : 1 < 2)),
      Wanted.inputPairs_get qs ⟨i, hi⟩]
    simpa only [Fin.val_zero, Fin.val_one, Nat.add_zero, ↓reduceIte, Fin.reduceEq] using ⟨hr, hc⟩
  obtain ⟨r, old, hr, rp, rg, rv, ro, rs, rf⟩ :=
    exec_prepareRouting hm qs x hL hm' hN hQ hqueries hfit
  have rsource (j : ℕ) (hj : j < 2 * (N * D m)) :
      r.mem (snapshotBase L m N qs.length + 5 + j) =
        (State.init (input bits L X Y qs) : State 160).data.mem (5 + j) := by
    rw [show snapshotBase L m N qs.length + 5 + j =
      snapshotBase L m N qs.length + (5 + j) by omega, rs _ (by omega)]
    exact hinput _ (by omega) (by omega)
  obtain ⟨c, hc, cp, cm, cf⟩ :=
    exec_prepareInputMatrices hw bits X Y qs r rp rsource hX hY hbits hmag hfit
  obtain ⟨b, hb, bp, bl, br, bf⟩ := exec_bands hw hm X Y c cp
    ((cf 1 (Or.inl (by omega))).trans ((rf 1 (Or.inl (by omega))).trans hL))
    ((cf 2 (Or.inl (by omega))).trans ((rf 2 (Or.inl (by omega))).trans hm'))
    ((cf 3 (Or.inl (by omega))).trans ((rf 3 (Or.inl (by omega))).trans hN))
    cm hX hY hmag hfit
  obtain ⟨d, hd, dp, de, di, dm, df⟩ := exec_initializeDirectory b bp hfit
  have dg : SavedGroups L m N qs.length old d.mem :=
    rg.reframe fun a _ _ =>
      (df a (Or.inl (by omega))).trans ((bf a (Or.inr (by omega))).trans (cf a (Or.inr (by omega))))
  have de' : EncodedBands hm X Y d.mem :=
    EncodedBands.reframe ⟨bl, br⟩ fun a _ => df a (Or.inl (by omega))
  obtain ⟨t, ht, tp, tg, _, tv, tf⟩ := exec_evaluateTiles hw hm X Y qs old d dp di de
    dg de' (fun i => (rv i).1) ro dm hX hY hmag hfit
  obtain ⟨o, ho, op, ov, of⟩ := exec_reconstruct X Y qs old t tp tg (fun i => (rv i).2) tv hfit
  obtain ⟨y, hy, yp, ym⟩ := exec_restoreInput o op hfit
  refine ⟨y, (hr.seq (hc.seq (hb.seq (hd.seq (ht.seq (ho.seq hy)))))).mono
    (by unfold timeBound; omega), yp, ?_, ?_⟩
  · intro i
    rw [ym, ArrayCopy.copyPrefix_outside (by omega), ov i]
  · intro a ha
    by_cases hi : a < inputEnd m N qs.length
    · rw [ym]
      have hread := ArrayCopy.copyPrefix_read (mem := o.mem)
        (src := snapshotBase L m N qs.length) (dst := 0) hi
      have hos : o.mem (snapshotBase L m N qs.length + a) = x.mem a := by
        rw [of _ (Or.inl (by omega)), tf _ (by omega) (by omega), df _ (Or.inl (by omega)),
          bf _ (Or.inr (by omega)), cf _ (Or.inr (by omega))]
        exact rs a hi
      simpa only [Nat.zero_add] using hread.trans hos
    · have habove : memoryEnd L m N qs.length ≤ a := by omega
      rw [ym, ArrayCopy.copyPrefix_outside (by omega), of _ (Or.inr (by omega)),
        tf _ (by omega) (by omega), df _ (Or.inr habove), bf _ (Or.inr (by omega)),
        cf _ (Or.inr (by omega)), rf _ (Or.inr (by omega))]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.QueriedProduct
