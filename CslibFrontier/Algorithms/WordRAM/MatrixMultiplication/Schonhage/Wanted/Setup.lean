/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Memory
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BandBounds
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Initialization, per-step contracts and cost bound for wanted-query grouping

## Main definitions

* `Wanted.tileKey`: row-major tile key computed from two original coordinate words.
* `Wanted.timeBound`: sum of actual parameter/table, zero/count, prefix and scatter charges.

## Main results

* `Wanted.exec_setup`: read the query count and compute all relocated addresses natively.
* `Wanted.exec_tables`: scalar/header/count setup and actual valid-mask tables from the
  original four input words, preserving every original query word.
* `Wanted.exec_countStep`: load the actual pair, compute its tile and increment exactly
  that bucket while preserving original query memory and all other counts.
* `Wanted.exec_prefixStep`: load the actual bucket count, store its immutable start and
  mutable cursor, and advance the running sum with every instruction charged.
* `Wanted.exec_scatterWrite`: store one computed code and original position at the actual
  cursor, then increment that cursor and the original-input counter.
* `Wanted.timeBound_add_one_le`: a bound polynomial in depth times query, tile and mask counts.

The per-step stage lemmas are internal implementation APIs for the complete grouping execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Parameter and table initialization -/

section

attribute [local wram_arith] memoryLimit originalAddress codeAddress cursorAddressBase
  offsetAddress countAddress tableAddress inputLimit wordBudget routeBudget

/-- Expanded allocated size, useful without hiding any arithmetic behind a layout record. -/
theorem memoryLimit_eq (L m N Q : ℕ) :
    memoryLimit L m N Q = 6 + 4 * Q + 2 * 2 ^ L + 3 * numBands L m N ^ 2 := by wram_omega

/-- The original numerical word budget covers every scalar used by the grouping loops. -/
theorem local_fits {w L m N Q : ℕ} (hfit : Fits w (wordBudget L m N Q)) :
    Fits w (16 * (L + N + Q + memoryLimit L m N Q + 10 ^ L + 2 ^ L +
      numBands L m N ^ 2 + 16)) := by wram_omega

/-- Relocate the actual computed-table parameters after the input and allocate all
count/prefix/cursor/code/permutation arrays using charged native arithmetic. -/
theorem exec_setup {w L m N Q : ℕ} (x : Data 96)
    (hx : BandPreparation.BandParameters L m N x) (hQ : x.mem 4 = Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w setup x y 16 ∧ Parameters L m N Q y ∧ y.mem = x.mem := by
  have hl := local_fits hfit
  have hend := memoryLimit_eq L m N Q
  have hf (v : ℕ) (hv : v ≤ memoryLimit L m N Q + 10 ^ L) : Fits w v :=
    hl.of_le (by omega)
  have hB : bandSize L m ≤ 10 ^ L :=
    (bandSize_le_seven_pow L m).trans (Nat.pow_le_pow_left (by decide) _)
  have h5 : Fits w 5 := hf _ (by omega)
  have h4 : Fits w 4 := hf _ (by omega)
  have hq2 : Fits w (Q * 2) := hf _ (by omega)
  have hb : Fits w (bandSize L m) := hf _ (by omega)
  have ht2 : Fits w (numBands L m N * numBands L m N) := hf _ (by rw [← sq]; omega)
  simp only [bandSize] at hb
  obtain ⟨hi, ht, hc, ho, hcur0, hcur, hco, horig, hefit⟩ :
      Fits w (inputLimit Q) ∧ Fits w (tableAddress L Q) ∧ Fits w (countAddress L Q) ∧
      Fits w (offsetAddress L m N Q) ∧ Fits w (offsetAddress L m N Q + numBands L m N ^ 2) ∧
      Fits w (cursorAddressBase L m N Q) ∧ Fits w (codeAddress L m N Q) ∧
      Fits w (originalAddress L m N Q) ∧ Fits w (memoryLimit L m N Q) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine hf _ (by wram_omega)
  simp only [memoryLimit, originalAddress, codeAddress, cursorAddressBase, offsetAddress,
    countAddress, tableAddress, inputLimit, pow_two] at hi ht hc ho hcur0 hcur hco horig hefit
  wram_exec * [setup, hQ, h4, h5, hq2, hi, ht, hc, hb, ht2, ho, hcur0, hcur, hco, horig, hefit]
  refine ⟨?_, rfl⟩
  refine ⟨?_, ?_, by wram_simp, by wram_simp, by wram_simp; rfl,
    by wram_simp; simp only [offsetAddress, countAddress, tableAddress, inputLimit, pow_two],
    by wram_simp; simp only [cursorAddressBase, offsetAddress, countAddress, tableAddress,
      inputLimit, pow_two],
    by wram_simp; simp only [codeAddress, cursorAddressBase, offsetAddress, countAddress,
      tableAddress, inputLimit, pow_two],
    by wram_simp; simp only [originalAddress, codeAddress, cursorAddressBase, offsetAddress,
      countAddress, tableAddress, inputLimit, pow_two],
    by wram_simp [pow_two], by wram_simp; rfl,
    by wram_simp; simp only [memoryLimit, originalAddress, codeAddress, cursorAddressBase,
      offsetAddress, countAddress, tableAddress, inputLimit, pow_two]⟩
  · constructor <;> solve | wram_simp * | (wram_simp *; rfl)
  · constructor <;> solve | wram_simp * | (wram_simp *; rfl)

/-- The initialized producer of the tables used by routing, without invoking any encoders.
The only memory changes are the two relocated mask tables after the complete query input. -/
theorem exec_tables {w L m N Q : ℕ} (hm : m ≤ L) (x : Data 96)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N) (hQ : x.mem 4 = Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w (.seq BandPreparation.header (.seq BandPreparation.countCode
      (.seq setup BandPreparation.tablesCode))) x y
        (16 * L + (12 * L + 33) * 2 ^ L + 85) ∧ Parameters L m N Q y ∧
      (∀ gh : Fin (K0 L m) × Fin (K0 L m),
        y.mem (tableAddress L Q + (MaskTable.pairRank gh).val) =
          (MaskTable.selectedMask gh).val) ∧
      (∀ a, a < inputLimit Q ∨ tableAddress L Q + 2 ^ L ≤ a → y.mem a = x.mem a) := by
  have h10 := Nat.zero_le (10 ^ L)
  have h2 := Nat.zero_le (2 ^ L)
  have hpfit : Fits w (BandPreparation.wordBudget L m N) := by wram_omega
  obtain ⟨h, hh, hparams, hmem⟩ := BandPreparation.exec_header hm x hL hmemory hN hpfit
  obtain ⟨c, hc, cp, cm⟩ := BandPreparation.exec_countCode h hparams hpfit
  obtain ⟨s, hs, sp, sm⟩ := exec_setup c cp (by rw [cm, hmem]; exact hQ) hfit
  have htfit : Fits w (inputLimit Q + tableAddress L Q + 2 ^ L + L + 4) := by
    wram_omega [local_fits hfit, memoryLimit_eq L m N Q]
  obtain ⟨y, hy, _, _, hforward, hf⟩ := BandPreparation.exec_tables L m
    (inputLimit Q) (tableAddress L Q) s sp.tables (by rfl) htfit
  refine ⟨y, ?_, by regs_frame, hforward, ?_⟩
  · exact (hh.seq (hc.seq (hs.seq hy))).mono
      (by nlinarith only [Nat.zero_le ((6 * L + 16) * 2 ^ L)])
  · intro a ha
    rw [hf a (by wram_omega) (by wram_omega), sm, cm, hmem]

end

/-! ### Tile-count step -/

section

/-- A row-major tile key, computed from the two original coordinate words. -/
@[expose] def tileKey (L m N : ℕ) (q : ℕ × ℕ) : ℕ :=
  bandOf L m q.1 * numBands L m N + bandOf L m q.2

attribute [local wram_arith] countAddress tableAddress inputLimit tileKey bandOf

/-- Admitted original positions always name one of the actual tiles. -/
theorem tileKey_lt {L m N : ℕ} (hm : m ≤ L) (q : ℕ × ℕ)
    (hr : q.1 < N) (hc : q.2 < N) : tileKey L m N q < numBands L m N ^ 2 := by
  have hβ := bandOf_lt_numBands hm N q.1 hr
  have hγ := bandOf_lt_numBands hm N q.2 hc
  unfold tileKey
  nlinarith only [Nat.mul_le_mul_right (numBands L m N) (Nat.succ_le_of_lt hβ), hγ]

/-- The full native count update, including loading both original coordinates. Its count
bound comes from the original prefix length, rather than a supplied intermediate-state fit. -/
theorem exec_countStep {w L m N Q n : ℕ} (hm : m ≤ L) (pairs : ℕ → ℕ × ℕ)
    (hn : n < Q) (hpair : (pairs n).1 < N ∧ (pairs n).2 < N) (x : Data 96)
    (hx : Parameters L m N Q x) (hi : x.regs index = n)
    (hinput : x.mem (5 + 2 * n) = (pairs n).1 ∧
      x.mem (5 + 2 * n + 1) = (pairs n).2)
    (hcounts : ∀ t < numBands L m N ^ 2,
      x.mem (countAddress L Q + t) = Nat.count (fun k => (tileKey L m N ∘ pairs) k = t) n)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w countStep x y 14 ∧ Parameters L m N Q y ∧ y.regs index = n + 1 ∧
      (∀ t < numBands L m N ^ 2,
        y.mem (countAddress L Q + t) =
          Nat.count (fun k => (tileKey L m N ∘ pairs) k = t) (n + 1)) ∧
      (∀ a, a < countAddress L Q ∨ countAddress L Q + numBands L m N ^ 2 ≤ a →
        y.mem a = x.mem a) := by
  let I := (pairs n).1
  let J := (pairs n).2
  let B := numBands L m N
  let β := bandOf L m I
  let γ := bandOf L m J
  let key := tileKey L m N ∘ pairs
  let c := Nat.count (fun k => key k = key n) n
  have ht : key n < B ^ 2 := tileKey_lt hm _ hpair.1 hpair.2
  have hβ : β < B := bandOf_lt_numBands hm N I hpair.1
  have hγ : γ < B := bandOf_lt_numBands hm N J hpair.2
  have hB : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
  have hBeq : B ^ 2 = numBands L m N ^ 2 := rfl
  have h10 := Nat.zero_le (10 ^ L)
  have hprod : β * B ≤ key n := Nat.le_add_right _ _
  have hcle : c ≤ n := Nat.count_le _
  have hl := local_fits hfit
  have hend := memoryLimit_eq L m N Q
  have hcf : Fits w (countAddress L Q + key n) := by wram_omega
  have hload : x.mem (countAddress L Q + key n) = c := hcounts _ ht
  obtain ⟨hI, hJ⟩ : x.mem (n * 2 + 5) = I ∧ x.mem (n * 2 + 5 + 1) = J := by
    simpa only [Nat.mul_comm n 2, Nat.add_comm (2 * n) 5] using hinput
  dsimp only [I, J] at hI hJ
  dsimp only [key, Function.comp_def, tileKey, bandOf] at hcf hload
  refine WP.exists_execWithin ?_
  wram_exec * [countStep, loadQuery, tileCode, hI, hJ, hload, hcf]
  refine ⟨by regs_frame, by wram_simp, fun t ht' => ?_, fun a ha' => ?_⟩
  · rw [Nat.count_succ]
    by_cases h : key n = t
    · subst h
      dsimp only [key, Function.comp_def, tileKey, bandOf]; wram_simp; rfl
    · have hne : countAddress L Q + t ≠
          countAddress L Q + ((pairs n).1 / bandSize L m * numBands L m N +
            (pairs n).2 / bandSize L m) := by
        dsimp only [key, Function.comp_def] at h
        wram_omega
      wram_simp [hne, hcounts t ht']
      dsimp only [key] at h
      rw [ite_eq_right h, Nat.add_zero]
  · have hne : a ≠ countAddress L Q + ((pairs n).1 / bandSize L m * numBands L m N +
        (pairs n).2 / bandSize L m) := by
      change a ≠ countAddress L Q + key n; omega
    wram_simp [hne]

end

/-! ### Tile-prefix step -/

/-- One actual prefix update; the two stored cells are the only possible memory changes. -/
theorem exec_prefixStep {w L m N Q t : ℕ} (key : ℕ → ℕ)
    (ht : t < numBands L m N ^ 2) (x : Data 96) (hx : Parameters L m N Q x)
    (hi : x.regs index = t) (hs : x.regs total = Nat.count (fun k => key k < t) Q)
    (hc : x.mem (countAddress L Q + t) = Nat.count (fun k => key k = t) Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w prefixStep x y 8 ∧ Parameters L m N Q y ∧
      y.regs index = t + 1 ∧ y.regs total = Nat.count (fun k => key k < (t + 1)) Q ∧
      y.mem (offsetAddress L m N Q + t) = Nat.count (fun k => key k < t) Q ∧
      y.mem (cursorAddressBase L m N Q + t) = Nat.count (fun k => key k < t) Q ∧
      (∀ a, a ≠ offsetAddress L m N Q + t → a ≠ cursorAddressBase L m N Q + t →
        y.mem a = x.mem a) := by
  have hl := local_fits hfit
  have hend := memoryLimit_eq L m N Q
  have h10 := Nat.zero_le (10 ^ L)
  have hf (v : ℕ) (hv : v ≤ memoryLimit L m N Q) : Fits w v := hl.of_le (by omega)
  have hcount : Fits w (countAddress L Q + t) := hf _ (by
    unfold countAddress tableAddress inputLimit
    omega)
  have hoff : Fits w (offsetAddress L m N Q + t) := hf _ (by
    unfold offsetAddress countAddress tableAddress inputLimit
    omega)
  have hcursor : Fits w (cursorAddressBase L m N Q + t) := hf _ (by
    unfold cursorAddressBase offsetAddress countAddress tableAddress inputLimit
    omega)
  have hadd : Fits w (Nat.count (fun k => key k < t) Q + Nat.count (fun k => key k = t) Q) :=
    hf _ (by
    rw [← CountingSort.count_lt_succ]
    have := Nat.count_le (fun i => key i < t + 1) (n := Q)
    omega)
  have hnext : Fits w (t + 1) := hf _ (by omega)
  have hsep : offsetAddress L m N Q + t ≠ cursorAddressBase L m N Q + t := by
    unfold cursorAddressBase
    omega
  wram_exec * [prefixStep, hcount, hoff, hcursor, hadd, hnext]
  refine ⟨by regs_frame, by wram_simp, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact (CountingSort.count_lt_succ key Q t).symm
  · wram_simp [hsep]
  · wram_simp
  · intro a ho hcur
    wram_simp [ho, hcur]

/-! ### Stable-scatter write -/

section

attribute [local wram_arith] memoryLimit originalAddress codeAddress cursorAddressBase
  offsetAddress countAddress tableAddress inputLimit

/-- Three actual memory stores suffice for one stable occurrence. Address fits and
separation follow from the original query length and the proved counting-sort position. -/
theorem exec_scatterWrite {w L m N Q n v : ℕ} (key : ℕ → ℕ) (hn : n < Q)
    (hk : key n < numBands L m N ^ 2) (x : Data 96) (hx : Parameters L m N Q x)
    (hi : x.regs index = n) (ht : x.regs tile = key n)
    (hv : x.regs (packRegisters code) = v)
    (hc : x.mem (cursorAddressBase L m N Q + key n) = CountingSort.position key Q n)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w scatterWrite x y 9 ∧ Parameters L m N Q y ∧ y.regs index = n + 1 ∧
      y.mem (codeAddress L m N Q + CountingSort.position key Q n) = v ∧
      y.mem (originalAddress L m N Q + CountingSort.position key Q n) = n ∧
      y.mem (cursorAddressBase L m N Q + key n) = CountingSort.position key Q n + 1 ∧
      (∀ a, a ≠ cursorAddressBase L m N Q + key n →
        a ≠ codeAddress L m N Q + CountingSort.position key Q n →
        a ≠ originalAddress L m N Q + CountingSort.position key Q n → y.mem a = x.mem a) := by
  let p := CountingSort.position key Q n
  have hp : p < Q := CountingSort.position_lt key hn
  have hl := local_fits hfit
  have hend := memoryLimit_eq L m N Q
  have hf (v : ℕ) (hv : v ≤ memoryLimit L m N Q) : Fits w v := by
    wram_omega [Nat.zero_le (10 ^ L), Nat.zero_le (2 ^ L)]
  have hcursor : Fits w (cursorAddressBase L m N Q + key n) := hf _ (by wram_omega)
  have hcode : Fits w (codeAddress L m N Q + p) := hf _ (by wram_omega)
  have horig : Fits w (originalAddress L m N Q + p) := hf _ (by wram_omega)
  have hnext : Fits w (p + 1) := hf _ (by omega)
  have hnnext : Fits w (n + 1) := hf _ (by omega)
  have hcurcode : cursorAddressBase L m N Q + key n < codeAddress L m N Q := by wram_omega
  have hcodeorig : codeAddress L m N Q + p < originalAddress L m N Q := by wram_omega
  dsimp only [p] at hcode horig hnext
  simp only [packRegisters, code] at hv
  refine WP.exists_execWithin ?_
  unfold scatterWrite packRegisters
  wram_exec * [hcursor, hcode, horig, hnext, hnnext]
  refine ⟨by regs_frame, by wram_simp, ?_, ?_, ?_, ?_⟩
  · have hne1 : codeAddress L m N Q + p ≠ cursorAddressBase L m N Q + key n := by omega
    have hne2 : codeAddress L m N Q + p ≠ originalAddress L m N Q + p := by omega
    dsimp only [p] at hne1 hne2
    wram_simp [hne1, hne2]
  · have hne1 : originalAddress L m N Q + p ≠ cursorAddressBase L m N Q + key n := by omega
    dsimp only [p] at hne1
    wram_simp [hne1]
  · wram_simp
  · intro a hc' hk' ho'
    wram_simp [hc', hk', ho']

end

/-! ### Charged instruction bound -/

/-- Prefix instruction budget, before the final flat halt. All initialization and loops count. -/
@[expose] def timeBound (L m N Q : ℕ) : ℕ :=
  16 * L + (12 * L + 33) * 2 ^ L + 15 * numBands L m N ^ 2 + (15 * L + 57) * Q + 100

/-- Including halt, routing is polynomial in depth times the original query, tile and
subset-table sizes. In particular it does not scan `10^L` cells per query or tile. -/
theorem timeBound_add_one_le (L m N Q : ℕ) :
    timeBound L m N Q + 1 ≤
      128 * (L + 1) * (Q + numBands L m N ^ 2 + 2 ^ L + 1) := by
  unfold timeBound
  nlinarith only [Nat.zero_le (L * Q), Nat.zero_le (L * numBands L m N ^ 2),
    Nat.zero_le (L * 2 ^ L), Nat.zero_le Q, Nat.zero_le (numBands L m N ^ 2),
    Nat.zero_le (2 ^ L), Nat.zero_le L]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted
