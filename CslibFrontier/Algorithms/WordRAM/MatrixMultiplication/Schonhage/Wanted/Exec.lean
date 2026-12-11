/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Setup
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Complete native routing passes from original scalar and coordinate inputs

## Main results

* `Wanted.exec_clearCounts`: initialize exactly the actual tile-count cells.
* `Wanted.exec_countQueries`: all original occurrences, including repetitions, are counted
  by the actual coordinate-loading and tile-index code in linear charged time.
* `Wanted.exec_prefix`: compute every exact tile span and initialize its scatter cursor,
  including the terminal query-count offset, with native loads, stores and loop controls.
* `Wanted.exec_scatterStep`: the actual coordinate loads, table lookup, output-digit loop
  and three scatter stores preserve the exact stable-counting cursor invariant.
* `Wanted.exec_scatter`: compute every original position's output code and stable destination,
  retaining repetitions and writing the original-position permutation with a charged bound.
* `Wanted.exec_program`: compute tables, counts, prefix offsets, query codes and stable
  scatter positions in the fixed native program, retaining the original input and outside frame.

All table and cursor premises of the internal stages are established by actual preceding code.
The caller supplies only the original scalar headers and the ordinary coordinate list.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Count pass -/

section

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

end

/-! ### Prefix pass -/

/-- The actual prefix loop initializes every immutable span and mutable cursor. Neither
the offsets nor the total input length are supplied as precomputed memory certificates. -/
theorem exec_prefix {w L m N Q : ℕ} (key : ℕ → ℕ)
    (hkey : ∀ i < Q, key i < numBands L m N ^ 2) (x : Data 96)
    (hx : Parameters L m N Q x)
    (hcounts : ∀ t < numBands L m N ^ 2,
      x.mem (countAddress L Q + t) = Nat.count (fun k => key k = t) Q)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w prefixCode x y (10 * numBands L m N ^ 2 + 6) ∧
      Parameters L m N Q y ∧
      (∀ t ≤ numBands L m N ^ 2,
        y.mem (offsetAddress L m N Q + t) = Nat.count (fun k => key k < t) Q) ∧
      (∀ t < numBands L m N ^ 2,
        y.mem (cursorAddressBase L m N Q + t) = Nat.count (fun k => key k < t) Q) ∧
      y.mem (offsetAddress L m N Q + numBands L m N ^ 2) = Q ∧
      (∀ a, a < offsetAddress L m N Q ∨ codeAddress L m N Q ≤ a → y.mem a = x.mem a) := by
  have hoa : offsetAddress L m N Q = countAddress L Q + numBands L m N ^ 2 := rfl
  have hca : cursorAddressBase L m N Q = offsetAddress L m N Q + numBands L m N ^ 2 + 1 := rfl
  have hda : codeAddress L m N Q = cursorAddressBase L m N Q + numBands L m N ^ 2 := rfl
  let P (j : ℕ) (z : Data 96) : Prop := Parameters L m N Q z ∧
    z.regs total = Nat.count (fun k => key k < j) Q ∧
    (∀ t < j,
      z.mem (offsetAddress L m N Q + t) = Nat.count (fun k => key k < t) Q ∧
      z.mem (cursorAddressBase L m N Q + t) = Nat.count (fun k => key k < t) Q) ∧
    (∀ t < numBands L m N ^ 2,
      z.mem (countAddress L Q + t) = Nat.count (fun k => key k = t) Q) ∧
    (∀ a, a < offsetAddress L m N Q ∨ codeAddress L m N Q ≤ a → z.mem a = x.mem a)
  have hb (z : Data 96) (hz : P (z.regs index) z) (hn : z.regs index < numBands L m N ^ 2) :
      ∃ u, ExecWithin w prefixStep z u 8 ∧
        P (z.regs index + 1) u ∧ u.regs index = z.regs index + 1 := by
    obtain ⟨u, he, hu, hidx, hsum, hoff, hcur, hf⟩ := exec_prefixStep key hn z hz.1 rfl
      hz.2.1 (hz.2.2.2.1 _ hn) hfit
    refine ⟨u, he, ⟨hu, hsum, fun t ht => ?_, fun t ht => ?_, fun a ha => ?_⟩, hidx⟩
    · by_cases ht' : t = z.regs index
      · subst t
        exact ⟨hoff, hcur⟩
      · rw [hf _ (by omega) (by omega), hf _ (by omega) (by omega)]
        exact hz.2.2.1 t (by omega)
    · exact (hf _ (by omega) (by omega)).trans (hz.2.2.2.1 t ht)
    · exact (hf _ (by omega) (by omega)).trans (hz.2.2.2.2 a ha)
  have hl := local_fits hfit
  have hend := memoryLimit_eq L m N Q
  have h10 := Nat.zero_le (10 ^ L)
  have haddr : Fits w (offsetAddress L m N Q + numBands L m N ^ 2) := hl.of_le (by
    unfold offsetAddress countAddress tableAddress inputLimit
    omega)
  have hlast : Nat.count (fun k => key k < numBands L m N ^ 2) Q = Q := Nat.count_of_forall hkey
  wram_exec [prefixCode]
  wram_call (ExecWithin.loop_count P (fun _ hy => hy.1.tileCount) hb (Nat.zero_le _)
    ⟨by regs_frame, by wram_simp; simp, by wram_simp; simp, hcounts, fun _ _ => rfl⟩)
    with y ⟨⟨hyp, hsum, hyoff, _, hyframe⟩, _⟩
  wram_exec * [haddr]
  refine ⟨by regs_frame, fun t ht => ?_, fun t ht => ?_, by wram_simp [hlast], fun a ha => ?_⟩
  · by_cases h : t = numBands L m N ^ 2
    · subst t
      wram_simp
    · have hne : offsetAddress L m N Q + t ≠ offsetAddress L m N Q + numBands L m N ^ 2 := by omega
      wram_simp [hne, (hyoff t (by omega)).1]
  · have hne : cursorAddressBase L m N Q + t ≠ offsetAddress L m N Q + numBands L m N ^ 2 := by
      omega
    wram_simp [hne, (hyoff t ht).2]
  · have hne : a ≠ offsetAddress L m N Q + numBands L m N ^ 2 := by omega
    wram_simp [hne, hyframe a ha]

/-! ### Scatter step and pass -/

/-- Load, compute and scatter one original query, preserving the original input and exact
per-tile cursors. Every loop in the digit computation and every address instruction is charged. -/
theorem exec_scatterStep {w L m N Q n : ℕ} (hm : m ≤ L) (pairs : ℕ → ℕ × ℕ)
    (hn : n < Q) (hpair : (pairs n).1 < N ∧ (pairs n).2 < N) (x : Data 96)
    (hx : Parameters L m N Q x) (hi : x.regs index = n)
    (hinput : x.mem (5 + 2 * n) = (pairs n).1 ∧
      x.mem (5 + 2 * n + 1) = (pairs n).2)
    (htable : ∀ gh : Fin (K0 L m) × Fin (K0 L m),
      x.mem (tableAddress L Q + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val)
    (hcursors : ∀ t < numBands L m N ^ 2,
      x.mem (cursorAddressBase L m N Q + t) = Nat.count (fun k => (tileKey L m N ∘ pairs) k < t) Q +
        Nat.count (fun k => (tileKey L m N ∘ pairs) k = t) n)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w scatterStep x y (15 * L + 39) ∧ Parameters L m N Q y ∧
      y.regs index = n + 1 ∧
      (∀ t < numBands L m N ^ 2,
        y.mem (cursorAddressBase L m N Q + t) =
          Nat.count (fun k => (tileKey L m N ∘ pairs) k < t) Q +
            Nat.count (fun k => (tileKey L m N ∘ pairs) k = t) (n + 1)) ∧
      y.mem (codeAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q n) =
        (PrunedQuery.queryIndex (outStrOfPos (MaskTable.layout hm) (pairs n).1 (pairs n).2)).val ∧
      y.mem (originalAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q n) = n ∧
      (∀ a, a ≠ cursorAddressBase L m N Q + (tileKey L m N ∘ pairs) n →
        a ≠ codeAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q n →
        a ≠ originalAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q n →
          y.mem a = x.mem a) := by
  let key := tileKey L m N ∘ pairs
  let p := CountingSort.position key Q n
  let I : Fin N := ⟨(pairs n).1, hpair.1⟩
  let J : Fin N := ⟨(pairs n).2, hpair.2⟩
  have hk : key n < numBands L m N ^ 2 := tileKey_lt hm _ hpair.1 hpair.2
  have hl := local_fits hfit
  have hend := memoryLimit_eq L m N Q
  have h10 := Nat.zero_le (10 ^ L)
  have h2 := Nat.zero_le (2 ^ L)
  have hn2 : Fits w (n * 2) := hl.of_le (by omega)
  have ha0 : Fits w (n * 2 + 5) := hl.of_le (by omega)
  have ha1 : Fits w (n * 2 + 5 + 1) := hl.of_le (by omega)
  obtain ⟨hI, hJ⟩ : x.mem (n * 2 + 5) = I.val ∧ x.mem (n * 2 + 5 + 1) = J.val := by
    simpa only [Nat.mul_comm n 2, Nat.add_comm (2 * n) 5] using hinput
  have hrfit : Fits w (routeBudget L m N (tableAddress L Q)) :=
    hfit.of_le (by unfold wordBudget; omega)
  wram_exec * [scatterStep, loadQuery, hn2, ha0, ha1, hI, hJ]
  wram_call (exec_route hm I J _ (by regs_frame)
    (by wram_simp) (by wram_simp) (by wram_simp; exact htable) hrfit)
    with routed ⟨_, _, htile, hvalue, hrmem, hrregs⟩
  wram_simp at hrmem
  have rp : Parameters L m N Q routed := by regs_frame
  have hidx : routed.regs index = n := by regs_frame
  have hcursor : routed.mem (cursorAddressBase L m N Q + key n) = p :=
    (congrFun hrmem _).trans (hcursors _ hk)
  wram_call (exec_scatterWrite key hn hk routed rp hidx htile hvalue hcursor hfit)
    with y ⟨yp, hiy, hcode, horig, hcur, hf⟩
  refine ⟨by omega, yp, hiy, fun t ht => ?_, hcode, horig,
    fun a hc hv ho => (hf a hc hv ho).trans (congrFun hrmem a)⟩
  change y.mem (cursorAddressBase L m N Q + t) =
    Nat.count (fun k => key k < t) Q + Nat.count (fun k => key k = t) (n + 1)
  rw [Nat.count_succ]
  by_cases h : key n = t
  · subst t; rw [hcur]; simp only [↓reduceIte]; rfl
  have hlow : cursorAddressBase L m N Q + t < codeAddress L m N Q := by unfold codeAddress; omega
  have horiglow : codeAddress L m N Q ≤ originalAddress L m N Q := by
    unfold originalAddress; omega
  rw [hf _ (by omega) (by omega) (by omega), hrmem, hcursors t ht, ite_eq_right h]
  rfl

section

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

end

/-! ### Complete routing execution -/

/-- The complete native program, with no table, query-code, prefix or permutation oracle.
Every original query occurrence has one computed stable destination and retains its index. -/
theorem exec_program {w L m N Q : ℕ} (hm : m ≤ L) (pairs : ℕ → ℕ × ℕ)
    (hpairs : ∀ i < Q, (pairs i).1 < N ∧ (pairs i).2 < N) (x : Data 96)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N) (hQ : x.mem 4 = Q)
    (hinput : ∀ i < Q, x.mem (5 + 2 * i) = (pairs i).1 ∧
      x.mem (5 + 2 * i + 1) = (pairs i).2)
    (hfit : Fits w (wordBudget L m N Q)) :
    ∃ y, ExecWithin w program x y (timeBound L m N Q) ∧ Parameters L m N Q y ∧
      (∀ i < Q,
        y.mem (codeAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q i) =
            (PrunedQuery.queryIndex
              (outStrOfPos (MaskTable.layout hm) (pairs i).1 (pairs i).2)).val ∧
          y.mem (originalAddress L m N Q + CountingSort.position (tileKey L m N ∘ pairs) Q i) = i) ∧
      (∀ t ≤ numBands L m N ^ 2,
        y.mem (offsetAddress L m N Q + t) = Nat.count (fun k => (tileKey L m N ∘ pairs) k < t) Q) ∧
      y.mem (offsetAddress L m N Q + numBands L m N ^ 2) = Q ∧
      (∀ a, a < inputLimit Q ∨ memoryLimit L m N Q ≤ a → y.mem a = x.mem a) := by
  let key := tileKey L m N ∘ pairs
  have h2 := Nat.zero_le (2 ^ L)
  have hT := Nat.zero_le (numBands L m N ^ 2)
  have horder : inputLimit Q ≤ countAddress L Q ∧
      countAddress L Q + numBands L m N ^ 2 = offsetAddress L m N Q ∧
      offsetAddress L m N Q ≤ cursorAddressBase L m N Q ∧
      cursorAddressBase L m N Q ≤ codeAddress L m N Q ∧
      codeAddress L m N Q ≤ memoryLimit L m N Q := by
    simp only [countAddress, tableAddress, offsetAddress, cursorAddressBase,
      codeAddress, memoryLimit, originalAddress]
    exact ⟨by omega, trivial, by omega, by omega, by omega⟩
  obtain ⟨a, ha, ap, atable, af⟩ := exec_tables hm x hL hmemory hN hQ hfit
  obtain ⟨b, hb, bp, bz, bf⟩ := exec_clearCounts a ap hfit
  have bin (i : ℕ) (hi : i < Q) : b.mem (5 + 2 * i) = (pairs i).1 ∧
      b.mem (5 + 2 * i + 1) = (pairs i).2 := by
    have hbound : 5 + 2 * i + 1 < inputLimit Q := by unfold inputLimit; omega
    rw [bf _ (Or.inl (by omega)), af _ (Or.inl (by omega)),
      bf _ (Or.inl (by omega)), af _ (Or.inl hbound)]
    exact hinput i hi
  obtain ⟨c, hc, cp, ccounts, cf⟩ := exec_countQueries hm pairs hpairs b bp bin bz hfit
  have hkeys : ∀ i < Q, key i < numBands L m N ^ 2 := fun i hi =>
    tileKey_lt hm _ (hpairs i hi).1 (hpairs i hi).2
  obtain ⟨p, hp, pp, poff, pcur, plast, pf⟩ := exec_prefix key hkeys c cp ccounts hfit
  have pin (i : ℕ) (hi : i < Q) : p.mem (5 + 2 * i) = (pairs i).1 ∧
      p.mem (5 + 2 * i + 1) = (pairs i).2 := by
    have hbound : 5 + 2 * i + 1 < inputLimit Q := by unfold inputLimit; omega
    rw [pf _ (Or.inl (by omega)), cf _ (Or.inl (by omega)),
      pf _ (Or.inl (by omega)), cf _ (Or.inl (by omega))]
    exact bin i hi
  have ptable (gh : Fin (K0 L m) × Fin (K0 L m)) :
      p.mem (tableAddress L Q + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val := by
    have hr : (MaskTable.pairRank gh).val < 2 ^ L :=
      (MaskTable.pairRank gh).isLt.trans_le (Nat.choose_le_two_pow L m)
    have htable : tableAddress L Q + (MaskTable.pairRank gh).val < countAddress L Q := by
      unfold countAddress; omega
    rw [pf _ (Or.inl (by omega)), cf _ (Or.inl htable), bf _ (Or.inl htable)]
    exact atable gh
  obtain ⟨y, hy, yp, yout, _, yf⟩ := exec_scatter hm pairs hpairs p pp pin ptable pcur hfit
  refine ⟨y, ?_, yp, yout, ?_, ?_, ?_⟩
  · exact (ha.seq (hb.seq (hc.seq (hp.seq hy)))).mono (by unfold timeBound; nlinarith)
  · intro t ht
    rw [yf _ (Or.inl (by unfold cursorAddressBase; omega)), poff t ht]
  · rw [yf _ (Or.inl (by unfold cursorAddressBase; omega)), plast]
  · intro addr hi
    rw [yf _ (by omega), pf _ (by omega), cf _ (by omega), bf _ (by omega),
      af addr (by unfold countAddress at horder; omega)]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted
