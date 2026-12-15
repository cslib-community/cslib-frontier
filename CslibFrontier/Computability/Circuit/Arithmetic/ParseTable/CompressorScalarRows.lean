/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarKey
public import CslibFrontier.Computability.WordRAM.RadixFieldScan
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple
import Mathlib.Tactic.FinCases

/-!
# Exact native scalar addresses from the coordinate rows

One fixed program scans the physical selectors and the actual coordinate words
per copy. It computes the high key from the selector and the row configuration, resolves
the actual base-map entry at the read-only table and writes the corresponding
dense counter address to a contiguous tape.

## Main definitions

* `NativeScalar.digitsCode` reads the digits of one scalar address.
* `NativeScalarRows.Layout` locates the input tables and destination tape.
* `NativeScalarRows.initialColumns` and `NativeScalarRows.initial` initialize the loop.

## Main results

* `NativeScalar.exec_numbered_digits` verifies the digit computation.
* `NativeScalarRows.exec_columns` and `NativeScalarRows.exec` verify the address tape.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeScalar

open Cslib.WordRAM

private abbrev packBank : Fin 7 → Fin 13 := Fin.castAdd 6
private abbrev emitBank : Fin 6 → Fin 13 := Fin.natAdd 7

/-- Pack the selected coordinates, then resolve and emit their scalar address. -/
def digitsCode : Code .exact 13 :=
  .seq (RadixFieldScan.code.rename packBank) <|
    .seq (.op (.copy (emitBank 1) (packBank RadixFieldScan.value))) (code.rename emitBank)

/-- The numeric register image for a physical coordinate lookup. -/
@[expose] def numericDigitsCount (columns radix high base table counters destination : ℕ)
    (mem : ℕ → ℕ) : Data 13 :=
  ⟨fun i => Fin.addCases (RadixFieldScan.initial base columns radix high mem).regs
    (initial table 0 counters destination mem).regs i, mem⟩

/-- Resolve one literal row of radix digits into its numbered scalar counter address. -/
theorem exec_numbered_digits {w k selectors columns radix : ℕ} (high : Fin selectors)
    (digits : Fin columns → Fin radix) (entry : Fin k)
    (base table counters destination : ℕ) (mem : ℕ → ℕ)
    (hRadix : 0 < radix) (hCoords : Fits w (base + columns))
    (hTable : Fits w (table + selectors * radix ^ columns)) (hCounters : Fits w (counters + k))
    (hRead : ∀ i : Fin columns, mem (base + i.val) = (digits i).val)
    (hLookup : mem (table + (finProdFinEquiv (high, finFunctionFinEquiv digits)).val) =
      entry.val) :
    ∃ y, ExecWithin w digitsCode
        (numericDigitsCount columns radix high.val base table counters destination mem) y
        (7 * columns + 7) ∧
      y.mem = Function.update mem destination (counters + entry.val) := by
  let key := finProdFinEquiv (high, finFunctionFinEquiv digits)
  let x := numericDigitsCount columns radix high.val base table counters destination mem
  have hp := Fin.castAdd_injective 7 6
  have he := Fin.natAdd_injective 6 7
  have hBound : radix ^ columns * (high.val + 1) ≤ 2 ^ w := by
    have hl := Nat.mul_le_mul_left (radix ^ columns) high.isLt
    have ht : radix ^ columns * selectors ≤ 2 ^ w := by
      have h := hTable.of_le (Nat.le_add_left ..)
      change selectors * radix ^ columns < 2 ^ w at h
      rw [Nat.mul_comm] at h
      exact h.le
    exact hl.trans ht
  have hDigit (i : ℕ) (hi : i < columns) : mem (base + i) < radix := by
    rw [hRead ⟨i, hi⟩]
    exact (digits ⟨i, hi⟩).isLt
  obtain ⟨p, hPack, hpMem, hNumber⟩ := RadixFieldScan.exec base columns radix high.val mem
    hRadix hCoords hBound hDigit
  have hPackView : x.comap packBank = RadixFieldScan.initial base columns radix high.val mem := by
    apply Data.ext
    · funext j
      simp only [x, numericDigitsCount, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hKey : p.regs RadixFieldScan.value = key.val := by
    rw [hNumber]
    have digitSum : BitString.packRadix radix columns (fun i => mem (base + i)) =
        (finFunctionFinEquiv digits).val := by
      simp only [BitString.packRadix, finFunctionFinEquiv_apply]
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [hRead]
    rw [digitSum]
    change _ = (finFunctionFinEquiv digits).val + radix ^ columns * high.val
    ac_rfl
  let z := p.extend packBank x
  have hP : ExecWithin w (RadixFieldScan.code.rename packBank) x z (7 * columns + 2) :=
    ExecWithin.rename hp (hPackView.symm ▸ hPack)
  have keepKey : z.regs (packBank RadixFieldScan.value) = key.val :=
    (Data.extend_regs_of_eq hp p x _ _ rfl).trans hKey
  let a := z.set (emitBank 1) key.val
  have hCopy : ExecWithin w (Code.op (B := .exact)
      (.copy (emitBank 1) (packBank RadixFieldScan.value))) z a 1 := by
    dsimp only [a]
    rw [← keepKey]
    exact ExecWithin.copy
  have hEmitView : a.comap emitBank = initial table key.val counters destination mem := by
    dsimp only [a]
    rw [Data.comap_set he]
    apply Data.ext
    · have hRegs : (z.comap emitBank).regs =
          (initial table 0 counters destination mem).regs := by
        funext j
        rw [Data.comap_regs,
          Data.extend_regs_of_forall_ne p x _ (fun i => Fin.castAdd_ne_natAdd i j)]
        simp only [x, numericDigitsCount, Fin.addCases_right]
      rw [Data.set_regs, hRegs]
      funext j
      fin_cases j <;> rfl
    · exact hpMem
  obtain ⟨b, hEmit, hm⟩ :=
    exec_slot key entry table counters destination mem hTable hCounters hLookup
  have hE : ExecWithin w (code.rename emitBank) a (b.extend emitBank a) 4 :=
    ExecWithin.rename he (hEmitView.symm ▸ hEmit)
  exact ⟨b.extend emitBank a, (hP.seq (hCopy.seq hE)).mono (by omega), hm⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeScalar

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeScalarRows

open Cslib.WordRAM

/-- Physical addresses of a local scalar-address pass. -/
structure Layout where
  /-- The admitted selector tape. -/
  selectors : ℕ
  /-- The rectangle of physical coordinate words. -/
  rows : ℕ
  /-- The writable entry-to-counter address tape. -/
  entries : ℕ
  /-- The dense read-only key lookup table. -/
  table : ℕ
  /-- The first scalar counter. -/
  counters : ℕ

private abbrev sel : Fin 26 := 0
private abbrev row : Fin 26 := 1
private abbrev dst : Fin 26 := 2
private abbrev remaining : Fin 26 := 3
private abbrev table : Fin 26 := 4
private abbrev counters : Fin 26 := 5
private abbrev radix : Fin 26 := 6
private abbrev offsetReg : Fin 26 := 7
private abbrev zero : Fin 26 := 8
private abbrev one : Fin 26 := 9
private abbrev strideReg : Fin 26 := 10
private abbrev scaleReg : Fin 26 := 11
private abbrev high : Fin 26 := 12
private abbrev lookup (i : Fin 13) : Fin 26 := Fin.natAdd 13 i

private def header : Code .exact 26 := ram_exact[
  high ← *sel; high ← scaleReg * high; high ← high + offsetReg]

private def prepare : Code .exact 26 :=
  .seq (.op (.exactBin .add (lookup 0) row strideReg)) <|
  .seq (.op (.copy (lookup 1) strideReg)) <|
  .seq (.op (.copy (lookup 2) zero)) <|
  .seq (.op (.copy (lookup 3) one)) <|
  .seq (.op (.copy (lookup 4) radix)) <|
  .seq (.op (.copy (lookup 5) high)) <|
  .seq (.op (.copy (lookup 6) zero)) <|
  .seq (.op (.copy (lookup 7) table)) <|
  .seq (.op (.copy (lookup 8) zero)) <|
  .seq (.op (.copy (lookup 9) counters)) <|
  .seq (.op (.copy (lookup 10) dst)) <|
  .seq (.op (.copy (lookup 11) zero)) (.op (.copy (lookup 12) zero))

private def advance : Code .exact 26 := ram_exact[
  sel ← sel + one; row ← row + strideReg; dst ← dst + one; remaining ← remaining - one]

private def body : Code .exact 26 :=
  .seq (.seq header prepare) (.seq (NativeScalar.digitsCode.rename lookup) advance)

/-- Fixed native program for the whole admitted sequence of copies. -/
def code : Code .exact 26 := .loop (.lt zero remaining) body

/-- Initialize the actual pointers, radix, column stride and high-key parameters. -/
@[expose] def initialColumns (L : Layout) (count r columns scale offset : ℕ)
    (mem : ℕ → ℕ) : Data 26 :=
  ⟨![L.selectors, L.rows, L.entries, count, L.table, L.counters, r,
    offset, 0, 1, columns, scale, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Initialize the fixed native row loop for the six-party table. -/
@[expose] def initial (L : Layout) (count r : ℕ) (v : Party) (mem : ℕ → ℕ) : Data 26 :=
  initialColumns L count r 9 6 (NativeScalar.partyOrder.symm v).val mem

private theorem separate (i : Fin 13) (j : Fin 26) (h : j.val < 13) : lookup i ≠ j := by
  intro eq
  have e : 13 + i.val = j.val := congrArg Fin.val eq
  omega

private theorem header_exec {w q scale : ℕ} (x : Data 26) (hScale : x.regs scaleReg = scale)
    (hSel : x.mem (x.regs sel) = q) (hHigh : Fits w (scale * q + x.regs offsetReg)) :
    ExecWithin w header x (x.set high (scale * q + x.regs offsetReg)) 3 := by
  have hMul := hHigh.of_le (Nat.le_add_right ..)
  refine WP.execWithin ?_
  wram_exec [header, hScale, hSel, hHigh, hMul]
  apply Data.ext
  · funext j
    by_cases h : j = high
    · subst j
      wram_simp
    · simp only [Data.set_regs, Function.update_of_ne h]
  · rfl

private theorem prepare_exec {w columns : ℕ} (x : Data 26)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hn : x.regs strideReg = columns)
    (hEnd : Fits w (x.regs row + columns)) :
    ExecWithin w prepare x
      ((NativeScalar.numericDigitsCount columns (x.regs radix) (x.regs high) (x.regs row)
        (x.regs table) (x.regs counters) (x.regs dst) x.mem).extend lookup x) 13 := by
  have h := Fin.natAdd_injective 13 13
  refine WP.execWithin ?_
  wram_exec [prepare, hn, hEnd]
  apply Data.ext
  · funext j
    refine Fin.addCases (m := 13) (n := 13) (motive := fun _ => _ = _) ?_ ?_ j
    · intro i
      rw [Data.extend_regs_of_forall_ne _ _ _ (fun j => separate j _ i.isLt)]
      fin_cases i <;> wram_simp
    · intro i
      rw [Data.extend_regs_of_eq h _ _ i _ rfl]
      fin_cases i <;>
        wram_simp [NativeScalar.numericDigitsCount, RadixFieldScan.initial, NativeScalar.initial,
          hz, ho, hn, lookup] <;> rfl
  · rfl

private def advanced (x : Data 26) : Data 26 :=
  let y := (x.set sel (x.regs sel + 1)).set row (x.regs row + x.regs strideReg)
  (y.set dst (x.regs dst + 1)).set remaining (x.regs remaining - 1)

private theorem advance_exec {w columns : ℕ} (x : Data 26)
    (ho : x.regs one = 1) (hn : x.regs strideReg = columns)
    (hSel : Fits w (x.regs sel + 1)) (hRow : Fits w (x.regs row + columns))
    (hDst : Fits w (x.regs dst + 1)) (hPos : 0 < x.regs remaining)
    (hRem : Fits w (x.regs remaining - 1)) :
    ExecWithin w advance x (advanced x) 4 := by
  refine WP.execWithin ?_
  wram_exec [advance, advanced, ho, hn, hSel, hRow, hDst, hPos, hRem]
  simp only [advanced, hn]

variable {N : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}

private theorem step_exec {w k highCount r columns scale selector : ℕ}
    (turn : Fin highCount) (digits : Fin columns → Fin r) (entry : Fin k) (x : Data 26)
    (hPositive : 0 < r) (hRadix : x.regs radix = r)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hn : x.regs strideReg = columns) (hs : x.regs scaleReg = scale)
    (hCode : scale * selector + x.regs offsetReg = turn.val)
    (hSelRead : x.mem (x.regs sel) = selector)
    (hSel : Fits w (x.regs sel + 1)) (hRow : Fits w (x.regs row + columns))
    (hDst : Fits w (x.regs dst + 1)) (hPos : 0 < x.regs remaining)
    (hRem : Fits w (x.regs remaining - 1))
    (hTable : Fits w (x.regs table + highCount * r ^ columns))
    (hCounters : Fits w (x.regs counters + k))
    (hRead : ∀ i : Fin columns, x.mem (x.regs row + i.val) = (digits i).val)
    (hLookup : x.mem (x.regs table + (finProdFinEquiv (turn, finFunctionFinEquiv digits)).val) =
      entry.val) :
    ∃ z, ExecWithin w body x z (7 * columns + 27) ∧
      z.regs sel = x.regs sel + 1 ∧ z.regs row = x.regs row + columns ∧
      z.regs dst = x.regs dst + 1 ∧ z.regs remaining = x.regs remaining - 1 ∧
      (∀ j : Fin 26, 4 ≤ j.val → j.val < 12 → z.regs j = x.regs j) ∧
      z.mem = Function.update x.mem (x.regs dst) (x.regs counters + entry.val) := by
  let highWord := scale * selector + x.regs offsetReg
  have hb : highCount ≤ highCount * r ^ columns :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos hPositive)
  have hHigh : Fits w turn.val := hTable.of_le
    (turn.isLt.le.trans (hb.trans (Nat.le_add_left ..)))
  let a := x.set high highWord
  have hHeader : ExecWithin w header x a 3 := header_exec x hs hSelRead (hCode.symm ▸ hHigh)
  let callStart := NativeScalar.numericDigitsCount columns r turn.val (x.regs row) (x.regs table)
    (x.regs counters) (x.regs dst) x.mem
  let b := callStart.extend lookup a
  have hPrep : ExecWithin w prepare a b 13 := by
    have ha (j : Fin 26) (hj : j ≠ high) : a.regs j = x.regs j := by
      simp only [a, Data.set_regs, Function.update_of_ne hj]
    have hargs : NativeScalar.numericDigitsCount columns (a.regs radix) (a.regs high) (a.regs row)
        (a.regs table) (a.regs counters) (a.regs dst) a.mem = callStart := by
      rw [ha radix (by decide), ha row (by decide), ha table (by decide),
        ha counters (by decide), ha dst (by decide), hRadix]
      simp only [a, Data.set_regs, Function.update_self, Data.set_mem,
        callStart, highWord, hCode]
    dsimp only [b]
    rw [← hargs]
    exact prepare_exec a (by rwa [ha zero (by decide)]) (by rwa [ha one (by decide)])
      (by rwa [ha strideReg (by decide)]) (by rwa [ha row (by decide)])
  obtain ⟨c, hc, hm⟩ := NativeScalar.exec_numbered_digits turn digits entry (x.regs row)
    (x.regs table) (x.regs counters) (x.regs dst) x.mem hPositive hRow hTable hCounters
    hRead hLookup
  let d := c.extend lookup b
  have hinj := Fin.natAdd_injective 13 13
  have hLookup : ExecWithin w (NativeScalar.digitsCode.rename lookup) b d (7 * columns + 7) :=
    ExecWithin.rename hinj ((Data.comap_extend hinj callStart a).symm ▸ hc)
  have hold (j : Fin 26) (hj : j.val < 12) : d.regs j = x.regs j := by
    rw [Data.extend_regs_of_forall_ne c b _ (fun i => separate i j (by omega)),
      Data.extend_regs_of_forall_ne callStart a _ (fun i => separate i j (by omega))]
    have hne : j ≠ high := fun he => by
      have e : j.val = 12 := congrArg Fin.val he
      omega
    simp only [a, Data.set_regs, Function.update_of_ne hne]
  have hAdv := advance_exec d ((hold one (by decide)).trans ho)
    ((hold strideReg (by decide)).trans hn)
    (by rwa [hold sel (by decide)]) (by rwa [hold row (by decide)])
    (by rwa [hold dst (by decide)]) (by rwa [hold remaining (by decide)])
    (by rwa [hold remaining (by decide)])
  refine ⟨advanced d, ((hHeader.seq hPrep).seq (hLookup.seq hAdv)).mono (by omega),
    ?_, ?_, ?_, ?_, ?_, hm⟩
  · wram_simp [advanced, hold sel (by decide)]
  · wram_simp [advanced, hold row (by decide), hold strideReg (by decide), hn]
  · wram_simp [advanced, hold dst (by decide)]
  · wram_simp [advanced, hold remaining (by decide)]
  · intro j hj hlt
    have hn0 : j ≠ sel := fun he => by have e : j.val = 0 := congrArg Fin.val he; omega
    have hn1 : j ≠ row := fun he => by have e : j.val = 1 := congrArg Fin.val he; omega
    have hn2 : j ≠ dst := fun he => by have e : j.val = 2 := congrArg Fin.val he; omega
    have hn3 : j ≠ remaining := fun he => by have e : j.val = 3 := congrArg Fin.val he; omega
    simp only [advanced, Data.set_regs, Function.update_of_ne hn0, Function.update_of_ne hn1,
      Function.update_of_ne hn2, Function.update_of_ne hn3, hold j hlt]

/-- The fixed row pass reads each admitted selected key and emits its absolute scalar counter. -/
theorem exec_columns {w u k highCount r columns : ℕ} (L : Layout) (scale offset : ℕ)
    (selectors : Fin u → ℕ) (turns : Fin u → Fin highCount)
    (digits : Fin u → Fin columns → Fin r) (entries : Fin u → Fin k)
    (mem : ℕ → ℕ) (hPositive : 0 < r)
    (hCode : ∀ i, scale * selectors i + offset = (turns i).val)
    (hNumbers : L.selectors + u ≤ L.entries) (hRows : L.rows + u * columns ≤ L.entries)
    (hTable : L.table + highCount * r ^ columns ≤ L.entries)
    (hEntries : Fits w (L.entries + u)) (hCounters : Fits w (L.counters + k))
    (hSelectorRead : ∀ i : Fin u, mem (L.selectors + i.val) = selectors i)
    (hDigitRead : ∀ (i : Fin u) (j : Fin columns),
      mem (L.rows + i.val * columns + j.val) = (digits i j).val)
    (hTableRead : ∀ i, mem (L.table + (finProdFinEquiv
      (turns i, finFunctionFinEquiv (digits i))).val) = (entries i).val) :
    ∃ y, ExecWithin w code (initialColumns L u r columns scale offset mem) y
        ((7 * columns + 29) * u + 2) ∧
      (∀ i : Fin u, y.mem (L.entries + i.val) = L.counters + (entries i).val) ∧
      ∀ a, a < L.entries ∨ L.entries + u ≤ a → y.mem a = mem a := by
  let init := initialColumns L u r columns scale offset mem
  let I (x : Data 26) := ∃ n ≤ u,
    x.regs sel = L.selectors + n ∧ x.regs row = L.rows + n * columns ∧ x.regs dst = L.entries + n ∧
    x.regs remaining = u - n ∧
    (∀ j : Fin 26, 4 ≤ j.val → j.val < 12 → x.regs j = init.regs j) ∧
    (∀ i : Fin u, i.val < n → x.mem (L.entries + i.val) = L.counters + (entries i).val) ∧
    ∀ a, a < L.entries ∨ L.entries + n ≤ a → x.mem a = mem a
  have hFirst : I init := by
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, by simp, fun _ _ => rfl⟩
    all_goals simp [init, initialColumns, sel, row, dst, remaining]
  have hStep (x : Data 26) (hx : I x) (run : (Cond.lt zero remaining).Holds x) :
      ∃ y, ExecWithin w body x y (7 * columns + 27) ∧ I y ∧
        y.regs remaining < x.regs remaining := by
    obtain ⟨n, hnu, hs, hr, hd, hn, kept, done, frame⟩ := hx
    have hZero : x.regs zero = 0 := kept zero (by decide) (by decide)
    have hlt : n < u := by
      change x.regs zero < x.regs remaining at run
      omega
    let i : Fin u := ⟨n, hlt⟩
    have hSel : x.mem (x.regs sel) = selectors i := by
      rw [hs, frame _ (Or.inl (by omega))]
      exact hSelectorRead i
    have rowEnd : n * columns + columns ≤ u * columns := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hlt
    have hRow (j : Fin columns) :
        x.mem (x.regs row + j.val) = (digits i j).val := by
      rw [hr, frame _ (Or.inl (by have := j.isLt; omega))]
      exact hDigitRead i j
    have ht : x.regs table = L.table := kept table (by decide) (by decide)
    have hc : x.regs counters = L.counters := kept counters (by decide) (by decide)
    let key := finProdFinEquiv (turns i, finFunctionFinEquiv (digits i))
    have hTable' : x.mem (x.regs table + key.val) = (entries i).val := by
      have hKey : key.val < highCount * r ^ columns := key.isLt
      rw [ht, frame _ (Or.inl (by omega))]
      exact hTableRead i
    have hOffset : x.regs offsetReg = offset := kept offsetReg (by decide) (by decide)
    obtain ⟨y, hy, hnSel, hnRow, hnDst, hnRem, hKeep, hm⟩ := step_exec (turns i) (digits i)
      (entries i) x hPositive (kept radix (by decide) (by decide)) hZero
      (kept one (by decide) (by decide)) (kept strideReg (by decide) (by decide))
      (kept scaleReg (by decide) (by decide)) (by rw [hOffset]; exact hCode i) hSel
      (hEntries.of_le (by omega)) (hEntries.of_le (by omega)) (hEntries.of_le (by omega))
      (by omega) (hEntries.of_le (by omega)) (hEntries.of_le (by omega)) (by rwa [hc]) hRow hTable'
    refine ⟨y, hy, ?_, by omega⟩
    refine ⟨n + 1, by omega, by omega, by rw [hnRow, hr, Nat.succ_mul, Nat.add_assoc],
      by omega, by omega,
      fun j hj1 hj2 => (hKeep j hj1 hj2).trans (kept j hj1 hj2), ?_, ?_⟩
    · intro j hj
      by_cases h : j.val = n
      · have he : j = i := Fin.ext h
        subst j
        rw [hm, hd, hc, Function.update_self]
      · rw [hm, hd, Function.update_of_ne (by omega)]
        exact done j (by omega)
    · intro a ha
      rw [hm, hd, Function.update_of_ne (by omega)]
      exact frame a (by omega)
  obtain ⟨y, hy, hi, hStop⟩ := ExecWithin.loop_invariant I (fun x => x.regs remaining) hStep hFirst
  obtain ⟨n, hnu, _, _, _, hn, kept, done, frame⟩ := hi
  have hZero : y.regs zero = 0 := kept zero (by decide) (by decide)
  change ¬y.regs zero < y.regs remaining at hStop
  have hFinal : n = u := by omega
  subst n
  refine ⟨y, hy.mono ?_, fun i => done i i.isLt, frame⟩
  change u * (7 * columns + 27 + 2) + 2 ≤ (7 * columns + 29) * u + 2
  rw [Nat.add_assoc, Nat.mul_comm u]

/-- A complete pass over the admitted rows writes exactly the checked scalar addresses,
including the empty sequence. All read-only data live below the output tape. -/
theorem exec {w u k : ℕ} (L : Layout) (S : NativeScalar.Shape width target)
    (number : EntryIndex width target → Fin k) (v : Party)
    (labels : Fin u → EntryIndex width target) (mem : ℕ → ℕ) (hParty : ∀ i, (labels i).party = v)
    (hNumbers : L.selectors + u ≤ L.entries) (hRows : L.rows + u * 9 ≤ L.entries)
    (hTable : L.table + NativeScalar.slots N S.bits ≤ L.entries)
    (hEntries : Fits w (L.entries + u)) (hCounters : Fits w (L.counters + k))
    (hSelectorRead : ∀ i : Fin u, mem (L.selectors + i.val) = (labels i).selector.val)
    (hDigitRead : ∀ (i : Fin u) (j : Fin 9),
      mem (L.rows + i.val * 9 + j.val) = (NativeScalar.digits S (labels i) j).val)
    (hTableRead : ∀ i : Fin (NativeScalar.slots N S.bits),
      mem (L.table + i.val) = NativeScalar.tableWord S number i) :
    ∃ y, ExecWithin w code (initial L u (2 ^ S.bits) v mem) y (92 * u + 2) ∧
      (∀ i : Fin u, y.mem (L.entries + i.val) = L.counters + (number (labels i)).val) ∧
      ∀ a, a < L.entries ∨ L.entries + u ≤ a → y.mem a = mem a := by
  let turns (i : Fin u) := finProdFinEquiv
    ((labels i).selector, NativeScalar.partyOrder.symm (labels i).party)
  refine exec_columns L 6 (NativeScalar.partyOrder.symm v).val
    (fun i => (labels i).selector.val) turns (fun i => NativeScalar.digits S (labels i))
    (fun i => number (labels i)) mem (Nat.pow_pos (by decide : 0 < 2)) ?_ hNumbers hRows
    hTable hEntries hCounters hSelectorRead hDigitRead ?_
  · intro i
    change _ = ((NativeScalar.partyOrder.symm (labels i).party).val + 6 * (labels i).selector.val)
    rw [hParty i, Nat.add_comm]
  · intro i
    exact (hTableRead (NativeScalar.key S (labels i))).trans
      (NativeScalar.tableWord_key S number (labels i))

end Cslib.Circuits.Frontier.SixPartyLayout.NativeScalarRows

end
