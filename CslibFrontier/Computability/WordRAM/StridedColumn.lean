/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Checking a sum of entries in a strided column

Read a stream of row indices, reject indices outside the table and compare the sum
of the selected entries in one column with an advertised value. The scan preserves
memory. Its cost is linear in the stream length.
-/

public section

namespace Cslib.WordRAM.StridedColumn

private abbrev src : Fin 13 := 0
private abbrev lengthReg : Fin 13 := 1
private abbrev zero : Fin 13 := 2
private abbrev one : Fin 13 := 3
private abbrev strideReg : Fin 13 := 4
private abbrev column : Fin 13 := 5
private abbrev terms : Fin 13 := 6
private abbrev claimed : Fin 13 := 7
private abbrev sumReg : Fin 13 := 8

/-- The Boolean verdict is one after every range and width check. -/
abbrev verdict : Fin 13 := 9

private abbrev selectorReg : Fin 13 := 10
private abbrev address : Fin 13 := 11
private abbrev cell : Fin 13 := 12

private def selectedWidth : Code .exact 13 := ram_exact[
  address ← selectorReg * strideReg; address ← column + address;
  cell ← *address; sumReg ← sumReg + cell]
private def lookup : Code .exact 13 :=
  .branch (.lt selectorReg terms) selectedWidth (.op (.const verdict 0))
private def advance : Code .exact 13 := ram_exact[src ← src + one; lengthReg ← lengthReg - one]
private def body : Code .exact 13 := .seq (.op (.load selectorReg src)) (.seq lookup advance)
private def loop : Code .exact 13 := .loop (.lt zero lengthReg) body
private def compare : Code .exact 13 :=
  .branch (.eq sumReg claimed) (.op (.copy verdict verdict)) (.op (.const verdict 0))

/-- Fixed loop over the selector words, followed by a literal width comparison. -/
def code : Code .exact 13 := .seq loop compare

/-- Initialize a column scan with the supplied physical row stride. -/
@[expose] def initialStride (stride start length table col N width : ℕ)
    (mem : ℕ → ℕ) : Data 13 :=
  ⟨![start, length, 0, 1, stride, table + col, N, width, 0, 1, 0, 0, 0], mem⟩

/-- Out-of-range selector words are assigned zero for the masked sum. Their separate
range verdict still rejects the complete input. -/
@[expose] def chosen {N : ℕ} (width : Fin N → ℕ) (word : ℕ) : ℕ :=
  if h : word < N then width ⟨word, h⟩ else 0

/-- The sum of the selected rows at one column. -/
@[expose] def widthSum {N : ℕ} (width : Fin N → ℕ) (mem : ℕ → ℕ) (start length : ℕ) : ℕ :=
  ∑ i ∈ Finset.range length, chosen width (mem (start + i))

-- With no available rows, a masked sum of zero cannot certify that the stream is valid.
example : widthSum (N := 0) Fin.elim0 (fun _ => 0) 0 1 = 0 ∧
    ¬ (∀ i < 1, (fun _ : ℕ => 0 : ℕ → ℕ) (0 + i) < 0) := by
  simp [widthSum, chosen]

private def good (x : Data 13) : Data 13 :=
  let a := x.regs column + x.regs selectorReg * x.regs strideReg
  let v := x.mem a
  (((x.set address (x.regs selectorReg * x.regs strideReg)).set address a).set cell v).set sumReg
    (x.regs sumReg + v)

private def advanceState (x : Data 13) : Data 13 :=
  (x.set src (x.regs src + 1)).set lengthReg (x.regs lengthReg - 1)

private def step (x : Data 13) : Data 13 :=
  let y := x.set selectorReg (x.mem (x.regs src))
  advanceState (if x.mem (x.regs src) < x.regs terms then good y else y.set verdict 0)

private theorem step_exec {w stride : ℕ} (x : Data 13) (h1 : x.regs one = 1)
    (hStride : x.regs strideReg = stride)
    (hLen : 0 < x.regs lengthReg) (hSrc : Fits w (x.regs src + 1))
    (hDec : Fits w (x.regs lengthReg - 1))
    (hSafe : let q := x.mem (x.regs src); q < x.regs terms →
      Fits w (x.regs column + q * stride) ∧
      Fits w (x.regs sumReg + x.mem (x.regs column + q * stride))) :
    ExecWithin w body x (step x) 9 := by
  let q := x.mem (x.regs src)
  let y := x.set selectorReg q
  have load : ExecWithin w (Code.op (B := .exact) (.load selectorReg src)) x y 1 :=
    ExecWithin.op (o := .load selectorReg src) rfl
  have hsel : y.regs selectorReg = q := by wram_simp [y]
  have hN : y.regs terms = x.regs terms := by wram_simp [y]
  have hTest : (Cond.lt selectorReg terms).Holds y ↔ q < x.regs terms := by
    change y.regs selectorReg < y.regs terms ↔ _
    rw [hsel, hN]
  have runAdvance (z : Data 13) (hzSrc : z.regs src = x.regs src)
      (hzLen : z.regs lengthReg = x.regs lengthReg) (hzOne : z.regs one = 1) :
      ExecWithin w advance z (advanceState z) 2 := by
    have hp : Fits w (z.regs src + 1) := hzSrc.symm ▸ hSrc
    have hn : Fits w (z.regs lengthReg - 1) := hzLen.symm ▸ hDec
    have hpos : 0 < z.regs lengthReg := hzLen.symm ▸ hLen
    refine WP.execWithin ?_
    wram_exec [advance, advanceState, hzOne, hp, hn, hpos]
    rfl
  by_cases h : q < x.regs terms
  · obtain ⟨hAddr, hSum⟩ := hSafe h
    have hmul : Fits w (q * stride) := hAddr.of_le (Nat.le_add_left ..)
    have hcol : y.regs column = x.regs column := by wram_simp [y]
    have hacc : y.regs sumReg = x.regs sumReg := by wram_simp [y]
    have ht : y.regs strideReg = stride := by wram_simp [y, hStride]
    have hm : y.mem = x.mem := rfl
    have hExec : ExecWithin w selectedWidth y (good y) 4 := by
      refine WP.execWithin ?_
      wram_exec [selectedWidth, good, hsel, hcol, hacc, ht, hm, hmul, hAddr, hSum]
      simp only [good, hsel, hcol, hacc, ht, hm]
    have hThen := ExecWithin.branch_pos (neg := .op (.const verdict 0)) (hTest.mpr h) hExec
    have hAdv := runAdvance (good y) (by wram_simp [good, y]) (by wram_simp [good, y])
      (by wram_simp [good, y, h1])
    have hRun := load.seq (hThen.seq hAdv)
    have hStep : step x = advanceState (good y) := by
      change advanceState (if q < x.regs terms then good y else y.set verdict 0) = _
      rw [ite_eq_left h]
    exact hStep.symm ▸ hRun.mono (by decide)
  · have hElse := ExecWithin.branch_neg (pos := selectedWidth) (mt hTest.mp h)
      (ExecWithin.const (d := verdict) (fits_zero w))
    have hAdv := runAdvance (y.set verdict 0) (by wram_simp [y]) (by wram_simp [y])
      (by wram_simp [y, h1])
    have hRun := load.seq (hElse.seq hAdv)
    have hStep : step x = advanceState (y.set verdict 0) := by
      change advanceState (if q < x.regs terms then good y else y.set verdict 0) = _
      rw [ite_eq_right h]
    exact hStep.symm ▸ hRun.mono (by decide)

private theorem widthSum_succ {N : ℕ} (width : Fin N → ℕ) (mem : ℕ → ℕ) (start n : ℕ) :
    widthSum width mem start (n + 1) = chosen width (mem start) +
      widthSum width mem (start + 1) n := by
  unfold widthSum
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, ← Nat.add_assoc, Nat.add_comm]

private theorem loop_exec {w N stride : ℕ} (width : Fin N → ℕ) (table col cap start n : ℕ)
    (x : Data 13) (hSrc : x.regs src = start) (hLen : x.regs lengthReg = n)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (hStride : x.regs strideReg = stride)
    (hCol : x.regs column = table + col) (hTerms : x.regs terms = N)
    (hVerd : x.regs verdict ≤ 1) (hColBound : col < stride)
    (hTable : Fits w (table + stride * N)) (hStream : Fits w (start + n))
    (hBudget : Fits w (x.regs sumReg + n * cap)) (hCap : ∀ i, width i ≤ cap)
    (hRead : ∀ i : Fin N, x.mem (table + stride * i.val + col) = width i) :
    ∃ y, ExecWithin w loop x y (11 * n + 2) ∧ y.mem = x.mem ∧
      y.regs sumReg = x.regs sumReg + widthSum width x.mem start n ∧
      y.regs claimed = x.regs claimed ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ x.regs verdict = 1 ∧ ∀ i < n, x.mem (start + i) < N) := by
  induction n generalizing x start with
  | zero =>
    refine ⟨x, ExecWithin.loop_exit ?_, rfl, ?_, rfl, hVerd, ?_⟩
    · simp [Cond.Holds, h0, hLen]
    · simp [widthSum]
    · simp
  | succ n ih =>
    let id := x.mem start
    let next := step x
    have lookupLE : chosen width id ≤ cap := by
      unfold chosen
      split
      · exact hCap _
      · exact Nat.zero_le _
    have nextFit : Fits w (x.regs sumReg + chosen width id + n * cap) :=
      hBudget.of_le (by rw [Nat.succ_mul]; omega)
    have hSafe (h : id < N) :
        Fits w (table + col + id * stride) ∧
          Fits w (x.regs sumReg + x.mem (table + col + id * stride)) := by
      have ht : id * stride + stride ≤ stride * N := by
        calc
          _ = (id + 1) * stride := (Nat.succ_mul id stride).symm
          _ ≤ N * stride := Nat.mul_le_mul_right stride h
          _ = stride * N := Nat.mul_comm ..
      refine ⟨hTable.of_le (by omega), ?_⟩
      have hr := hRead ⟨id, h⟩
      have ha : table + col + id * stride = table + stride * id + col := by ac_rfl
      rw [ha, hr]
      have hc := nextFit.of_le (Nat.le_add_right (x.regs sumReg + chosen width id) (n * cap))
      simpa only [chosen, dite_eq_left h] using hc
    have hRunStep := step_exec x h1 hStride (by omega)
      (hStream.of_le (by omega : x.regs src + 1 ≤ start + (n + 1)))
      (hStream.of_le (by omega : x.regs lengthReg - 1 ≤ start + (n + 1)))
      (by simpa only [hSrc, hCol, hTerms] using hSafe)
    have nextFields : next.regs src = start + 1 ∧ next.regs lengthReg = n ∧
        next.regs zero = 0 ∧ next.regs one = 1 ∧ next.regs strideReg = stride ∧
        next.regs column = table + col ∧ next.regs terms = N ∧
        next.regs sumReg = x.regs sumReg + chosen width id ∧ next.mem = x.mem ∧
        next.regs claimed = x.regs claimed ∧ next.regs verdict ≤ 1 ∧
        (next.regs verdict = 1 ↔ x.regs verdict = 1 ∧ id < N) := by
      by_cases h : id < N
      · have ha : table + col + id * stride = table + stride * id + col := by ac_rfl
        have hv := hRead ⟨id, h⟩
        wram_simp [next, step, advanceState, good, hSrc, hLen, h0, h1, hStride, hCol, hTerms,
          id, h, hVerd, ha, hv, chosen]
        simp only [dite_true]
      · wram_simp [next, step, advanceState, hSrc, hLen, h0, h1, hStride, hCol, hTerms,
          id, h, hVerd, chosen]
        simp only [dite_false, Nat.add_zero, and_false, and_self, iff_self]
    obtain ⟨s', l', z', o', e', c', t', sum', mem', claim', bit', ok'⟩ := nextFields
    obtain ⟨y, hLoop, hyMem, hySum, hyClaim, hyBit, hyValid⟩ :=
      ih (start + 1) next s' l' z' o' e' c' t' bit'
        (hStream.of_le (by omega)) (by simpa only [sum'] using nextFit)
        (fun i => (congrFun mem' _).trans (hRead i))
    have hPos : (Cond.lt zero lengthReg).Holds x := by simp [Cond.Holds, h0, hLen]
    refine ⟨y, (ExecWithin.loop_iter hPos hRunStep hLoop).mono (by omega),
      hyMem.trans mem', ?_, hyClaim.trans claim', hyBit, ?_⟩
    · rw [hySum, sum', mem', widthSum_succ, Nat.add_assoc]
    · rw [hyValid, ok', mem']
      constructor
      · rintro ⟨⟨hok, hId⟩, hRest⟩
        refine ⟨hok, fun i hi => ?_⟩
        cases i with
        | zero => simpa only [Nat.add_zero] using hId
        | succ j => simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hRest j (by omega)
      · rintro ⟨hok, hAll⟩
        exact ⟨⟨hok, by simpa only [id, Nat.add_zero] using hAll 0 (by omega)⟩,
          fun i hi => by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hAll (i + 1) (by omega)⟩

/-- Check an actual column of the fixed selector-width table. Every invalid selector is rejected,
and on well-formed selectors the verdict exactly compares the sum with the announced width. -/
theorem exec_stride {w N stride : ℕ} (width : Fin N → ℕ)
    (table col cap start n advertised : ℕ)
    (mem : ℕ → ℕ) (hCol : col < stride) (hTable : Fits w (table + stride * N))
    (hStream : Fits w (start + n)) (hBudget : Fits w (n * cap)) (hCap : ∀ i, width i ≤ cap)
    (hRead : ∀ i : Fin N, mem (table + stride * i.val + col) = width i) :
    ∃ y, ExecWithin w code (initialStride stride start n table col N advertised mem) y
        (11 * n + 5) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ (∀ i < n, mem (start + i) < N) ∧
        widthSum width mem start n = advertised) := by
  let x := initialStride stride start n table col N advertised mem
  obtain ⟨z, hLoop, hm, hs, hc, hb, hv⟩ := loop_exec width table col cap start n x
    rfl rfl rfl rfl rfl rfl rfl le_rfl hCol hTable hStream
    (by change Fits w (0 + n * cap); simpa only [Nat.zero_add] using hBudget) hCap hRead
  have hEq : (Cond.eq sumReg claimed).Holds z ↔ widthSum width mem start n = advertised := by
    change z.regs sumReg = z.regs claimed ↔ _
    change z.regs sumReg = 0 + widthSum width mem start n at hs
    change z.regs claimed = advertised at hc
    rw [hs, hc, Nat.zero_add]
  have hValid : z.regs verdict = 1 ↔ ∀ i < n, mem (start + i) < N := by
    change z.regs verdict = 1 ↔ (1 : ℕ) = 1 ∧ ∀ i < n, mem (start + i) < N at hv
    simpa only [true_and] using hv
  by_cases h : (Cond.eq sumReg claimed).Holds z
  · have run := hLoop.seq (ExecWithin.branch_pos (neg := .op (.const verdict 0)) h
      (ExecWithin.copy_self (d := verdict) (w := w)))
    exact ⟨z, run.mono (by omega), hm, hb, by simpa only [hEq.mp h, and_true] using hValid⟩
  · have run := hLoop.seq (ExecWithin.branch_neg (pos := .op (.copy verdict verdict)) h
      (ExecWithin.const (d := verdict) (fits_zero w)))
    refine ⟨z.set verdict 0, run, hm, ?_, ?_⟩
    · wram_simp
    · simp [Data.set_regs, mt hEq.mpr h]

end Cslib.WordRAM.StridedColumn

end
