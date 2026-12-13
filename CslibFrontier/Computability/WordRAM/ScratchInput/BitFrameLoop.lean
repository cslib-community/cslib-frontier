/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrame
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed-program bit-frame writer reading a table from memory

`BitFrame.program` unrolls one sequence of instructions per output bit, so its code size grows
linearly with the frame length. This module provides a single constant-size program
`BitFrame.Loop.code : Code .exact 10`, fixed before the input size `n`, that reads a two-word
descriptor `(tag, arg)` per bit from memory:

* `tag = 0`: write the literal bit `arg` (`0` or `1`);
* `tag = a + 1`: load `*a`, shift right by `arg`, and write the low bit `(*a >>> arg) % 2`.

Its effect on memory is identical to `BitFrame.exec`.
-/

public section

namespace Cslib.WordRAM.BitFrame

namespace Loop

/-- Destination cursor (advances by `1` per bit). -/
abbrev base : Fin 10 := 0
/-- Source table pointer (advances by `2` per bit). -/
abbrev ptr : Fin 10 := 1
/-- Remaining entries to write. -/
abbrev remaining : Fin 10 := 2
/-- Constant zero. -/
private abbrev zero : Fin 10 := 3
/-- Constant one. -/
private abbrev one : Fin 10 := 4
/-- Constant two. -/
private abbrev two : Fin 10 := 5
/-- Entry tag: `0` for a literal, `addr + 1` for a bit read from `addr`. -/
private abbrev tag : Fin 10 := 6
/-- Entry argument: literal bit (`0`/`1`) or bit index. -/
private abbrev arg : Fin 10 := 7
/-- Computed output bit. -/
private abbrev val : Fin 10 := 8
/-- Decoded source address `tag - 1`. -/
private abbrev addr : Fin 10 := 9

/-- Two-word table encoding of a `BitFrame.Source` entry. -/
@[expose] def entryTag : Source → ℕ
  | .literal _ => 0
  | .bit a _ => a + 1

/-- Second word of the table encoding of a `BitFrame.Source` entry. -/
@[expose] def entryArg : Source → ℕ
  | .literal b => b.toNat
  | .bit _ i => i

/-- Memory holds the two-word descriptor table for `pins` starting at `table`. -/
@[expose] def Table (mem : ℕ → ℕ) (table : ℕ) (pins : List Source) : Prop :=
  ∀ i (hi : i < pins.length),
    mem (table + 2 * i) = entryTag pins[i] ∧ mem (table + 2 * i + 1) = entryArg pins[i]

/-- One iteration of the fixed bit-frame loop. -/
private def body : Code .exact 10 := ram_exact[
  tag ← *ptr; ptr ← ptr + one; arg ← *ptr; ptr ← ptr + one;
  if zero < tag then [
    addr ← tag - one; val ← *addr; val ← val >>> arg; val ← val % two
  ] else [
    val ← arg
  ];
  *base ← val; base ← base + one; remaining ← remaining - one
]

/-- Single constant-size exact-basis bit-frame writer, fixed before `n`. -/
def code : Code .exact 10 :=
  .seq ram_exact[zero ← #0; one ← #1; two ← #2] (.loop (.lt zero remaining) body)

/-- The loop program has constant size independent of the frame length. -/
theorem code_size : code.size = 20 := by
  unfold code body
  rfl

private theorem exec_body {w : ℕ} (pin : Source) (x : Data 10)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hrem : 0 < x.regs remaining)
    (hptr : Fits w (x.regs ptr + 2)) (hbase : Fits w (x.regs base + 1))
    (hfit2 : Fits w 2) (hfitRem : Fits w (x.regs remaining))
    (htag : x.mem (x.regs ptr) = entryTag pin)
    (harg : x.mem (x.regs ptr + 1) = entryArg pin)
    (hread : ∀ a i, Source.bit a i = pin → Fits w (a + 1) ∧ Fits w i ∧ Fits w (x.mem a)) :
    ∃ y, ExecWithin w body x y 15 ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs base = x.regs base + 1 ∧ y.regs ptr = x.regs ptr + 2 ∧
      y.regs remaining = x.regs remaining - 1 ∧
      y.mem = Function.update x.mem (x.regs base) (pin.value x.mem).toNat := by
  have hptr1 : Fits w (x.regs ptr + 1) := hptr.of_le (by omega)
  have hbase0 : Fits w (x.regs base) := hbase.of_le (by omega)
  have hrem1 : Fits w (x.regs remaining - 1) := hfitRem.of_le (Nat.sub_le _ _)
  cases pin with
  | literal b =>
    have hb : Fits w b.toNat := hfit2.of_le ((Bool.toNat_le b).trans (by decide))
    have htag0 : x.mem (x.regs ptr) = 0 := htag
    have hargb : x.mem (x.regs ptr + 1) = b.toNat := harg
    wram_exec [body, h0, h1, h2, hptr, hptr1, hbase, hbase0, hrem1, hb, htag0, hargb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [h0]
    · wram_simp [h1]
    · wram_simp [h2]
    · wram_simp [h1]
    · wram_simp [h1]
    · wram_simp [h1]
    · rfl
  | bit a i =>
    obtain ⟨ha1, hi, hv⟩ := hread a i rfl
    have ha : Fits w a := ha1.of_le (by omega)
    have hs : Fits w (x.mem a >>> i) := hv.of_le (Nat.shiftRight_le _ _)
    have hbit : Fits w ((x.mem a >>> i) % 2) := hfit2.of_le (Nat.mod_lt _ (by decide)).le
    have htaga : x.mem (x.regs ptr) = a + 1 := htag
    have hargi : x.mem (x.regs ptr + 1) = i := harg
    have hpos : (0 : ℕ) < a + 1 := Nat.succ_pos a
    have hsub : a + 1 - 1 = a := Nat.add_sub_cancel a 1
    wram_exec [body, h0, h1, h2, hptr, hptr1, hbase, hbase0, hrem1, ha1, ha, hi, hv, hs, hbit,
      hfit2, htaga, hargi, hpos, hsub]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [h0]
    · wram_simp [h1]
    · wram_simp [h2]
    · wram_simp [h1]
    · wram_simp [h1]
    · wram_simp [h1]
    · change Function.update x.mem (x.regs base) ((x.mem a >>> i) % 2) = _
      rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
      rfl

private theorem exec_loop {w : ℕ} (pins : List Source) (x : Data 10)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hrem : x.regs remaining = pins.length)
    (hfit2 : Fits w 2)
    (hbase : Fits w (x.regs base + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins)
    (hread : ∀ a i, Source.bit a i ∈ pins →
      a < x.regs base ∧ Fits w i ∧ Fits w (x.mem a)) :
    ∃ y, ExecWithin w (.loop (.lt zero remaining) body) x y (17 * pins.length + 2) ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pins.map (Bool.toNat ∘ Source.value x.mem)).getD · 0) (x.regs base) pins.length := by
  induction pins generalizing x with
  | nil =>
    have hstop : ¬ (Cond.lt zero remaining).Holds x := by
      change ¬ x.regs zero < x.regs remaining
      simp only [List.length_nil] at hrem
      omega
    exact ⟨x, ExecWithin.loop_exit hstop, (ScratchInput.installPrefix_zero _ _ _).symm⟩
  | cons pin pins ih =>
    have hptr : Fits w (x.regs ptr + 2 * (pin :: pins).length) := hbase.of_le
      (hsep.trans (Nat.le_add_right ..))
    have hgo : (Cond.lt zero remaining).Holds x := by
      change x.regs zero < x.regs remaining
      simp only [List.length_cons] at hrem
      omega
    have hremPos : 0 < x.regs remaining := by simp only [List.length_cons] at hrem; omega
    have hfitRem : Fits w (x.regs remaining) :=
      hbase.of_le (by simp only [List.length_cons] at hrem ⊢; omega)
    have htag0 : x.mem (x.regs ptr) = entryTag pin := by
      simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using
        (htable 0 (Nat.zero_lt_succ _)).1
    have harg0 : x.mem (x.regs ptr + 1) = entryArg pin := by
      simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using
        (htable 0 (Nat.zero_lt_succ _)).2
    have hreadHead : ∀ a i, Source.bit a i = pin →
        Fits w (a + 1) ∧ Fits w i ∧ Fits w (x.mem a) := by
      intro a i heq
      have h := hread a i (heq ▸ List.mem_cons_self ..)
      exact ⟨hbase.of_le (h.1.trans_le (Nat.le_add_right ..)), h.2⟩
    obtain ⟨y, hy, hy0, hy1, hy2, hyBase, hyPtr, hyRem, hyMem⟩ :=
      exec_body pin x h0 h1 h2 hremPos
        (hptr.of_le (by simp only [List.length_cons]; omega))
        (hbase.of_le (by simp only [List.length_cons]; omega))
        hfit2 hfitRem htag0 harg0 hreadHead
    have hyTable : Table y.mem (y.regs ptr) pins := by
      intro i hi
      have horig := htable (i + 1) (by simp; omega)
      have hne1 : x.regs ptr + 2 * (i + 1) ≠ x.regs base := by
        simp only [List.length_cons] at hsep; omega
      have hne2 : x.regs ptr + 2 * (i + 1) + 1 ≠ x.regs base := by
        simp only [List.length_cons] at hsep; omega
      rw [hyPtr, hyMem]
      constructor
      · rw [show x.regs ptr + 2 + 2 * i = x.regs ptr + 2 * (i + 1) by omega,
          Function.update_of_ne hne1]
        exact horig.1
      · rw [show x.regs ptr + 2 + 2 * i + 1 = x.regs ptr + 2 * (i + 1) + 1 by omega,
          Function.update_of_ne hne2]
        exact horig.2
    have hyRead : ∀ a i, Source.bit a i ∈ pins →
        a < y.regs base ∧ Fits w i ∧ Fits w (y.mem a) := by
      intro a i hmem
      have h := hread a i (List.mem_cons_of_mem _ hmem)
      rw [hyBase, hyMem, Function.update_of_ne h.1.ne]
      exact ⟨h.1.trans (Nat.lt_succ_self _), h.2⟩
    obtain ⟨z, hz, hzMem⟩ := ih y hy0 hy1 hy2
      (by simp only [List.length_cons] at hrem; omega)
      (by rw [hyBase]; exact hbase.of_le (by simp only [List.length_cons]; omega))
      (by rw [hyPtr, hyBase]; simp only [List.length_cons] at hsep; omega)
      hyTable hyRead
    refine ⟨z, (ExecWithin.loop_iter hgo hy hz).mono (by simp only [List.length_cons]; omega), ?_⟩
    have hWords : pins.map (Bool.toNat ∘ Source.value y.mem) =
        pins.map (Bool.toNat ∘ Source.value x.mem) := by
      apply List.map_congr_left
      intro p hp
      cases p with
      | literal b => rfl
      | bit a i =>
        simp only [Function.comp_apply, Source.value, hyMem,
          Function.update_of_ne (hread a i (List.mem_cons_of_mem _ hp)).1.ne]
    rw [hWords, hyMem, hyBase] at hzMem
    have hCons := ScratchInput.installPrefix_cons x.mem (x.regs base) (pin.value x.mem).toNat
      (pins.map (Bool.toNat ∘ Source.value x.mem))
    rw [List.length_map] at hCons
    exact hzMem.trans hCons

/-- **Fixed-program bit-frame execution.** Starting with `x.regs base = dst`,
`x.regs ptr = table`, `x.regs remaining = pins.length`, and the two-word descriptor table stored
at `table` below `dst`, the fixed 20-instruction program `BitFrame.Loop.code` installs the exact
same prefix as `BitFrame.exec`. -/
theorem exec {w : ℕ} (pins : List Source) (x : Data 10)
    (hrem : x.regs remaining = pins.length)
    (hfit2 : Fits w 2)
    (hbase : Fits w (x.regs base + pins.length))
    (hsep : x.regs ptr + 2 * pins.length ≤ x.regs base)
    (htable : Table x.mem (x.regs ptr) pins)
    (hread : ∀ a i, Source.bit a i ∈ pins →
      a < x.regs base ∧ Fits w i ∧ Fits w (x.mem a)) :
    ∃ y, ExecWithin w code x y (17 * pins.length + 5) ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pins.map (Bool.toNat ∘ Source.value x.mem)).getD · 0) (x.regs base) pins.length := by
  have hfit0 : Fits w 0 := hfit2.of_le (by decide)
  have hfit1 : Fits w 1 := hfit2.of_le (by decide)
  let x1 := ((x.set zero 0).set one 1).set two 2
  have hpre : ExecWithin (B := .exact) w ram_exact[zero ← #0; one ← #1; two ← #2] x x1 3 := by
    wram_exec [x1, hfit0, hfit1, hfit2]
  have hx1_0 : x1.regs zero = 0 := by wram_simp [x1]
  have hx1_1 : x1.regs one = 1 := by wram_simp [x1]
  have hx1_2 : x1.regs two = 2 := by wram_simp [x1]
  have hx1_base : x1.regs base = x.regs base := by wram_simp [x1]
  have hx1_ptr : x1.regs ptr = x.regs ptr := by wram_simp [x1]
  have hx1_rem : x1.regs remaining = x.regs remaining := by wram_simp [x1]
  have hx1_mem : x1.mem = x.mem := rfl
  obtain ⟨y, hy, hyMem⟩ := exec_loop pins x1 hx1_0 hx1_1 hx1_2 (hx1_rem.trans hrem)
    hfit2 (hx1_base ▸ hbase) (hx1_ptr ▸ hx1_base ▸ hsep)
    (hx1_ptr ▸ hx1_mem ▸ htable) (hx1_base ▸ hx1_mem ▸ hread)
  refine ⟨y, (hpre.seq hy).mono (by omega), ?_⟩
  simpa only [hx1_base, hx1_mem] using hyMem

end Loop

end Cslib.WordRAM.BitFrame

end
