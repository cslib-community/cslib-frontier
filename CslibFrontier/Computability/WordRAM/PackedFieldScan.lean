/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Native reading of a little-endian field from a bit tape

A fixed read-only loop reads a bounded field backwards and accumulates its
unsigned number. It carries a separate Boolean verdict for malformed cells
and continues with zero digits at those cells, so the same clock and width
bounds apply to every initialized tape.
-/

public section

namespace Cslib.WordRAM.PackedFieldScan

/-- The number read from the bounded field, with non-binary cells treated as zero. -/
abbrev value : Fin 8 := 5

/-- The tape was binary if and only if this register is one. -/
abbrev verdict : Fin 8 := 7

private abbrev endPtr : Fin 8 := 0
private abbrev remaining : Fin 8 := 1
private abbrev zero : Fin 8 := 2
private abbrev one : Fin 8 := 3
private abbrev two : Fin 8 := 4
private abbrev digit : Fin 8 := 6

private def read : Code .exact 8 := ram_exact[endPtr ← endPtr - one; digit ← *endPtr]
private def sanitize : Code .exact 8 :=
  .branch (.lt digit two) (.op (.copy digit digit))
    (.seq (.op (.const digit 0)) (.op (.const verdict 0)))
private def accumulate : Code .exact 8 :=
  ram_exact[value ← value * two; value ← value + digit; remaining ← remaining - one]
private def body : Code .exact 8 := .seq read (.seq sanitize accumulate)

/-- Scan backwards from the exclusive end of the field. The loop uses eight registers. -/
def code : Code .exact 8 := .loop (.lt zero remaining) body

/-- Initialize a read of `length` words from `base` with no accumulated suffix. -/
@[expose] def initial (base length : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![base + length, length, 0, 1, 2, 0, 0, 1], mem⟩

/-- Interpret cells exactly equal to one as one, and other cells as zero. -/
@[expose] def bits (mem : ℕ → ℕ) (base length : ℕ) : BitString length :=
  fun i => decide (mem (base + i.val) = 1)

private def readState (x : Data 8) : Data 8 :=
  (x.set endPtr (x.regs endPtr - 1)).set digit (x.mem (x.regs endPtr - 1))

private def checkedState (x : Data 8) : Data 8 :=
  if x.regs digit < 2 then x else (x.set digit 0).set verdict 0

private def nextState (x : Data 8) : Data 8 :=
  ((x.set value (2 * x.regs value)).set value (2 * x.regs value + x.regs digit)).set
    remaining (x.regs remaining - 1)

private theorem read_exec {w : ℕ} (x : Data 8) (hOne : x.regs one = 1)
    (hEnd : 0 < x.regs endPtr) (hf : Fits w (x.regs endPtr - 1)) :
    ExecWithin w read x (readState x) 2 := by
  refine WP.execWithin ?_
  wram_exec [read, readState, hOne, hEnd, hf]
  rfl

private theorem sanitize_exec {w : ℕ} (x : Data 8) (hTwo : x.regs two = 2) :
    ExecWithin w sanitize x (checkedState x) 4 := by
  by_cases h : x.regs digit < 2
  · rw [checkedState, ite_eq_left h]
    exact (ExecWithin.branch_pos (show (Cond.lt digit two).Holds x by
      change x.regs digit < x.regs two
      rwa [hTwo])
      (ExecWithin.copy_self (d := digit))).mono (by decide)
  · rw [checkedState, ite_eq_right h]
    exact ExecWithin.branch_neg (show ¬ (Cond.lt digit two).Holds x by
      change ¬ x.regs digit < x.regs two
      rwa [hTwo])
      ((ExecWithin.const (fits_zero w)).seq (ExecWithin.const (fits_zero w)))

private theorem accumulate_exec {w : ℕ} (x : Data 8) (hOne : x.regs one = 1)
    (hTwo : x.regs two = 2) (hRem : 0 < x.regs remaining)
    (hf : Fits w (2 * x.regs value + x.regs digit)) (hn : Fits w (x.regs remaining - 1)) :
    ExecWithin w accumulate x (nextState x) 3 := by
  have hDouble := hf.of_le (Nat.le_add_right ..)
  refine WP.execWithin ?_
  wram_exec [accumulate, nextState, hOne, hTwo, hRem, hf, hn, hDouble, Nat.mul_comm]
  rfl

private theorem scan {w : ℕ} (base n : ℕ) (x : Data 8) (hEnd : x.regs endPtr = base + n)
    (hRem : x.regs remaining = n) (hZero : x.regs zero = 0) (hOne : x.regs one = 1)
    (hTwo : x.regs two = 2) (hBit : x.regs verdict ≤ 1)
    (hAddress : Fits w (base + n)) (hBudget : 2 ^ n * (x.regs value + 1) ≤ 2 ^ w) :
    ∃ y, ExecWithin w code x y (11 * n + 2) ∧ y.mem = x.mem ∧
      y.regs value = 2 ^ n * x.regs value + (BitString.equivFin n (bits x.mem base n)).val ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ x.regs verdict = 1 ∧ ∀ i < n, x.mem (base + i) < 2) := by
  induction n generalizing x with
  | zero =>
    have hb : (BitString.equivFin 0 (bits x.mem base 0)).val = 0 := by
      have h := (BitString.equivFin 0 (bits x.mem base 0)).isLt
      simp only [pow_zero] at h
      omega
    refine ⟨x, ExecWithin.loop_exit ?_, rfl, ?_, hBit, ?_⟩
    · simp [Cond.Holds, hZero, hRem]
    · simp only [pow_zero, one_mul, hb, Nat.add_zero]
    · simp
  | succ n ih =>
    have hcur : x.regs endPtr - 1 = base + n := by omega
    have hprev : Fits w (base + n) := hAddress.of_le (by omega)
    have hr := read_exec x hOne (by omega) (hcur.symm ▸ hprev)
    let r := readState x
    let k := checkedState r
    let next := nextState k
    let b := (decide (x.mem (base + n) = 1)).toNat
    have props : k.regs endPtr = base + n ∧ k.regs remaining = n + 1 ∧
        k.regs zero = 0 ∧ k.regs one = 1 ∧ k.regs two = 2 ∧
        k.regs value = x.regs value ∧ k.regs digit = b ∧ k.mem = x.mem ∧
        k.regs verdict ≤ 1 ∧
        (k.regs verdict = 1 ↔ x.regs verdict = 1 ∧ x.mem (base + n) < 2) := by
      by_cases h : x.mem (base + n) < 2
      · have hb : x.mem (base + n) = b := by
          by_cases ho : x.mem (base + n) = 1
          · simp only [b, ho, decide_true, Bool.toNat_true]
          · have hz : x.mem (base + n) = 0 := by omega
            simp only [b, hz, Nat.zero_ne_one, decide_false, Bool.toNat_false]
        have hRead : r.regs digit < 2 := by
          simpa only [r, readState, Data.set_regs, Function.update_self, hcur] using h
        have hK : k = r := ite_eq_left hRead
        wram_simp [hK, r, readState, hcur, hRem, hZero, hOne, hTwo, hBit, h, hb]
        simp only [show b < 2 from hb ▸ h, and_true]
      · have hb : b = 0 := by simp [b, show x.mem (base + n) ≠ 1 by omega]
        have hRead : ¬ r.regs digit < 2 := by
          simpa only [r, readState, Data.set_regs, Function.update_self, hcur] using h
        have hK : k = (r.set digit 0).set verdict 0 := ite_eq_right hRead
        wram_simp [hK, r, readState, hcur, hRem, hZero, hOne, hTwo, h, hb]
        simp only [and_false]
    obtain ⟨he, hn, hz, ho, ht, hv, hd, hm, hbit, hcheck⟩ := props
    have hB : b ≤ 1 := by simp only [b, Bool.toNat_le]
    have hPow : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
    have hNextBudget : 2 ^ n * (2 * x.regs value + b + 1) ≤ 2 ^ w := by
      have bound : 2 * x.regs value + b + 1 ≤ 2 * (x.regs value + 1) := by omega
      refine (Nat.mul_le_mul_left _ bound).trans ?_
      simpa only [pow_succ, Nat.mul_assoc] using hBudget
    have hNextValue : Fits w (2 * x.regs value + b) := by
      have bound := (Nat.le_mul_of_pos_left (2 * x.regs value + b + 1)
        hPow).trans hNextBudget
      exact Nat.lt_of_succ_le bound
    have ha := accumulate_exec k ho ht (by omega) (by simpa only [hv, hd] using hNextValue)
      (hprev.of_le (by omega : k.regs remaining - 1 ≤ base + n))
    have hStep : ExecWithin w body x next 9 := hr.seq ((sanitize_exec r (by
      wram_simp [r, readState, hTwo])).seq ha)
    have nextProps : next.regs endPtr = base + n ∧ next.regs remaining = n ∧ next.regs zero = 0 ∧
        next.regs one = 1 ∧ next.regs two = 2 ∧ next.regs value = 2 * x.regs value + b ∧
        next.mem = x.mem ∧ next.regs verdict = k.regs verdict := by
      wram_simp [next, nextState, he, hn, hz, ho, ht, hv, hd, hm]
    obtain ⟨he', hn', hz', ho', ht', hv', hm', hbit'⟩ := nextProps
    obtain ⟨y, hRun, hyMem, hyVal, hyBit, hyVerdict⟩ := ih next he' hn' hz' ho' ht'
      (hbit'.symm ▸ hbit) hprev (by simpa only [hv'] using hNextBudget)
    have hCond : (Cond.lt zero remaining).Holds x := by simp [Cond.Holds, hZero, hRem]
    refine ⟨y, (ExecWithin.loop_iter hCond hStep hRun).mono (by omega), hyMem.trans hm',
      ?_, hyBit, ?_⟩
    · rw [hyVal, hm', hv', BitString.val_equivFin_succ]
      have hi : Fin.init (bits x.mem base (n + 1)) = bits x.mem base n := rfl
      rw [hi]
      have hb' : ((bits x.mem base (n + 1)) (Fin.last n)).toNat = b := rfl
      rw [hb', pow_succ]
      ring
    · rw [hyVerdict, hbit', hcheck, hm']
      constructor
      · rintro ⟨⟨hOK, hLast⟩, hPrefix⟩
        refine ⟨hOK, fun i hi => ?_⟩
        by_cases h : i < n
        · exact hPrefix i h
        · simpa only [show i = n by omega] using hLast
      · rintro ⟨hOK, hAll⟩
        exact ⟨⟨hOK, hAll n (by omega)⟩, fun i hi => hAll i (by omega)⟩

/-- Read an arbitrary physical field whose length fits in a single word. Malformed bit
cells give a zero verdict, and all memory stays unchanged. -/
theorem exec {w : ℕ} (base length : ℕ) (mem : ℕ → ℕ) (hAddress : Fits w (base + length))
    (hWidth : length ≤ w) :
    ∃ y, ExecWithin w code (initial base length mem) y (11 * length + 2) ∧
      y.mem = mem ∧ y.regs value = (BitString.equivFin length (bits mem base length)).val ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ i < length, mem (base + i) < 2) := by
  obtain ⟨y, he, hm, hv, hb, hr⟩ := scan base length (initial base length mem)
    rfl rfl rfl rfl rfl le_rfl hAddress (by
      change 2 ^ length * (0 + 1) ≤ 2 ^ w
      simpa only [Nat.zero_add, Nat.mul_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hWidth)
  change y.regs value =
    2 ^ length * 0 + (BitString.equivFin length (bits mem base length)).val at hv
  change y.regs verdict = 1 ↔ (1 : ℕ) = 1 ∧ ∀ i < length, mem (base + i) < 2 at hr
  exact ⟨y, he, hm, by simpa only [Nat.mul_zero, Nat.zero_add] using hv, hb,
    by simpa only [true_and] using hr⟩

/-- A literal bit tape is read in the repository's little-endian order. -/
theorem exec_encoded {w length : ℕ} (base : ℕ) (mem : ℕ → ℕ) (field : BitString length)
    (hAddress : Fits w (base + length)) (hWidth : length ≤ w)
    (hRead : ∀ i : Fin length, mem (base + i.val) = (field i).toNat) :
    ∃ y, ExecWithin w code (initial base length mem) y (11 * length + 2) ∧
      y.mem = mem ∧ y.regs value = (BitString.equivFin length field).val ∧ y.regs verdict = 1 := by
  obtain ⟨y, hRun, hm, hv, _, hok⟩ := exec base length mem hAddress hWidth
  have hbits : bits mem base length = field := by
    funext i
    unfold bits
    rw [hRead]
    cases field i <;> rfl
  refine ⟨y, hRun, hm, hbits ▸ hv, hok.mpr ?_⟩
  intro i hi
  rw [hRead ⟨i, hi⟩]
  exact Nat.lt_succ_of_le (Bool.toNat_le _)

private abbrev writeBank : Fin 8 → Fin 9 := Fin.castAdd 1
private abbrev destinationReg : Fin 9 := 8

/-- Read a physical field and store its unsigned value into one designated scratch cell. -/
def writeCode : Code .exact 9 :=
  .seq (code.rename writeBank) (.op (.store destinationReg (writeBank value)))

/-- Place the reader registers beside the destination scratch address. -/
@[expose] def writeInitial (base length destination : ℕ) (mem : ℕ → ℕ) : Data 9 :=
  ⟨fun i => Fin.addCases (initial base length mem).regs (fun _ : Fin 1 => destination) i, mem⟩

/-- Store the result of the same physical read with one further instruction.
The only changed cell is the specified destination. -/
theorem write_of_exec {w base length destination T result : ℕ} {mem : ℕ → ℕ}
    (read : ∃ y, ExecWithin w code (initial base length mem) y T ∧
      y.mem = mem ∧ y.regs value = result) :
    ∃ y, ExecWithin w writeCode (writeInitial base length destination mem) y (T + 1) ∧
      y.mem = Function.update mem destination result := by
  let x := writeInitial base length destination mem
  have hi := Fin.castAdd_injective 8 1
  have hView : x.comap writeBank = initial base length mem := by
    apply Data.ext
    · funext j
      simp only [x, writeInitial, Data.comap_regs, Fin.addCases_left]
    · rfl
  obtain ⟨z, hz, hm, hv⟩ := read
  let a := z.extend writeBank x
  have hRead : ExecWithin w (code.rename writeBank) x a T :=
    ExecWithin.rename hi (hView.symm ▸ hz)
  have hDest : a.regs destinationReg = destination := by
    rw [Data.extend_regs_of_forall_ne z x _ (fun j he => by
      have he' : j.val = 8 := congrArg Fin.val he
      have := j.isLt
      omega)]
    change x.regs (Fin.natAdd 8 (0 : Fin 1)) = _
    simp only [x, writeInitial, Fin.addCases_right]
  have hVal : a.regs (writeBank value) = result :=
    (Data.extend_regs_of_eq hi z x _ _ rfl).trans hv
  let y := a.write destination result
  have hStore : ExecWithin w (Code.op (B := .exact)
      (.store destinationReg (writeBank value))) a y 1 := by
    apply ExecWithin.op (o := .store destinationReg (writeBank value))
    change some (a.write (a.regs destinationReg) (a.regs (writeBank value))) = some y
    rw [hDest, hVal]
  refine ⟨y, hRead.seq hStore, ?_⟩
  change Function.update z.mem destination result = _
  rw [hm]

end Cslib.WordRAM.PackedFieldScan

end
