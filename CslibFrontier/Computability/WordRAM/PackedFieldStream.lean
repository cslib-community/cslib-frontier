/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.PackedFieldScan
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Native materialization of consecutive bit fields

A fixed loop reads successive little-endian fields from a physical bit tape and
writes their numerical values to a contiguous word buffer. Only that buffer is
changed. It handles empty tapes and fields of width zero.
-/

public section

namespace Cslib.WordRAM.PackedFieldStream

private abbrev source : Fin 14 := 0
private abbrev target : Fin 14 := 1
private abbrev remaining : Fin 14 := 2
private abbrev fieldWidth : Fin 14 := 3
private abbrev zero : Fin 14 := 4
private abbrev one : Fin 14 := 5
private abbrev reader (j : Fin 8) : Fin 14 := Fin.natAdd 6 j
private abbrev readerVal : Fin 14 := reader PackedFieldScan.value

private def prepare : Code .exact 14 :=
  .seq (.op (.exactBin .add (reader 0) source fieldWidth)) <|
  .seq (.op (.copy (reader 1) fieldWidth)) <|
  .seq (.op (.const (reader 2) 0)) <|
  .seq (.op (.const (reader 3) 1)) <|
  .seq (.op (.const (reader 4) 2)) <|
  .seq (.op (.const (reader 5) 0)) <|
  .seq (.op (.const (reader 6) 0)) (.op (.const (reader 7) 1))

private def writeNumber : Code .exact 14 := ram_exact[
  *target ← readerVal; source ← source + fieldWidth;
  target ← target + one; remaining ← remaining - one]

private def body : Code .exact 14 :=
  .seq prepare (.seq (PackedFieldScan.code.rename reader) writeNumber)

/-- One fixed loop packs all fields. -/
def code : Code .exact 14 := .loop (.lt zero remaining) body

/-- Initialize the literal bit input, numeric output, count and common field width. -/
@[expose] def initial (src dst count width : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![src, dst, count, width, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

private theorem reader_inj : reader.Injective := Fin.natAdd_injective 8 6

private theorem bank_disjoint (i : Fin 8) (j : Fin 14) (hj : j.val < 6) : reader i ≠ j := by
  intro h
  have hv : 6 + i.val = j.val := congrArg Fin.val h
  omega

private theorem prepare_exec {w : ℕ} (x : Data 14) (hTwo : Fits w 2)
    (hEnd : Fits w (x.regs source + x.regs fieldWidth)) :
    ExecWithin w prepare x
      ((PackedFieldScan.initial (x.regs source) (x.regs fieldWidth) x.mem).extend reader x) 8 := by
  have hOne := hTwo.of_le (by decide : 1 ≤ 2)
  have hZero := fits_zero w
  refine WP.execWithin ?_
  wram_exec [prepare, hTwo, hEnd, hOne, hZero]
  apply Data.ext
  · funext i
    refine Fin.addCases (m := 6) (n := 8) (motive := fun j => _ = _) ?_ ?_ i
    · intro j
      rw [Data.extend_regs_of_forall_ne _ _ _ (fun i => bank_disjoint i _ j.isLt)]
      fin_cases j <;> wram_simp
    · intro j
      rw [Data.extend_regs_of_eq reader_inj _ _ j _ rfl]
      fin_cases j <;> wram_simp [PackedFieldScan.initial] <;> rfl
  · rfl

private def afterWrite (x : Data 14) : Data 14 :=
  (((x.write (x.regs target) (x.regs readerVal)).set source
    (x.regs source + x.regs fieldWidth)).set target (x.regs target + 1)).set
      remaining (x.regs remaining - 1)

private theorem write_exec {w : ℕ} (x : Data 14) (hOne : x.regs one = 1)
    (hSrc : Fits w (x.regs source + x.regs fieldWidth)) (hDst : Fits w (x.regs target + 1))
    (hRem : 0 < x.regs remaining) (hNext : Fits w (x.regs remaining - 1)) :
    ExecWithin w writeNumber x (afterWrite x) 4 := by
  refine WP.execWithin ?_
  wram_exec [writeNumber, afterWrite, hOne, hSrc, hDst, hRem, hNext]
  rfl

private theorem one_exec {w s : ℕ} (x : Data 14) (field : BitString s) (hTwo : Fits w 2)
    (hWidth : s ≤ w) (hSize : x.regs fieldWidth = s) (hOne : x.regs one = 1)
    (hSrc : Fits w (x.regs source + s)) (hDst : Fits w (x.regs target + 1))
    (hRem : 0 < x.regs remaining) (hNext : Fits w (x.regs remaining - 1))
    (hRead : ∀ i : Fin s, x.mem (x.regs source + i.val) = (field i).toNat) :
    ∃ y, ExecWithin w body x y (11 * s + 14) ∧
      y.regs source = x.regs source + s ∧ y.regs target = x.regs target + 1 ∧
      y.regs remaining = x.regs remaining - 1 ∧ y.regs fieldWidth = s ∧
      y.regs zero = x.regs zero ∧ y.regs one = 1 ∧
      y.mem = Function.update x.mem (x.regs target) (BitString.equivFin s field).val := by
  let init := PackedFieldScan.initial (x.regs source) s x.mem
  let start := init.extend reader x
  have hPrep : ExecWithin w prepare x start 8 := by
    simpa only [hSize] using prepare_exec x hTwo (hSize.symm ▸ hSrc)
  have hReadView : start.comap reader = init := Data.comap_extend reader_inj init x
  have hReadCall : ∃ read,
      ExecWithin w PackedFieldScan.code (start.comap reader) read (11 * s + 2) ∧
        read.mem = x.mem ∧ read.regs PackedFieldScan.value = (BitString.equivFin s field).val := by
    rw [hReadView]
    obtain ⟨read, hRun, hMem, hVal, _⟩ :=
      PackedFieldScan.exec_encoded (x.regs source) x.mem field hSrc hWidth hRead
    exact ⟨read, hRun, hMem, hVal⟩
  simp only [body, show 11 * s + 14 = 8 + (11 * s + 2) + 4 by omega]
  refine ExecWithin.call reader_inj hPrep hReadCall ?_
  rintro readback ⟨hrMem, hv⟩ hFrame
  have keep (j : Fin 14) (hj : j.val < 6) : readback.regs j = x.regs j :=
    (hFrame j (fun i => bank_disjoint i j hj)).trans
      (Data.extend_regs_of_forall_ne init x j (fun i => bank_disjoint i j hj))
  have hs := keep source (by decide)
  have hd := keep target (by decide)
  have hn := keep remaining (by decide)
  have hw : readback.regs fieldWidth = s := (keep fieldWidth (by decide)).trans hSize
  have hz := keep zero (by decide)
  have ho : readback.regs one = 1 := (keep one (by decide)).trans hOne
  change readback.regs readerVal = (BitString.equivFin s field).val at hv
  change readback.mem = x.mem at hrMem
  have hWrite := write_exec readback ho (by rwa [hs, hw]) (by rwa [hd])
    (by rwa [hn]) (by rwa [hn])
  refine ⟨afterWrite readback, hWrite, ?_⟩
  wram_simp [afterWrite, hs, hd, hn, hw, hz, ho, hv, hrMem]

private theorem run {w s count : ℕ} (x : Data 14) (fields : Fin count → BitString s)
    (hTwo : Fits w 2) (hWidth : s ≤ w) (hSize : x.regs fieldWidth = s)
    (hZero : x.regs zero = 0) (hOne : x.regs one = 1) (hCount : x.regs remaining = count)
    (hSep : x.regs source + count * s ≤ x.regs target)
    (hSpace : Fits w (x.regs target + count))
    (hRead : ∀ (i : Fin count) (j : Fin s),
      x.mem (x.regs source + i.val * s + j.val) = (fields i j).toNat) :
    ∃ y, ExecWithin w code x y (count * (11 * s + 16) + 2) ∧
      (∀ i : Fin count, y.mem (x.regs target + i.val) = (BitString.equivFin s (fields i)).val) ∧
      ∀ a, a < x.regs target ∨ x.regs target + count ≤ a → y.mem a = x.mem a := by
  induction count generalizing x with
  | zero =>
    refine ⟨x, ?_, fun i => i.elim0, fun _ _ => rfl⟩
    rw [Nat.zero_mul, Nat.zero_add]
    exact ExecWithin.loop_exit (by simp [Cond.Holds, hCount, hZero])
  | succ count ih =>
    have hSpan : (count + 1) * s = count * s + s := Nat.succ_mul count s
    have hSrc : Fits w (x.regs source + s) := hSpace.of_le (by omega)
    have hDst : Fits w (x.regs target + 1) := hSpace.of_le (by omega)
    have hRem : 0 < x.regs remaining := by omega
    have hSub : Fits w (x.regs remaining - 1) := hSpace.of_le (by omega)
    obtain ⟨step, hStep, hs, hd, hn, hw, hz, ho, hm⟩ := one_exec x (fields 0) hTwo hWidth hSize
      hOne hSrc hDst hRem hSub (fun j => by
        have hr := hRead 0 j
        simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using hr)
    have hReadTail (i : Fin count) (j : Fin s) :
        step.mem (step.regs source + i.val * s + j.val) = (fields i.succ j).toNat := by
      have ha : x.regs source + s + i.val * s + j.val =
          x.regs source + i.succ.val * s + j.val := by simp only [Fin.val_succ, Nat.succ_mul]; omega
      have hi : i.succ.val * s + j.val < (count + 1) * s := by
        have hb : (i.succ.val + 1) * s ≤ (count + 1) * s :=
          Nat.mul_le_mul_right s i.succ.isLt
        have hj := j.isLt
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      rw [hs, hm, ha, Function.update_of_ne (by omega)]
      exact hRead i.succ j
    obtain ⟨y, hRun, hy, hframe⟩ := ih step (fun i => fields i.succ) hw (hz.trans hZero) ho
      (by omega) (by rw [hs, hd]; omega) (hSpace.of_le (by omega)) hReadTail
    have hGo : (Cond.lt zero remaining).Holds x := by simp [Cond.Holds, hZero, hCount]
    refine ⟨y, (ExecWithin.loop_iter hGo hStep hRun).mono ?_, ?_, ?_⟩
    · have clock : (count + 1) * (11 * s + 16) =
          count * (11 * s + 16) + (11 * s + 16) := Nat.succ_mul ..
      rw [clock]
      omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h := hframe (x.regs target) (Or.inl (by omega))
        simpa only [Fin.val_zero, Nat.add_zero, hm, Function.update_self] using h
      · have h := hy j
        rw [hd, Nat.add_assoc, Nat.add_comm 1 j.val] at h
        exact h
    · intro a ha
      rw [hframe a (by omega), hm, Function.update_of_ne (by omega)]

/-- Pack the literal rectangular bit tape and preserve every cell outside its output buffer. -/
theorem exec {w s count : ℕ} (src dst : ℕ) (fields : Fin count → BitString s) (mem : ℕ → ℕ)
    (hTwo : Fits w 2) (hWidth : s ≤ w) (hSep : src + count * s ≤ dst)
    (hSpace : Fits w (dst + count))
    (hRead : ∀ (i : Fin count) (j : Fin s), mem (src + i.val * s + j.val) = (fields i j).toNat) :
    ∃ y, ExecWithin w code (initial src dst count s mem) y (count * (11 * s + 16) + 2) ∧
      (∀ i : Fin count, y.mem (dst + i.val) = (BitString.equivFin s (fields i)).val) ∧
      ∀ a, a < dst ∨ dst + count ≤ a → y.mem a = mem a :=
  run (initial src dst count s mem) fields hTwo hWidth rfl rfl rfl rfl hSep hSpace hRead

end Cslib.WordRAM.PackedFieldStream

end
