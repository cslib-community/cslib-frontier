/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
public import CslibFrontier.Computability.WordRAM.RepeatedWordCheck
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native cursor-zero carry-copy verification

At cursor zero the final ordinary row is on the stay buffer and all copies
of that row are on the flip buffer. A fixed native comparison loop reads
each physical carry bit and the corresponding bit of the final ordinary row.

## Main definitions

* `launchInput` initializes the two read-only scans on the same port image.
* `launchCode` runs them in sequence and combines their verdicts in `launchVerdict`.

## Main results

* `launch_exec` checks padding and the copies of the terminal row at cursor zero.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCopies

open Layers
open SlotDirection hiding code
open RepeatedWordCheck

/-- Every carry copy is on the flip side at cursor zero. -/
private theorem carry_side {h low side width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (c : Fin h) (hc : c.val = 0) (j : Fin h) (b : Fin (side + width)) :
    ((Neighbors.mask (Stationary.schedule side (Batcher.schedule key h low))
      (.inr (j, b))).val).testBit c.val = true := by
  simp only [Neighbors.mask, rowMask, hc, Nat.testBit_two_pow_sub_one, Nat.zero_lt_succ,
    decide_true]

private theorem terminal_ordinal {h low width : ℕ} (b : Fin width) :
    ordinal (h := h) (low := low) (.inl (Fin.last ((h + low) * (h + low)),
      Neighbors.last low, b)) = (cells h low - 1) * width + b.val := by
  have hIndex : (h + low) * (h + low) * 2 ^ low + (2 ^ low - 1) = cells h low - 1 := by
    simp only [cells, Nat.add_mul, Nat.one_mul]
    have := Nat.two_pow_pos low
    omega
  simp only [ordinal, Fin.val_last, Neighbors.last, hIndex]

/-- The circuit-network carry-copy clause follows from one execution on the same
four port buffers as the physical relay checker. No extracted row array is needed. -/
private theorem physical_exec {w h low side width base : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (c : Fin h) (hc : c.val = 0) (mem : ℕ → ℕ)
    (out : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool) :
    let W := side + width
    let L := RelayScan.physical c low W base
    let carry := L.outBase true + cells h low * W
    let last := L.outBase false + (cells h low - 1) * W
    let launch := Butterfly.selected (Neighbors.mask (Stationary.schedule side
      (Batcher.schedule key h low))) c out
    Fits w (base + 2 * L.slots + 1) →
      (∀ b s, mem (L.outBase b + ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin w code (initial (h * W) W carry last mem) y (11 * (h * W) + 2) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ (j : Fin h) (b : Fin W),
          launch (.inr (j, b)) = launch (.inl (Fin.last ((h + low) * (h + low)),
            Neighbors.last low, b))) := by
  intro W L carry last launch room read
  have hCells : 0 < cells h low := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have hCarry : Fits w (carry + h * W) := room.of_le (by
    dsimp [carry, L, RelayScan.physical]
    rw [Nat.add_assoc, ← Nat.add_mul]
    omega)
  have hLast : Fits w (last + W) := room.of_le (by
    have he : (cells h low - 1) * W + W = cells h low * W := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hCells]
    dsimp [last, L, RelayScan.physical]
    rw [Nat.add_assoc, he, Nat.add_mul]
    omega)
  have carryWord (j : Fin h) (b : Fin W) :
      mem (carry + (j.val * W + b.val)) = (launch (.inr (j, b))).toNat := by
    simp only [launch, Butterfly.selected, carry_side key c hc]
    rw [← read true (.inr (j, b))]
    simp only [ordinal, carry, W, Nat.add_mul, Nat.add_assoc]
  have lastWord (b : Fin W) :
      mem (last + b.val) = (launch (.inl (Fin.last ((h + low) * (h + low)),
        Neighbors.last low, b))).toNat := by
    simp only [launch, Butterfly.selected, terminal_side key c]
    rw [← read false (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b)),
      terminal_ordinal]
    exact congrArg mem (Nat.add_assoc _ _ _)
  have positive : 0 < h * W → 0 < W := Nat.pos_of_mul_pos_left
  obtain ⟨y, he, hm, hb, hv⟩ :=
    RepeatedWordCheck.exec (carry := carry) (last := last) (length := h * W) (width := W) mem
      positive (hCarry.of_le (Nat.le_add_left ..))
      (fun i hi => hCarry.of_le (Nat.add_le_add_left hi.le _))
      (fun i hi => hLast.of_le
        (Nat.add_le_add_left (Nat.mod_lt i (positive (Nat.zero_lt_of_lt hi))).le _))
  refine ⟨y, he, hm, hb, hv.trans ?_⟩
  have step (j : Fin h) (b : Fin W) :
      mem (carry + (j.val * W + b.val)) = mem (last + (j.val * W + b.val) % W) ↔
        launch (.inr (j, b)) = launch
          (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b)) := by
    rw [Nat.mul_comm j.val W, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt,
      Nat.mul_comm W j.val, carryWord, lastWord]
    cases launch (.inr (j, b)) <;>
      cases launch (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b)) <;> decide
  refine ⟨fun hall j b => (step j b).mp (hall _ ((Nat.add_lt_add_left b.isLt _).trans_le
      ((Nat.succ_mul j.val W).symm ▸ Nat.mul_le_mul_right W j.isLt))), fun hall i hi => ?_⟩
  obtain ⟨⟨j, b⟩, heq⟩ := finProdFinEquiv.surjective (⟨i, hi⟩ : Fin (h * W))
  have idx : j.val * W + b.val = i := by
    simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using congrArg Fin.val heq
  exact idx ▸ (step j b).mpr (hall j b)

private abbrev paddingBank : Fin 25 → Fin 34 := Fin.castAdd 9
private abbrev copyBank : Fin 9 → Fin 34 := Fin.natAdd 25

private def joinCode : Code .exact 34 :=
  .branch (.eq (paddingBank 19) (copyBank one)) (.op (.copy (copyBank verdict) (copyBank verdict)))
    (.op (.const (copyBank verdict) 0))

/-- One fixed program checks the padding and the carry copies of the physical bucket. -/
def launchCode : Code .exact 34 :=
  .seq (RelayScan.code.rename paddingBank) (.seq (code.rename copyBank) joinCode)

/-- Output register of the composed read-only scan. -/
def launchVerdict : Fin 34 := copyBank verdict

/-- The two scans start from disjoint register banks and share their physical port buffers. -/
@[expose] def launchInput (L : RelayScan.Layout) (length carry last : ℕ) (mem : ℕ → ℕ) : Data 34 :=
  (RelayScan.initial L mem).banks (initial length L.width carry last mem).regs

/-- Fixed cursor-zero prefix of the weighted verifier. It checks the real port padding
and the actual last-row copy conjunct of the neighboring schedule. -/
theorem launch_exec {w h low side width base : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (v : Position h) (hv : v.1.val = 0) (mem : ℕ → ℕ)
    (out inc : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool) :
    let W := side + width
    let L := RelayScan.physical v.1 low W base
    let carry := L.outBase true + cells h low * W
    let last := L.outBase false + (cells h low - 1) * W
    let p := Stationary.schedule side (Batcher.schedule key h low)
    let launch := Butterfly.selected (Neighbors.mask p) v.1 out
    Fits w (base + 4 * L.slots + 2 * (h + low)) →
      (∀ b s, mem (L.outBase b + ordinal s) = (out b s).toNat) →
      (∀ b s, mem (L.incBase b + ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin w launchCode (launchInput L (h * W) carry last mem) y
          (55 * L.slots + 11 * (h * W) + 7) ∧
        y.mem = mem ∧ y.regs launchVerdict ≤ 1 ∧
        (y.regs launchVerdict = 1 ↔ Butterfly.checks (Neighbors.mask p) (fun _ _ => true) v
          out inc ∧ ∀ (j : Fin h) (b : Fin W),
            launch (.inr (j, b)) = launch (.inl (Fin.last ((h + low) * (h + low)),
              Neighbors.last low, b))) := by
  intro W L carry last p launch room ho hi
  have hvPos : 0 < h + low := by have := v.1.isLt; omega
  have hroom : Fits w (base + 2 * L.slots + 1) := by fits
  obtain ⟨a, ha, hma, hva⟩ := RelayScan.physical_exec (w := w) (base := base) key v mem
    out inc room ho hi
  obtain ⟨b, hb, hmb, hBit, hvb⟩ := physical_exec (w := w) (base := base) key v.1 hv mem
    out hroom ho
  let regs := (initial (h * W) W carry last mem).regs
  have ra := ha.banks_left regs
  have hb' : ExecWithin w code ⟨regs, a.mem⟩ b (11 * (h * W) + 2) := by
    rw [hma]
    exact hb
  have rb := hb'.banks_right a regs
  let z := b.extend copyBank (a.banks regs)
  have hzPad : z.regs (paddingBank 19) = a.regs 19 := by
    unfold z copyBank paddingBank
    rw [Data.extend_regs_of_forall_ne b _ _
      (fun j => (Fin.castAdd_ne_natAdd 19 j).symm)]
    simp only [Data.banks, Fin.addCases_left]
  have hzCopy (i : Fin 9) : z.regs (copyBank i) = b.regs i :=
    Data.extend_regs_of_eq (Fin.natAdd_injective 9 25) b _ i _ rfl
  have hzOne : z.regs (copyBank one) = 1 := (hzCopy one).trans (hb.regs_eq preserves_one)
  obtain ⟨y, hc, hm, hBit', he⟩ :
      ∃ y, ExecWithin w joinCode z y 3 ∧ y.mem = mem ∧ y.regs launchVerdict ≤ 1 ∧
        (y.regs launchVerdict = 1 ↔ a.regs 19 = 1 ∧ b.regs verdict = 1) := by
    have hz := hzCopy verdict
    wram_exec [joinCode, hzPad, hzOne, fits_zero w] <;>
      wram_simp [launchVerdict, hz, hBit, hc, false_and] <;> exact hmb
  exact ⟨y, (ra.seq (rb.seq hc)).mono (by dsimp only [L, W]; omega), hm, hBit',
    he.trans (and_congr hva hvb)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCopies
