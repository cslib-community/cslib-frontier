/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Cell

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Charged shared-coordinate array loop

## Main results

* `Encoding.exec_cells`: all cells in one shared coordinate transform, preserving the input
  and every memory cell outside the destination block.

## References

The forms are from [AlmanWilliams2026, Section 2.4.1]; see `Encoding` for provenance.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- The linear-form value at flat output position `i` of a stage with suffix stride `n`. -/
def stageResult (side : Bool) (n : ℕ) (v : ℕ → Fin 7 → ℤ) (i : ℕ) : ℤ :=
  ∑ a, coefficients side ⟨i / n % 10, Nat.mod_lt _ (by decide)⟩ a * v i a

/-- The complete cell loop has at most `207 * (10 * P * n) + 2` instructions. The seven
source entries for each output are shared values from the previous array, not separately
enumerated original input terms. Disjointness is permitted in either address order. -/
theorem exec_cells {w : ℕ} (hw : 0 < w) (side : Bool) (x : Data 32)
    (P n s d : ℕ) (hP : 0 < P) (hnpos : 0 < n)
    (hsrc : x.regs src = s) (hdst : x.regs dst = d) (hcell : x.regs cell = 0)
    (hn : x.regs stride = n) (hseven : x.regs seven = 7)
    (hten : x.regs ten = 10) (hone : x.regs one = 1)
    (hsize : x.regs stageSize = 10 * P * n)
    (v : ℕ → Fin 7 → ℤ) (B : ℤ) (hB : 0 ≤ B) (hv : ∀ i < 10 * P * n, ∀ a, |v i a| ≤ B)
    (hmem : ∀ i < 10 * P * n, ∀ a,
      x.mem (s + (i / (10 * n) * 7 + a.val) * n + i % n) = encode (v i a))
    (hval : 7 * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (s + d + 64 + 64 * P * n))
    (hdisj : s + 7 * P * n ≤ d ∨ d + 10 * P * n ≤ s) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt cell stageSize) (cellBody side)) x y
        (207 * (10 * P * n) + 2) ∧
      (∀ i < 10 * P * n, y.mem (d + i) = encode (stageResult side n v i)) ∧
      (∀ a, ¬(d ≤ a ∧ a < d + 10 * P * n) → y.mem a = x.mem a) ∧
      (∀ a, 9 ≤ a.val → ¬CellLocal a → y.regs a = x.regs a) := by
  obtain ⟨y, hy, ⟨hm, hf, hr⟩, -⟩ := ExecWithin.loop_count (w := w + 2) (N := 10 * P * n) (T := 205)
    (index := cell) (limit := stageSize) (body := cellBody side)
    (fun j y => (∀ i < j, y.mem (d + i) = encode (stageResult side n v i)) ∧
      (∀ a, ¬(d ≤ a ∧ a < d + j) → y.mem a = x.mem a) ∧
      (∀ a, 9 ≤ a.val → ¬CellLocal a → y.regs a = x.regs a))
    (fun y ⟨_, _, hr⟩ => (hr stageSize (by decide) (by decide)).trans hsize)
    (fun y ⟨hm, hf, hr⟩ hi => by
      have hreg {a : Fin 32} {u : ℕ} (h : x.regs a = u)
          (ha : 9 ≤ a.val := by decide) (hl : ¬CellLocal a := by decide) := (hr a ha hl).trans h
      have hyinput (a : Fin 7) :
          y.mem (s + (y.regs cell / (10 * n) * 7 + a.val) * n + y.regs cell % n) =
            encode (v (y.regs cell) a) := by
        have hp : y.regs cell / (10 * n) < P :=
          (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) hnpos)).mpr (by
            rw [Nat.mul_left_comm, ← Nat.mul_assoc]
            exact hi)
        have hprod : (y.regs cell / (10 * n) * 7 + a.val + 1) * n ≤ 7 * P * n :=
          Nat.mul_le_mul_right n (by omega)
        have hoff : (y.regs cell / (10 * n) * 7 + a.val) * n + y.regs cell % n < 7 * P * n := by
          have := Nat.mod_lt (y.regs cell) hnpos
          rw [Nat.add_mul, Nat.one_mul] at hprod
          omega
        rw [hf _ (by rcases hdisj with h | h <;> omega)]
        exact hmem _ hi a
      obtain ⟨z, hz, hzmem, hzcell, hzreg⟩ := exec_cell hw side y P n s d (y.regs cell) hP hnpos hi
        (hreg hsrc) (hreg hdst) rfl (hreg hn) (hreg hseven) (hreg hten) (hreg hone)
        (v (y.regs cell)) B hB (hv _ hi) hyinput hval haddr
      have hstep := prefix_write_step (e := fun i => encode (stageResult side n v i)) hm hf hzmem
      exact ⟨z, hz, ⟨hstep.1, hstep.2, fun a ha hl => (hzreg a ha hl).trans (hr a ha hl)⟩, hzcell⟩)
    (hcell.symm ▸ Nat.zero_le _)
    (hcell.symm ▸ ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ _ => rfl⟩)
  rw [hcell, Nat.sub_zero, Nat.mul_comm] at hy
  exact ⟨y, hy, hm, hf, hr⟩

/-- Registers changed by the stage controller or its cell loop. -/
def StageLocal (i : Fin 32) : Prop :=
  CellLocal i ∨ i = stride ∨ i = stageSize ∨ i = src ∨ i = dst ∨ i = prefixes ∨ i = stage

instance (i : Fin 32) : Decidable (StageLocal i) :=
  inferInstanceAs (Decidable (CellLocal i ∨ i = stride ∨ i = stageSize ∨ i = src ∨
    i = dst ∨ i = prefixes ∨ i = stage))

/-- A complete coordinate stage, including stride division, stage-size arithmetic, both
cell-loop control instructions per entry, buffer alternation and the next-stage counters. -/
theorem exec_stageBody {w : ℕ} (hw : 0 < w) (side : Bool) (x : Data 32)
    (P n s d j o q : ℕ) (hP : 0 < P) (hnpos : 0 < n)
    (hsrc : x.regs src = s) (hdst : x.regs dst = d) (hj : x.regs stage = j)
    (hn : x.regs stride = 7 * n) (hp : x.regs prefixes = P)
    (hseven : x.regs seven = 7) (hten : x.regs ten = 10) (hone : x.regs one = 1)
    (hout : x.regs output = o) (hscratch : x.regs scratch = q)
    (v : ℕ → Fin 7 → ℤ) (B : ℤ) (hB : 0 ≤ B) (hv : ∀ i < 10 * P * n, ∀ a, |v i a| ≤ B)
    (hmem : ∀ i < 10 * P * n, ∀ a,
      x.mem (s + (i / (10 * n) * 7 + a.val) * n + i % n) = encode (v i a))
    (hval : 7 * B < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (s + d + 64 + 64 * P * n)) (hjfit : Fits (w + 2) (j + 1))
    (hdisj : s + 7 * P * n ≤ d ∨ d + 10 * P * n ≤ s) :
    ∃ y, ExecWithin (w + 2) (stageBody side) x y (207 * (10 * P * n) + 12) ∧
      (∀ i < 10 * P * n, y.mem (d + i) = encode (stageResult side n v i)) ∧
      (∀ a, ¬(d ≤ a ∧ a < d + 10 * P * n) → y.mem a = x.mem a) ∧
      y.regs src = d ∧ y.regs dst = (if d = o then q else o) ∧
      y.regs stride = n ∧ y.regs prefixes = 10 * P ∧ y.regs stage = j + 1 ∧
      (∀ a, 9 ≤ a.val → ¬StageLocal a → y.regs a = x.regs a) := by
  have h64 : 64 * P * n = 64 * (P * n) := Nat.mul_assoc 64 P n
  have h10P : Fits (w + 2) (P * 10) := haddr.of_le (by
    have := Nat.le_mul_of_pos_right P hnpos
    omega)
  have hN : Fits (w + 2) (P * 10 * n) := haddr.of_le (by
    have h10 : P * 10 * n = 10 * (P * n) := by ring
    omega)
  have hnfit : Fits (w + 2) n := haddr.of_le (by
    have := Nat.le_mul_of_pos_left n hP
    omega)
  unfold stageBody stageHead stageTail
  wram_exec [hn, hseven, hp, hten, Nat.mul_div_right n (by decide : 0 < 7), hnfit, h10P, hN]
  wram_call (exec_cells hw side _ P n s d hP hnpos (by wram_simp [hsrc]) (by wram_simp [hdst])
    (by wram_simp) (by wram_simp) (by wram_simp [hseven]) (by wram_simp [hten])
    (by wram_simp [hone]) (by
      wram_simp
      ring) v B hB hv hmem hval haddr hdisj)
    with u ⟨hum, huf, hur⟩
  have un : u.regs stride = n := by
    rw [hur stride (by decide) (by decide)]
    wram_simp
  wram_exec * [h10P, hjfit]
  all_goals
    refine ⟨hum, huf, by wram_simp, by wram_simp; simp [hc], by wram_simp; exact un,
      by wram_simp; ring, by wram_simp, fun a ha hl => ?_⟩
    simp only [StageLocal, not_or] at hl
    rcases hl with ⟨hcl, h9, h10, h11, h12, h13, h14⟩
    have hcell : a ≠ cell := fun h => hcl (Or.inl h)
    wram_simp
    rw [hur a ha hcl]
    wram_simp

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding
