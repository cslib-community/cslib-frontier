/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Controller

import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Copy
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Complete charged execution of the shared encoder

## Main results

* `Encoding.exec_coordinates`: all shared coordinate transforms, with charged loop control.
* `Encoding.exec`: complete initialization, transforms and fixed-output copy with an explicit
  `240 * (L+1) * 10^L` native instruction bound.

The code is directly over the standard unsigned WordRAM. Its signed add/subtract blocks use
two extra target bits and respectively at most fifteen/seventeen actual instructions. There
is no whole-program signed compiler in this construction and no uncharged simulation premise.

## References

The encodings are from [AlmanWilliams2026, Section 2.4.1]; see `Encoding` for provenance.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open CoordinateTransform

/-- Explicit total instruction bound, including header preparation, all index arithmetic,
stage and cell loop control, and the final copy. A final halt costs one additional instruction. -/
def timeBound (L : ℕ) : ℕ := 240 * (L + 1) * 10 ^ L

/-- Every coordinate stage is executed natively. Charging every stage at the maximum buffer
size gives `L * (207 * 10^L + 14) + 2` instructions, including both outer loop controls. -/
theorem exec_coordinates {w L : ℕ} (hw : 0 < w) (side : Bool) (arr : ℕ → ℤ)
    (initial : ℕ → ℕ) (x : Data 32) (hx : Progress side L 0 arr initial x)
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ i < 7 ^ L, |arr i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt stage depth) (stageBody side)) x y
        (L * (207 * 10 ^ L + 14) + 2) ∧ Progress side L L arr initial y := by
  wram_loop_count (fun j y => Progress side L j arr initial y)
    limit L cost (207 * 10 ^ L + 12) [hx.stage, hx.fixed.1]
  · cases side <;> decide
  · intro j hlt v m _ hy
    wram_call (progress_step hw hlt side arr initial _ hy A hA ha hmag haddr) with z hz
    exact ⟨le_rfl, hz.stage, hz⟩
  · intro v m _ hy
    exact ⟨le_rfl, hy⟩

/-- The encoder runs from a concrete flat memory layout and preserves every cell outside
its output/scratch region. Only the original input magnitude and explicit address bounds are
assumed; every intermediate signed arithmetic fit is derived in the coordinate-stage proof. -/
theorem exec {w L : ℕ} (hw : 0 < w) (side : Bool) (arr : ℕ → ℤ) (x : Data 32)
    (hheader : x.mem 1 = L) (hinput : ∀ i < 7 ^ L, x.mem (2 + i) = encode (arr i))
    (A : ℤ) (hA : 0 ≤ A) (ha : ∀ i < 7 ^ L, |arr i| ≤ A)
    (hmag : (7 ^ L : ℕ) * A < (2 : ℤ) ^ (w - 1))
    (haddr : Fits (w + 2) (addressBound L)) :
    ∃ y, ExecWithin (w + 2) (program side) x y (timeBound L) ∧
      (∀ p < 10 ^ L, y.mem (outputBase L + p) =
        encode (value (table (coefficients side)) L 0 arr p 0)) ∧
      (∀ a, ¬(outputBase L ≤ a ∧ a < scratchBase L + 10 ^ L) → y.mem a = x.mem a) ∧
      y.regs output = outputBase L ∧ y.regs capacity = 10 ^ L := by
  obtain ⟨z, hz, hsetup⟩ := exec_setup L x hheader haddr
  have hzero := progress_zero side L arr x z hsetup hinput
  obtain ⟨u, hu, hp⟩ := exec_coordinates hw side arr x.mem z hzero A hA ha hmag haddr
  have hsource := hp.src
  have hout := hp.fixed.2.2.1
  have hcap := hp.fixed.2.1
  have hcap1 : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  have hsfit : Fits (w + 2) (u.regs src + u.regs capacity) := by
    have hb := (buffer_address_le L L).1
    rw [hsource, hcap]; exact haddr.of_le (by unfold addressBound; omega)
  have hdfit : Fits (w + 2) (u.regs output + u.regs capacity) := by
    have h7 := Nat.pow_le_pow_left (by decide : 7 ≤ 10) L
    rw [hout, hcap]; exact haddr.of_le (by unfold addressBound outputBase; omega)
  have hdisj : u.regs src + u.regs capacity ≤ u.regs output ∨
      u.regs output + u.regs capacity ≤ u.regs src ∨ u.regs src = u.regs output := by
    rw [hsource, hout, hcap]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · left; decide
    rcases source_cases (L := L) (j := L) (by omega) with h | h
    exacts [Or.inr (Or.inr h), Or.inr (Or.inl (by rw [h]; rfl))]
  obtain ⟨y, hy, hymem, hyr⟩ := exec_copyOut u (haddr.of_le (by unfold addressBound; omega))
    hsfit hdfit hdisj
  have hLcap : L ≤ L * 10 ^ L := Nat.le_mul_of_pos_right L hcap1
  refine ⟨y, (hz.seq (hu.seq hy)).mono
      (by rw [hcap]; unfold timeBound; nlinarith only [hcap1, hLcap]),
    fun p hpp => ?_, fun a haout => ?_, by regs_frame, by regs_frame⟩
  · rw [hymem, hsource, hout, hcap, ArrayCopy.copyPrefix_read hpp]
    simpa only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero] using
      hp.values p hpp 0 (by simp)
  · rw [hymem, hsource, hout, hcap,
      ArrayCopy.copyPrefix_outside (by unfold scratchBase at haout; omega)]
    exact hp.frame a haout

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding
