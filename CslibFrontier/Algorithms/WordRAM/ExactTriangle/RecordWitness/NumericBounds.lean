/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordWitness.Width
import CslibFrontier.Foundations.Data.Nat.ClogPow
import CslibFrontier.Tactic.NatLog

/-!
# Numerical width and word bounds for candidate recovery

The width threshold and word envelope are logarithmic and polynomial in the original input
size. These numerical facts do not import the initialized record caller; its actual prefix
theorem remains in `RecordWitness.SourceBounds`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-- Every admitted physical width can be chosen logarithmic in original size. The positive
constant is explicit for each original magnitude exponent; geometry is not weakened. -/
theorem admissionWidth_le_log {n D g p A κ : ℕ} (hn : 1 ≤ n)
    (hD : D ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    admissionWidth n D g p A ≤ (257 * κ + 5909) * Nat.clog 2 (n + 2) := by
  let b := n + 2
  let E := 2 * κ + 512
  have hb : 2 ≤ b := by dsimp only [b]; omega
  have hb1 : 1 ≤ b := by omega
  have hP : PreparationInput.wordBound n D g p A ≤ b ^ E :=
    (PreparationInput.wordBound_le_pow hn hD hg hp hA).trans (by nat_log)
  have hfour : 2 * (n + n ^ 2 + 3) ≤ b ^ 4 := by
    dsimp only [b]
    nlinarith only [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  have hM : CallableProduct.windowSize n (n ^ 2) ≤ b ^ E :=
    (CallableProduct.windowSize_le n (n ^ 2)).trans (by nat_log)
  have hn2 : n ^ 2 ≤ b ^ E :=
    (Nat.pow_le_pow_left (by dsimp only [b]; omega) 2).trans
      (Nat.pow_le_pow_right hb1 (by dsimp only [E]; omega))
  have hAE : A ≤ b ^ E := by nat_log
  have hconst : 4096 ≤ b ^ E :=
    (by decide : 4096 ≤ 2 ^ 12).trans ((Nat.pow_le_pow_left hb 12).trans (by nat_log))
  have hsum : envelope n D g p A ≤ 576 * b ^ E := by
    have hnE : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    have hprod : n * D ≤ n ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_left n hD
    unfold envelope
    omega
  have henvelope : envelope n D g p A ≤ b ^ (2 * κ + 522) := by
    have h576 : 576 ≤ b ^ 10 := (by decide : 576 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left hb 10)
    refine (hsum.trans (Nat.mul_le_mul_right _ h576)).trans_eq ?_
    dsimp only [E]
    rw [← pow_add, show 10 + (2 * κ + 512) = 2 * κ + 522 by omega]
  have hlog' : Nat.clog 2 (envelope n D g p A) ≤ (257 * κ + 5906) * Nat.clog 2 b := by
    rw [Nat.clog_le_iff_le_pow (by decide), mul_comm, Nat.pow_mul]
    exact henvelope.trans ((Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) b) _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)))
  have hmax := max_le (RecordProduct.admissionWidth_le_log hn hD hg hp hA) hlog'
  have hpositive : 1 ≤ Nat.clog 2 b := Nat.clog_pos (by decide) (by omega : 1 < b)
  unfold admissionWidth
  dsimp only [b] at hmax hpositive
  nlinarith only [hmax, hpositive]

/-- Original-input prefix word/address envelope, independent of the caller's larger width. -/
@[expose] def wordBound (n D g p A : ℕ) : ℕ := 2 ^ admissionWidth n D g p A

/-- All prefix words and memory support have a fixed polynomial envelope for each κ. -/
theorem wordBound_le_pow {n D g p A κ : ℕ} (hn : 1 ≤ n)
    (hD : D ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    wordBound n D g p A ≤ (n + 2) ^ (514 * κ + 11818) :=
  (Nat.pow_le_pow_right (by decide) (admissionWidth_le_log hn hD hg hp hA)).trans
    (Nat.two_pow_mul_clog_le_pow (by omega) (by omega))

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness
