/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePackingSchedule
public import CslibFrontier.Computability.WordRAM.SplitFieldAdvance
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVolumeSchedule

/-!
# Generating all packing rows from one position count

At each visit the generator divides the current volume by the size of a block
to recover both word counts. It advances three addresses, scales the width
and divides the volume for the next visit. No list of counts is supplied.

## Main results

* `generate_rows` bounds the instruction count, identifies the resulting table
  with the packing schedule and preserves memory outside the table.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

open WordRAM PackedFieldStream

/-- Iterate the fixed 23-register row step until the remaining count reaches zero. -/
def generate : Code .exact 23 := .loop (.lt 14 22) Rows.step

/-- Starting from the volume, write each 28-word configuration in visit order.
The clock is uniform in the starting addresses and the initial memory. -/
theorem generate_rows {K D : Type} [Fintype D] (T : BlockTables K D) (f : ℕ)
    {w r depth n W S A R dst ceiling : ℕ} (mem : ℕ → ℕ)
    (width : stageBits f W + depth * Nat.clog 2 (f + 1) ≤ ceiling) (lim : Fits w ceiling)
    (seed : Fits w ((W + 2) * (f + 1) ^ depth))
    (vol : Fits w (n * 2 ^ T.inputLanes r depth))
    (src : Fits w (S + guessBitCharge T f r depth n W))
    (gs : Fits w (A + guessSize T r depth n)) (rs : Fits w (R + indexSize T r depth n))
    (endRow : Fits w (dst + 28 * depth)) :
    let x := Rows.initial (W + 1) (Nat.clog 2 (f + 1)) (n * 2 ^ T.inputLanes r depth)
      (2 ^ laneBits T.port 0 T.degrees) (guessRows T.port 0 T.degrees 1 * 8)
      (T.nextBases 1 * Fintype.card D) S A R dst f (divisor T.degrees) depth mem
    ∃ y, ExecWithin w generate x y ((5 * ceiling + 80) * depth + 2) ∧
      (Block.mk dst _).Realizes y.mem (matrixWords (Equiv.refl _) (Equiv.refl _)
        (rows T f r depth n W S A R)) ∧
      ∀ i, i < dst ∨ dst + 28 * depth ≤ i → y.mem i = mem i := by
  induction depth generalizing n W S A R dst mem with
  | zero =>
    intro x
    exact ⟨x, ExecWithin.loop_exit (by change ¬0 < 0; omega), fun i => i.elim0, fun _ _ => rfl⟩
  | succ k ih =>
    intro x
    let s := T.inputLanes r k
    let V := n * 2 ^ laneBits T.port s T.degrees
    let block := 2 ^ laneBits T.port 0 T.degrees
    let m := guessRows T.port s T.degrees n * 8
    let z := T.nextBases n * 2 ^ s * Fintype.card D
    let H := (m + z) * stageBits f W
    let next := f * (W + 1)
    obtain ⟨hm, hraw, smaller⟩ := volumeStep T n s
    have budget : stageBits f next + k * Nat.clog 2 (f + 1) ≤ ceiling := by
      have h := stageBits_next f W
      rw [Nat.succ_mul] at width
      unfold next
      omega
    have laterSeed := seed.of_le (seed_next_le f W k)
    have step (u j : ℕ) : u ≤ u * (f + 1) ^ j :=
      Nat.le_mul_of_pos_right _ (by positivity)
    change Fits w (S + (H + guessBitCharge T f r k (T.nextBases n) next)) at src
    change Fits w (A + (m + guessSize T r k (T.nextBases n))) at gs
    change Fits w (R + (z + indexSize T r k (T.nextBases n))) at rs
    rw [← Nat.add_assoc] at src gs rs
    rw [show dst + 28 * (k + 1) = dst + 28 + 28 * k by omega] at endRow
    obtain ⟨out, first, tape, keep⟩ := Rows.step_exec (W + 1) (Nat.clog 2 (f + 1))
      V block (guessRows T.port 0 T.degrees 1 * 8) (T.nextBases 1 * Fintype.card D)
      S A R dst f (divisor T.degrees) k mem (Nat.two_pow_pos _) (divisor_pos _)
      (seed.of_le (step _ _)) (lim.of_le ((Nat.le_add_right ..).trans width))
      (vol.of_le (Nat.div_le_self V block))
      (laterSeed.of_le ((Nat.le_succ _).trans (step _ _)))
      (vol.of_le (Nat.div_le_self V _))
      (by rw [hm, hraw]; exact src.of_le (Nat.le_add_right ..))
      (by rw [hm]; exact gs.of_le (Nat.le_add_right ..))
      (by rw [hraw]; exact rs.of_le (Nat.le_add_right ..))
      (endRow.of_le (Nat.le_add_right ..)) (endRow.of_le (by omega))
    rw [hm, hraw] at first tape
    rw [smaller] at first
    have lower := vol.of_le (Nat.div_le_self V (divisor T.degrees))
    rw [smaller] at lower
    obtain ⟨last, rest, tail, frame⟩ := ih out budget laterSeed lower src gs rs endRow
    have run := ExecWithin.loop_iter
      (show (Cond.lt 14 22).Holds x by change 0 < k + 1; omega) first rest
    refine ⟨last, run.mono ?_, (realizes_rows_succ T f r k n W S A R dst last.mem).mpr
      ⟨?_, tail⟩, fun i hi => (frame i (by omega)).trans (keep i (by omega))⟩
    · have small : Nat.clog 2 (W + 1) ≤ ceiling :=
        (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans width)
      rw [Nat.mul_succ]
      omega
    · exact fun i => (frame _ (.inl (Nat.add_lt_add_left i.isLt dst))).trans (tape i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
