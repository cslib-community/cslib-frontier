/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables

/-!
# Dimensions of repeated binary blocks

`nextBases` counts bases after shrinking and incorporating the port bits. The exact
position identity `positions_eq` accounts for the surviving suffix. For repeated
blocks, `inputLanes` works backwards from that suffix while `outputBases` works
forwards from the initial count. The latter grows by a fixed factor per block.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- Number of bases after the final port bits have been incorporated. -/
def nextBases (n : ℕ) := beforeRefresh B.degrees n * 2 ^ B.port

/-- The number of bases scales linearly with the initial count. -/
theorem nextBases_eq_mul_one (n : ℕ) : B.nextBases n = n * B.nextBases 1 := by
  have h := beforeRefresh_scale B.degrees n 1
  rw [Nat.mul_one] at h
  rw [nextBases, h, Nat.mul_assoc, nextBases]

/-- Shrinking and port refresh can only increase the number of bases. -/
theorem le_nextBases (n : ℕ) : n ≤ B.nextBases n := by
  suffices h : n ≤ beforeRefresh B.degrees n from
    h.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  induction B.degrees generalizing n with
  | nil => exact le_rfl
  | cons j js ih => exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (ih _)

/-- The position count divides exactly by the physical block divisor. -/
theorem positions_eq (n r : ℕ) : n * 2 ^ laneBits B.port r B.degrees =
    (B.nextBases n * 2 ^ r) * divisor B.degrees := by
  simpa only [finalBases_eq, nextBases] using block_positions n B.port r B.degrees

/-- Lane bits needed for a specified number of blocks and a terminal suffix. -/
def inputLanes (r : ℕ) : ℕ → ℕ
  | 0 => r
  | t + 1 => laneBits B.port (inputLanes r t) B.degrees

/-- Each block consumes the same number of lane bits. -/
theorem inputLanes_eq (r t : ℕ) :
    B.inputLanes r t = t * laneBits B.port 0 B.degrees + r := by
  induction t with
  | zero => simp [inputLanes]
  | succ t ih => rw [inputLanes, laneBits_eq, ih, Nat.succ_mul]; omega

/-- With a nonempty input and at least twofold shrinkage per block, the number
of visits is strictly smaller than the initial number of positions. -/
theorem depth_lt_volume (r : ℕ) (factor : 2 ≤ divisor B.degrees) (depth : ℕ) {n : ℕ}
    (hn : 0 < n) : depth < n * 2 ^ B.inputLanes r depth := by
  induction depth generalizing n with
  | zero => exact Nat.mul_pos hn (Nat.two_pow_pos _)
  | succ k ih =>
    have smaller := ih (hn.trans_le (B.le_nextBases n))
    rw [inputLanes, B.positions_eq]
    exact lt_of_lt_of_le (by omega : k + 1 < B.nextBases n * 2 ^ B.inputLanes r k * 2)
      (Nat.mul_le_mul_left _ factor)

/-- Base count after a specified number of complete blocks. -/
def outputBases : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => outputBases t (B.nextBases n)

/-- Each block multiplies the base count by the same factor. -/
theorem outputBases_eq_mul_pow (t n : ℕ) : B.outputBases t n = n * B.nextBases 1 ^ t := by
  induction t generalizing n with
  | zero => simp [outputBases]
  | succ t ih => rw [outputBases, ih, B.nextBases_eq_mul_one n, Nat.mul_assoc, pow_succ']

/-- Iterating blocks preserves the initial lower bound on the base count. -/
theorem le_outputBases (t n : ℕ) : n ≤ B.outputBases t n := by
  rw [B.outputBases_eq_mul_pow]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (B.le_nextBases 1))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
