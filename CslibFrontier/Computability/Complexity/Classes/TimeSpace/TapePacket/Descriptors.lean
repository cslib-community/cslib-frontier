/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Heads
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Round
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Capacity
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.Ring

/-!
# Bit counts for suspended packet queries

A query into an epoch-start tape retains the descriptor and the index of the slot currently
being translated. The descriptor contains the guessed bounded controller and every trit of
the walk. Repeated physical addresses are counted separately when bounding the slot index.

## Main results

* `address_le` bounds even speculative addresses on the rounded schedule.
* `Slots.card_le` shows that one field-residue width suffices for the slot index.
* `Candidates.card_le` bounds the descriptor width by a fixed multiple of the sum of
  the controller word width and the number of chunks.
-/

public section

namespace Cslib.TapePacket

variable {ι Q : Type*} {d n b T w m v : ℕ}

/-- One slot per tape, chunk and point in the surrounding box. -/
theorem Slots.card (ι : Type*) [Fintype ι] (d n b : ℕ) :
    Fintype.card (Slots ι d n b) = Fintype.card ι * (n * (3 * b) ^ d) := by
  simp only [Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]

/-- If the packet fits the register, its slot counter fits the residue width used
to accommodate the interpolation field. -/
theorem Slots.card_le [Fintype ι] (hslot : Fintype.card ι * (n * (3 * b) ^ d) ≤ m * w)
    (hmod : 2 * (m + 2) * 2 ^ w ≤ 2 ^ v) :
    Fintype.card (Slots ι d n b) ≤ 2 ^ v := by
  rw [Slots.card]
  exact hslot.trans ((Nat.mul_le_mul (by omega) (Nat.lt_two_pow_self (n := w)).le).trans hmod)

/-- Two bits per trit and two words per signed position suffice for the actual descriptor
type, independently of the tape contents and the cardinality of the packet. -/
theorem Candidates.card_le [Fintype ι] [DecidableEq ι] [Fintype Q]
    (hT : T < 2 ^ w) (hs : Fintype.card Q ≤ 2 ^ w) :
    Fintype.card (Candidates ι (Controller ι d Q (Fin (2 * T + 1))) d n) ≤
      2 ^ ((1 + 2 * (d * Fintype.card ι)) * (w + n)) := by
  simp only [Candidates, Fintype.card_prod, Controller.card, Fintype.card_fun, Fintype.card_fin]
  rw [← Nat.pow_mul 3, ← Nat.pow_mul 3]
  have hc := Nat.mul_le_mul hs (Nat.pow_le_pow_left (signed_coordinate_le hT)
    (d * Fintype.card ι))
  have ht := Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by decide) (d * Fintype.card ι * n)
  refine (Nat.mul_le_mul hc ht).trans ?_
  rw [← Nat.pow_mul 2 (2 * w), ← Nat.pow_mul 2 2, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_add_right _ n).trans (Nat.le_of_eq (by ring))

-- Dividing a negative start coordinate rounds down, contributing up to one extra
-- cube of displacement at the lower end of the packet.
private theorem address_bound (hb : 0 < b) (start : ι → Fin d → ℤ)
    (y : Fin n → ι → Fin d → Fin 3) (i : ι) (k : Fin n)
    (u : Fin d → Fin (3 * b)) (j : Fin d) :
    (address b start y i k u j).natAbs ≤ (start i j).natAbs + (n + 1) * b := by
  have drift (t : ℕ) : (origin b start y t i j - start i j / b).natAbs ≤ t := by
    induction t with
    | zero => simp [origin]
    | succ t ih =>
      rw [origin]
      split
      next h =>
        have := (y ⟨t, h⟩ i j).isLt
        omega
      next => omega
  have h := Nat.mul_le_mul_right b (drift k.val)
  rw [← Int.natAbs_natCast b, ← Int.natAbs_mul, Int.sub_mul, Int.natAbs_natCast] at h
  have hk := Nat.mul_le_mul_right b k.isLt
  rw [Nat.succ_mul] at hk
  have := Int.ediv_mul_add_emod (start i j) b
  have := Int.emod_nonneg (start i j) (by omega : (b : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (start i j) (by omega : (0 : ℤ) < b)
  have := (u j).isLt
  rw [address, Nat.add_mul, Nat.one_mul]
  omega

/-- Every candidate for a round of at most `2 * T` steps and cube side at most `2 * T` queries
only coordinates of magnitude at most `7 * T`. This includes rejected candidates, padding slots,
and starting coordinates on either face of the controller box. -/
theorem address_le {q : ℕ} (hb : b ≤ 2 * T) (hq : q ≤ 2 * T)
    (start : ι → Fin d → ℤ) (y : Fin (q ⌈/⌉ b) → ι → Fin d → Fin 3) (i : ι)
    (k : Fin (q ⌈/⌉ b)) (u : Fin d → Fin (3 * b)) (j : Fin d)
    (hs : (start i j).natAbs ≤ T) : (address b start y i k u j).natAbs ≤ 7 * T := by
  have hbpos : 0 < b := by
    have := (u j).isLt
    omega
  refine (address_bound hbpos start y i k u j).trans ?_
  have := Nat.ceilDiv_mul_lt (a := q) hbpos
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Cslib.TapePacket
