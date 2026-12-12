/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Budget
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.Ring

/-!
# Simultaneous capacity of three registers for writable tape packets

A register must hold an epoch history or a complete packet. These two objects are counted
in bits, but the operations on a register take place in a larger prime field. This original
calculation accounts for padding and for the field size needed to interpolate on the grid.

## Main results

* `exists_capacity` chooses a common number of grid digits and a residue width that
  suffice for both objects, and bounds all three registers by a constant times `mixedCost`.
-/

public section

namespace Cslib.TapePacket

variable {a d s T w b q L z M : ℕ}

/-- A coordinate between `-T` and `T` fits in two width-`w` words, including the sign. -/
theorem signed_coordinate_le (hT : T < 2 ^ w) : 2 * T + 1 ≤ 2 ^ (2 * w) := by
  cases w with
  | zero => omega
  | succ w =>
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (n := 2) (by decide)
      (show w + 2 ≤ 2 * (w + 1) by omega))
    rw [Nat.pow_succ]
    omega

-- The number of possible histories includes a signed position per tape and coordinate.
private theorem history_le (hT : T < 2 ^ w) (hs : s ≤ 2 ^ w) (hlt : L ≤ 2 * T) :
    s * (2 * T + 1) ^ (d * a) * (L + 1) * 2 ^ (L * a) ≤
      2 ^ ((3 + 2 * (d * a)) * w + a * L) := by
  have h := signed_coordinate_le hT
  refine (Nat.mul_le_mul_right (2 ^ (L * a)) (Nat.mul_le_mul
    (Nat.mul_le_mul hs (Nat.pow_le_pow_left h (d * a)))
    (show L + 1 ≤ 2 ^ (2 * w) by omega))).trans ?_
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.le_of_eq (congrArg (2 ^ ·) (by ring))

-- If x = 2^w, the three payload terms are each at most x^(2+3d).
private theorem payload_le (hw : 0 < w) (hT : T < 2 ^ w) (hb : 0 < b)
    (hbL : b ≤ L) (hql : q ≤ L) (hlt : L ≤ 2 * T) :
    w + L + q ⌈/⌉ b * (3 * b) ^ d ≤ 4 * (2 ^ w) ^ (2 + 3 * d) := by
  let x := 2 ^ w
  have hx : 2 ≤ x := Nat.pow_le_pow_right (n := 2) (by decide) hw
  have hx2 : 2 * x ≤ x ^ 2 := (Nat.mul_le_mul_right x hx).trans_eq (Nat.pow_two x).symm
  have hL : L ≤ x ^ 2 := by omega
  have hq : q ⌈/⌉ b ≤ x ^ 2 :=
    ((Nat.ceilDiv_le_iff hb).2 (Nat.le_mul_of_pos_right q hb)).trans (hql.trans hL)
  have hb' : 3 * b ≤ x ^ 3 := by
    have h6 : 6 * (x - 1) ≤ x ^ 3 := by
      rcases eq_or_lt_of_le hx with hx2' | hx3
      · rw [← hx2']
        decide
      · have : 6 * x ≤ x * x * x :=
          Nat.mul_le_mul_right x ((Nat.mul_le_mul hx3 hx3).trans' (by decide))
        rw [Nat.pow_succ, Nat.pow_two]
        omega
    omega
  have hp := (Nat.mul_le_mul hq (Nat.pow_le_pow_left hb' d)).trans_eq
    (by rw [← Nat.pow_mul x 3 d, ← Nat.pow_add])
  have hx' : x ^ 2 ≤ x ^ (2 + 3 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hw' : w < x := Nat.lt_two_pow_self
  change _ ≤ 4 * x ^ (2 + 3 * d)
  omega

-- The same digit width works for an arbitrary prime up to the Bertrand bound.
private theorem modulus_le (hw : 0 < w) (ha : a ≤ 2 ^ w)
    {m N : ℕ} (hN : N ≤ 4 * (2 ^ w) ^ (2 + 3 * d)) (hn : 0 < N)
    (hm : m ≤ (3 + 2 * (d * a) + a) * N) :
    2 * (m + 2) * 2 ^ w ≤ 2 ^ ((11 + 4 * d) * w) := by
  let x := 2 ^ w
  have hx : 2 ≤ x := Nat.pow_le_pow_right (n := 2) (by decide) hw
  have hda : d * a ≤ x ^ (d + 1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx d)) ha
  have hx' : x ≤ x ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) x
  have hA : 3 + 2 * (d * a) + a + 2 ≤ 8 * x ^ (d + 1) := by
    change a ≤ x at ha
    omega
  have hm' : m + 2 ≤ (3 + 2 * (d * a) + a + 2) * N := by
    rw [Nat.add_mul]
    omega
  have hc : 64 ≤ x ^ 7 :=
    (by decide : 64 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left hx 7)
  calc
    _ ≤ 2 * (8 * x ^ (d + 1) * (4 * x ^ (2 + 3 * d))) * x :=
      Nat.mul_le_mul_right x (Nat.mul_le_mul_left 2 (hm'.trans (Nat.mul_le_mul hA hN)))
    _ = 64 * (x ^ (d + 1) * x ^ (2 + 3 * d) * x) := by ring
    _ ≤ x ^ 7 * (x ^ (d + 1) * x ^ (2 + 3 * d) * x) := Nat.mul_le_mul_right _ hc
    _ = _ := by
      rw [Nat.mul_comm (11 + 4 * d), Nat.pow_mul]
      change _ = x ^ (11 + 4 * d)
      ring

/-- Choose positive grid capacity `m` at width `w` and a residue width `v` for `a` tapes,
`s` control states and coordinates in `[-T,T]`. The capacity covers both the number of
possible histories and the full list of packet bits. The upper bound on the modulus from
`exists_prime_nodes` fits `v` bits per residue. -/
theorem exists_capacity (hT : T < 2 ^ w) (ha : a ≤ 2 ^ w) (hs : s ≤ 2 ^ w)
    (hb : 0 < b) (hbL : b ≤ L) (hql : q ≤ L) (hlt : L ≤ 2 * T) :
    ∃ m v : ℕ, 0 < m ∧
      s * (2 * T + 1) ^ (d * a) * (L + 1) * 2 ^ (L * a) ≤ 2 ^ (m * w) ∧
      a * (q ⌈/⌉ b * (3 * b) ^ d) ≤ m * w ∧
      2 * (m + 2) * 2 ^ w ≤ 2 ^ v ∧ v ≤ (11 + 4 * d) * w ∧
      3 * m * v ≤ 3 * (11 + 4 * d) * (4 + 2 * (d * a) + a) * mixedCost d T 0 w b q L z M := by
  have hw : 0 < w := by
    by_contra h
    have : w = 0 := by omega
    subst this
    omega
  let P := q ⌈/⌉ b * (3 * b) ^ d
  let N := w + L + P
  let A := 3 + 2 * (d * a) + a
  let m := (A * N) ⌈/⌉ w
  have hn : 0 < N := by omega
  have hm : A * N ≤ m * w := Nat.le_ceilDiv_mul hw
  have hsmall : m ≤ A * N := (Nat.ceilDiv_le_iff hw).2 (Nat.le_mul_of_pos_right _ hw)
  have hbudget : N ≤ mixedCost d T 0 w b q L z M := by
    have := Nat.le_mul_of_pos_left (w + q ⌈/⌉ b + z) (show 0 < 1 + T ⌈/⌉ L + 0 ⌈/⌉ M by omega)
    simp only [mixedCost]
    omega
  refine ⟨m, (11 + 4 * d) * w, Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (show 0 < A by omega) hn).trans_le hm), ?_,
    (Nat.mul_le_mul (show a ≤ A by omega) (show P ≤ N by omega)).trans hm,
    modulus_le hw ha (payload_le hw hT hb hbL hql hlt) hn hsmall, le_rfl, ?_⟩
  · refine (history_le hT hs hlt).trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans ?_ hm))
    rw [show A * N = (3 + 2 * (d * a)) * N + a * N by rw [Nat.add_mul]]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  · have hround : m * w < A * N + w := Nat.ceilDiv_mul_lt hw
    have hAN : m * w ≤ (A + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsum := hAN.trans (Nat.mul_le_mul_left _ hbudget)
    exact (Nat.mul_le_mul_left (3 * (11 + 4 * d)) hsum).trans_eq' (by ring) |>.trans_eq (by ring)

end Cslib.TapePacket
