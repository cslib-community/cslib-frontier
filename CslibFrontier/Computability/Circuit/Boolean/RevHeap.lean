/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Reverse-heap indexing for complete binary trees (`revHeapNode`)

Complete binary tree with `2 ^ r` leaves indexed bottom-up (`0, …, 2 ^ r - 1` at level `0`,
internal nodes `2 ^ r, …, 2 * 2 ^ r - 2` at levels `1, …, r`), used for logspace-uniform binary
reduction trees across `CslibFrontier.Computability.Circuit.Boolean.UniformNC` (`MatrixSquaring`,
`IntegerMatrixPowering`, and `LogCFL`).

## Main definitions

* `Cslib.Circuits.Boolean.revHeapNode`: node index at level `lvl` and position `q` in a complete
  binary tree with `2 ^ r` leaves.

## Main results

* `Cslib.Circuits.Boolean.revHeapNode_zero`, `Cslib.Circuits.Boolean.revHeapNode_top_eq`,
  `Cslib.Circuits.Boolean.revHeapNode_lt`, `Cslib.Circuits.Boolean.two_mul_revHeapNode_succ_sub`:
  boundary, range, and parent-to-child indexing equations.
-/

public section

namespace Cslib.Circuits.Boolean

/-- Reverse-heap node index at level `lvl ≤ r` and position `q < 2 ^ (r - lvl)` for `2 ^ r` leaves.
-/
@[expose] def revHeapNode (r lvl q : ℕ) : ℕ :=
  2 * 2 ^ r - 2 ^ (r - lvl + 1) + q

theorem revHeapNode_zero (r q : ℕ) : revHeapNode r 0 q = q := by
  dsimp only [revHeapNode]
  rw [Nat.sub_zero, Nat.pow_succ']
  omega

theorem revHeapNode_add_one (r lvl q : ℕ) :
    revHeapNode r lvl q + 1 = revHeapNode r lvl (q + 1) :=
  Nat.add_assoc _ _ 1

theorem revHeapNode_lt {r lvl q : ℕ} (hlvl : lvl ≤ r) (hq : q < 2 ^ (r - lvl)) :
    revHeapNode r lvl q < 2 * 2 ^ r - 1 := by
  have h1 : 2 ^ (r - lvl + 1) = 2 * 2 ^ (r - lvl) := Nat.pow_succ' ..
  have h2 : 2 ^ (r - lvl + 1) ≤ 2 * 2 ^ r := by
    rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h3 : 1 ≤ 2 ^ (r - lvl) := Nat.one_le_two_pow
  dsimp only [revHeapNode]
  omega

theorem revHeapNode_top_eq (r : ℕ) : revHeapNode r r 0 = 2 * 2 ^ r - 2 := by
  dsimp only [revHeapNode]
  rw [Nat.sub_self, Nat.zero_add, Nat.pow_one, Nat.add_zero]

theorem revHeapNode_top {r : ℕ} (hr : 1 ≤ r) :
    revHeapNode r r 0 = 2 ^ r + (2 ^ r - 2) := by
  have h2 : 2 ≤ 2 ^ r := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right Nat.two_pos hr
  rw [revHeapNode_top_eq]
  omega

theorem revHeapNode_succ_ge {r lvl q : ℕ} (hlvl : lvl + 1 ≤ r) :
    2 ^ r ≤ revHeapNode r (lvl + 1) q := by
  have hle : 2 ^ (r - (lvl + 1) + 1) ≤ 2 ^ r := Nat.pow_le_pow_right Nat.two_pos (by omega)
  dsimp only [revHeapNode]
  omega

theorem revHeapNode_succ_sub_lt {r lvl q : ℕ} (hlvl : lvl + 1 ≤ r)
    (hq : q < 2 ^ (r - (lvl + 1))) :
    revHeapNode r (lvl + 1) q - 2 ^ r < 2 ^ r - 1 := by
  have hlt := revHeapNode_lt hlvl hq
  have h2r : 2 ≤ 2 ^ r := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ r)
  omega

theorem two_mul_revHeapNode_succ_sub {r lvl q : ℕ} (hlvl : lvl + 1 ≤ r) :
    2 * (revHeapNode r (lvl + 1) q - 2 ^ r) = revHeapNode r lvl (2 * q) := by
  have hle : 2 ^ (r - (lvl + 1) + 1) ≤ 2 ^ r := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have he : r - lvl + 1 = (r - (lvl + 1) + 1) + 1 := by omega
  have hp : 2 ^ (r - lvl + 1) = 2 * 2 ^ (r - (lvl + 1) + 1) := by rw [he, Nat.pow_succ']
  dsimp only [revHeapNode]
  omega

end Cslib.Circuits.Boolean
