/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.Nat.Find

/-!
# Scheduling visits to a single active tape block

This original integer calculation concerns the budget for checking visits with guessed
exit records. Let `w` be the width of a suspended control record and suppose `p` exits of
width `v` fit in it. A round guesses `p * r` exits. An epoch contains `r` rounds.

## Main results

* `exists_visit_schedule` chooses an integral cube side and a round count at a target
  scale `S`. Ordinary exit records use `p = 1`, giving the powers `T^(2*d) * w^(3*d)`
  and `J^2 * w^3` for the step and switch constraints. For constant-width exits in
  dimension one, setting `v = 1` and `p = w` reduces the step constraint to
  `T^2 * w ≤ S^5` when `w` is positive.
-/

public section

namespace Cslib.TapePacket

private theorem rounded_power {d S w : ℕ} (hd : 0 < d) (hw : 0 < w) (hs : w ≤ S) :
    ∃ a : ℕ, 0 < a ∧ S ≤ a ^ d * w ∧ a ^ d * w ≤ 2 ^ d * S := by
  have hex : ∃ a : ℕ, S ≤ a ^ d * w :=
    ⟨S, Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt hd) S) (Nat.le_mul_of_pos_right _ hw)⟩
  let a := Nat.find hex
  have h : S ≤ a ^ d * w := Nat.find_spec hex
  have ha : 0 < a := by
    have := Nat.pow_pos_iff.mp (Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le hw hs) h))
    omega
  refine ⟨a, ha, h, ?_⟩
  have hl : max 1 (a - 1) ^ d * w ≤ S := by
    by_cases ho : a = 1
    · simpa [ho] using hs
    exact Nat.le_of_lt (Nat.lt_of_not_ge (Nat.find_min hex
      (show max 1 (a - 1) < a by omega)))
  calc
    _ ≤ (2 * max 1 (a - 1)) ^ d * w :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
    _ ≤ _ := by
      rw [Nat.mul_pow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hl

private theorem visit_capacity {d T S w a p r : ℕ} (hd : 0 < d) (hw : 0 < w)
    (ha : S ≤ a ^ d) (hr : S ≤ r ^ 2 * w)
    (ht : T ^ (2 * d) * w ^ (3 * d) ≤ p ^ (2 * d) * S ^ (3 * d + 2)) :
    T ≤ a * p * r ^ 3 := by
  apply (Nat.pow_le_pow_iff_left (show 2 * d ≠ 0 by omega)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 3 * d) hw)
  calc
    _ ≤ p ^ (2 * d) * (S ^ (3 * d) * S ^ 2) := by
      rw [← Nat.pow_add]
      exact ht
    _ ≤ p ^ (2 * d) * ((r ^ 2 * w) ^ (3 * d) * (a ^ d) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hr _)
        (Nat.pow_le_pow_left ha _))
    _ = _ := by
      simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d 2,
        show 2 * (3 * d) = 3 * (2 * d) by omega]
      ac_rfl

/-- For a step cap `T` and switch cap `J`, choose cube side `a` and rounds per epoch `r`.
The first two inequalities give room for the crossing and switch counts separately.
With at most `1 + (d + 1) * r` epochs, the last inequality bounds the cube, epoch history
and all waiting records, including the guess of `p * r` exits once per epoch. -/
theorem exists_visit_schedule {d T J S w p v : ℕ} (hd : 0 < d)
    (hv : 0 < v) (hp : 0 < p) (hwidth : p * v ≤ w) (hs : w ≤ S)
    (ht : T ^ (2 * d) * w ^ (3 * d) ≤ p ^ (2 * d) * S ^ (3 * d + 2))
    (hj : J ^ 2 * w ^ 3 ≤ p ^ 2 * S ^ 3) :
    ∃ a r : ℕ, 0 < a ∧ 0 < r ∧ T ≤ a * p * r ^ 3 ∧ J ≤ p * r ^ 3 ∧
      a ^ d + r * (p * r) * v + (1 + (d + 1) * r) * (w + r * w + p * r * v) ≤
        (2 ^ d + 4 + 12 * (d + 2)) * S := by
  have hw := Nat.lt_of_lt_of_le (Nat.mul_pos hp hv) hwidth
  obtain ⟨a, ha, ha₁, ha₂⟩ := rounded_power hd (Nat.le_refl 1) (Nat.le_trans hw hs)
  rw [Nat.mul_one] at ha₁ ha₂
  obtain ⟨r, hr, hr₁, hr₂⟩ := rounded_power (by decide : 0 < 2) hw hs
  have hJ : J ≤ p * r ^ 3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 3) hw)
    calc
      _ ≤ p ^ 2 * (r ^ 2 * w) ^ 3 := Nat.le_trans hj
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr₁ _))
      _ = _ := by grind only
  refine ⟨a, r, ha, hr, visit_capacity hd hw ha₁ hr₁ ht, hJ, ?_⟩
  have hg : p * r * v ≤ r * w := by
    rw [Nat.mul_comm p r, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hwidth
  have hl : r * (p * r) * v ≤ r ^ 2 * w := by
    rw [Nat.mul_assoc r (p * r) v, Nat.pow_two, Nat.mul_assoc r r w]
    exact Nat.mul_le_mul_left _ hg
  have he : 1 + (d + 1) * r ≤ (d + 2) * r := by
    rw [Nat.succ_mul (d + 1) r]
    omega
  have hf : w + r * w + p * r * v ≤ 3 * (r * w) := by
    have := Nat.le_mul_of_pos_left w hr
    omega
  calc
    _ ≤ 2 ^ d * S + r ^ 2 * w + (d + 2) * r * (3 * (r * w)) :=
      Nat.add_le_add (Nat.add_le_add ha₂ hl) (Nat.mul_le_mul he hf)
    _ = 2 ^ d * S + (1 + 3 * (d + 2)) * (r ^ 2 * w) := by grind only
    _ ≤ 2 ^ d * S + (1 + 3 * (d + 2)) * (2 ^ 2 * S) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hr₂) _
    _ = _ := by grind only

end Cslib.TapePacket
