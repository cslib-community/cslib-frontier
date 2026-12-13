/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.BinaryAlternating
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Labeled
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.LinearCount
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.PointDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unbounded separation between minimum degree and point count

Use a partition in which each coordinate is free at most once. Its cell count
is close to a power of two with alternating bits removed. A minimal cover of the
same deficiency with nearly that many points would leave a model count with
many binary runs when its points are deleted. The normalized count bounds the
number of runs, forcing a gap even when the competing cover has overlaps.

## Main results

* `exists_alternating_separation` gives a gap of at least `⌊log₂ r⌋ - 1` in dimension
  `2 * r ^ 2`.
* `degree_point_gap_unbounded` gives a tight partition with any prescribed gap
  against all minimal covers of deficiency at most that of the partition.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

universe u

private theorem alternating_size {r n m : ℕ} (hr : 2 ≤ r) (hn : 4 * r ≤ n)
    (hm : m + ∑ i ∈ range r, 2 ^ (r + 2 * i) = 2 ^ n + r) :
    n < m ∧ m < 2 ^ n := by
  have hhi : (∑ i ∈ range r, 2 ^ (r + 2 * i)) ≤ 2 ^ (n - 1) := calc
    _ ≤ ∑ _i ∈ range r, 2 ^ (3 * r - 2) := by
      refine sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide) ?_
      have := mem_range.mp hi
      omega
    _ = r * 2 ^ (3 * r - 2) := by rw [sum_const, card_range, Nat.nsmul_eq_mul]
    _ ≤ 2 ^ r * 2 ^ (3 * r - 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (n - 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : 2 ^ r ≤ ∑ i ∈ range r, 2 ^ (r + 2 * i) := by
    simpa using single_le_sum (f := fun i => 2 ^ (r + 2 * i)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show 0 < r by omega))
  have hp : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  have hr' : r < 2 ^ r := Nat.lt_two_pow_self
  have hn' : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  omega

-- Writing j = m - f, the normalized count is strictly below 2^j. If j ≤ r,
-- the unchanged high bits force r ≤ R(f), so that r < 2^(j+1).
private theorem alternating_point_bound {r n k m : ℕ} (hr : 0 < r) (hn : 3 * r ≤ n)
    (hm : m + ∑ i ∈ range r, 2 ^ (r + 2 * i) = 2 ^ n + r)
    (hmax : m < 2 ^ n) (hk : m = n + k)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {Q : Finset (PartialAssignment ι)}
    (hQ : IsMinimalCover Q) (hq : Q.card ≤ Fintype.card ι + k) :
    pointCount Q + (Nat.log 2 r - 1) < m := by
  have scale {f : ℕ} (hfm : f ≤ m) : (f : ℚ) * 2 ^ k / 2 ^ f < 2 ^ (m - f) := by
    rw [div_lt_iff₀ (by positivity), ← pow_add, Nat.sub_add_cancel hfm, hk, pow_add]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hfm.trans_lt hmax) (by positivity)
  have hf := hQ.pointCount_lt hq (show 0 < m by omega) (by simpa using scale (le_refl m))
  by_cases hj : m - pointCount Q ≤ r
  · have hruns := binaryRuns_alternating (f := pointCount Q) hn
      ((Nat.sub_le r (m - pointCount Q)).trans_lt Nat.lt_two_pow_self) (by omega)
    have hb := binaryRuns_le_twice_normalizedCount (nonpoints Q)
    rw [hQ.card_models_nonpoints] at hb
    have hnorm := (hQ.normalized_nonpoints_le hq).trans_lt (scale hf.le)
    have hh : (r : ℚ) < 2 ^ (m - pointCount Q + 1) := calc
      _ ≤ (Nat.binaryRuns (pointCount Q) : ℚ) := Nat.cast_le.mpr hruns
      _ ≤ 2 * normalizedCount (nonpoints Q) := hb
      _ < 2 * (2 : ℚ) ^ (m - pointCount Q) := mul_lt_mul_of_pos_left hnorm (by norm_num)
      _ = _ := (pow_succ' _ _).symm
    have := Nat.log_lt_of_lt_pow hr.ne'
      (show r < 2 ^ (m - pointCount Q + 1) by exact_mod_cast hh)
    omega
  · have := Nat.log_le_self 2 r
    omega

/-- Every coordinate of this partition occurs at least `⌊log₂ r⌋ - 1` more often
than the number of points of any minimal cover of deficiency at most `k`.
The competing cover may have a different number of coordinates. -/
theorem exists_alternating_separation (r : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∃ P : Finset (PartialAssignment (Fin (2 * r ^ 2))),
      IsPartition P ∧ Tight P ∧ P.card = 2 * r ^ 2 + k ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (Q : Finset (PartialAssignment ι)),
        IsMinimalCover Q → Q.card ≤ Fintype.card ι + k →
        ∀ i, pointCount Q + (Nat.log 2 r - 1) ≤ degree P i := by
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨1, by decide, {PartialAssignment.empty}, ?_, fun i => Fin.elim0 i, rfl,
      fun _ _ _ i => Fin.elim0 i⟩
    intro x
    exact ⟨_, ⟨mem_singleton_self _, PartialAssignment.agrees_empty x⟩,
      fun _ h => mem_singleton.mp h.1⟩
  rcases eq_or_ne r 1 with rfl | hr1
  · obtain ⟨P, hp, hm, hd⟩ := exists_alternating 1
    have hsum : ∑ i ∈ range 1, 2 ^ (1 + 2 * i) = 2 := by decide
    rw [hsum] at hm
    have hdeg (i) : 2 ≤ degree P i := by
      have := hd i
      omega
    refine ⟨1, by decide, P, hp,
      tight_iff_degree_pos.mpr fun i => Nat.lt_of_lt_of_le (by decide) (hdeg i),
      by omega, fun Q hQ hq i => ?_⟩
    have hlt := hQ.pointCount_lt hq (by decide : 0 < 3) (by norm_num)
    have hlog : Nat.log 2 1 = 0 := by decide
    have := hdeg i
    omega
  have hr : 2 ≤ r := by omega
  obtain ⟨P, hp, hm, hd⟩ := exists_alternating r
  have hn : 4 * r ≤ 2 * r ^ 2 := by nlinarith
  obtain ⟨hlo, hhi⟩ := alternating_size hr hn hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlo.le
  refine ⟨k, by omega, P, hp, tight_iff_degree_pos.mpr ?_, hk, ?_⟩
  · intro i
    have := hd i
    omega
  · intro ι _ _ Q hQ hq i
    have hb := alternating_point_bound (by omega : 0 < r) (by omega) hm hhi hk hQ hq
    have := hd i
    omega

/-- Minimum degree of tight partitions exceeds the maximum possible point count
of minimal covers of deficiency at most `k` by arbitrarily large amounts.
The witness for a gap of `G` uses dimension `2^(2G+3)` and has smaller double
logarithm of the deficiency than this exponent. -/
theorem degree_point_gap_unbounded (G : ℕ) :
    ∃ k n : ℕ, 0 < k ∧ 0 < n ∧ Nat.log 2 (Nat.log 2 k) ≤ 2 * G + 2 ∧
      ∃ P : Finset (PartialAssignment (Fin n)),
      IsPartition P ∧ Tight P ∧ P.card = n + k ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (Q : Finset (PartialAssignment ι)),
        IsMinimalCover Q → Q.card ≤ Fintype.card ι + k →
        ∀ i, pointCount Q + G ≤ degree P i := by
  obtain ⟨k, hk, P, hp, ht, hc, hd⟩ := exists_alternating_separation.{u} (2 ^ (G + 1))
  refine ⟨k, 2 * (2 ^ (G + 1)) ^ 2, hk, by positivity, ?_, P, hp, ht, hc, ?_⟩
  · have hvol : P.card ≤ 2 ^ (2 * (2 ^ (G + 1)) ^ 2) := by
      have hv := hp.volume
      rw [Fintype.card_fin] at hv
      rw [← hv]
      calc
        _ = ∑ _ ∈ P, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum fun _ _ => Nat.succ_le_of_lt (by positivity)
    have hl := Nat.log_lt_of_lt_pow hk.ne' (show k < 2 ^ (2 * (2 ^ (G + 1)) ^ 2) by
      have : 0 < 2 * (2 ^ (G + 1)) ^ 2 := by positivity
      omega)
    rw [← pow_mul, ← pow_succ'] at hl
    have := Nat.log_lt_of_lt_pow' (by omega) hl
    omega
  intro ι _ _ Q hQ hq i
  have h := hd Q hQ hq i
  rw [Nat.log_pow (by decide : 1 < 2)] at h
  omega

end Cslib.BitString.SubcubePartition
