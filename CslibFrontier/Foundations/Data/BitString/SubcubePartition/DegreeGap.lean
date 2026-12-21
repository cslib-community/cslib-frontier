/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Factorial
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Labeled
import Mathlib.Tactic.Ring

/-!
# A logarithmic gap between variable degrees and point counts

At a sequence of deficiencies `k`, the minimum degree can exceed the largest point count
by `r` with `2r < log₂ k < 2r + 1 + ⌈log₂(2r)⌉`. Restricting to `r = 2 ^ (2 * t)`
absorbs the lower-order terms into an arbitrarily small fraction of the logarithm.

## Main results

* `exists_degree_gap` gives the raw separation from complementary pairs.
* `exists_degree_gap_ge_clog_mul` shows that the minimum degree of a tight partition
  exceeds the largest point count at the same deficiency by at least
  `(q - 1) / (2 * q)` times the ceiling logarithm along an unbounded sequence.
-/

public section

namespace Cslib.BitString.SubcubePartition

/-- The complementary construction has every variable degree at least `r` above the
point count of any tight partition at the same deficiency, in any dimension. The two
power bounds give the scale of the deficiency. -/
theorem exists_degree_gap {r : ℕ} (hr : 0 < r) :
    let e := Nat.clog 2 (2 * r)
    let n := 2 * r + 1 + e
    let k := 2 ^ n - 2 ^ (2 * r + 1) - e + 1
    2 ^ (2 * r) < k ∧ k < 2 ^ n ∧
      ∃ P : Finset (PartialAssignment (Fin n)), IsPartition P ∧ Tight P ∧ P.card = n + k ∧
        ∀ (m : ℕ) (Q : Finset (PartialAssignment (Fin m))),
          IsPartition Q → Tight Q → Q.card = m + k → ∀ j, pointCount Q + r ≤ degree P j := by
  intro e n k
  have hl : 2 * r ≤ 2 ^ e := Nat.le_pow_clog (by decide) _
  obtain ⟨P, hp, hc, hg⟩ := exists_complementary hl
  obtain ⟨he, hmax⟩ := isGreatest_pointCount_pow_sub_pow (h := 2 * r + 1) (by omega) e
  change P.card = 2 ^ n - 2 ^ (2 * r + 1) + (2 * r + 1) + 1 at hc
  change e ≤ 2 ^ n - 2 ^ (2 * r + 1) at he
  have hk : 2 ^ (2 * r) < k ∧ k < 2 ^ n := by
    have hsmall := (2 * r).lt_two_pow_self
    have he' : e ≤ 2 * r := Nat.clog_le_of_le_pow hsmall.le
    have hpos : 0 < e := Nat.clog_pos (by decide) (by omega)
    have hbig : (2 : ℕ) ^ (2 * r + 1 + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hbig
    have hbase := pow_succ (2 : ℕ) (2 * r)
    omega
  refine ⟨hk.1, hk.2, P, hp, tight_iff_degree_pos.mpr ?_, by omega, ?_⟩
  · intro j
    have := hg j
    omega
  · intro m Q hq ht hcard j
    have hq' : pointCount Q ≤ 2 ^ n - 2 ^ (2 * r + 1) + 2 :=
      hmax.2 ⟨m, Q, hq, ht, hcard, rfl⟩
    have := hg j
    omega

/-- At arbitrarily large deficiencies the gap between minimum variable degree and
maximum point count for tight partitions approaches at least half the logarithm.
The competing partition can have any dimension. -/
theorem exists_degree_gap_ge_clog_mul (q K : ℕ) (hq : 1 ≤ q) :
    ∃ k ≥ K, 0 < k ∧ ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (PartialAssignment (Fin n)),
      IsPartition P ∧ Tight P ∧ P.card = n + k ∧
        ∀ (m : ℕ) (Q : Finset (PartialAssignment (Fin m))),
          IsPartition Q → Tight Q → Q.card = m + k → ∀ j,
            2 * q * pointCount Q + (q - 1) * Nat.clog 2 k ≤ 2 * q * degree P j := by
  let t := q + K
  let r := 2 ^ (2 * t)
  let e := Nat.clog 2 (2 * r)
  let n := 2 * r + 1 + e
  let k := 2 ^ n - 2 ^ (2 * r + 1) - e + 1
  have ht : 2 * t < r := Nat.lt_two_pow_self
  have hr : 2 * t ^ 2 + 1 ≤ r := Nat.two_mul_sq_add_one_le_two_pow_two_mul t
  have he : e ≤ 2 * t + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ, Nat.mul_comm]
  have hcost : q * (1 + e) ≤ n := by
    calc
      _ ≤ t * (4 * t) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * t ^ 2 := by ring
      _ ≤ n := by omega
  obtain ⟨hlo, hhi, P, hp, htight, hc, hg⟩ := exists_degree_gap (r := r) (by omega)
  have hlarge : 2 * r < k := (2 * r).lt_two_pow_self.trans hlo
  have hscale : (q - 1) * Nat.clog 2 k ≤ q * (2 * r) := by
    refine (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow hhi.le)).trans ?_
    rw [Nat.sub_mul, one_mul, Nat.sub_le_iff_le_add]
    refine (Nat.mul_le_mul_left q (show n ≤ 2 * r + (1 + e) by omega)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_left hcost _
  have hk := (show K ≤ 2 * r by omega).trans hlarge.le
  refine ⟨k, hk, Nat.zero_lt_of_lt hlarge, n, by omega, P, hp, htight, hc, ?_⟩
  intro m Q hQ hT hcard j
  calc
    _ ≤ 2 * q * pointCount Q + q * (2 * r) := Nat.add_le_add_left hscale _
    _ = 2 * q * (pointCount Q + r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hg m Q hQ hT hcard j)

end Cslib.BitString.SubcubePartition
