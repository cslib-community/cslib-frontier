/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Labeled
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Factorial

/-!
# A logarithmic gap between variable degrees and point counts

At a sequence of deficiencies `k`, the minimum degree can exceed the largest point count
by `r` with `2r < log₂ k < 2r + 1 + ⌈log₂(2r)⌉`.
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

end Cslib.BitString.SubcubePartition
