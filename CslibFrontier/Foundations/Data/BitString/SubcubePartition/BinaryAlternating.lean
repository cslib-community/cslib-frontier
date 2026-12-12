/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.BinaryRuns
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Runs after subtracting alternating powers of two

In `binaryRuns_alternating` we subtract the sizes of disjoint cells of
dimensions `r, r + 2, …, 3r - 2` from the size of a cube. Adding back at most
`r` points only affects the lowest `r` bits. Above those bits, the base-four
digits force at least `r` runs.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

private theorem binaryRuns_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.binaryRuns n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.binaryRuns_step]
    by_cases he : n = 1
    · simp [he]
    have := ih (n / 2) (by omega) (by omega)
    omega

-- After the first subtraction each further step replaces an odd number
-- ending in 11 by four times that number minus one, gaining exactly one run.
private theorem alternating_four {r n f : ℕ} (hn : 2 * r ≤ n)
    (hf : f + ∑ i ∈ range r, 4 ^ i = 2 ^ n) :
    r ≤ Nat.binaryRuns f ∧ (0 < r → f % 4 = 3) := by
  induction r generalizing n f with
  | zero => simp
  | succ r ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    have hs : (∑ i ∈ range r, 4 ^ (i + 1)) = 4 * ∑ i ∈ range r, 4 ^ i := by
      simp [pow_succ', mul_sum]
    rw [sum_range_succ', hs, pow_zero, pow_add] at hf
    have hl : f % 4 = 3 := by omega
    refine ⟨?_, fun _ => hl⟩
    by_cases hr : r = 0
    · rw [hr]
      exact binaryRuns_pos (by omega)
    obtain ⟨hk, he⟩ := ih (n := m) (f := f / 4 + 1) (by omega) (by omega)
    have hm := he (by omega)
    rw [Nat.binaryRuns_step f, ite_eq_right (by omega), add_zero, Nat.binaryRuns_step (f / 2),
      ite_eq_left (by omega), Nat.div_div_eq_div_mul, show (2 : ℕ) * 2 = 4 from rfl,
      Nat.binaryRuns_step (f / 4), ite_eq_right (by omega), add_zero]
    rw [Nat.binaryRuns_step (f / 4 + 1), ite_eq_right (by omega), add_zero,
      show (f / 4 + 1) / 2 = f / 4 / 2 by omega] at hk
    omega

/-- Removing alternating powers from a cube and adding back at most `r`
points leaves at least `r` runs of ones in the binary volume. -/
theorem binaryRuns_alternating {r n f a : ℕ} (hn : 3 * r ≤ n) (ha : a ≤ r)
    (hf : f + ∑ i ∈ range r, 2 ^ (r + 2 * i) = 2 ^ n + a) :
    r ≤ Nat.binaryRuns f := by
  have hs : (∑ i ∈ range r, 2 ^ (r + 2 * i)) = 2 ^ r * ∑ i ∈ range r, 4 ^ i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
  rw [hs, hm, pow_add] at hf
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have ha' : a < 2 ^ r := ha.trans_lt Nat.lt_two_pow_self
  have hd : f / 2 ^ r + ∑ i ∈ range r, 4 ^ i = 2 ^ m := by
    rw [← Nat.add_mul_div_left _ _ hpos, hf, add_comm, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt ha', zero_add]
  exact (alternating_four (by omega) hd).1.trans (Nat.binaryRuns_div_pow_le f r)

end Cslib.BitString.SubcubePartition
