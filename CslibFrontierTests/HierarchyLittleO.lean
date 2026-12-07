/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Complexity.Classes.Constructible.Log
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimeLittleO

/-! The time hierarchy theorem with the textbook gap `f n * log (f n) = o(g n)` on a concrete
pair of bounds. -/

namespace CslibFrontierTests.HierarchyLittleO

open Cslib Cslib.Complexity Turing.MultiTapeTM Filter Asymptotics

/-- The number of binary digits bounds the natural logarithm. -/
private lemma log_le_size (n : ℕ) : Real.log n ≤ Nat.size n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h : (n : ℝ) < 2 ^ Nat.size n := by exact_mod_cast Nat.lt_size_self n
    calc Real.log n ≤ Real.log (2 ^ Nat.size n) := Real.log_le_log (by exact_mod_cast hn) h.le
      _ = Nat.size n * Real.log 2 := Real.log_pow _ _
      _ ≤ Nat.size n * 1 := by
          gcongr
          linarith [Real.log_two_lt_d9]
      _ = Nat.size n := mul_one _

/-- **Linear time is strictly contained in time `n (size n + 1) (size (n (size n + 1)) + 1)`**,
a gap of only a logarithmic factor beyond `n log n`. The polylogarithmic gap
`Cslib.Complexity.exists_DTIME_ssubset_DTIME_polylog` of `Hierarchy.TimePolylog` has an absolute
exponent on the extra logarithms. -/
example : DTIME encBits (fun n => n) ⊂ DTIME encBits
    fun n => n * (Nat.size n + 1) * (Nat.size (n * (Nat.size n + 1)) + 1) := by
  refine DTIME_ssubset_DTIME_of_isLittleO timeConstructible_id
    timeConstructible_id.mul_size_succ.mul_size_succ (fun n => le_rfl) ?_
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop (2 ^ N)] with n hn
  have hnN : N < Nat.size n := Nat.lt_size.mpr hn
  have hsz : Nat.size n ≤ Nat.size (n * (Nat.size n + 1)) :=
    Nat.size_le_size (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : Real.log n ≤ Nat.size n := log_le_size n
  have hNε : (1 : ℝ) ≤ ε * (N + 1) := by
    have : 1 / ε < N + 1 := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  have hfl : (0 : ℝ) ≤ n * Real.log n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · exact mul_nonneg hpos (Real.log_nonneg (by exact_mod_cast h))
  rw [Real.norm_of_nonneg hfl, Real.norm_of_nonneg (by positivity)]
  have hs1 : (N : ℝ) + 1 ≤ Nat.size (n * (Nat.size n + 1)) + 1 := by
    have : N ≤ Nat.size (n * (Nat.size n + 1)) := by omega
    exact_mod_cast Nat.succ_le_succ this
  push_cast
  calc (n : ℝ) * Real.log n ≤ n * Nat.size n := by gcongr
    _ = 1 * (n * Nat.size n) := (one_mul _).symm
    _ ≤ (ε * (N + 1)) * (n * Nat.size n) := by gcongr
    _ ≤ ε * (n * (Nat.size n + 1) * (Nat.size (n * (Nat.size n + 1)) + 1)) := by
        have h₁ : (Nat.size n : ℝ) ≤ Nat.size n + 1 := by linarith
        have : (N + 1 : ℝ) * (n * Nat.size n) ≤
            n * (Nat.size n + 1) * (Nat.size (n * (Nat.size n + 1)) + 1) := by
          calc (N + 1 : ℝ) * (n * Nat.size n) ≤ (Nat.size (n * (Nat.size n + 1)) + 1) *
                (n * Nat.size n) := by gcongr
            _ ≤ (Nat.size (n * (Nat.size n + 1)) + 1) * (n * (Nat.size n + 1)) := by gcongr
            _ = _ := by ring
        nlinarith

end CslibFrontierTests.HierarchyLittleO
