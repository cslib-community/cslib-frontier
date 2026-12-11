/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Order.Lattice.Nat

/-!
# Binary runs and signed powers of two

Adding a power of two flips a contiguous block of bits. The number of maximal
runs of ones therefore changes by at most one. Applying this first to the
positive terms and then to the negative terms of a representation gives a lower
bound on its length.

## Main definitions

* `binaryRuns` counts the maximal runs of ones.
* `signedWeight` is the minimum length of a sum of signed powers of two.

## Main results

* `binaryRuns_le_signedWeight` bounds the number of runs by the signed weight.
* `signedWeight_add_le` and `signedWeight_sub_le` give subadditivity for both
  addition and subtraction.
-/

public section

namespace Cslib.BitString.SubcubePartition

/-- Count the top bit of each run of ones. The low bit contributes exactly
when it is one and its immediate successor is zero. -/
def binaryRuns (n : ℕ) : ℕ :=
  if n = 0 then 0 else binaryRuns (n / 2) + if n % 4 = 1 then 1 else 0
termination_by n
decreasing_by omega

/-- There are no runs in zero. -/
@[simp] theorem binaryRuns_zero : binaryRuns 0 = 0 := by
  rw [binaryRuns, ite_eq_left rfl]

/-- Removing the low bit drops a run exactly for a word ending in `01`. -/
theorem binaryRuns_step (n : ℕ) :
    binaryRuns n = binaryRuns (n / 2) + if n % 4 = 1 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [binaryRuns, ite_eq_right hn]

/-- Discarding low bits cannot create runs. -/
theorem binaryRuns_div_pow_le (n k : ℕ) : binaryRuns (n / 2 ^ k) ≤ binaryRuns n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have := binaryRuns_step (n / 2 ^ k)
    omega

private theorem binaryRuns_succ (n : ℕ) :
    (n % 2 = 0 → binaryRuns n ≤ binaryRuns (n + 1) ∧ binaryRuns (n + 1) ≤ binaryRuns n + 1) ∧
    (n % 2 = 1 → binaryRuns (n + 1) ≤ binaryRuns n) ∧
    binaryRuns n ≤ binaryRuns (n + 1) + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [binaryRuns_step (n + 1), binaryRuns_step n]
    by_cases he : n % 2 = 0
    · rw [show (n + 1) / 2 = n / 2 by omega]
      split_ifs <;> omega
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega]
      have := ih (n / 2) (by omega)
      split_ifs <;> omega

-- A carry starting above the two low bits preserves them, so induction
-- reduces the estimate to the two possible low starting positions.
private theorem binaryRuns_add_pow (n k : ℕ) :
    binaryRuns (n + 2 ^ k) ≤ binaryRuns n + 1 ∧
    binaryRuns n ≤ binaryRuns (n + 2 ^ k) + 1 := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero]
    have := binaryRuns_succ n
    omega
  | succ k ih =>
    rw [binaryRuns_step (n + 2 ^ (k + 1)), binaryRuns_step n,
      show (n + 2 ^ (k + 1)) / 2 = n / 2 + 2 ^ k by rw [Nat.pow_succ]; omega]
    cases k with
    | zero =>
      have := binaryRuns_succ (n / 2)
      rw [Nat.pow_zero, show (2 : ℕ) ^ (0 + 1) = 2 from rfl]
      split_ifs <;> omega
    | succ k =>
      rw [show (n + 2 ^ (k + 1 + 1)) % 4 = n % 4 by rw [Nat.pow_succ, Nat.pow_succ]; omega]
      have := ih (n / 2)
      omega

private def powerSum (xs : List ℕ) : ℕ := (xs.map (fun a => 2 ^ a)).sum

private theorem binaryRuns_add_powerSum (xs : List ℕ) (n : ℕ) :
    binaryRuns (n + powerSum xs) ≤ binaryRuns n + xs.length ∧
    binaryRuns n ≤ binaryRuns (n + powerSum xs) + xs.length := by
  induction xs with
  | nil => simp [powerSum]
  | cons k xs ih =>
    rw [show powerSum (k :: xs) = 2 ^ k + powerSum xs from rfl, add_comm (2 ^ k),
      ← add_assoc, List.length_cons]
    have := binaryRuns_add_pow (n + powerSum xs) k
    omega

/-- Minimum number of powers of two, each with either sign and a nonnegative
exponent, whose sum is `n`. The two lists store the exponents of positive and
negative terms respectively. -/
noncomputable def signedWeight (n : ℕ) : ℕ :=
  sInf {k | ∃ p q : List ℕ, powerSum p = n + powerSum q ∧ p.length + q.length = k}

private theorem signedWeight_min (n : ℕ) :
    ∃ p q : List ℕ, powerSum p = n + powerSum q ∧ p.length + q.length = signedWeight n := by
  exact Nat.sInf_mem (s := {k | ∃ p q : List ℕ,
    powerSum p = n + powerSum q ∧ p.length + q.length = k})
    ⟨n, List.replicate n 0, [], by simp [powerSum]⟩

private theorem signedWeight_le {n : ℕ} {p q : List ℕ} (h : powerSum p = n + powerSum q) :
    signedWeight n ≤ p.length + q.length :=
  Nat.sInf_le (s := {k | ∃ p q : List ℕ,
    powerSum p = n + powerSum q ∧ p.length + q.length = k}) ⟨p, q, h, rfl⟩

/-- The empty representation has weight zero. -/
@[simp] theorem signedWeight_zero : signedWeight 0 = 0 :=
  Nat.eq_zero_of_le_zero (signedWeight_le (p := []) (q := []) rfl)

/-- A power of two needs at most one term. -/
theorem signedWeight_pow_le (k : ℕ) : signedWeight (2 ^ k) ≤ 1 :=
  signedWeight_le (p := [k]) (q := []) (by simp [powerSum])

/-- Concatenating the positive and negative lists gives a representation of a sum. -/
theorem signedWeight_add_le (m n : ℕ) :
    signedWeight (m + n) ≤ signedWeight m + signedWeight n := by
  obtain ⟨p, q, hp, hm⟩ := signedWeight_min m
  obtain ⟨r, s, hr, hn⟩ := signedWeight_min n
  have he : powerSum (p ++ r) = m + n + powerSum (q ++ s) := by
    simp only [powerSum, List.map_append, List.sum_append] at *
    omega
  have := signedWeight_le he
  rw [List.length_append, List.length_append] at this
  omega

/-- Reversing the signs of the second representation gives a difference. -/
theorem signedWeight_sub_le (m n : ℕ) :
    signedWeight (m - n) ≤ signedWeight m + signedWeight n := by
  by_cases h : m ≤ n
  · simp [Nat.sub_eq_zero_of_le h]
  obtain ⟨p, q, hp, hm⟩ := signedWeight_min m
  obtain ⟨r, s, hr, hn⟩ := signedWeight_min n
  have he : powerSum (p ++ s) = m - n + powerSum (q ++ r) := by
    simp only [powerSum, List.map_append, List.sum_append] at *
    omega
  have := signedWeight_le he
  rw [List.length_append, List.length_append] at this
  omega

/-- Adding all positive terms and then removing all negative terms changes
the number of runs by at most the length of the representation. -/
theorem binaryRuns_le_signedWeight (n : ℕ) : binaryRuns n ≤ signedWeight n := by
  obtain ⟨p, q, hp, hm⟩ := signedWeight_min n
  have h₁ := (binaryRuns_add_powerSum p 0).1
  have h₂ := (binaryRuns_add_powerSum q n).2
  rw [zero_add, hp, binaryRuns_zero] at h₁
  omega

end Cslib.BitString.SubcubePartition
