/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Lattice.Nat

/-!
# Binary runs and signed powers of two

Adding a power of two flips a contiguous block of bits. The number of maximal
runs of ones therefore changes by at most one. Applying this first to the
positive terms and then to the negative terms of a representation gives a lower
bound on its length.

## Main definitions

* `Nat.binaryRuns` counts the maximal runs of ones.
* `Nat.signedWeight` is the minimum length of a sum of signed powers of two.

## Main results

* `Nat.exists_signedWeight` and `Nat.signedWeight_le` characterize `Nat.signedWeight` via
  witnessing positive and negative exponent lists.
* `Nat.binaryRuns_le_signedWeight` bounds the number of runs by the signed weight.
* `Nat.signedWeight_add_le`, `Nat.signedWeight_sub_le`, and `Nat.signedWeight_shift_le` give
  subadditivity and a two-bit rounding bound for shifted natural numbers.
-/

public section

namespace Nat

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

private theorem binaryRuns_add_powerSum (xs : List ℕ) (n : ℕ) :
    binaryRuns (n + (xs.map (2 ^ ·)).sum) ≤ binaryRuns n + xs.length ∧
    binaryRuns n ≤ binaryRuns (n + (xs.map (2 ^ ·)).sum) + xs.length := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    rw [List.map_cons, List.sum_cons, add_comm (2 ^ k), ← add_assoc, List.length_cons]
    have := binaryRuns_add_pow (n + (xs.map (2 ^ ·)).sum) k
    omega

/-- Minimum number of powers of two, each with either sign and a nonnegative
exponent, whose sum is `n`. The two lists store the exponents of positive and
negative terms respectively. -/
@[expose] noncomputable def signedWeight (n : ℕ) : ℕ :=
  sInf {k | ∃ p q : List ℕ,
    (p.map (2 ^ ·)).sum = n + (q.map (2 ^ ·)).sum ∧ p.length + q.length = k}

/-- Every natural number has a signed power-of-two representation achieving `signedWeight n`. -/
theorem exists_signedWeight (n : ℕ) :
    ∃ p q : List ℕ, (p.map (2 ^ ·)).sum = n + (q.map (2 ^ ·)).sum ∧
      p.length + q.length = signedWeight n :=
  Nat.sInf_mem (s := {k | ∃ p q : List ℕ,
    (p.map (2 ^ ·)).sum = n + (q.map (2 ^ ·)).sum ∧ p.length + q.length = k})
    ⟨n, List.replicate n 0, [], by simp⟩

/-- Any signed power-of-two representation bounds `signedWeight n` from above. -/
theorem signedWeight_le {n : ℕ} {p q : List ℕ}
    (h : (p.map (2 ^ ·)).sum = n + (q.map (2 ^ ·)).sum) :
    signedWeight n ≤ p.length + q.length :=
  Nat.sInf_le (s := {k | ∃ p q : List ℕ,
    (p.map (2 ^ ·)).sum = n + (q.map (2 ^ ·)).sum ∧ p.length + q.length = k}) ⟨p, q, h, rfl⟩

/-- The empty representation has weight zero. -/
@[simp] theorem signedWeight_zero : signedWeight 0 = 0 :=
  Nat.eq_zero_of_le_zero (signedWeight_le (p := []) (q := []) rfl)

/-- A power of two needs at most one term. -/
theorem signedWeight_pow_le (k : ℕ) : signedWeight (2 ^ k) ≤ 1 :=
  signedWeight_le (p := [k]) (q := []) (by simp)

/-- Concatenating the positive and negative lists gives a representation of a sum. -/
theorem signedWeight_add_le (m n : ℕ) :
    signedWeight (m + n) ≤ signedWeight m + signedWeight n := by
  obtain ⟨p, q, hp, hm⟩ := exists_signedWeight m
  obtain ⟨r, s, hr, hn⟩ := exists_signedWeight n
  have he : ((p ++ r).map (2 ^ ·)).sum = m + n + ((q ++ s).map (2 ^ ·)).sum := by
    simp only [List.map_append, List.sum_append]
    omega
  have := signedWeight_le he
  rw [List.length_append, List.length_append] at this
  omega

/-- Reversing the signs of the second representation gives a difference. -/
theorem signedWeight_sub_le (m n : ℕ) :
    signedWeight (m - n) ≤ signedWeight m + signedWeight n := by
  by_cases h : m ≤ n
  · simp [Nat.sub_eq_zero_of_le h]
  obtain ⟨p, q, hp, hm⟩ := exists_signedWeight m
  obtain ⟨r, s, hr, hn⟩ := exists_signedWeight n
  have he : ((p ++ s).map (2 ^ ·)).sum = m - n + ((q ++ r).map (2 ^ ·)).sum := by
    simp only [List.map_append, List.sum_append]
    omega
  have := signedWeight_le he
  rw [List.length_append, List.length_append] at this
  omega

/-- Rounding two bits at a time bounds the signed weight of a shifted `m`-bit number
by `m / 2 + 1`. -/
theorem signedWeight_shift_le {m n : ℕ} (k : ℕ) (h : n ≤ 2 ^ m) :
    signedWeight (n * 2 ^ k) ≤ m / 2 + 1 := by
  have digit (j r : ℕ) (hr : r ≤ 2) : signedWeight (r * 2 ^ j) ≤ 1 := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · simp
    · simpa using signedWeight_pow_le j
    · rw [← Nat.pow_succ']
      exact signedWeight_pow_le _
  induction m using Nat.strong_induction_on generalizing n k with
  | ind m ih =>
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm
    · exact digit k n (by omega)
    · exact digit k n h
    · have hm' : m - 2 + 2 = m := by omega
      rw [← hm', Nat.pow_add] at h
      have block (a : ℕ) (ha : a ≤ 2 ^ (m - 2)) :
          signedWeight (4 * a * 2 ^ k) ≤ (m - 2) / 2 + 1 := by
        rw [Nat.mul_comm 4, Nat.mul_assoc, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]
        exact ih (m - 2) (by omega) _ ha
      by_cases hr : n % 4 ≤ 2
      · rw [show n = 4 * (n / 4) + n % 4 by omega, Nat.add_mul]
        exact (signedWeight_add_le ..).trans
          ((Nat.add_le_add (block (n / 4) (by omega)) (digit k _ hr)).trans (by omega))
      · rw [show n = 4 * (n / 4 + 1) - 1 by omega, Nat.sub_mul, Nat.one_mul]
        exact (signedWeight_sub_le ..).trans
          ((Nat.add_le_add (block (n / 4 + 1) (by omega)) (signedWeight_pow_le k)).trans
            (by omega))

/-- Adding all positive terms and then removing all negative terms changes
the number of runs by at most the length of the representation. -/
theorem binaryRuns_le_signedWeight (n : ℕ) : binaryRuns n ≤ signedWeight n := by
  obtain ⟨p, q, hp, hm⟩ := exists_signedWeight n
  have h₁ := (binaryRuns_add_powerSum p 0).1
  have h₂ := (binaryRuns_add_powerSum q n).2
  rw [zero_add, hp, binaryRuns_zero] at h₁
  omega

end Nat
