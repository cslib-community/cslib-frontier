/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Floors
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.NoiseDecay
import CslibFrontier.Tactic.SumRing

/-!
# Dyadic mean, preloss and false-event moment payments

The floor has base 1/1024 and capacities dominate 2^(64*dyadicSlack). These elementary
finite-sum estimates absorb factor-28 propagation and growing mean envelopes without a
row-width or horizon factor. The capacity comparison bounds numerical denominators only;
it supplies no monotonicity of compression outputs or events.
-/

public section

namespace Cslib.RowCompression

open Finset
open scoped BigOperators

/-- Capacity exponent 64 absorbs the inverse floor and fourth powers of mean growth
with slope seven, leaving at least fourth powers of 1/64 decay. -/
lemma mean_schedule_term {η M ε : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (d : ℕ) :
    ((2 + 256 * M / (η * (1 / 1024) ^ d)) / (2 : ℝ) ^ (64 * d)) * (ε * 128 ^ d) ^ 4 ≤
      (2 + 256 * M / η) * ε ^ 4 * ((1 / 64 : ℝ) ^ d) ^ 4 := by
  have h1 : (((2 : ℝ) ^ 36)⁻¹) ^ d ≤ (((2 : ℝ) ^ 24)⁻¹) ^ d :=
    pow_le_pow_left₀ (by positivity) (by norm_num) d
  have h2 : (((2 : ℝ) ^ 26)⁻¹) ^ d ≤ (((2 : ℝ) ^ 24)⁻¹) ^ d :=
    pow_le_pow_left₀ (by positivity) (by norm_num) d
  have hid : ((2 + 256 * M / (η * (1 / 1024) ^ d)) / (2 : ℝ) ^ (64 * d)) * (ε * 128 ^ d) ^ 4 =
      ε ^ 4 * (2 * (((2 : ℝ) ^ 36)⁻¹) ^ d + (256 * M / η) * (((2 : ℝ) ^ 26)⁻¹) ^ d) := by
    rw [mul_pow, pow_right_comm (128 : ℝ), pow_mul (2 : ℝ),
      show ((2 : ℝ) ^ 36)⁻¹ = (128 : ℝ) ^ 4 / (2 : ℝ) ^ 64 by norm_num,
      show ((2 : ℝ) ^ 26)⁻¹ = (128 : ℝ) ^ 4 / ((2 : ℝ) ^ 64 * (1 / 1024)) by norm_num,
      div_pow (128 ^ 4 : ℝ), div_pow (128 ^ 4 : ℝ), mul_pow (2 ^ 64 : ℝ)]
    ring
  rw [hid, pow_right_comm (1 / 64 : ℝ),
    show ((1 / 64 : ℝ) ^ 4) = ((2 : ℝ) ^ 24)⁻¹ by norm_num]
  calc _ ≤ ε ^ 4 * (2 * (((2 : ℝ) ^ 24)⁻¹) ^ d + (256 * M / η) * (((2 : ℝ) ^ 24)⁻¹) ^ d) := by
        gcongr
    _ = _ := by ring

/-- A slope-one prefix mean envelope pays for the actual factor-28 tail propagation.
This deliberately coarse estimate has no horizon or row-width factor. -/
lemma mean_tail_growth {ε : ℝ} (hε : 0 ≤ ε) (m j : ℕ) (hj : j < m)
    (e : ℕ → ℝ) (he : ∀ i, j ≤ i → i < m → e i ≤ ε * 2 ^ dyadicSlack m i) :
    ∑ i ∈ Ico j m, (28 : ℝ) ^ (m - i) * e i ≤ ε * 128 ^ dyadicSlack m j := by
  let d := dyadicSlack m j
  have hrem : m - j ≤ d := sub_le_dyadicSlack m j
  have hd : (m - j : ℕ) ≤ 2 ^ d := hrem.trans Nat.lt_two_pow_self.le
  have ht (i : ℕ) (hi : i ∈ Ico j m) : (28 : ℝ) ^ (m - i) * e i ≤ ε * 64 ^ d := by
    obtain ⟨hji, him⟩ := mem_Ico.mp hi
    have hr : (28 : ℝ) ^ (m - i) ≤ 32 ^ d :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : (2 : ℝ) ^ dyadicSlack m i ≤ 2 ^ d :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) (by omega))
    refine (mul_le_mul_of_nonneg_left (he i hji him) (by positivity)).trans ?_
    refine (mul_le_mul hr (mul_le_mul_of_nonneg_left h2 hε) (by positivity)
      (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← mul_pow]
    norm_num
  calc
    _ ≤ ∑ _i ∈ Ico j m, ε * 64 ^ d := sum_le_sum ht
    _ = (m - j : ℕ) * (ε * 64 ^ d) := by simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ d * (ε * 64 ^ d) := mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
      (by positivity)
    _ = ε * 128 ^ d := by
      rw [mul_left_comm, ← mul_pow]
      norm_num

/-- The concrete floor/capacity/mean schedule supplies a summable fourth-moment budget,
with no convergence premise or configurable floor framework. -/
lemma mean_schedule_budget {η M ε : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (m j : ℕ) :
    ((2 + 256 * M / dyadicFloor η m j) / ((2 : ℝ) ^ (64 * dyadicSlack m j))) *
      (ε * 128 ^ dyadicSlack m j) ^ 4 ≤
      (2 + 256 * M / η) * ε ^ 4 * ((1 / 64 : ℝ) ^ dyadicSlack m j) ^ 4 :=
  mean_schedule_term hη hM _

/-- The actual false-first-overflow charge is summable with slope-one prefix budgets. -/
lemma false_schedule_identity (η ε : ℝ) (d : ℕ) :
    (ε * 2 ^ d) ^ 4 / ((2 : ℝ) ^ (64 * d) * (η * (1 / 1024) ^ d) ^ 4) =
      ε ^ 4 / η ^ 4 * (1 / 1048576 : ℝ) ^ d := by
  rw [mul_pow, mul_pow, pow_right_comm (2 : ℝ), pow_right_comm (1 / 1024 : ℝ), pow_mul (2 : ℝ),
    mul_left_comm (((2 : ℝ) ^ 64) ^ d), ← mul_pow,
    show (2 : ℝ) ^ 64 * (1 / 1024) ^ 4 = (2 : ℝ) ^ 24 by norm_num,
    show (1 / 1048576 : ℝ) = (2 : ℝ) ^ 4 / (2 : ℝ) ^ 24 by norm_num, div_pow]
  ring

lemma false_schedule_sum {η ε R K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (m : ℕ) :
    ∑ i ∈ range m, (64 * K * R ^ 4 / ((2 : ℝ) ^ (64 * dyadicSlack m i) * dyadicFloor η m i ^ 4)) *
      (ε * 2 ^ dyadicSlack m i) ^ 4 ≤ 64 * K * R ^ 4 / η ^ 4 * ε ^ 4 / 63 := by
  have hs := sum_propagation_mul_dyadic_decay_le (C := 1) (q := (1 / 64 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m
  norm_num only [one_pow, one_mul,
    show (1 : ℝ) * (1 / 64) / (1 - 1 * (1 / 64)) = 1 / 63 by norm_num] at hs
  calc
    _ = (64 * K * R ^ 4 / η ^ 4 * ε ^ 4) * ∑ i ∈ range m, (1 / 1048576 : ℝ) ^ dyadicSlack m i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [dyadicFloor]
      calc
        _ = (64 * K * R ^ 4) * ((ε * 2 ^ dyadicSlack m i) ^ 4 /
          ((2 : ℝ) ^ (64 * dyadicSlack m i) * (η * (1 / 1024) ^ dyadicSlack m i) ^ 4)) := by ring
        _ = _ := by
          rw [false_schedule_identity]
          ring
    _ ≤ (64 * K * R ^ 4 / η ^ 4 * ε ^ 4) * (1 / 63) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ =>
        pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans hs) (by positivity)
    _ = _ := by ring

/-- The weighted preloss budget has no horizon factor. -/
lemma pre_schedule_sum {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (m : ℕ) :
    ∑ i ∈ range m, dyadicFloor η m i * (ε * 2 ^ dyadicSlack m i) ≤ η * ε / 511 := by
  have hs := sum_propagation_mul_dyadic_decay_le (C := 1) (q := (1 / 512 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m
  norm_num only [one_pow, one_mul,
    show (1 : ℝ) * (1 / 512) / (1 - 1 * (1 / 512)) = 1 / 511 by norm_num] at hs
  calc
    _ = η * ε * ∑ i ∈ range m, (1 / 512 : ℝ) ^ dyadicSlack m i := by
      sum_ring [dyadicFloor, show (1 / 512 : ℝ) = (1 / 1024) * 2 by norm_num, mul_pow]
    _ ≤ η * ε * (1 / 511) := mul_le_mul_of_nonneg_left hs (mul_nonneg hη hε)
    _ = _ := by ring

/-- A larger actual capacity lowers the numerical false-event charge. No comparison
between outputs of different compression schedules is used. -/
lemma false_schedule_sum_capacity {η ε R K : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (m : ℕ) (n : ℕ → ℕ) (hn : ∀ i < m, 2 ^ (64 * dyadicSlack m i) ≤ n i) :
    ∑ i ∈ range m, (64 * K * R ^ 4 / ((n i : ℝ) * dyadicFloor η m i ^ 4)) *
      (ε * 2 ^ dyadicSlack m i) ^ 4 ≤ 64 * K * R ^ 4 / η ^ 4 * ε ^ 4 / 63 := by
  refine (sum_le_sum fun i hi => ?_).trans (false_schedule_sum hη hK m)
  have hni : ((2 : ℝ) ^ (64 * dyadicSlack m i)) ≤ n i := mod_cast hn i (mem_range.mp hi)
  gcongr

end Cslib.RowCompression
