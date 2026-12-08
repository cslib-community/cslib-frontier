/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The batch lengths of the hash chain

Starting at a natural length `r₀`, floor the product of each length with `1 - κ`. Stop at the
first index with length strictly below `δ r₀`, retaining a length equal to the threshold.
The retained lengths are zero-indexed, so for `P > 0` the last one is at `P - 1`.

With `κ = (1/2 + δ)/m` this is the recurrence in the proof of Lemma 7.2 of
[OpenAI2026HamiltonianPermanent, Section 7.1]. The Lean estimates leave the parameters
explicit. For example, the last-length estimate uses `κ ≤ 3/5`, `δ ≤ 1`, and `5 ≤ δ r₀`
to absorb the loss from rounding down.

## Main definitions

* `Cslib.Probability.LampChart.Lengths.seq`: the rounded recurrence.
* `Cslib.Probability.LampChart.Lengths.stop`: the first index below the threshold.
* `Cslib.Probability.LampChart.Lengths.len`: the lengths of the retained batches, zero thereafter.

## Main results

* `Cslib.Probability.LampChart.Lengths.len_last_le`: the last retained length is at most `3 δ r₀`.
* `Cslib.Probability.LampChart.Lengths.mul_stop_sub_one_le`: the logarithmic bound on the number
  of retained batches.
* `Cslib.Probability.LampChart.Lengths.sum_seq_le` and
  `Cslib.Probability.LampChart.Lengths.sub_le_sum_seq`: upper and lower bounds on the total.
* `Cslib.Probability.LampChart.Lengths.mul_sum_sqrt_seq_le`: the square-root sum bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2,
  Section 7.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.LampChart.Lengths

variable (κ : ℝ) (r₀ : ℕ)

/-- The lengths: `s₀ = r₀` and `s_{a+1} = ⌊(1 - κ) s_a⌋`. -/
noncomputable def seq : ℕ → ℕ
  | 0 => r₀
  | a + 1 => ⌊(1 - κ) * seq a⌋₊

variable {κ r₀}

@[simp] theorem seq_zero : seq κ r₀ 0 = r₀ := by simp only [seq]

theorem seq_succ (a : ℕ) : seq κ r₀ (a + 1) = ⌊(1 - κ) * seq κ r₀ a⌋₊ := by
  simp only [seq]

theorem seq_succ_le (hκ1 : κ ≤ 1) (a : ℕ) :
    (seq κ r₀ (a + 1) : ℝ) ≤ (1 - κ) * seq κ r₀ a := by
  rw [seq_succ]
  exact Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))

theorem seq_succ_gt (a : ℕ) : (1 - κ) * seq κ r₀ a - 1 < seq κ r₀ (a + 1) := by
  rw [seq_succ]
  linarith [Nat.lt_floor_add_one ((1 - κ) * seq κ r₀ a)]

theorem seq_le_pow (hκ1 : κ ≤ 1) (a : ℕ) :
    (seq κ r₀ a : ℝ) ≤ (1 - κ) ^ a * r₀ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    exact (seq_succ_le hκ1 a).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hκ1))

private theorem seq_le (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (a : ℕ) : (seq κ r₀ a : ℝ) ≤ r₀ :=
  (seq_le_pow hκ1 a).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (by linarith) (by linarith)))

/-- While positive, the lengths decrease. -/
private theorem seq_le_sub (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (a : ℕ) : seq κ r₀ a ≤ r₀ - a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := seq_succ_le (r₀ := r₀) hκ1 a
    by_cases h0 : seq κ r₀ a = 0
    · have : seq κ r₀ (a + 1) = 0 := by
        rw [seq_succ, h0]; simp
      omega
    · have hpos : (0 : ℝ) < seq κ r₀ a := by exact_mod_cast Nat.pos_of_ne_zero h0
      have : (seq κ r₀ (a + 1) : ℝ) < seq κ r₀ a :=
        h1.trans_lt (mul_lt_of_lt_one_left hpos (sub_lt_self _ hκ0))
      have : seq κ r₀ (a + 1) < seq κ r₀ a := by exact_mod_cast this
      omega

private theorem exists_seq_lt {δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ * r₀) :
    ∃ a, (seq κ r₀ a : ℝ) < δ * r₀ :=
  ⟨r₀, by
    have := seq_le_sub (r₀ := r₀) hκ0 hκ1 r₀
    rw [Nat.sub_self, Nat.le_zero] at this
    rw [this, Nat.cast_zero]
    exact hδ⟩

open Classical in
/-- The first index whose length is below `δ r₀`, or zero if none exists. -/
noncomputable def stop (κ δ : ℝ) (r₀ : ℕ) : ℕ :=
  if h : ∃ a, (seq κ r₀ a : ℝ) < δ * r₀ then Nat.find h else 0

/-- The lengths, cut off at the stop. -/
@[expose] noncomputable def len (κ δ : ℝ) (r₀ : ℕ) (a : ℕ) : ℕ :=
  if a < stop κ δ r₀ then seq κ r₀ a else 0

variable {δ : ℝ}

section Stop

variable (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ * r₀)
include hκ0 hκ1 hδ

theorem stop_spec : (seq κ r₀ (stop κ δ r₀) : ℝ) < δ * r₀ := by
  classical
  have h := exists_seq_lt (r₀ := r₀) hκ0 hκ1 hδ
  simp only [stop, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem one_le_stop (hδ1 : δ ≤ 1) : 1 ≤ stop κ δ r₀ := by
  by_contra h
  have h0 : stop κ δ r₀ = 0 := by omega
  have := stop_spec hκ0 hκ1 hδ
  rw [h0, seq_zero] at this
  have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  nlinarith

omit hκ0 hκ1 hδ in
theorem le_seq_of_lt_stop {a : ℕ} (ha : a < stop κ δ r₀) : δ * r₀ ≤ seq κ r₀ a := by
  classical
  unfold stop at ha
  split at ha
  · exact le_of_not_gt (Nat.find_min ‹∃ a, (seq κ r₀ a : ℝ) < δ * r₀› ha)
  · exact (Nat.not_lt_zero _ ha).elim

omit hκ0 hκ1 hδ in
theorem len_of_lt {a : ℕ} (ha : a < stop κ δ r₀) : len κ δ r₀ a = seq κ r₀ a := by
  simp only [len, ha, ↓reduceIte]

omit hκ0 hκ1 hδ in
theorem le_len {a : ℕ} (ha : a < stop κ δ r₀) : δ * r₀ ≤ len κ δ r₀ a := by
  rw [len_of_lt ha]
  exact le_seq_of_lt_stop ha

omit hκ1 hδ in
/-- The last length is at most `3 δ r₀`. -/
theorem len_last_le (hκ : κ ≤ 3 / 5) (h5 : 5 ≤ δ * r₀) (hδ1 : δ ≤ 1) :
    (len κ δ r₀ (stop κ δ r₀ - 1) : ℝ) ≤ 3 * (δ * r₀) := by
  have hκ1 : κ ≤ 1 := hκ.trans (by norm_num)
  have hδ : 0 < δ * r₀ := lt_of_lt_of_le (by norm_num) h5
  have h1 := one_le_stop hκ0 hκ1 hδ hδ1
  rw [len_of_lt (by omega)]
  have h2 := seq_succ_gt (κ := κ) (r₀ := r₀) (stop κ δ r₀ - 1)
  rw [show stop κ δ r₀ - 1 + 1 = stop κ δ r₀ by omega] at h2
  have h3 := stop_spec hκ0 hκ1 hδ
  have h4 : (0 : ℝ) ≤ seq κ r₀ (stop κ δ r₀ - 1) := Nat.cast_nonneg _
  nlinarith

/-- **The number of batches**: `κ (P - 1) ≤ log (1/δ)`. -/
theorem mul_stop_sub_one_le (hδ1 : δ ≤ 1) :
    κ * ((stop κ δ r₀ : ℝ) - 1) ≤ Real.log (1 / δ) := by
  have h1 := one_le_stop hκ0 hκ1 hδ hδ1
  have hlt : stop κ δ r₀ - 1 < stop κ δ r₀ := by omega
  have h2 := le_seq_of_lt_stop hlt
  have h3 := seq_le_pow (r₀ := r₀) hκ1 (stop κ δ r₀ - 1)
  have hδ0 : 0 < δ := pos_of_mul_pos_left hδ (Nat.cast_nonneg _)
  have hr : (0 : ℝ) < r₀ := pos_of_mul_pos_right hδ hδ0.le
  have h4 : δ ≤ (1 - κ) ^ (stop κ δ r₀ - 1) := le_of_mul_le_mul_right (h2.trans h3) hr
  have h5 : (1 - κ) ^ (stop κ δ r₀ - 1) ≤ Real.exp (-κ * (stop κ δ r₀ - 1 : ℕ)) := by
    rw [show -κ * ((stop κ δ r₀ - 1 : ℕ) : ℝ) = (stop κ δ r₀ - 1 : ℕ) * (-κ) by ring,
      Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-κ)]) _
  have h6 : Real.log δ ≤ -κ * (stop κ δ r₀ - 1 : ℕ) := by
    rw [← Real.log_exp (-κ * _)]
    exact Real.log_le_log hδ0 (h4.trans h5)
  rw [one_div, Real.log_inv]
  push_cast [h1] at h6
  linarith

end Stop

theorem len_le (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (a : ℕ) : (len κ δ r₀ a : ℝ) ≤ r₀ := by
  unfold len
  split_ifs
  · exact seq_le hκ0 hκ1 a
  · simp

/-- The sum of the lengths up to the stop, as a sum over `range`. -/
theorem sum_len (P : ℕ) (f : ℕ → ℝ) (hP : P = stop κ δ r₀) :
    ∑ a : Fin P, f (len κ δ r₀ a) = ∑ a ∈ range P, f (seq κ r₀ a) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => f (len κ δ r₀ a))]
  exact sum_congr rfl fun a ha => by
    rw [len_of_lt (hP ▸ mem_range.1 ha)]

/-- A finite sum bounded termwise by a geometric progression. -/
private theorem mul_sum_le_of_le_geom {f : ℕ → ℝ} {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hB : 0 ≤ B) (P : ℕ) (hf : ∀ a ∈ range P, f a ≤ q ^ a * B) :
    (1 - q) * ∑ a ∈ range P, f a ≤ B := by
  calc
    _ ≤ (1 - q) * ∑ a ∈ range P, q ^ a * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum hf) (sub_nonneg.mpr hq1)
    _ = (1 - q ^ P) * B := by rw [← sum_mul, ← mul_assoc, mul_neg_geom_sum]
    _ ≤ B := mul_le_of_le_one_left hB (sub_le_self _ (pow_nonneg hq0 _))

/-- The geometric upper bound on total length. -/
theorem sum_seq_le (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : ℕ) :
    κ * ∑ a ∈ range P, (seq κ r₀ a : ℝ) ≤ r₀ := by
  simpa only [sub_sub_cancel] using mul_sum_le_of_le_geom (sub_nonneg.mpr hκ1)
    (sub_le_self _ hκ0) (Nat.cast_nonneg r₀) P (fun a _ => seq_le_pow hκ1 a)

/-- A lower bound on the total length accounting for floor losses. In the batch-schedule
construction for #8623, this bounds the typical-report list size by controlling the term
`P + S - (1/2 - δ/4) R`, where `R` is the total length. -/
theorem sub_le_sum_seq (hκ0 : 0 ≤ κ) (P : ℕ) :
    (r₀ : ℝ) - seq κ r₀ (P - 1) - P ≤ κ * ∑ a ∈ range P, (seq κ r₀ a : ℝ) := by
  have htel : ∑ a ∈ range (P - 1), ((seq κ r₀ a : ℝ) - seq κ r₀ (a + 1)) =
      r₀ - seq κ r₀ (P - 1) := by
    rw [Finset.sum_range_sub' (fun a => (seq κ r₀ a : ℝ)), seq_zero]
  have hstep : ∑ a ∈ range (P - 1), ((seq κ r₀ a : ℝ) - seq κ r₀ (a + 1)) ≤
      ∑ a ∈ range (P - 1), (κ * seq κ r₀ a + 1) :=
    sum_le_sum fun a _ => by linarith [seq_succ_gt (κ := κ) (r₀ := r₀) a]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at hstep
  have hmono : ∑ a ∈ range (P - 1), (seq κ r₀ a : ℝ) ≤ ∑ a ∈ range P, (seq κ r₀ a : ℝ) :=
    sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_range.2 ((mem_range.1 hx).trans_le (Nat.sub_le P 1)))
      fun _ _ _ => Nat.cast_nonneg _
  have hP : ((P - 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast Nat.sub_le P 1
  nlinarith

/-- The scaled square-root sum is at most `2 √r₀`. -/
theorem mul_sum_sqrt_seq_le (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : ℕ) :
    κ * ∑ a ∈ range P, √(seq κ r₀ a : ℝ) ≤ 2 * √(r₀ : ℝ) := by
  let q := √(1 - κ)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = 1 - κ := Real.sq_sqrt (sub_nonneg.mpr hκ1)
  have hq : κ / 2 ≤ 1 - q := by nlinarith only [hqq, sq_nonneg (q - 1)]
  have hq1 : q ≤ 1 := by linarith
  have hstep (a : ℕ) : √(seq κ r₀ a : ℝ) ≤ q ^ a * √(r₀ : ℝ) := by
    refine (Real.sqrt_le_sqrt (seq_le_pow hκ1 a)).trans_eq ?_
    rw [Real.sqrt_mul (pow_nonneg (sub_nonneg.mpr hκ1) _), ← hqq, ← pow_mul,
      mul_comm 2 a, pow_mul, Real.sqrt_sq (pow_nonneg hq0 _)]
  have hsum := mul_sum_le_of_le_geom hq0 hq1 (Real.sqrt_nonneg _) P (fun a _ => hstep a)
  have hsum0 : 0 ≤ ∑ a ∈ range P, √(seq κ r₀ a : ℝ) := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h := (mul_le_mul_of_nonneg_right hq hsum0).trans hsum
  linarith only [h]

end Cslib.Probability.LampChart.Lengths
