/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Algorithm
public import CslibFrontier.GameTheory.Network.IMM.Probe
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed probe controlling the tail of the IMM sampling length
-/

public section

namespace Cslib.GameTheory.Network.IMM

/-- Fix the first probe that reaches the analysis threshold, or the last available
probe if that threshold is out of reach. The index is independent of the tape. -/
theorem exists_cutoff {n : ℕ} {q : ℝ} (hn : 2 ≤ n) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ j : ℕ, j ≤ rounds n ∧ (2 : ℝ) ^ j * q ≤ 64 ∧
      ((j = rounds n ∧ (n : ℝ) * q ≤ 128) ∨ (0 < j ∧ 16 ≤ (2 : ℝ) ^ j * q)) := by
  rcases lt_or_ge ((2 : ℝ) ^ rounds n * q) 16 with h | h
  · refine ⟨rounds n, le_rfl, by linarith, .inl ⟨rfl, ?_⟩⟩
    have h1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    have hpow : (n : ℝ) < 2 ^ (rounds n + 2) := by
      rw [show rounds n + 2 = (Nat.log 2 n).succ by unfold rounds; omega]
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_add] at hpow
    linarith only [h, mul_lt_mul_of_pos_right hpow hq]
  obtain ⟨j, hj, hjq, hmin⟩ := Nat.exists_least_le
    (P := fun i => 16 ≤ (2 : ℝ) ^ i * q) h
  obtain _ | j := j
  · rw [pow_zero, one_mul] at hjq
    linarith
  refine ⟨j + 1, hj, ?_, .inr ⟨Nat.succ_pos _, hjq⟩⟩
  rw [pow_succ]
  linarith only [lt_of_not_ge (hmin j (Nat.lt_succ_self _))]

/-- At the fixed probe, failure to pass the test forces a lower-tail deviation
whose Chernoff exponent is at least the prescribed logarithmic parameter. -/
theorem delay_threshold (P : Schedule) {i : ℕ} {q A c : ℝ} (hd : 0 < P.d)
    (hd' : P.d ≤ 2) (hb : P.pilot = probeScale A P.d) (hA : 0 < A) (hi : 0 < i)
    (hq : 16 ≤ (2 : ℝ) ^ i * q)
    (hfail : (1 - Real.exp (-1)) * c / ((1 + P.d) * P.probe i) < 1 / (2 : ℝ) ^ i) :
    A ≤ (P.probe i : ℝ) * q * ((P.d / (1 + P.d)) ^ 2 / 2) ∧
      c ≤ (1 - P.d / (1 + P.d)) * ((P.probe i : ℝ) * q) := by
  have hb0 : 0 < P.pilot := by rw [hb, probeScale]; positivity
  have ht : P.pilot * 2 ^ i < P.probe i := by
    rw [Schedule.probe, ite_eq_right hi.ne', Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have ht0 : 0 < (P.probe i : ℝ) := lt_trans (by positivity) ht
  have hs : (1 + P.d) ^ 2 ≤ 9 := by nlinarith
  constructor
  · have hq0 : 0 < q := pos_of_mul_pos_right (by linarith only [hq] :
      0 < (2 : ℝ) ^ i * q) (by positivity)
    have hmul : P.pilot * 16 ≤ (P.probe i : ℝ) * q := calc
      _ ≤ P.pilot * (2 ^ i * q) := mul_le_mul_of_nonneg_left hq hb0.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.le hq0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hmul (by positivity))
    rw [hb, probeScale]
    field_simp
    linarith
  · have ha : 3 / 5 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_neg_one_lt_d9]
    have ha0 : 0 < 1 - Real.exp (-1) := by linarith
    have hs' : (1 + P.d) ^ 2 ≤ (1 - Real.exp (-1)) * ((2 : ℝ) ^ i * q) :=
      hs.trans ((show (9 : ℝ) ≤ 3 / 5 * 16 by norm_num).trans
        (mul_le_mul ha hq (by norm_num) ha0.le))
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hfail
    rw [show 1 - P.d / (1 + P.d) = 1 / (1 + P.d) by field_simp; ring,
      one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (1 - Real.exp (-1)) * 2 ^ i by positivity)
    linarith only [mul_le_mul_of_nonneg_right hfail.le (show 0 ≤ 1 + P.d by positivity),
      mul_le_mul_of_nonneg_right hs' ht0.le]

open Finset

variable (P : Schedule)

/-- Tape capacity for paths that stop by probe `j` with lower bound at least `1 / z`. -/
@[expose] noncomputable def Schedule.cap (z : ℝ) (j : ℕ) : ℕ :=
  max (P.probe j) (⌊P.target * z⌋₊ + 1)

/-- The full horizon corresponds to a lower bound of one vertex. -/
theorem Schedule.horizon_eq_cap (n : ℕ) : P.horizon n = P.cap n (rounds n) := by
  simp [horizon, cap, div_eq_mul_inv]

/-- Passing the test at any index bounds the length even if an earlier probe succeeded. -/
theorem Schedule.length_le_cap {V : Type*} [DecidableEq V] [Fintype V] {N : ℕ}
    (xs : List V) (k : ℕ) (ω : Fin N → Finset V) {j : ℕ}
    (hb : 0 ≤ P.pilot) (hf : 0 ≤ P.target) (hi : 0 < j)
    (hj : j ≤ rounds (Fintype.card V)) (pass : 1 / (2 : ℝ) ^ j ≤ P.estimate xs k ω j) :
    P.length xs k ω ≤ P.cap (2 ^ j) j := by
  have hstop := P.stop_le_of_pass xs k ω hi hj pass
  have hpass : 0 < P.stop xs k ω ∧
      1 / (2 : ℝ) ^ P.stop xs k ω ≤ P.estimate xs k ω (P.stop xs k ω) := by
    rcases hstop.eq_or_lt with heq | hlt
    · rw [heq]
      exact ⟨hi, pass⟩
    · exact P.stop_pass xs k ω (hlt.trans_le hj)
  have hbound : 1 / (2 : ℝ) ^ j ≤ P.lower xs k ω := by
    simp only [lower, ite_eq_left hpass]
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hstop)) hpass.2
  refine max_le_max (P.probe_mono hb hstop) (Nat.add_le_add_right (Nat.floor_mono ?_) _)
  simpa only [one_div, div_inv_eq_mul] using
    div_le_div_of_nonneg_left hf (by positivity) hbound

/-- Cumulative number of records processed, including the full final prefix and
the prefixes revisited by the first `j` probes. Integer rounding is included. -/
theorem Schedule.cap_size {K z : ℝ} {j : ℕ} (hb : 0 ≤ P.pilot) (hf : 0 ≤ P.target)
    (hK : 1 ≤ 2 * K) (hB : P.pilot ≤ 64 * K) (hF : P.target ≤ 64 * K)
    (hz : (2 : ℝ) ^ j ≤ z) :
    (P.cap z j : ℝ) + ∑ i ∈ range (j + 1), (P.probe i : ℝ) ≤ 256 * K * z := by
  have hK0 : 0 < K := by linarith
  have hround {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 64 * K) (hy : 1 ≤ y) :
      ((⌊x * y⌋₊ + 1 : ℕ) : ℝ) ≤ 66 * K * y := by
    rw [Nat.cast_add_one]
    have hy0 : 0 ≤ y := zero_le_one.trans hy
    linarith only [Nat.floor_le (mul_nonneg hx hy0), mul_le_mul_of_nonneg_right hx' hy0,
      hK.trans (le_mul_of_one_le_right (by positivity) hy)]
  have hprobe (i : ℕ) : (P.probe i : ℝ) ≤ 66 * K * 2 ^ i := by
    rw [probe]
    split
    · simp only [Nat.cast_zero]
      positivity
    · exact hround hb hB (one_le_pow₀ (by norm_num))
  have hcap : (P.cap z j : ℝ) ≤ 66 * K * z := by
    rw [cap, Nat.cast_max]
    exact max_le ((hprobe j).trans (mul_le_mul_of_nonneg_left hz (by positivity)))
      (hround hf hF ((one_le_pow₀ (by norm_num)).trans hz))
  refine le_trans (add_le_add hcap (sum_le_sum fun i _ => hprobe i)) ?_
  rw [← mul_sum]
  have hsum := geom_sum_mul (2 : ℝ) (j + 1)
  rw [pow_succ] at hsum
  linarith only [congrArg (K * ·) hsum, mul_le_mul_of_nonneg_left hz hK0.le,
    mul_pos hK0 (show 0 < (2 : ℝ) ^ j by positivity), hK0]

end Cslib.GameTheory.Network.IMM
