/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.Params
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Quadratic `O(N² / (log N)²)` Asymptotic Term Bounds for Four-Russians Edit Distance

Isolates the real-logarithm term bounds for `subquadraticEditDistSteps` above `Subquadratic.Params`,
compiling in parallel with the Word-RAM program execution proofs:

* `exp_one_le_four`: elementary real-exponential bound `Real.exp 1 ≤ 4`.
* `blockGridTerm_le_div_log_sq`, `remainderTerm_le_div_log_sq`, `linearTerm_le_div_log_sq`:
  per-term `O(N² / (log N)²)` bounds assembled in `SubquadraticEditDistance`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.exp_one_le_four`
* `Cslib.Algorithms.WordRAM.EditDistance.blockGridTerm_le_div_log_sq`
* `Cslib.Algorithms.WordRAM.EditDistance.remainderTerm_le_div_log_sq`
* `Cslib.Algorithms.WordRAM.EditDistance.linearTerm_le_div_log_sq`
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open FourRussiansTiling

/-- Elementary upper bound `(Real.log x) ^ k ≤ k ^ k * x` for `k ≥ 1` and `x ≥ 1`. -/
private theorem log_pow_le_nat (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ k ≤ (k : ℝ) ^ k * x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : Real.log x / (k : ℝ) ≤ Real.exp (Real.log x / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (Real.log x / (k : ℝ))]
  have hpow : (Real.log x / (k : ℝ)) ^ k ≤ (Real.exp (Real.log x / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (div_nonneg hlog_nn hk_pos.le) h1 k
  have hexp : (Real.exp (Real.log x / (k : ℝ))) ^ k = x := by
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk_pos.ne', Real.exp_log (by linarith)]
  rw [hexp, div_pow, div_le_iff₀ (pow_pos hk_pos k)] at hpow
  linarith

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa only [Real.log_exp] using Real.log_le_log (by positivity) hexp

/-- Elementary bound `Real.exp 1 ≤ 4`. -/
theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-1 / 2 : ℝ)
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hinv] at h
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    have h2' := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h2'
    linarith
  nlinarith

/-- Two-sided logarithmic comparison for `blockSize σ m n` when `max m n ≥ 4`. -/
private theorem blockSize_log_bounds {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    let b := alphabetBits σ
    let t := blockSize σ m n
    Real.log (N : ℝ) ≤ 8 * (b : ℝ) * (t : ℝ) ∧ (t : ℝ) ≤ 6 * Real.log (N : ℝ) := by
  intro N b t
  have hb_pos : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hmN : m ≤ N := le_max_left m n
  have hnN : n ≤ N := le_max_right m n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  set lg := Nat.log 2 (m + n + 2)
  have hlg_le : lg + 1 ≤ 8 * b * t := by
    have hdiv_mod := Nat.div_add_mod lg (4 * b)
    have hmod_lt := Nat.mod_lt lg (show 0 < 4 * b by omega)
    have hmul : 4 * b * (lg / (4 * b)) ≤ 4 * b * t := Nat.mul_le_mul_left _ (le_max_right 1 _)
    have ht_pos : 1 ≤ t := blockSize_pos σ m n
    nlinarith
  have hpow_gt : m + n + 2 < 2 ^ (lg + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (m + n + 2)
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (lg + 1) := by
    have hle : N ≤ 2 ^ (lg + 1) := by omega
    exact_mod_cast hle
  refine ⟨?_, ?_⟩
  · have hle1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (lg + 1)) :=
      Real.log_le_log hN_pos hN_le_pow
    rw [Real.log_pow] at hle1
    have hlog2 := log_two_le_one
    cast_nlinarith [hlg_le]
  · have hpow_le : 2 ^ t ≤ m + n + 2 :=
      (Nat.pow_le_pow_right (by decide) (blockSize_le_log σ m n)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hpow_le_4N : (2 : ℝ) ^ t ≤ 4 * (N : ℝ) := by
      have : 2 ^ t ≤ 4 * N := by omega
      exact_mod_cast this
    have h1 : (t : ℝ) * Real.log 2 ≤ Real.log (4 * (N : ℝ)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le_4N
    have h4N : Real.log (4 * (N : ℝ)) = Real.log 4 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    have hlog4 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN4_r
    have hhalf := half_le_log_two
    nlinarith

private theorem le_div_log_sq_of_ge_four {N : ℕ} (hN4 : 4 ≤ N) :
    (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (Real.log_pos hN1)
  have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
    have h := log_pow_le_nat 2 (by decide) hN1.le
    norm_num at h
    exact h
  rw [le_div_iff₀ hlog2_pos]
  nlinarith

/-- `O(N² / (log N)²)` bound on the `P × Q` block-lookup term of `subquadraticEditDistSteps`. -/
theorem blockGridTerm_le_div_log_sq {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    let b := alphabetBits σ
    let t := blockSize σ m n
    (19 : ℝ) * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) ≤
      (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  intro N b t
  have hlog_le : Real.log (N : ℝ) ≤ 8 * (b : ℝ) * (t : ℝ) := (blockSize_log_bounds hN4).1
  have hN_div : (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := le_div_log_sq_of_ge_four hN4
  have hmN : m ≤ N := le_max_left m n
  have hnN : n ≤ N := le_max_right m n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hm_div : ((m / t : ℕ) : ℝ) ≤ (N : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos_r]
    exact_mod_cast (Nat.div_mul_le_self m t).trans hmN
  have hQ_le : (colBlocks t n : ℝ) ≤ (N : ℝ) / (t : ℝ) + 1 := by
    have hnat : colBlocks t n ≤ n / t + 1 := by
      unfold colBlocks
      have h2 := Nat.div_le_div_right (c := t) (show n + t - 1 ≤ n + t by omega)
      rwa [Nat.add_div_right n ht_pos] at h2
    have hndiv : ((n / t : ℕ) : ℝ) ≤ (N : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ ht_pos_r]
      exact_mod_cast (Nat.div_mul_le_self n t).trans hnN
    cast_linarith [hnat]
  have hstep1 : (19 : ℝ) * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) ≤
      19 * ((N : ℝ) / (t : ℝ)) * ((N : ℝ) / (t : ℝ) + 1) := by gcongr
  have hinv : 1 / (t : ℝ) ≤ 8 * (b : ℝ) / Real.log (N : ℝ) := by
    rw [div_le_div_iff₀ ht_pos_r hlog_pos]
    linarith
  have hNsq_div : (N : ℝ) ^ 2 / (t : ℝ) ^ 2 ≤
      64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinv 2) (sq_nonneg (N : ℝ))
    linarith [show (N : ℝ) ^ 2 * (1 / (t : ℝ)) ^ 2 = (N : ℝ) ^ 2 / (t : ℝ) ^ 2 by ring,
      show (N : ℝ) ^ 2 * (8 * (b : ℝ) / Real.log (N : ℝ)) ^ 2 =
        64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by ring]
  have hNt : (N : ℝ) / (t : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le (by exact_mod_cast ht_pos)
  linarith [show (19 : ℝ) * ((N : ℝ) / (t : ℝ)) * ((N : ℝ) / (t : ℝ) + 1) =
      19 * ((N : ℝ) ^ 2 / (t : ℝ) ^ 2) + 19 * ((N : ℝ) / (t : ℝ)) by ring,
    show (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 =
      19 * (64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
        19 * (4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) by ring]

/-- `O(N² / (log N)²)` bound on the `< t` remainder-row term of `subquadraticEditDistSteps`. -/
theorem remainderTerm_le_div_log_sq {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    (21 : ℝ) * (blockSize σ m n : ℝ) * (n : ℝ) ≤
      3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  intro N
  have ht_upper : (blockSize σ m n : ℝ) ≤ 6 * Real.log (N : ℝ) := (blockSize_log_bounds hN4).2
  have hnN : n ≤ N := le_max_right m n
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  have hlog_cube_le : (Real.log (N : ℝ)) ^ 3 ≤ 27 * (N : ℝ) := by
    have h := log_pow_le_nat 3 (by decide) hN1.le
    norm_num at h
    exact h
  have h1 : (21 : ℝ) * (blockSize σ m n : ℝ) * (n : ℝ) ≤ 126 * (N : ℝ) * Real.log (N : ℝ) := by
    cast_nlinarith [hnN, ht_upper, hlog_pos]
  have h2 : (126 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤
      3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hcube : (Real.log (N : ℝ)) ^ 3 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    nlinarith
  linarith

/-- `O(N² / (log N)²)` bound on the linear and constant terms of `subquadraticEditDistSteps`. -/
theorem linearTerm_le_div_log_sq {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    (220 : ℝ) * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460 ≤
      (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  intro N
  change 4 ≤ N at hN4
  have hN_div := le_div_log_sq_of_ge_four hN4
  have hmN : m ≤ N := le_max_left m n
  have hnN : n ≤ N := le_max_right m n
  have hlin : (220 : ℝ) * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460 ≤
      (920 * (σ : ℝ) ^ 2 + 555) * (N : ℝ) := by cast_nlinarith [hmN, hnN, hN4]
  have hmul := mul_le_mul_of_nonneg_left hN_div
    (by positivity : (0 : ℝ) ≤ 920 * (σ : ℝ) ^ 2 + 555)
  have hnn : 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by positivity
  linarith [show (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 -
      (920 * (σ : ℝ) ^ 2 + 555) * (4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) =
      2 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) by ring]

end Cslib.Algorithms.WordRAM.EditDistance
