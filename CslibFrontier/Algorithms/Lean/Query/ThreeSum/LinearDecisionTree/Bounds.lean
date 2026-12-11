/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Block-Size Parameters and Asymptotic Real-Analysis Bounds

This module collects the block-size parameters (`logParam`, `gpBlockSize`) and discrete-to-real
asymptotic inequalities translating the exact `ℕ` query counts of Grønlund–Pettie 3SUM,
Convolution-3SUM, and `k`-SUM decision trees into explicit `O(n^{3/2} √(log₂ (n + 2)))` and
`O_k(n^{k/2} √(log₂ (n + 2)))` real bounds.

## Main definitions

* `Cslib.Query.ThreeSum.logParam`: discrete log parameter `⌊log₂ (n + 2)⌋ + 1`.
* `Cslib.Query.ThreeSum.gpBlockSize`: block size `min n (max 1 ⌊√(n * logParam n)⌋)`.
* `Cslib.Query.ThreeSum.gpGridSize`, `Cslib.Query.ThreeSum.gpDiffCount`: grid dimension
  `⌈N / s⌉ = (N + s - 1) / s` and difference-form count `g * (s * (s - 1))`.
* `Cslib.Query.ThreeSum.gpScaleReal`, `Cslib.Query.ThreeSum.gpLogScaleReal`: real scale functions
  `n √n √(logParam n)` and `n √n √(log₂ (n + 2))`.

## Main results

* `Cslib.Query.ThreeSum.threeSum_real_bound_core`: reduces the `ℕ` query count of 3-set 4-linear
  3SUM to `24 * n ^ (3 / 2) * √(log₂ (n + 2))`.
* `Cslib.Query.ThreeSum.conv3Sum_real_bound_core`: reduces the `ℕ` query count of 4-linear
  Convolution-3SUM to `20 * n ^ (3 / 2) * √(log₂ (n + 2))`.
* `Cslib.Query.ThreeSum.distinctThreeSum_prefix_real_le`,
  `Cslib.Query.ThreeSum.distinctThreeSum_case3_term1_real_le`,
  `Cslib.Query.ThreeSum.distinctThreeSum_case3_term2_real_le`: termwise real bounds for
  distinct-position 4-linear 3SUM.

## Implementation notes

Small regimes `2 ≤ n < 16` are handled symbolically via `SmallGpBounds` and `SmallGpConcrete` to
avoid kernel reduction of `Nat.log` and `Nat.sqrt`. All square-root coefficient bounds share
`sqrt_le_mul_sqrt_of_le_sq_mul` rather than ad-hoc nested rewrites.
-/

public section

namespace Cslib.Query.ThreeSum

section Parameters

/-- Discrete log parameter `⌊log₂ (n + 2)⌋ + 1`. -/
@[expose] def logParam (n : ℕ) : ℕ :=
  Nat.log 2 (n + 2) + 1

/-- Block size `min n (max 1 ⌊√(n * logParam n)⌋)` for 4-linear 3SUM and Convolution-3SUM. -/
@[expose] def gpBlockSize (n : ℕ) : ℕ :=
  min n (max 1 (Nat.sqrt (n * logParam n)))

/-- Number of blocks `⌈N / s⌉ = (N + s - 1) / s` covering `N` items with block size `s`. -/
@[expose] def gpGridSize (N s : ℕ) : ℕ :=
  (N + s - 1) / s

/-- Total intra-block difference count `⌈N / s⌉ * (s * (s - 1))`. -/
@[expose] def gpDiffCount (N s : ℕ) : ℕ :=
  gpGridSize N s * (s * (s - 1))

/-- Discrete-log real scale `n √n √(logParam n)`. -/
@[expose] noncomputable def gpScaleReal (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ)

/-- Continuous-log real scale `n √n √(log₂ (n + 2))`. -/
@[expose] noncomputable def gpLogScaleReal (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ))

/-- At `n = 1`, `gpBlockSize 1 = 1`. -/
lemma gpBlockSize_one : gpBlockSize 1 = 1 :=
  min_eq_left (le_max_left 1 _)

end Parameters

section BasicRealNatBounds

/-- If `a ≤ c ^ 2 * b` with `0 ≤ c`, then `√a ≤ c * √b`. -/
lemma sqrt_le_mul_sqrt_of_le_sq_mul {a b c : ℝ} (hc : 0 ≤ c) (h : a ≤ c ^ 2 * b) :
    Real.sqrt a ≤ c * Real.sqrt b := by
  calc Real.sqrt a
      ≤ Real.sqrt (c ^ 2 * b) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (c ^ 2) * Real.sqrt b := Real.sqrt_mul (sq_nonneg c) b
    _ = c * Real.sqrt b := by rw [Real.sqrt_sq hc]

/-- For `n ≥ 2`, `3 ≤ logParam n`. -/
lemma three_le_logParam {n : ℕ} (hn : 2 ≤ n) : 3 ≤ logParam n := by
  unfold logParam
  have h1 : 2 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  omega

/-- For `n ≥ 16`, `5 ≤ logParam n`. -/
private lemma five_le_logParam {n : ℕ} (hn : 16 ≤ n) : 5 ≤ logParam n := by
  unfold logParam
  have h1 : 4 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  omega

/-- For `n ≥ 16`, `3 * logParam n ≤ n`. -/
private lemma three_mul_logParam_le {n : ℕ} (hn : 16 ≤ n) : 3 * logParam n ≤ n := by
  have h5 : 5 ≤ logParam n := five_le_logParam hn
  by_contra hlt
  push Not at hlt
  have hpow_le : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hlog_ge : 4 ≤ Nat.log 2 (n + 2) := by
    unfold logParam at h5
    omega
  by_cases hk5 : 5 ≤ Nat.log 2 (n + 2)
  · have h5_pow : ∀ m, 5 ≤ m → 3 * (m + 1) + 2 < 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hm5 : 5 ≤ m
        · have := ihm hm5
          rw [pow_succ]
          omega
        · have hm4 : m = 4 := by omega
          subst hm4
          decide
    have := h5_pow (Nat.log 2 (n + 2)) hk5
    unfold logParam at hlt
    omega
  · have hk_eq : Nat.log 2 (n + 2) = 4 := by omega
    unfold logParam at hlt
    rw [hk_eq] at hlt
    omega

/-- For `n ≥ 2`, `2 * logParam n ≤ 3 * n`. -/
lemma two_mul_logParam_le {n : ℕ} (hn : 2 ≤ n) : 2 * logParam n ≤ 3 * n := by
  by_cases h16 : 16 ≤ n
  · have := three_mul_logParam_le h16
    omega
  · have hlt : Nat.log 2 (n + 2) < 5 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
    by_cases h6 : 6 ≤ n
    · unfold logParam
      omega
    · have hlt3 : Nat.log 2 (n + 2) < 3 :=
        (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
      unfold logParam
      omega

/-- Real base-2 logarithm dominates `Nat.log 2`. -/
private lemma natLog_two_le_logb (m : ℕ) : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  simpa only [Nat.cast_ofNat] using Real.natLog_le_logb m 2

/-- Cast `logParam n` to `ℝ` as `Nat.log 2 (n + 2) + 1`. -/
private lemma logParam_cast (n : ℕ) : (logParam n : ℝ) = (Nat.log 2 (n + 2) : ℝ) + 1 := by
  unfold logParam
  rw [Nat.cast_add, Nat.cast_one]

/-- Nonnegativity of `gpScaleReal`. -/
private lemma gpScaleReal_nonneg (n : ℕ) : 0 ≤ gpScaleReal n := by
  unfold gpScaleReal
  positivity

/-- Nonnegativity of `gpLogScaleReal`. -/
private lemma gpLogScaleReal_nonneg (n : ℕ) : 0 ≤ gpLogScaleReal n := by
  unfold gpLogScaleReal
  positivity

/-- Grid-size upper bound `⌈N / s⌉ ≤ ⌊N / s⌋ + 1` for `s > 0`. -/
lemma gpGridSize_le_div_add_one {N s : ℕ} (hs : 0 < s) : gpGridSize N s ≤ N / s + 1 := by
  change (N + s - 1) / s ≤ N / s + 1
  rw [Nat.add_sub_one_div_eq_ite hs]
  split_ifs <;> omega

/-- Difference-count upper bound `gpDiffCount N s ≤ 2 * N * s` whenever `0 < s ≤ N`. -/
lemma gpDiffCount_le_two_mul {N s : ℕ} (hs : 0 < s) (hsN : s ≤ N) :
    gpDiffCount N s ≤ 2 * N * s := by
  have hgs_le : gpGridSize N s * s ≤ N + s :=
    (Nat.ceilDiv_eq_add_pred_div N s ▸ Nat.ceilDiv_mul_lt hs).le
  calc gpDiffCount N s
      = (gpGridSize N s * s) * (s - 1) := by
        unfold gpDiffCount
        ring
    _ ≤ (N + s) * s := Nat.mul_le_mul hgs_le (by omega)
    _ ≤ (N + N) * s := Nat.mul_le_mul_right s (by omega)
    _ = 2 * N * s := by ring

/-- Lower bound on `Real.logb 2 (n + 2)` from a power-of-two inequality `2 ^ k ≤ n + 2`. -/
private lemma nat_le_real_logb_of_pow {n k : ℕ} (hpow : 2 ^ k ≤ n + 2) :
    (k : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
  have h1 := natLog_two_le_logb (n + 2)
  have h2 : (k : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) :=
    Nat.cast_le.mpr ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow)
  linarith

/-- For `n ≥ 2`, `2 ≤ Real.logb 2 (n + 2)`. -/
private lemma two_le_real_logb {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
  simpa only [Nat.cast_ofNat] using nat_le_real_logb_of_pow (n := n) (k := 2) (by omega)

/-- For `n ≥ 16`, `4 ≤ Real.logb 2 (n + 2)`. -/
private lemma four_le_real_logb {n : ℕ} (hn : 16 ≤ n) :
    (4 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
  simpa only [Nat.cast_ofNat] using nat_le_real_logb_of_pow (n := n) (k := 4) (by omega)

/-- Real square-root upper bound `√(n * L) < s + 1` from `n * L < (s + 1) ^ 2`. -/
lemma sqrt_mul_lt_succ_of_lt {s n L : ℕ} (h : n * L < (s + 1) * (s + 1)) :
    Real.sqrt ((n : ℝ) * (L : ℝ)) < (s : ℝ) + 1 := by
  rw [Real.sqrt_lt' (by positivity), sq]
  have hc : ((n * L : ℕ) : ℝ) < (((s + 1) * (s + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hc

/-- Real square-root lower bound `s ≤ √(n * L)` from `s ^ 2 ≤ n * L`. -/
lemma nat_le_sqrt_mul_of_sq_le {s n L : ℕ} (hsq : s * s ≤ n * L) :
    (s : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) := by
  rw [Real.le_sqrt (by positivity) (by positivity), sq]
  have hcast : ((s * s : ℕ) : ℝ) ≤ ((n * L : ℕ) : ℝ) := Nat.cast_le.mpr hsq
  simpa only [Nat.cast_mul] using hcast

/-- Upper bound on `⌊N / s⌋` from a real lower bound `α * M ≤ s` with `α * β = 1`. -/
lemma div_le_mul_div_of_lower {N s : ℕ} {α β M : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hM : 0 < M) (hinv : α * β = 1) (hlow : α * M ≤ (s : ℝ)) :
    ((N / s : ℕ) : ℝ) ≤ β * ((N : ℝ) / M) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hdiv_le : ((N / s : ℕ) : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    exact_mod_cast Nat.div_mul_le_self N s
  have h1 : (N : ℝ) / (s : ℝ) ≤ (N : ℝ) / (α * M) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hα hM) hlow
  have h2 : (N : ℝ) / (α * M) = β * ((N : ℝ) / M) := by
    rw [eq_one_div_of_mul_eq_one_right hinv]
    field_simp
  linarith

/-- Algebraic simplification `a * (c / √(a * b)) * b = c * √a * √b` for `a, b > 0`. -/
lemma mul_div_sqrt_mul_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (c / Real.sqrt (a * b)) * b = c * Real.sqrt a * Real.sqrt b := by
  have hpa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_mul ha.le]
  field_simp
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  ring

/-- `n ^ (3 / 2) = n * √n` for every `n : ℕ`. -/
lemma real_rpow_three_halves (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_mul]
    rw [Real.zero_rpow (by norm_num)]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hexp : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hpos, Real.rpow_one]

/-- `n ^ ((2 * r + 1) / 2) = n ^ r * √n` for all `r, n : ℕ`. -/
lemma real_rpow_odd_half (r n : ℕ) :
    (n : ℝ) ^ ((2 * r + 1 : ℝ) / 2) = (n : ℝ) ^ r * Real.sqrt (n : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by positivity), Real.zero_rpow (by norm_num), mul_zero]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hexp : ((2 * r + 1 : ℝ) / 2) = (r : ℝ) + (1 / 2 : ℝ) := by ring
    rw [hexp, Real.rpow_add hpos, Real.rpow_natCast]

/-- `Nat.clog 2 (n + 1) ≤ logParam n`. -/
private lemma clog_le_logParam (n : ℕ) : Nat.clog 2 (n + 1) ≤ logParam n := by
  unfold logParam
  have : n + 1 ≤ n + 2 := by omega
  nat_log

/-- For `n ≥ 2`, `Nat.log 2 (n * logParam n) < 2 * logParam n`. -/
lemma nat_log_mul_logParam_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 (n * logParam n) < 2 * logParam n := by
  have h1 : n + 2 < 2 ^ logParam n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hL : logParam n ≤ n + 2 := by
    by_cases h16 : 16 ≤ n
    · have := three_mul_logParam_le h16
      omega
    · by_cases h6 : 6 ≤ n
      · have : Nat.log 2 (n + 2) < 5 := by nat_log
        unfold logParam
        omega
      · have : Nat.log 2 (n + 2) < 3 := by nat_log
        unfold logParam
        omega
  have : n ≤ n + 2 := by omega
  have := three_le_logParam hn
  have : 0 < n * logParam n := Nat.mul_pos (by omega) (by omega)
  nat_log

/-- For `n ≥ 16`, `√(logParam n) ≤ (3 / 5) * √n`. -/
private lemma sqrt_logParam_le_three_fifths {n : ℕ} (h16 : 16 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (3 / 5 : ℝ) * Real.sqrt (n : ℝ) := by
  have h3L := three_mul_logParam_le h16
  exact sqrt_le_mul_sqrt_of_le_sq_mul (by norm_num) (by cast_linarith)

/-- For `n ≥ 16`, `√(logParam n) ≤ (9 / 8) * √(log₂ (n + 2))`. -/
private lemma sqrt_logParam_le_nine_eighths_logb {n : ℕ} (h16 : 16 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hlog4 := four_le_real_logb h16
  have hlog_nat := natLog_two_le_logb (n + 2)
  have hLdef := logParam_cast n
  exact sqrt_le_mul_sqrt_of_le_sq_mul (by norm_num) (by linarith)

/-- For `n ≥ 2`, `√(logParam n) ≤ (5 / 4) * √(log₂ (n + 2))`. -/
lemma sqrt_logParam_le_five_fourths_logb {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hlog2 := two_le_real_logb hn
  have hlog_nat := natLog_two_le_logb (n + 2)
  have hLdef := logParam_cast n
  exact sqrt_le_mul_sqrt_of_le_sq_mul (by norm_num) (by linarith only [hlog2, hlog_nat, hLdef])

private lemma mul_logParam_le_three_fifths_X {n : ℕ} (h16 : 16 ≤ n) :
    (n : ℝ) * (logParam n : ℝ) ≤ (3 / 5 : ℝ) * gpScaleReal n := by
  have hsq : Real.sqrt (logParam n : ℝ) * Real.sqrt (logParam n : ℝ) = (logParam n : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_logParam_le_three_fifths h16) (Nat.cast_nonneg n))
    (Real.sqrt_nonneg (logParam n : ℝ))
  unfold gpScaleReal
  nlinarith [hsq]

private lemma mul_logParam_le_logb {n : ℕ} (h16 : 16 ≤ n) :
    (n : ℝ) * (logParam n : ℝ) ≤ (27 / 40 : ℝ) * gpLogScaleReal n := by
  have h1 := mul_logParam_le_three_fifths_X h16
  have h3 := mul_le_mul_of_nonneg_left (sqrt_logParam_le_nine_eighths_logb h16)
    (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg (n : ℝ)))
  unfold gpScaleReal at h1
  unfold gpLogScaleReal
  nlinarith

private lemma real_le_of_sq_nat_le {n q c : ℕ} (hn : 2 ≤ n) (hsq : q ^ 2 ≤ 2 * c ^ 2 * n ^ 3) :
    (q : ℝ) ≤ (c : ℝ) * gpLogScaleReal n := by
  have hlog2 : (2 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := two_le_real_logb hn
  have h1 : (q : ℝ) ^ 2 ≤ 2 * (c : ℝ) ^ 2 * (n : ℝ) ^ 3 := by exact_mod_cast hsq
  have h2 : ((c : ℝ) * gpLogScaleReal n) ^ 2 =
      (c : ℝ) ^ 2 * (n : ℝ) ^ 3 * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    unfold gpLogScaleReal
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
    ring
  have hsq_real : (q : ℝ) ^ 2 ≤ ((c : ℝ) * gpLogScaleReal n) ^ 2 := by
    rw [h2]
    have hnn : 0 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ (c : ℝ) * gpLogScaleReal n :=
    mul_nonneg (Nat.cast_nonneg c) (gpLogScaleReal_nonneg n)
  nlinarith [sq_nonneg ((q : ℝ) - (c : ℝ) * gpLogScaleReal n)]

/-- `1 ≤ √(log₂ (n + 2))` for every `n : ℕ`. -/
lemma one_le_sqrt_logb_add_two (n : ℕ) :
    (1 : ℝ) ≤ Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_one] using nat_le_real_logb_of_pow (n := n) (k := 1) (by omega)
  have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_ofNat]
  rw [hcast]
  exact Real.sqrt_one ▸ Real.sqrt_le_sqrt h1

/-- Constant bound at `n = 1` lifted to the `c * 1 ^ (3 / 2) * √(log₂ (1 + 2))` form. -/
lemma real_le_of_le_const_sqrt {q c : ℕ} (hq : q ≤ c) :
    (q : ℝ) ≤ (c : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt (Real.logb 2 (((1 : ℕ) : ℝ) + 2)) := by
  have hsqrt := one_le_sqrt_logb_add_two 1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hsqrt ⊢
  cast_nlinarith

/-- Simplify the `n = 1` block-query expression when `s = g = 1`. -/
lemma nat_le_of_gp_one {q k c : ℕ} (hk : k ≤ c)
    (hq : q ≤ k + (4 * 1 * Nat.clog 2 (gpDiffCount 1 (gpBlockSize 1) + 1) +
      2 * (gpDiffCount 1 (gpBlockSize 1) - 1))) :
    q ≤ c := by
  have hc : Nat.clog 2 1 = 0 := by decide
  unfold gpDiffCount gpGridSize at hq
  rw [gpBlockSize_one] at hq
  simp only [Nat.add_sub_cancel, Nat.div_one, Nat.sub_self, mul_zero, zero_add, hc] at hq
  omega

end BasicRealNatBounds

section GpBlockBounds

/-- Bundled discrete block-parameter bounds for `n ≥ 16`. -/
private structure GpLargeBlockBounds (n : ℕ) : Prop where
  eight_le_s : 8 ≤ gpBlockSize n
  s_lt_n : gpBlockSize n < n
  sq_le : gpBlockSize n * gpBlockSize n ≤ n * logParam n
  lt_succ_sq : n * logParam n < (gpBlockSize n + 1) * (gpBlockSize n + 1)
  g_le : gpGridSize n (gpBlockSize n) ≤ n / gpBlockSize n + 1
  diff_le : gpDiffCount n (gpBlockSize n) ≤ 2 * n * gpBlockSize n
  clog_diff_le : Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) ≤ 2 * logParam n + 1
  log_sq_lt : Nat.log 2 (gpBlockSize n * gpBlockSize n) < 2 * logParam n
  log_s_lt : Nat.log 2 (gpBlockSize n) < logParam n

/-- Bundled large-`n` (`n ≥ 16`) real bounds for `gpDiffCount` and staircase terms. -/
private structure GpLargeTerms (n : ℕ) : Prop where
  /-- Intra-block difference count bound `≤ 2 * gpScaleReal n`. -/
  diff_real_le : ((gpDiffCount n (gpBlockSize n) - 1 : ℕ) : ℝ) ≤ 2 * gpScaleReal n
  /-- Ceiling-log bound on difference count. -/
  clog_diff_le : Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) ≤ 2 * logParam n + 1
  /-- Non-strict 3SUM staircase term bound (`+ 2` overhead). -/
  stair_two_le :
    ((n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
      (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2)) : ℕ) : ℝ) ≤ (63 / 10 : ℝ) * gpScaleReal n
  /-- Strict-mode 3SUM staircase term bound (`+ 3` overhead). -/
  stair_three_le :
    ((n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
      (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 3)) : ℕ) : ℝ) ≤ 7 * gpScaleReal n
  /-- Convolution-3SUM anti-diagonal search term bound. -/
  conv_le :
    ((n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
      (Nat.log 2 (gpBlockSize n) + 1)) : ℕ) : ℝ) ≤ (4 : ℝ) * gpScaleReal n

/-- Symbolic piecewise bounds on `logParam n`, `gpBlockSize n`, `gpGridSize`, and `Nat.clog 2 n`
for `2 ≤ n < 16`. -/
private structure SmallGpBounds (n : ℕ) : Prop where
  /-- Upper bound on `logParam n`. -/
  logParam_le : logParam n ≤ if n < 6 then 3 else if n < 14 then 4 else 5
  /-- Upper bound on `gpGridSize n (gpBlockSize n)`. -/
  gridSize_le : gpGridSize n (gpBlockSize n) ≤ if n < 4 then 1 else 2
  /-- Upper bound on `gpBlockSize n`. -/
  blockSize_le :
    gpBlockSize n ≤
      if n < 4 then n else if n < 6 then 3 else if n < 9 then 5 else if n < 14 then 7 else 8
  /-- Upper bound on `Nat.clog 2 n`. -/
  clog_le : Nat.clog 2 n ≤ if n < 3 then 1 else if n < 5 then 2 else if n < 9 then 3 else 4

/-- Concrete squared-integer query bounds for `2 ≤ n < 16` across 3-set 3SUM, distinct-position
3SUM (Case 3), and Convolution-3SUM. -/
private structure SmallGpConcrete (n : ℕ) : Prop where
  /-- Squared bound for 3-set 3SUM (`c = 24`). -/
  threeSet_sq_le :
    (2 * n * Nat.clog 2 n +
      4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2))) ^ 2 ≤ 2 * 24 ^ 2 * n ^ 3
  /-- Squared bound for distinct-position 3SUM Case 3 (`c = 13`). -/
  distinct_sq_le :
    (2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 3))) ^ 2 ≤ 2 * 13 ^ 2 * n ^ 3
  /-- Squared bound for Convolution-3SUM (`c = 20`). -/
  conv_sq_le :
    (4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n) + 1))) ^ 2 ≤ 2 * 20 ^ 2 * n ^ 3

private lemma gp_large_block_nat {n : ℕ} (h16 : 16 ≤ n) : GpLargeBlockBounds n := by
  set L := logParam n
  set s := gpBlockSize n
  set g := gpGridSize n s
  have hL5 : 5 ≤ L := five_le_logParam h16
  have h3L : 3 * L ≤ n := three_mul_logParam_le h16
  have hs_lt : Nat.sqrt (n * L) < n := by
    rw [Nat.sqrt_lt']
    nlinarith
  have hs_ge8 : 8 ≤ Nat.sqrt (n * L) := by
    rw [Nat.le_sqrt]
    nlinarith
  have hs_eq : s = Nat.sqrt (n * L) := by
    change min n (max 1 (Nat.sqrt (n * L))) = Nat.sqrt (n * L)
    rw [max_eq_right (by omega), min_eq_right (le_of_lt hs_lt)]
  have hs8 : 8 ≤ s := hs_eq ▸ hs_ge8
  have hsq_le : s * s ≤ n * L := hs_eq ▸ Nat.sqrt_le (n * L)
  have hlt_succ : n * L < (s + 1) * (s + 1) := hs_eq ▸ Nat.lt_succ_sqrt (n * L)
  have hm_le : g * (s * (s - 1)) ≤ 2 * n * s := gpDiffCount_le_two_mul (by omega) (by omega)
  have hpowL : n + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hclog_m : Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * L + 1 := by
    have : g * (s * (s - 1)) + 1 ≤ 2 * ((n + 2) * (n + 2)) := by
      have : 2 * n * s ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
      nlinarith
    nat_log
  have hlog_ss_lt : Nat.log 2 (s * s) < 2 * L :=
    lt_of_le_of_lt (Nat.log_mono_right (b := 2) hsq_le) (nat_log_mul_logParam_lt (by omega))
  have hlog_s_lt : Nat.log 2 s < L := by nat_log
  have hg_le : g ≤ n / s + 1 := gpGridSize_le_div_add_one (by omega)
  exact ⟨hs8, by omega, hsq_le, hlt_succ, hg_le, hm_le, hclog_m, hlog_ss_lt, hlog_s_lt⟩

/-- Large-`n` (`n ≥ 16`) real bounds on `gpDiffCount` and staircase search terms. -/
private theorem gp_large_terms {n : ℕ} (h16 : 16 ≤ n) : GpLargeTerms n := by
  set L := logParam n
  set s := gpBlockSize n
  set g := gpGridSize n s
  set X := gpScaleReal n
  have hL5 : 5 ≤ L := five_le_logParam h16
  have hb := gp_large_block_nat h16
  have hX_eq : (n : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) = X := by
    unfold X gpScaleReal
    rw [Real.sqrt_mul (by positivity)]
    ring
  -- Convert discrete `s ≈ √(n * L)` bounds into real lower/upper bounds on `s` and `n / s`.
  have hsq_real : (s : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) := nat_le_sqrt_mul_of_sq_le hb.sq_le
  have hsqrt_lt : Real.sqrt ((n : ℝ) * (L : ℝ)) < (s : ℝ) + 1 :=
    sqrt_mul_lt_succ_of_lt hb.lt_succ_sq
  have hs8 : 8 ≤ s := hb.eight_le_s
  have hs_lower : (8 / 9 : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) ≤ (s : ℝ) := by cast_linarith
  have hdiv_sqrt : ((n / s : ℕ) : ℝ) ≤
      (9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) :=
    div_le_mul_div_of_lower (N := n) (by omega) (by norm_num) (by positivity) (by norm_num) hs_lower
  have hmul_div : (n : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ) = X := by
    have hsq : Real.sqrt ((n : ℝ) * (L : ℝ)) * Real.sqrt ((n : ℝ) * (L : ℝ)) =
        (n : ℝ) * (L : ℝ) := Real.mul_self_sqrt (by positivity)
    have hpos_sq : 0 < Real.sqrt ((n : ℝ) * (L : ℝ)) := by positivity
    field_simp
    rw [← hX_eq]
    nlinarith [hsq]
  have hnL_le : (n : ℝ) * (L : ℝ) ≤ (3 / 5 : ℝ) * X := mul_logParam_le_three_fifths_X h16
  have hm_real : ((gpDiffCount n s - 1 : ℕ) : ℝ) ≤ 2 * X := by
    have h2 : ((gpDiffCount n s - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) * (s : ℝ) := by
      have hc : ((gpDiffCount n s - 1 : ℕ) : ℝ) ≤ ((2 * n * s : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((Nat.sub_le _ 1).trans hb.diff_le)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
    rw [← hX_eq]
    nlinarith [hsq_real]
  -- Generic staircase bound for any per-block query cost `B ≤ c * L`.
  have hstair_gen : ∀ (B : ℕ) (c : ℝ), (B : ℝ) ≤ c * (L : ℝ) →
      ((n * ((2 * g - 1) * B) : ℕ) : ℝ) ≤ ((9 / 4 : ℝ) * c + (3 / 5 : ℝ) * c) * X := by
    intro B c hc
    have hg_le : g ≤ n / s + 1 := hb.g_le
    have hnat : n * ((2 * g - 1) * B) ≤ n * (2 * (n / s) + 1) * B := by
      calc n * ((2 * g - 1) * B)
          ≤ n * ((2 * (n / s) + 1) * B) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_right B (by omega))
        _ = n * (2 * (n / s) + 1) * B := by ring
    have hreal : ((n * ((2 * g - 1) * B) : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * ((n / s : ℕ) : ℝ) + 1) * (B : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr hnat
    have hA : 2 * ((n / s : ℕ) : ℝ) + 1 ≤
        2 * ((9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ)))) + 1 := by linarith
    have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)) hc
      (Nat.cast_nonneg B) (by positivity)
    have hstep2 : (n : ℝ) * (2 * ((9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ)))) + 1) *
          (c * (L : ℝ)) =
        (9 / 4 : ℝ) * c * ((n : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ)) +
        c * ((n : ℝ) * (L : ℝ)) := by ring
    have hc_nn : 0 ≤ c := by cast_nlinarith
    rw [hstep2, hmul_div] at hstep1
    nlinarith [hreal, hstep1, hnL_le]
  have hX_nn : 0 ≤ X := gpScaleReal_nonneg n
  have hfin : ∀ (B M : ℕ) (c K : ℝ), B ≤ M → (M : ℝ) ≤ c * (L : ℝ) →
      ((9 / 4 : ℝ) * c + (3 / 5 : ℝ) * c) ≤ K → ((n * ((2 * g - 1) * B) : ℕ) : ℝ) ≤ K * X :=
    fun B M c K hBM hMc hcK =>
      (hstair_gen B c ((Nat.cast_le.mpr hBM).trans hMc)).trans (by nlinarith)
  have hlog_ss_lt := hb.log_sq_lt
  have hlog_s_lt := hb.log_s_lt
  exact
    { diff_real_le := hm_real
      clog_diff_le := hb.clog_diff_le
      stair_two_le :=
        hfin _ (2 * L + 1) (11 / 5) (63 / 10) (by omega) (by cast_linarith) (by norm_num)
      stair_three_le := hfin _ (2 * L + 2) (12 / 5) 7 (by omega) (by cast_linarith) (by norm_num)
      conv_le := hfin _ L 1 4 (by omega) (by linarith) (by norm_num) }

/-- Symbolic bounds on `logParam n`, `gpBlockSize n`, and `gpGridSize` for `2 ≤ n < 16`,
avoiding kernel reduction of `Nat.log` and `Nat.sqrt`. -/
private theorem small_gp_bounds {n : ℕ} (hn : 2 ≤ n) (h16 : n < 16) : SmallGpBounds n := by
  set L := logParam n
  set s := gpBlockSize n
  set g := gpGridSize n s
  have hL_le : L ≤ if n < 6 then 3 else if n < 14 then 4 else 5 := by
    unfold L logParam
    split_ifs with h6 h14
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : n + 2 < 2 ^ 3)
      omega
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : n + 2 < 2 ^ 4)
      omega
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : n + 2 < 2 ^ 5)
      omega
  have hL_ge : (if n < 6 then 3 else if n < 14 then 4 else 5) ≤ L := by
    unfold L logParam
    split_ifs with h6 h14
    · have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : 2 ^ 2 ≤ n + 2)
      omega
    · have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : 2 ^ 3 ≤ n + 2)
      omega
    · have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : 2 ^ 4 ≤ n + 2)
      omega
  have hL_eq : L = if n < 6 then 3 else if n < 14 then 4 else 5 := le_antisymm hL_le hL_ge
  -- Bound `s` from below and above via `Nat.le_sqrt` / `Nat.sqrt_lt'`.
  have hs_lo : (if n < 4 then n else if n < 6 then 3 else if n < 9 then 4 else
      if n < 13 then 6 else if n < 14 then 7 else 8) ≤ s := by
    change _ ≤ min n (max 1 (Nat.sqrt (n * L)))
    refine le_min ?_ (le_trans ?_ (le_max_right 1 _))
    · split_ifs <;> omega
    · rw [Nat.le_sqrt, hL_eq]
      split_ifs <;> nlinarith
  have hs_hi : s ≤ if n < 4 then n else if n < 6 then 3 else if n < 9 then 5 else
      if n < 14 then 7 else 8 := by
    change min n (max 1 (Nat.sqrt (n * L))) ≤ _
    by_cases h4 : n < 4
    · simp only [h4, ↓reduceIte]
      exact min_le_left _ _
    · simp only [h4, ↓reduceIte]
      refine (min_le_right _ _).trans (max_le (by split_ifs <;> omega) ?_)
      have hlt : Nat.sqrt (n * L) < (if n < 6 then 3 else if n < 9 then 5 else
          if n < 14 then 7 else 8) + 1 := by
        rw [Nat.sqrt_lt', hL_eq]
        split_ifs <;> nlinarith
      omega
  have hg_le : g ≤ if n < 4 then 1 else 2 := by
    unfold g gpGridSize
    by_cases h4 : n < 4
    · simp only [h4, ↓reduceIte] at hs_lo ⊢
      have hs_eq : s = n := le_antisymm (min_le_left _ _) hs_lo
      rw [hs_eq]
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    · simp only [h4, ↓reduceIte] at hs_lo ⊢
      refine Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul ?_)
      split_ifs at hs_lo <;> omega
  have hclog_le : Nat.clog 2 n ≤
      if n < 3 then 1 else if n < 5 then 2 else if n < 9 then 3 else 4 := by
    split_ifs <;> exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  exact ⟨hL_le, hg_le, hs_hi, hclog_le⟩

private lemma small_gp_concrete_of_bounds {m gB sB cN cM lSS lS : ℕ}
    (hgB : gpGridSize m (gpBlockSize m) ≤ gB)
    (hsB : gpBlockSize m ≤ sB) (hcN : Nat.clog 2 m ≤ cN)
    (hcM : gB * (sB * (sB - 1)) + 1 ≤ 2 ^ cM)
    (hlSS : sB * sB < 2 ^ (lSS + 1)) (hlS : sB < 2 ^ (lS + 1))
    (hb1 : (2 * m * cN + 4 * m * cM + 2 * (gB * (sB * (sB - 1))) +
      m * ((2 * gB - 1) * (lSS + 2))) ^ 2 ≤ 2 * 24 ^ 2 * m ^ 3)
    (hb2 : (2 * (gB * (sB * (sB - 1))) +
      m * ((2 * gB - 1) * (lSS + 3))) ^ 2 ≤ 2 * 13 ^ 2 * m ^ 3)
    (hb3 : (4 * m * cM + 2 * (gB * (sB * (sB - 1))) +
      m * ((2 * gB - 1) * (lS + 1))) ^ 2 ≤ 2 * 20 ^ 2 * m ^ 3) :
    SmallGpConcrete m := by
  set s := gpBlockSize m
  set g := gpGridSize m s
  have hm : gpDiffCount m s ≤ gB * (sB * (sB - 1)) :=
    Nat.mul_le_mul hgB (Nat.mul_le_mul hsB (by omega))
  have hcM' : Nat.clog 2 (gpDiffCount m s + 1) ≤ cM :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have hlSS' : Nat.log 2 (s * s) ≤ lSS := by
    have hs2 : s * s ≤ sB * sB := Nat.mul_le_mul hsB hsB
    by_cases h0 : s * s = 0
    · rw [h0, Nat.log_zero_right]
      omega
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr (by omega : s * s < 2 ^ (lSS + 1))
      omega
  have hlS' : Nat.log 2 s ≤ lS := by
    by_cases h0 : s = 0
    · rw [h0, Nat.log_zero_right]
      omega
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr (by omega : s < 2 ^ (lS + 1))
      omega
  have hm1 : 2 * m * Nat.clog 2 m ≤ 2 * m * cN := Nat.mul_le_mul_left _ hcN
  have hm2 : 4 * m * Nat.clog 2 (gpDiffCount m s + 1) ≤ 4 * m * cM := Nat.mul_le_mul_left _ hcM'
  have hm3 : m * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) ≤ m * ((2 * gB - 1) * (lSS + 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hm4 : m * ((2 * g - 1) * (Nat.log 2 (s * s) + 3)) ≤ m * ((2 * gB - 1) * (lSS + 3)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hm5 : m * ((2 * g - 1) * (Nat.log 2 s + 1)) ≤ m * ((2 * gB - 1) * (lS + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  dsimp only [s, g] at hm hm2 hm3 hm4 hm5
  exact
    { threeSet_sq_le := (Nat.pow_le_pow_left (by omega) 2).trans hb1
      distinct_sq_le := (Nat.pow_le_pow_left (by omega) 2).trans hb2
      conv_sq_le := (Nat.pow_le_pow_left (by omega) 2).trans hb3 }

/-- Concrete small-`n` (`2 ≤ n < 16`) squared bounds for 3SUM and Convolution-3SUM. -/
private theorem small_gp_concrete {n : ℕ} (hn : 2 ≤ n) (h16 : n < 16) : SmallGpConcrete n := by
  have hb := small_gp_bounds hn h16
  refine small_gp_concrete_of_bounds hb.gridSize_le hb.blockSize_le hb.clog_le
    (cM := if n < 3 then 2 else if n < 4 then 3 else if n < 6 then 4 else if n < 9 then 6 else 7)
    (lSS := if n < 3 then 2 else if n < 6 then 3 else if n < 9 then 4 else if n < 14 then 5 else 6)
    (lS := if n < 6 then 1 else if n < 14 then 2 else 3)
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · interval_cases n <;> decide

private lemma gp_X_to_logb {n : ℕ} {q cX cLog : ℝ} (h16 : 16 ≤ n)
    (hqX : q ≤ cX * gpScaleReal n) (hcX : 0 ≤ cX) (hcoef : (9 / 8 : ℝ) * cX ≤ cLog) :
    q ≤ cLog * gpLogScaleReal n := by
  have hX_logb : gpScaleReal n ≤ (9 / 8 : ℝ) * gpLogScaleReal n := by
    have := mul_le_mul_of_nonneg_left (sqrt_logParam_le_nine_eighths_logb h16)
      (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg (n : ℝ)))
    unfold gpScaleReal gpLogScaleReal
    linarith
  have hnn : 0 ≤ gpLogScaleReal n := gpLogScaleReal_nonneg n
  nlinarith

private lemma gp_large_linear_comb {n q a b : ℕ} {cStair cX cLog : ℝ} (h16 : 16 ≤ n)
    (hq : q ≤ a * n * logParam n + 4 * n + 2 * (gpDiffCount n (gpBlockSize n) - 1) + b)
    (hb : (b : ℝ) ≤ cStair * gpScaleReal n)
    (hc1 : ((3 / 5 : ℝ) * ((a : ℝ) + 4 / 5) + 4 + cStair) ≤ cX)
    (hcX : 0 ≤ cX) (hcoef : (9 / 8 : ℝ) * cX ≤ cLog) :
    (q : ℝ) ≤ cLog * gpLogScaleReal n := by
  have hL5 : (5 : ℝ) ≤ (logParam n : ℝ) := by exact_mod_cast five_le_logParam h16
  have hm_r := (gp_large_terms h16).diff_real_le
  have hq_r : (q : ℝ) ≤ (a : ℝ) * ((n : ℝ) * (logParam n : ℝ)) + 4 * (n : ℝ) +
      2 * ((gpDiffCount n (gpBlockSize n) - 1 : ℕ) : ℝ) + (b : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
    linarith
  have hnL_le : (n : ℝ) * (logParam n : ℝ) ≤ (3 / 5 : ℝ) * gpScaleReal n :=
    mul_logParam_le_three_fifths_X h16
  have h4n : 4 * (n : ℝ) ≤ (4 / 5 : ℝ) * ((n : ℝ) * (logParam n : ℝ)) := by nlinarith
  have hX_nn : 0 ≤ gpScaleReal n := gpScaleReal_nonneg n
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  exact gp_X_to_logb h16 (cX := cX) (by nlinarith) hcX hcoef

private lemma gp_threeHalf_bound_of_cases {n q c : ℕ} (hn : 2 ≤ n)
    (hlarge : 16 ≤ n → (q : ℝ) ≤ (c : ℝ) * gpLogScaleReal n)
    (hsmall : n < 16 → q ^ 2 ≤ 2 * c ^ 2 * n ^ 3) :
    (q : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_ofNat]
  rw [hcast, real_rpow_three_halves]
  have hres : (q : ℝ) ≤ (c : ℝ) * gpLogScaleReal n := by
    by_cases h16 : 16 ≤ n
    · exact hlarge h16
    · exact real_le_of_sq_nat_le (c := c) hn (hsmall (by omega))
  unfold gpLogScaleReal at hres
  linarith

/-- Reduce the `ℕ` query bound for 3-set 4-linear 3SUM (`n ≥ 2`) to `24 n^{3/2} √(log₂ (n + 2))`. -/
theorem threeSum_real_bound_core {n : ℕ} (hn : 2 ≤ n) (q : ℕ)
    (hq : q ≤ 2 * n * Nat.clog 2 n +
      4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2))) :
    (q : ℝ) ≤ 24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  simpa only [Nat.cast_ofNat] using gp_threeHalf_bound_of_cases (c := 24) hn
    (fun h16 => by
      have ht := gp_large_terms h16
      have h1 := Nat.mul_le_mul_left (2 * n)
        ((Nat.clog_mono_right 2 (by omega : n ≤ n + 1)).trans (clog_le_logParam n))
      have h2 := Nat.mul_le_mul_left (4 * n) ht.clog_diff_le
      refine gp_large_linear_comb (a := 10) (cStair := 63 / 10) (cX := 18) h16 ?_ ht.stair_two_le
        (by norm_num) (by norm_num) (by norm_num)
      linarith)
    (fun hlt => (Nat.pow_le_pow_left hq 2).trans (small_gp_concrete hn hlt).threeSet_sq_le)

/-- Reduce the `ℕ` query bound for 4-linear Convolution-3SUM (`n ≥ 2`) to
`20 n^{3/2} √(log₂ (n + 2))`. -/
theorem conv3Sum_real_bound_core {n : ℕ} (hn : 2 ≤ n) (q : ℕ)
    (hq : q ≤ 4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) * (Nat.log 2 (gpBlockSize n) + 1))) :
    (q : ℝ) ≤ 20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  simpa only [Nat.cast_ofNat] using gp_threeHalf_bound_of_cases (c := 20) hn
    (fun h16 => by
      have ht := gp_large_terms h16
      have h2 := Nat.mul_le_mul_left (4 * n) ht.clog_diff_le
      refine gp_large_linear_comb (a := 8) (cStair := 4) (cX := 14) h16 ?_ ht.conv_le
        (by norm_num) (by norm_num) (by norm_num)
      linarith)
    (fun hlt => (Nat.pow_le_pow_left hq 2).trans (small_gp_concrete hn hlt).conv_sq_le)

end GpBlockBounds

section DistinctThreeSumBounds

private lemma linear_nlog_bound_real_le {n a b c : ℕ} (hn : 3 ≤ n)
    (hlarge : ((a : ℝ) + (b : ℝ) / 5) * (27 / 40 : ℝ) ≤ (c : ℝ))
    (hsmall : ∀ m : ℕ, 3 ≤ m → m < 16 →
      (a * m * (if m < 6 then 3 else if m < 14 then 4 else 5) + b * m) ^ 2 ≤ 2 * c ^ 2 * m ^ 3) :
    ((a * n * logParam n + b * n : ℕ) : ℝ) ≤ (c : ℝ) * gpLogScaleReal n := by
  by_cases h16 : 16 ≤ n
  · have hL5 : (5 : ℝ) ≤ (logParam n : ℝ) := by exact_mod_cast five_le_logParam h16
    have hnL := mul_logParam_le_logb h16
    have hbn : (b : ℝ) * (n : ℝ) ≤ ((b : ℝ) / 5) * ((n : ℝ) * (logParam n : ℝ)) := by
      have hbn_nn : (0 : ℝ) ≤ (b : ℝ) * (n : ℝ) := by positivity
      nlinarith
    have hnn : 0 ≤ gpLogScaleReal n := gpLogScaleReal_nonneg n
    have hcast : ((a * n * logParam n + b * n : ℕ) : ℝ) =
        (a : ℝ) * ((n : ℝ) * (logParam n : ℝ)) + (b : ℝ) * (n : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul]
      ring
    rw [hcast]
    nlinarith
  · have hL_le := (small_gp_bounds (by omega) (by omega : n < 16)).logParam_le
    have hub : a * n * logParam n + b * n ≤
        a * n * (if n < 6 then 3 else if n < 14 then 4 else 5) + b * n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (a * n) hL_le) _
    exact real_le_of_sq_nat_le (c := c) (by omega)
      ((Nat.pow_le_pow_left hub 2).trans (hsmall n hn (by omega)))

/-- Real bound `2 n L + 3 n ≤ 5 * gpLogScaleReal n` for the distinct-3SUM prefix phase. -/
theorem distinctThreeSum_prefix_real_le {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n * logParam n + 3 * n : ℕ) : ℝ) ≤ 5 * gpLogScaleReal n := by
  simpa only [Nat.cast_ofNat] using linear_nlog_bound_real_le (a := 2) (b := 3) (c := 5) hn
    (by norm_num) fun m hm h16 => by split_ifs <;> nlinarith

/-- Real bound `2 n (2 L + 1) ≤ 6 * gpLogScaleReal n` for the Case-3 Fredman log term. -/
theorem distinctThreeSum_case3_term1_real_le {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n * (2 * logParam n + 1) : ℕ) : ℝ) ≤ 6 * gpLogScaleReal n := by
  have heq : 2 * n * (2 * logParam n + 1) = 4 * n * logParam n + 2 * n := by ring
  rw [heq]
  simpa only [Nat.cast_ofNat] using linear_nlog_bound_real_le (a := 4) (b := 2) (c := 6) hn
    (by norm_num) fun m hm h16 => by split_ifs <;> nlinarith

/-- Real bound for the Case-3 difference-and-staircase terms on `R ≥ 3` runs. -/
theorem distinctThreeSum_case3_term2_real_le {R : ℕ} (hR : 3 ≤ R) :
    ((2 * (gpDiffCount R (gpBlockSize R) - 1) +
        R * ((2 * gpGridSize R (gpBlockSize R) - 1) *
          (Nat.log 2 (gpBlockSize R * gpBlockSize R) + 3)) : ℕ) : ℝ) ≤
      13 * gpLogScaleReal R := by
  by_cases h16 : 16 ≤ R
  · have ht := gp_large_terms h16
    have hsum : ((2 * (gpDiffCount R (gpBlockSize R) - 1) +
          R * ((2 * gpGridSize R (gpBlockSize R) - 1) *
            (Nat.log 2 (gpBlockSize R * gpBlockSize R) + 3)) : ℕ) : ℝ) ≤
        11 * gpScaleReal R := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith [ht.diff_real_le, ht.stair_three_le]
    exact gp_X_to_logb h16 hsum (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using real_le_of_sq_nat_le (c := 13) (by omega)
      (small_gp_concrete (by omega) (by omega)).distinct_sq_le

/-- `Nat.clog 2 (gpDiffCount R (gpBlockSize R) + 1) ≤ 2 * logParam n + 1` for `1 ≤ R ≤ n`. -/
theorem clog_gpBlock_le {R n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) :
    Nat.clog 2 (gpDiffCount R (gpBlockSize R) + 1) ≤ 2 * logParam n + 1 := by
  set s := gpBlockSize R
  have hs_le_R : s ≤ R := min_le_left _ _
  have hs_pos : 1 ≤ s := le_min hR (le_max_left 1 _)
  have hmR : gpDiffCount R s ≤ 2 * n * n :=
    (gpDiffCount_le_two_mul hs_pos hs_le_R).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRn) (hs_le_R.trans hRn))
  have h1 : n + 2 < 2 ^ logParam n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have : gpDiffCount R s + 1 ≤ 2 * ((n + 2) * (n + 2)) := by nlinarith
  nat_log

/-- Discrete prefix query bound for distinct-position 3SUM (`n ≥ 3`). -/
theorem distinctThreeSum_prefix_nat_le {n : ℕ} (hn3 : 3 ≤ n) :
    n * Nat.clog 2 n + (n - 1) + (Nat.log 2 n + 2) + n * (Nat.log 2 n + 2) ≤
      2 * n * logParam n + 3 * n := by
  have hclog_n : Nat.clog 2 n ≤ logParam n :=
    (Nat.clog_mono_right 2 (by omega : n ≤ n + 1)).trans (clog_le_logParam n)
  have hlog_n : Nat.log 2 n + 1 ≤ logParam n := by
    unfold logParam
    have := Nat.log_mono_right (b := 2) (by omega : n ≤ n + 2)
    omega
  have h1 : n * Nat.clog 2 n ≤ n * logParam n := Nat.mul_le_mul_left n hclog_n
  have h2 : n * (Nat.log 2 n + 2) ≤ n * logParam n + n := by
    have hmul := Nat.mul_le_mul_left n hlog_n
    have hexp : n * (Nat.log 2 n + 2) = n * (Nat.log 2 n + 1) + n := by ring
    omega
  have h3 : Nat.log 2 n + 2 ≤ n + 1 := by
    have hlog_le : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (b := 2) (by omega)
    by_cases h16 : 16 ≤ n
    · have := three_mul_logParam_le h16
      unfold logParam at this
      omega
    · have hL_le := (small_gp_bounds (n := n) (by omega) (by omega)).logParam_le
      unfold logParam at hL_le
      split_ifs at hL_le <;> omega
  have h4 : 2 * n * logParam n = n * logParam n + n * logParam n := by ring
  omega

end DistinctThreeSumBounds

end Cslib.Query.ThreeSum
