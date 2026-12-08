/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Discrepancy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Probability.BitString.Rademacher.Tail
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Shearer
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spencer's theorem via the entropy–pigeonhole partial coloring method

This module formalizes **Spencer's theorem** ([Spencer1985], [AlonSpencer2016]) for arbitrary real
matrices with entries in `[-1, 1]` using the entropy–pigeonhole partial coloring method:

1. **Entropy–pigeonhole partial coloring (`exists_partialColoring_discrepancy_le`):**
   For any `A : Matrix m n ℝ` with `|A i j| ≤ 1`, `1 ≤ Fintype.card n`, and `2 ≤ λ` satisfying
   `(41 / 10) * Fintype.card m * exp (-3 * λ ^ 2 / 8) ≤ (3 / 40) * Fintype.card n`, there exists a
   partial coloring `z : n → ℤ` with `z j ∈ {-1, 0, 1}`, strictly more than `(3 / 10) * |n|`
   nonzero entries, and `|∑ j, A i j * z j| ≤ λ * √|n|` for every row `i : m`.
   The proof combines:
   * subadditivity of finite Shannon entropy
     (`Cslib.Probability.PMF.entropy_le_sum_entropy_map_eval`),
   * one-sided sub-Gaussian Rademacher concentration on `[-1, 1]` dot products
     (`Cslib.BitString.dens_sum_mul_signVal_ge_le`),
   * exact-square exponential domination `1 + x ≤ 2 * exp (x / 4)` for bucketed tail entropy,
   * average-value bucket selection (`∃ b*, p(b*) ≥ exp (-H_nats)`), and
   * the binary Hamming-ball entropy bound (`Cslib.sum_choose_le_exp_mul_binEntropy`).
2. **Spencer's iterated discrepancy bound (`matrixDiscrepancy_le_mul_sqrt` and
   `matrixDiscrepancy_le_mul_sqrt_of_le`):**
   Strong induction on `Fintype.card n` with `(27 / 2) * √(n * (ln (2 m / n + e) + 7 / 2))` yields:
   * `matrixDiscrepancy A ≤ 29 * √(n * ln (2 m / n + e))` for all `m, n` and all `[-1, 1]`
     matrices `A` (matching Spencer's `O(√(n log (2 m / n)))` law with an explicit machine-checked
     constant),
   * `matrixDiscrepancy A ≤ 32 * √n` whenever `Fintype.card m ≤ Fintype.card n`, and
   * the direct set-system specialization `setSystemDiscrepancy_le_mul_sqrt`.

## Scope

* Proves the explicit constants `29 √(n ln (2 m / n + e))` and `32 √n` (`m ≤ n`) via the
  symmetric Hoeffding-bucket partial coloring method; Spencer's adaptive `6 √n` constant
  optimization is outside the scope of this file.

## References

* [J. H. Spencer, *Six standard deviations suffice*, Transactions of the American Mathematical
  Society 289(2): 679–706, 1985][Spencer1985]
* [N. Alon, J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016]
-/

public section

open Finset Real Cslib.Probability.PMF

namespace Cslib.Combinatorics.Discrepancy

/-! ### 1. Elementary entropy, Hoeffding, and numeric bounds -/

section EntropyHelpers

/-- Average-value bucket selection: every finite distribution `q` has a supported outcome `y` with
`exp (-H_nats(q)) ≤ (q y).toReal`, where `H_nats(q) = ∑ y, Real.negMulLog (q y).toReal`. -/
private theorem exists_exp_neg_entropy_le {β : Type*} [Fintype β] (q : PMF β) {H : ℝ}
    (hH : ∑ y : β, Real.negMulLog (q y).toReal ≤ H) :
    ∃ y : β, Real.exp (-H) ≤ (q y).toReal := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨y, hy, hsurp⟩ := exists_surprisal_eq_minEntropy q
  have hle : surprisal q y ≤ H / Real.log 2 := by
    rw [hsurp]
    refine (minEntropy_le_entropy q).trans ?_
    rw [entropy_eq_sum]
    exact div_le_div_of_nonneg_right hH hlog2.le
  refine ⟨y, ?_⟩
  have hmass : (2 : ℝ) ^ (-(H / Real.log 2)) ≤ (q y).toReal :=
    (surprisal_le_iff_mass_ge q y hy).mp hle
  rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_neg,
    mul_div_cancel₀ _ hlog2.ne'] at hmass

/-- Elementary monotonicity of `Real.negMulLog` on `[0, exp (-1)]`. -/
private theorem negMulLog_mono_on_Icc {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ Real.exp (-1)) :
    Real.negMulLog p ≤ Real.negMulLog q := by
  have hq_le1 : q ≤ 1 := hq.trans (Real.exp_le_one_iff.2 (by norm_num))
  by_cases hp : p = 0
  · subst hp
    rw [Real.negMulLog_zero]
    exact Real.negMulLog_nonneg (hp0.trans hpq) hq_le1
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have hq_pos : 0 < q := hp_pos.trans_le hpq
    have hlogq : Real.log q ≤ -1 := by
      have := Real.log_le_log hq_pos hq
      rwa [Real.log_exp] at this
    have hlog_qp : Real.log (q / p) ≤ q / p - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have hmul : p * Real.log (q / p) ≤ q - p := by
      have := mul_le_mul_of_nonneg_left hlog_qp hp_pos.le
      have hr : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
      linarith
    rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hmul
    rw [Real.negMulLog, Real.negMulLog]
    nlinarith

/-- Perfect-square exponential domination: `1 + x ≤ 2 * exp (x / 4)` for all `x ≥ 0`. -/
private theorem one_add_le_two_mul_exp_div_four {x : ℝ} (hx : 0 ≤ x) :
    1 + x ≤ 2 * Real.exp (x / 4) := by
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 4 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hexp
  nlinarith [sq_nonneg (x / 4 - 1)]

/-- Pushforward mass of the uniform distribution on `n → Bool` as fiber cardinality over `2 ^ |n|`.
-/
private theorem toReal_uniformOfFintype_boolFun_map {n β : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq β] (f : (n → Bool) → β) (y : β) :
    (((uniformOfFintype (n → Bool)).map f y).toReal) =
      (#{x : n → Bool | f x = y} : ℝ) / ((2 : ℝ) ^ Fintype.card n) := by
  have h := toReal_uniformOfFintype_map_apply (α := n → Bool) f y
  rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- One-sided sub-Gaussian tail for symmetric `±1` weighted sums with weights in `[-1, 1]`:
`#{x : n → Bool | u * √|n| ≤ ∑ j, a j * (±1)} / 2 ^ |n| ≤ exp (-u ^ 2 / 2)`. -/
private theorem card_filter_sum_sign_ge_le_exp {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 0 < Fintype.card n) (a : n → ℝ) (ha : ∀ j, |a j| ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    (#{x : n → Bool | u * Real.sqrt (Fintype.card n : ℝ) ≤
        ∑ j : n, a j * (if x j then (1 : ℝ) else -1)} : ℝ) /
      ((2 : ℝ) ^ Fintype.card n) ≤ Real.exp (-(u ^ 2 / 2)) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast hn
  have ha2 : ∑ j : n, (-a j) ^ 2 ≤ (Fintype.card n : ℝ) := by
    calc ∑ j : n, (-a j) ^ 2 ≤ ∑ _j : n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [neg_sq, ← sq_abs]
          nlinarith [ha j, abs_nonneg (a j)]
      _ = (Fintype.card n : ℝ) := by simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
  have htail := Cslib.BitString.dens_sum_mul_signVal_ge_le (fun j => -a j) hN_pos ha2
    (mul_nonneg hu (Real.sqrt_nonneg (Fintype.card n : ℝ)))
  have hset :
      ({x : n → Bool | u * Real.sqrt (Fintype.card n : ℝ) ≤
          ∑ j : n, (-a j) * Cslib.BitString.signVal (x j)} : Finset _) =
        ({x : n → Bool | u * Real.sqrt (Fintype.card n : ℝ) ≤
          ∑ j : n, a j * (if x j then (1 : ℝ) else -1)} : Finset _) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    have hsum : ∑ j : n, (-a j) * Cslib.BitString.signVal (x j) =
        ∑ j : n, a j * (if x j then (1 : ℝ) else -1) :=
      Finset.sum_congr rfl fun j _ => by
        cases x j <;> simp only [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
          Bool.false_eq_true, ↓reduceIte] <;> ring
    rw [hsum]
  have hexp : -((u * Real.sqrt (Fintype.card n : ℝ)) ^ 2) / (2 * (Fintype.card n : ℝ)) =
      -(u ^ 2 / 2) := by
    rw [mul_pow, Real.sq_sqrt hN_pos.le]
    field_simp [hN_pos.ne']
  rw [hset, hexp, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at htail
  exact htail

/-- Exact numeric gap `Real.binEntropy (3 / 10) < Real.log 2 - 3 / 40`. -/
private theorem binEntropy_three_tenths_lt :
    Real.binEntropy (3 / 10 : ℝ) < Real.log 2 - 3 / 40 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h7 : (1 : ℝ) - 3 / 10 = 7 / 10 := by norm_num
  rw [h7]
  have hpow : Real.exp 3 < ((2 ^ 10 * 3 ^ 3 * 7 ^ 7 : ℝ) / 10 ^ 10) ^ 4 := by
    have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 < (272 / 100 : ℝ) ^ 3 := by
      have : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [this]
      exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
    linarith [show (272 / 100 : ℝ) ^ 3 < ((2 ^ 10 * 3 ^ 3 * 7 ^ 7 : ℝ) / 10 ^ 10) ^ 4 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 3) hpow
  rw [Real.log_exp, Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hlog310 : Real.log (3 / 10 : ℝ) = Real.log 3 - Real.log 10 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog710 : Real.log (7 / 10 : ℝ) = Real.log 7 - Real.log 10 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hlog310, hlog710]
  cast_linarith [hlog]

/-- Elementary exponential lower bound `(27 / 10) ^ k < exp k` for `k ≠ 0`. -/
private theorem pow_27_div_10_lt_exp {k : ℕ} (hk : k ≠ 0) :
    (27 / 10 : ℝ) ^ k < Real.exp k := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : Real.exp k = (Real.exp 1) ^ k := by
    rw [← Real.exp_natCast_mul, mul_one]
  rw [hpow]
  exact pow_lt_pow_left₀ he (by norm_num) hk

/-- Elementary bound `Real.log (10 / 7) < 3 / 8` from `(10 / 7) ^ 8 < (27 / 10) ^ 3 < e ^ 3`. -/
private theorem log_ten_div_seven_lt : Real.log (10 / 7 : ℝ) < 3 / 8 := by
  have hpow : (10 / 7 : ℝ) ^ 8 < Real.exp 3 := by
    have he3 : (27 / 10 : ℝ) ^ 3 < Real.exp 3 := by
      simpa only [Nat.cast_ofNat] using pow_27_div_10_lt_exp (k := 3) (by decide)
    exact (show (10 / 7 : ℝ) ^ 8 < (27 / 10 : ℝ) ^ 3 by norm_num).trans he3
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  cast_linarith [hlog]

/-- Lower bound `1 ≤ log (2 * M / k + e)` for all natural numbers `M, k`. -/
private theorem one_le_log_two_mul_div_add_exp_one (M k : ℕ) :
    1 ≤ Real.log (2 * (M : ℝ) / (k : ℝ) + Real.exp 1) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * (M : ℝ) / (k : ℝ) + Real.exp 1) :=
        Real.log_le_log (Real.exp_pos 1)
          (by linarith [show (0 : ℝ) ≤ 2 * (M : ℝ) / (k : ℝ) by positivity])

/-- Raw signed integer bucket index for a row sum `∑ j, a j * (±1)`. -/
private noncomputable def rowBucketRaw {n : Type*} [Fintype n] (a : n → ℝ) (lam : ℝ)
    (x : n → Bool) : ℤ :=
  ⌊((∑ j : n, a j * (if x j then (1 : ℝ) else -1)) + lam * Real.sqrt (Fintype.card n : ℝ)) /
    (2 * lam * Real.sqrt (Fintype.card n : ℝ))⌋

/-- Bounds `- (|n| + 1) ≤ rowBucketRaw a lam x < (|n| + 1) + 1` for `|a j| ≤ 1`, `2 ≤ lam`. -/
private theorem rowBucketRaw_bounds {n : Type*} [Fintype n] (hn : 0 < Fintype.card n)
    (a : n → ℝ) (ha : ∀ j, |a j| ≤ 1) {lam : ℝ} (hlam : 2 ≤ lam) (x : n → Bool) :
    -((Fintype.card n + 1 : ℕ) : ℤ) ≤ rowBucketRaw a lam x ∧
      rowBucketRaw a lam x < ((Fintype.card n + 1 : ℕ) : ℤ) + 1 := by
  set N := Fintype.card n
  set Δ := 2 * lam * Real.sqrt (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hn
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    positivity
  have hΔ_ge4 : (4 : ℝ) ≤ Δ := by
    dsimp only [Δ]
    nlinarith
  have hS_abs : |∑ j : n, a j * (if x j then (1 : ℝ) else -1)| ≤ (N : ℝ) := by
    calc |∑ j : n, a j * (if x j then (1 : ℝ) else -1)|
        ≤ ∑ j : n, |a j * (if x j then (1 : ℝ) else -1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          have h1 : |if x j then (1 : ℝ) else -1| = 1 := by
            cases x j <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_one, abs_neg]
          rw [h1, mul_one]
          exact ha j
      _ = (N : ℝ) := by simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, N]
  have hlo : -((N + 1 : ℕ) : ℝ) ≤
      ((∑ j : n, a j * (if x j then (1 : ℝ) else -1)) + lam * Real.sqrt (N : ℝ)) / Δ := by
    rw [le_div_iff₀ hΔ_pos]
    have h1 := (abs_le.1 hS_abs).1
    cast_nlinarith
  have hhi : ((∑ j : n, a j * (if x j then (1 : ℝ) else -1)) + lam * Real.sqrt (N : ℝ)) / Δ <
      ((N + 1 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hΔ_pos]
    have h1 := (abs_le.1 hS_abs).2
    cast_nlinarith
  exact ⟨Int.le_floor.2 (by exact_mod_cast hlo), Int.floor_lt.2 (by exact_mod_cast hhi)⟩

/-- Shifted integer bucket index for a row sum `∑ j, a j * (±1)` in `Fin (2 * (N + 1) + 1)`. -/
private noncomputable def rowBucketFin {n : Type*} [Fintype n] (hn : 0 < Fintype.card n)
    (a : n → ℝ) (ha : ∀ j, |a j| ≤ 1) {lam : ℝ} (hlam : 2 ≤ lam) (x : n → Bool) :
    Fin (2 * (Fintype.card n + 1) + 1) :=
  ⟨(rowBucketRaw a lam x + (Fintype.card n + 1 : ℕ)).toNat, by
    have ⟨hlo_z, hhi_z⟩ := rowBucketRaw_bounds hn a ha hlam x
    omega⟩

/-- Signed integer index corresponding to `k : Fin (2 * (N + 1) + 1)`. -/
private def bucketToInt (N : ℕ) (k : Fin (2 * (N + 1) + 1)) : ℤ :=
  (k.val : ℤ) - (N + 1 : ℕ)

private theorem bucketToInt_rowBucketFin {n : Type*} [Fintype n] (hn : 0 < Fintype.card n)
    (a : n → ℝ) (ha : ∀ j, |a j| ≤ 1) {lam : ℝ} (hlam : 2 ≤ lam) (x : n → Bool) :
    bucketToInt (Fintype.card n) (rowBucketFin hn a ha hlam x) =
      ⌊((∑ j : n, a j * (if x j then (1 : ℝ) else -1)) +
          lam * Real.sqrt (Fintype.card n : ℝ)) /
        (2 * lam * Real.sqrt (Fintype.card n : ℝ))⌋ := by
  have hlo_z := (rowBucketRaw_bounds hn a ha hlam x).1
  dsimp only [bucketToInt, rowBucketFin]
  have hnn : 0 ≤ rowBucketRaw a lam x + ((Fintype.card n + 1 : ℕ) : ℤ) := by omega
  rw [Int.toNat_of_nonneg hnn]
  dsimp only [rowBucketRaw]
  ring

/-- If every `x : n → Bool` with `P x` satisfies `u * √|n| ≤ ∑ j, c j * (±1)` for weights
`|c j| ≤ 1`, then `#{x | P x} / 2 ^ |n| ≤ exp (-u ^ 2 / 2)`. -/
private theorem card_filter_le_exp_of_sum_sign_ge {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 0 < Fintype.card n) (P : (n → Bool) → Prop) [DecidablePred P]
    (c : n → ℝ) (hc : ∀ j, |c j| ≤ 1) {u : ℝ} (hu : 0 ≤ u)
    (hsub : ∀ x : n → Bool, P x →
      u * Real.sqrt (Fintype.card n : ℝ) ≤ ∑ j : n, c j * (if x j then (1 : ℝ) else -1)) :
    (#{x : n → Bool | P x} : ℝ) / ((2 : ℝ) ^ Fintype.card n) ≤ Real.exp (-(u ^ 2 / 2)) := by
  classical
  have hsub' : (Finset.univ.filter P) ⊆
      Finset.univ.filter fun x : n → Bool =>
        u * Real.sqrt (Fintype.card n : ℝ) ≤ ∑ j : n, c j * (if x j then (1 : ℝ) else -1) :=
    fun x hx => mem_filter.2 ⟨mem_univ _, hsub x (mem_filter.1 hx).2⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card hsub')) (by positivity)).trans
    (card_filter_sum_sign_ge_le_exp hn c hc hu)

/-- Sub-Gaussian tail bound on any nonzero bucket `bucketToInt N k ≠ 0`. -/
private theorem rowBucketFin_tail_le {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 0 < Fintype.card n) (a : n → ℝ) (ha : ∀ j, |a j| ≤ 1) {lam : ℝ} (hlam : 2 ≤ lam)
    (k : Fin (2 * (Fintype.card n + 1) + 1)) (hk : bucketToInt (Fintype.card n) k ≠ 0) :
    (((uniformOfFintype (n → Bool)).map (rowBucketFin hn a ha hlam) k).toReal) ≤
      Real.exp (-(((2 * ((bucketToInt (Fintype.card n) k).natAbs : ℝ) - 1) * lam) ^ 2 / 2)) := by
  classical
  rw [toReal_uniformOfFintype_boolFun_map (rowBucketFin hn a ha hlam) k]
  let N := Fintype.card n
  let Δ := 2 * lam * Real.sqrt (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hn
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    positivity
  let b := rowBucketFin hn a ha hlam
  let u : ℝ := (2 * ((bucketToInt N k).natAbs : ℝ) - 1) * lam
  have hu_nn : 0 ≤ u := by
    dsimp only [u]
    cast_nlinarith [Int.natAbs_pos.2 hk]
  have hbx_of (x : n → Bool) (hbx_eq : b x = k) :
      ⌊((∑ j : n, a j * (if x j then (1 : ℝ) else -1)) + lam * Real.sqrt (N : ℝ)) / Δ⌋ =
        bucketToInt N k := by
    rw [← hbx_eq]
    exact (bucketToInt_rowBucketFin hn a ha hlam x).symm
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · refine card_filter_le_exp_of_sum_sign_ge hn _ (fun j => -a j)
      (fun j => (abs_neg (a j)).trans_le (ha j)) hu_nn fun x hbx_eq => ?_
    have hlt : ((∑ j : n, a j * (if x j then (1 : ℝ) else -1)) + lam * Real.sqrt (N : ℝ)) / Δ <
        (bucketToInt N k : ℝ) + 1 := by
      rw [← hbx_of x hbx_eq]
      exact Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hΔ_pos).1 hlt
    have hk_eq : (bucketToInt N k : ℝ) = -((bucketToInt N k).natAbs : ℝ) := by
      have : bucketToInt N k = -((bucketToInt N k).natAbs : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos hneg.le
        dsimp only [N] at this ⊢
        omega
      exact_mod_cast this
    have hsum_neg : ∑ j : n, (-a j) * (if x j then (1 : ℝ) else -1) =
        -(∑ j : n, a j * (if x j then (1 : ℝ) else -1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_neg]
    dsimp only [Δ, u] at hmul ⊢
    rw [hk_eq] at hmul
    linarith
  · refine card_filter_le_exp_of_sum_sign_ge hn _ a ha hu_nn fun x hbx_eq => ?_
    have hle : (bucketToInt N k : ℝ) ≤
        ((∑ j : n, a j * (if x j then (1 : ℝ) else -1)) + lam * Real.sqrt (N : ℝ)) / Δ := by
      rw [← hbx_of x hbx_eq]
      exact Int.floor_le _
    have hmul := (le_div_iff₀ hΔ_pos).1 hle
    have hk_eq : (bucketToInt N k : ℝ) = ((bucketToInt N k).natAbs : ℝ) := by
      have h1 : bucketToInt N k = ((bucketToInt N k).natAbs : ℤ) :=
        (Int.natAbs_of_nonneg hpos.le).symm
      conv_lhs => rw [h1]
      exact Int.cast_natCast _
    dsimp only [Δ, u] at hmul ⊢
    rw [hk_eq] at hmul
    linarith

/-- For any PMF `q` and distinguished outcome `k0`,
`-q(k0) log q(k0) ≤ 1 - q(k0) = ∑_{k ≠ k0} q(k)`. -/
private theorem negMulLog_le_sum_erase {β : Type*} [Fintype β] [DecidableEq β]
    (q : PMF β) (k0 : β) :
    Real.negMulLog (q k0).toReal ≤ ∑ k ∈ univ.erase k0, (q k).toReal := by
  have hsum1 : (q k0).toReal + ∑ k ∈ univ.erase k0, (q k).toReal = 1 := by
    rw [Finset.add_sum_erase univ (fun k => (q k).toReal) (mem_univ k0), sum_toReal]
  by_cases hp0 : (q k0).toReal = 0
  · rw [hp0, Real.negMulLog_zero]
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  · have hp_pos : 0 < (q k0).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    have hlog : Real.log ((q k0).toReal)⁻¹ ≤ ((q k0).toReal)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.2 hp_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [mul_sub, mul_inv_cancel₀ hp_pos.ne', mul_one] at hmul
    rw [Real.negMulLog]
    linarith

/-- Per-bucket entropy domination: for `2 ≤ u` and `0 ≤ p ≤ exp (-u^2 / 2)`,
`negMulLog p + p ≤ 2 * exp (-3 u^2 / 8)`. -/
private theorem negMulLog_add_self_le_two_mul_exp {p u : ℝ} (hp0 : 0 ≤ p) (hu : 2 ≤ u)
    (hpu : p ≤ Real.exp (-(u ^ 2 / 2))) :
    Real.negMulLog p + p ≤ 2 * Real.exp (-(3 * u ^ 2 / 8)) := by
  have hexp_le_e1 : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hnml_le : Real.negMulLog p ≤ (u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) := by
    have h1 := negMulLog_mono_on_Icc hp0 hpu hexp_le_e1
    rw [Real.negMulLog, Real.negMulLog, Real.log_exp] at h1
    rw [Real.negMulLog]
    linarith
  have hdom := one_add_le_two_mul_exp_div_four (show 0 ≤ u ^ 2 / 2 by positivity)
  calc Real.negMulLog p + p
      ≤ (1 + u ^ 2 / 2) * Real.exp (-(u ^ 2 / 2)) := by linarith
    _ ≤ (2 * Real.exp ((u ^ 2 / 2) / 4)) * Real.exp (-(u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le
    _ = 2 * Real.exp (-(3 * u ^ 2 / 8)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Geometric decay across odd-multiple buckets for `2 ≤ lam`. -/
private theorem exp_odd_square_le_geom {lam : ℝ} (hlam : 2 ≤ lam) (j : ℕ) :
    Real.exp (-(3 * ((2 * ((j + 1 : ℕ) : ℝ) - 1) * lam) ^ 2 / 8)) ≤
      Real.exp (-(3 * lam ^ 2 / 8)) * (1 / 100 : ℝ) ^ j := by
  have he12 : Real.exp (-12 : ℝ) ≤ (1 / 100 : ℝ) := by
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h100 : (100 : ℝ) ≤ Real.exp 12 := by
      have h212 : (100 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
      have hpow : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h2le 12
      have hex : (Real.exp 1) ^ 12 = Real.exp 12 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h100
  have hsq : (1 : ℝ) + 8 * (j : ℝ) ≤ (2 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    have hnat : 1 + 8 * j ≤ (2 * j + 1) ^ 2 := by rcases j with _ | j <;> nlinarith
    have heq : (2 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 = (((2 * j + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact_mod_cast hnat
  have hmul : 3 * lam ^ 2 / 8 + 12 * (j : ℝ) ≤
      3 * ((2 * ((j + 1 : ℕ) : ℝ) - 1) * lam) ^ 2 / 8 := by
    rw [mul_pow]
    have hlam2 : (4 : ℝ) ≤ lam ^ 2 := by nlinarith
    have hsq_lam : ((1 : ℝ) + 8 * (j : ℝ)) * lam ^ 2 ≤
        (2 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 * lam ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg lam)
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
  have h1 : Real.exp (-(3 * ((2 * ((j + 1 : ℕ) : ℝ) - 1) * lam) ^ 2 / 8)) ≤
      Real.exp (-(3 * lam ^ 2 / 8) + (j : ℝ) * (-12 : ℝ)) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_add, Real.exp_natCast_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le he12 j) (Real.exp_pos _).le)

/-- Sum of paired odd-square exponentials bounded by `(41 / 10) * exp (-3 * lam ^ 2 / 8)`. -/
private theorem sum_exp_odd_squares_le (N : ℕ) {lam : ℝ} (hlam : 2 ≤ lam) :
    ∑ r ∈ Finset.Icc 1 (N + 1),
        4 * Real.exp (-(3 * ((2 * (r : ℝ) - 1) * lam) ^ 2 / 8)) ≤
      (41 / 10 : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) := by
  have hshift :
      ∑ r ∈ Finset.Icc 1 (N + 1),
          4 * Real.exp (-(3 * ((2 * (r : ℝ) - 1) * lam) ^ 2 / 8)) =
        ∑ j ∈ Finset.range (N + 1),
          4 * Real.exp (-(3 * ((2 * ((j + 1 : ℕ) : ℝ) - 1) * lam) ^ 2 / 8)) := by
    refine Finset.sum_nbij (fun r => r - 1) (fun r hr => Finset.mem_range.2 (by
      rw [Finset.mem_Icc] at hr
      omega))
      (fun r₁ hr₁ r₂ hr₂ heq => by
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
        omega)
      (fun j hj => ⟨j + 1, Finset.mem_coe.2 (Finset.mem_Icc.2
        ⟨by omega, by
          have hjlt := Finset.mem_range.1 (Finset.mem_coe.1 hj)
          omega⟩),
        Nat.add_sub_cancel j 1⟩)
      (fun r hr => by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
        rw [Nat.sub_add_cancel hr1])
  rw [hshift]
  have hsum_pow : ∑ j ∈ Finset.range (N + 1), (1 / 100 : ℝ) ^ j ≤ 41 / 40 := by
    rw [geom_sum_eq (by norm_num : (1 / 100 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ (N + 1) := by positivity
    have hdiv : ((1 / 100 : ℝ) ^ (N + 1) - 1) / (1 / 100 - 1) =
        (1 - (1 / 100 : ℝ) ^ (N + 1)) * (100 / 99) := by ring
    rw [hdiv]
    linarith
  calc ∑ j ∈ Finset.range (N + 1),
          4 * Real.exp (-(3 * ((2 * ((j + 1 : ℕ) : ℝ) - 1) * lam) ^ 2 / 8))
      ≤ ∑ j ∈ Finset.range (N + 1),
          (4 * Real.exp (-(3 * lam ^ 2 / 8))) * (1 / 100 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_left (exp_odd_square_le_geom hlam j)
            (by norm_num : (0 : ℝ) ≤ 4)
          linarith
    _ = (4 * Real.exp (-(3 * lam ^ 2 / 8))) * ∑ j ∈ Finset.range (N + 1), (1 / 100 : ℝ) ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * Real.exp (-(3 * lam ^ 2 / 8))) * (41 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_pow (by positivity)
    _ = (41 / 10 : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) := by ring

/-- Single-row bucket entropy bound in nats: for `|a j| ≤ 1`, `N ≥ 1`, and `2 ≤ λ`,
`rowBucketFin` has Shannon entropy in nats at most `(41 / 10) * exp (-3 * λ ^ 2 / 8)`. -/
private theorem row_bucket_entropy_le {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 0 < Fintype.card n) (a : n → ℝ) (ha : ∀ j, |a j| ≤ 1) {lam : ℝ} (hlam : 2 ≤ lam) :
    ∑ k : Fin (2 * (Fintype.card n + 1) + 1),
      Real.negMulLog (((uniformOfFintype (n → Bool)).map (rowBucketFin hn a ha hlam) k).toReal) ≤
      (41 / 10 : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) := by
  classical
  set N := Fintype.card n
  let q := (uniformOfFintype (n → Bool)).map (rowBucketFin hn a ha hlam)
  let k0 : Fin (2 * (N + 1) + 1) := ⟨N + 1, by omega⟩
  have hk0_iff (k : Fin (2 * (N + 1) + 1)) : bucketToInt N k = 0 ↔ k = k0 := by
    simp only [bucketToInt, k0, Fin.ext_iff]
    omega
  have hsum_split :
      ∑ k : Fin (2 * (N + 1) + 1), Real.negMulLog (q k).toReal ≤
        ∑ k ∈ univ.erase k0, (Real.negMulLog (q k).toReal + (q k).toReal) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ k0), Finset.sum_add_distrib]
    linarith [negMulLog_le_sum_erase q k0]
  have h1 : ∑ k ∈ univ.erase k0, (Real.negMulLog (q k).toReal + (q k).toReal) ≤
      ∑ k ∈ univ.erase k0,
        2 * Real.exp (-(3 * ((2 * ((bucketToInt N k).natAbs : ℝ) - 1) * lam) ^ 2 / 8)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hne : bucketToInt N k ≠ 0 := fun heq => (mem_erase.1 hk).1 ((hk0_iff k).1 heq)
    exact negMulLog_add_self_le_two_mul_exp ENNReal.toReal_nonneg
      (by cast_nlinarith [Int.natAbs_pos.2 hne])
      (rowBucketFin_tail_le hn a ha hlam k hne)
  have hfib : ∑ k ∈ univ.erase k0,
        2 * Real.exp (-(3 * ((2 * ((bucketToInt N k).natAbs : ℝ) - 1) * lam) ^ 2 / 8)) =
      ∑ r ∈ Finset.Icc 1 (N + 1),
        ∑ _k ∈ (univ.erase k0).filter (fun k => (bucketToInt N k).natAbs = r),
          2 * Real.exp (-(3 * ((2 * (r : ℝ) - 1) * lam) ^ 2 / 8)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => (bucketToInt N k).natAbs)
      (t := Finset.Icc 1 (N + 1))]
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k hk => ?_
      rw [(mem_filter.1 hk).2]
    · intro k hk
      have hne : bucketToInt N k ≠ 0 := fun heq => (mem_erase.1 hk).1 ((hk0_iff k).1 heq)
      have hlt := k.isLt
      rw [Finset.mem_Icc]
      refine ⟨Int.natAbs_pos.2 hne, ?_⟩
      dsimp only [bucketToInt]
      omega
  have hpair : ∑ r ∈ Finset.Icc 1 (N + 1),
        ∑ _k ∈ (univ.erase k0).filter (fun k => (bucketToInt N k).natAbs = r),
          2 * Real.exp (-(3 * ((2 * (r : ℝ) - 1) * lam) ^ 2 / 8)) ≤
      ∑ r ∈ Finset.Icc 1 (N + 1),
        4 * Real.exp (-(3 * ((2 * (r : ℝ) - 1) * lam) ^ 2 / 8)) := by
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard2 : #((univ.erase k0).filter fun k => (bucketToInt N k).natAbs = r) ≤ 2 := by
      have hr_le : r ≤ N + 1 := (Finset.mem_Icc.1 hr).2
      have hsub : ((univ.erase k0).filter fun k => (bucketToInt N k).natAbs = r) ⊆
          ({⟨N + 1 + r, by omega⟩, ⟨N + 1 - r, by omega⟩} : Finset (Fin (2 * (N + 1) + 1))) := by
        intro k hk
        have habs : (bucketToInt N k).natAbs = r := (mem_filter.1 hk).2
        simp only [mem_insert, mem_singleton, Fin.ext_iff]
        dsimp only [bucketToInt] at habs
        omega
      exact (card_le_card hsub).trans card_le_two
    cast_nlinarith [hcard2, Real.exp_pos (-(3 * ((2 * (r : ℝ) - 1) * lam) ^ 2 / 8))]
  exact hsum_split.trans (h1.trans (hfib.le.trans (hpair.trans (sum_exp_odd_squares_le N hlam))))

end EntropyHelpers

/-! ### 2. Entropy–pigeonhole partial coloring lemma -/

section PartialColoringHelpers

/-- The binary Hamming ball of radius `⌊(3 / 10) * |n|⌋` has strictly fewer than
`exp ((log 2 - 3 / 40) * |n|)` points when `0 < |n|`. -/
private theorem card_hammingBall_three_tenths_lt_exp {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 0 < Fintype.card n) (x : n → Bool) :
    (#{y : n → Bool | hammingDist x y ≤ ⌊(3 / 10 : ℝ) * (Fintype.card n : ℝ)⌋₊} : ℝ) <
      Real.exp ((Real.log 2 - 3 / 40) * (Fintype.card n : ℝ)) := by
  set N : ℕ := Fintype.card n
  set r : ℕ := ⌊(3 / 10 : ℝ) * (N : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hn
  have hball_eq :
      (#{y : n → Bool | hammingDist x y ≤ r} : ℝ) =
        ((∑ j ∈ Finset.range (r + 1), N.choose j : ℕ) : ℝ) := by
    have h1 := Cslib.Code.card_filter_hammingDist_le_eq_sum x r
    have h2 : ∀ j, #{y : n → Bool | hammingDist x y = j} = N.choose j := fun j => by
      simpa only [Fintype.card_bool, Nat.add_one_sub_one, one_pow, mul_one, N] using
        Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow
          (β := fun _ : n => Bool) (q := 2) (fun _ => Fintype.card_bool) x j
    rw [h1]
    exact_mod_cast Finset.sum_congr rfl fun j _ => h2 j
  have hball_ent : (#{y : n → Bool | hammingDist x y ≤ r} : ℝ) ≤
      Real.exp ((N : ℝ) * Real.binEntropy (3 / 10 : ℝ)) := by
    rw [hball_eq, Nat.cast_sum]
    exact Cslib.sum_choose_le_exp_mul_binEntropy (α := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
      (Nat.floor_le (by positivity))
  have hexp_lt :
      Real.exp ((N : ℝ) * Real.binEntropy (3 / 10 : ℝ)) <
        Real.exp ((Real.log 2 - 3 / 40) * (N : ℝ)) := by
    apply Real.exp_lt_exp.2
    have := mul_lt_mul_of_pos_left binEntropy_three_tenths_lt hN_pos
    linarith
  exact hball_ent.trans_lt hexp_lt

/-- Two `±1` colorings landing in the same `rowBucketFin` have half-difference discrepancy at most
`lam * √|n|`. -/
private theorem abs_sum_partial_le_of_same_rowBucketFin {n : Type*} [Fintype n]
    (hn : 0 < Fintype.card n) (a : n → ℝ) (ha : ∀ j, |a j| ≤ 1) {lam : ℝ} (hlam : 2 ≤ lam)
    {x y : n → Bool} (hxy : rowBucketFin hn a ha hlam x = rowBucketFin hn a ha hlam y) :
    |∑ j : n, a j * ((if x j = y j then (0 : ℤ) else if x j then 1 else -1 : ℤ) : ℝ)| ≤
      lam * Real.sqrt (Fintype.card n : ℝ) := by
  set N : ℕ := Fintype.card n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hn
  let Δ : ℝ := 2 * lam * Real.sqrt (N : ℝ)
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    positivity
  let sx : ℝ := ∑ j : n, a j * (if x j then (1 : ℝ) else -1)
  let sy : ℝ := ∑ j : n, a j * (if y j then (1 : ℝ) else -1)
  have hfloor_eq :
      ⌊(sx + lam * Real.sqrt (N : ℝ)) / Δ⌋ = ⌊(sy + lam * Real.sqrt (N : ℝ)) / Δ⌋ := by
    rw [← bucketToInt_rowBucketFin hn a ha hlam x, ← bucketToInt_rowBucketFin hn a ha hlam y]
    exact congrArg (bucketToInt N) hxy
  have h1 := (le_div_iff₀ hΔ_pos).1 (Int.floor_le ((sx + lam * Real.sqrt (N : ℝ)) / Δ))
  have h2 := (div_lt_iff₀ hΔ_pos).1 (Int.lt_floor_add_one ((sx + lam * Real.sqrt (N : ℝ)) / Δ))
  have h3 := (le_div_iff₀ hΔ_pos).1 (Int.floor_le ((sy + lam * Real.sqrt (N : ℝ)) / Δ))
  have h4 := (div_lt_iff₀ hΔ_pos).1 (Int.lt_floor_add_one ((sy + lam * Real.sqrt (N : ℝ)) / Δ))
  rw [← hfloor_eq] at h3 h4
  have hdiff_lt : |sx - sy| < Δ := by
    rw [abs_lt]
    constructor <;> linarith
  have hz_eq :
      (∑ j : n, a j * ((if x j = y j then (0 : ℤ) else if x j then 1 else -1 : ℤ) : ℝ)) =
        (sx - sy) / 2 := by
    dsimp only [sx, sy]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases x j <;> cases y j <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Int.cast_zero,
        Int.cast_one, Int.cast_neg] <;> ring
  rw [hz_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  dsimp only [Δ] at hdiff_lt
  linarith

/-- Subadditivity of finite Shannon entropy bounds the joint row-bucket entropy in nats by
`(41 / 10) * |m| * exp (-3 * lam ^ 2 / 8)`. -/
private theorem total_bucket_entropy_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (hn : 0 < Fintype.card n) (A : Matrix m n ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    {lam : ℝ} (hlam : 2 ≤ lam) :
    let q := (uniformOfFintype (n → Bool)).map fun x => fun i : m =>
      rowBucketFin hn (A i) (hA i) hlam x
    ∑ y, Real.negMulLog (q y).toReal ≤
      (41 / 10 : ℝ) * (Fintype.card m : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) := by
  classical
  intro q
  let b (i : m) (x : n → Bool) := rowBucketFin hn (A i) (hA i) hlam x
  have hsub : entropy q ≤ ∑ i : m, entropy ((uniformOfFintype (n → Bool)).map (b i)) := by
    simpa only [q, b, PMF.map_comp, Function.comp_def] using entropy_le_sum_entropy_map_eval q
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsub hlog2_pos.le
  rw [entropy_eq_sum, mul_div_cancel₀ _ hlog2_pos.ne', Finset.mul_sum] at hmul
  calc ∑ y, Real.negMulLog (q y).toReal
      ≤ ∑ i : m, Real.log 2 * entropy ((uniformOfFintype (n → Bool)).map (b i)) := hmul
    _ = ∑ i : m, ∑ k, Real.negMulLog (((uniformOfFintype (n → Bool)).map (b i) k).toReal) :=
        Finset.sum_congr rfl fun i _ => by rw [entropy_eq_sum, mul_div_cancel₀ _ hlog2_pos.ne']
    _ ≤ ∑ _i : m, (41 / 10 : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) :=
        Finset.sum_le_sum fun i _ => row_bucket_entropy_le hn (A i) (hA i) hlam
    _ = (41 / 10 : ℝ) * (Fintype.card m : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul]
        ring

end PartialColoringHelpers

/-- **Spencer's entropy–pigeonhole partial coloring lemma** ([Spencer1985], [AlonSpencer2016]):
given any finite real matrix `A : Matrix m n ℝ` with entries in `[-1, 1]`, `|n| ≥ 1`, and `2 ≤ λ`
satisfying `(41 / 10) * |m| * exp (-3 * λ ^ 2 / 8) ≤ (3 / 40) * |n|`, there exists a partial
coloring `z : n → ℤ` with `z j ∈ {-1, 0, 1}`, strictly more than `(3 / 10) * |n|` nonzero entries,
and `|∑ j, A i j * z j| ≤ λ * √|n|` for every row `i : m`. -/
theorem exists_partialColoring_discrepancy_le {m n : Type*} [Fintype m] [Fintype n]
    (hn : 0 < Fintype.card n) (A : Matrix m n ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    {lam : ℝ} (hlam : 2 ≤ lam)
    (hbudget : (41 / 10 : ℝ) * (Fintype.card m : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) ≤
      (3 / 40 : ℝ) * (Fintype.card n : ℝ)) :
    ∃ z : n → ℤ,
      (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) ∧
      (3 / 10 : ℝ) * (Fintype.card n : ℝ) < (#{j : n | z j ≠ 0} : ℝ) ∧
      ∀ i : m, |∑ j : n, A i j * (z j : ℝ)| ≤ lam * Real.sqrt (Fintype.card n : ℝ) := by
  classical
  set N : ℕ := Fintype.card n
  let b (i : m) (x : n → Bool) : Fin (2 * (N + 1) + 1) := rowBucketFin hn (A i) (hA i) hlam x
  let q := (uniformOfFintype (n → Bool)).map fun x => fun i : m => b i x
  have hH_nats : ∑ y, Real.negMulLog (q y).toReal ≤ (3 / 40 : ℝ) * (N : ℝ) :=
    (total_bucket_entropy_le hn A hA hlam).trans hbudget
  obtain ⟨bStar, hbStar⟩ := exists_exp_neg_entropy_le q hH_nats
  let S : Finset (n → Bool) := Finset.univ.filter fun x => (fun i => b i x) = bStar
  have hS_card : Real.exp ((Real.log 2 - 3 / 40) * (N : ℝ)) ≤ (#S : ℝ) := by
    rw [toReal_uniformOfFintype_boolFun_map (fun x i => b i x) bStar,
      le_div_iff₀ (by positivity)] at hbStar
    have h2N : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [h2N, ← Real.exp_add] at hbStar
    convert hbStar using 2
    ring
  obtain ⟨x, hxS⟩ : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hS_card
    linarith [Real.exp_pos ((Real.log 2 - 3 / 40) * (N : ℝ))]
  let r : ℕ := ⌊(3 / 10 : ℝ) * (N : ℝ)⌋₊
  have hball_lt : (#{y : n → Bool | hammingDist x y ≤ r} : ℝ) < (#S : ℝ) :=
    (card_hammingBall_three_tenths_lt_exp hn x).trans_le hS_card
  obtain ⟨y, hyS, hdist_gt⟩ : ∃ y ∈ S, r < hammingDist x y := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ Finset.univ.filter fun y => hammingDist x y ≤ r :=
      fun y hy => mem_filter.2 ⟨mem_univ _, hall y hy⟩
    linarith [Nat.cast_le (α := ℝ).2 (card_le_card hsub)]
  let z : n → ℤ := fun j => if x j = y j then 0 else if x j then 1 else -1
  refine ⟨z, fun j => ?_, ?_, fun i => ?_⟩
  · dsimp only [z]
    by_cases hxy : x j = y j
    · rw [ite_eq_left hxy]
      exact Or.inr (Or.inl rfl)
    · rw [ite_eq_right hxy]
      cases x j <;> simp only [Bool.false_eq_true, ↓reduceIte, true_or, or_true]
  · have hsupp_eq : #{j : n | z j ≠ 0} = hammingDist x y := by
      rw [hammingDist]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, z]
      by_cases hxy : x j = y j
      · simp only [hxy, ↓reduceIte, ne_eq, not_true_eq_false]
      · simp only [hxy, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]
        cases x j <;> decide
    rw [hsupp_eq]
    cast_linarith [hdist_gt, Nat.lt_floor_add_one ((3 / 10 : ℝ) * (N : ℝ))]
  · have hbx : b i x = bStar i := congrFun (mem_filter.1 hxS).2 i
    have hby : b i y = bStar i := congrFun (mem_filter.1 hyS).2 i
    exact abs_sum_partial_le_of_same_rowBucketFin hn (A i) (hA i) hlam (hbx.trans hby.symm)

/-! ### 3. Iterated Spencer discrepancy theorems -/

section IterationHelpers

/-- Parameter and entropy-budget verification for `lam = √((8 / 3) * (L + 7 / 2))`. -/
private theorem spencer_budget_le (M k : ℕ) (hk_pos : 0 < k) :
    let L : ℝ := Real.log (2 * (M : ℝ) / (k : ℝ) + Real.exp 1)
    let lam : ℝ := Real.sqrt ((8 / 3 : ℝ) * (L + 7 / 2))
    2 ≤ lam ∧
      (41 / 10 : ℝ) * (M : ℝ) * Real.exp (-(3 * lam ^ 2 / 8)) ≤ (3 / 40 : ℝ) * (k : ℝ) := by
  intro L lam
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hL_ge1 : 1 ≤ L := one_le_log_two_mul_div_add_exp_one M k
  refine ⟨?_, ?_⟩
  · dsimp only [lam]
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  · have hlam_sq : 3 * lam ^ 2 / 8 = L + 7 / 2 := by
      dsimp only [lam]
      rw [Real.sq_sqrt (by linarith)]
      ring
    rw [hlam_sq, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hexp_L : Real.exp L = 2 * (M : ℝ) / (k : ℝ) + Real.exp 1 :=
      Real.exp_log (by positivity)
    have h27 : (2734 / 100 : ℝ) ≤ Real.exp (7 / 2 : ℝ) := by
      have hsq : (2734 / 100 : ℝ) ^ 2 ≤ (Real.exp (7 / 2 : ℝ)) ^ 2 := by
        have h1 : (2734 / 100 : ℝ) ^ 2 ≤ (27 / 10 : ℝ) ^ 7 := by norm_num
        have h2 : (27 / 10 : ℝ) ^ 7 < Real.exp 7 := by
          simpa only [Nat.cast_ofNat] using pow_27_div_10_lt_exp (k := 7) (by decide)
        have h3 : Real.exp 7 = (Real.exp (7 / 2 : ℝ)) ^ 2 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          norm_num
        linarith
      exact le_of_sq_le_sq hsq (Real.exp_pos _).le
    rw [Real.exp_add, hexp_L]
    have hM_le : 2 * (M : ℝ) ≤ (2 * (M : ℝ) / (k : ℝ) + Real.exp 1) * (k : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hk_r.ne']
      linarith [mul_pos (Real.exp_pos 1) hk_r]
    nlinarith [Real.exp_pos (7 / 2 : ℝ)]

/-- A `{-1, 0, 1}` partial coloring `z` bounds the discrepancy of `A` restricted to its support
`S = {j | z j ≠ 0}`. -/
private theorem matrixDiscrepancy_submatrix_support_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (z : n → ℤ) (hz_val : ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1)
    {B : ℝ} (hB : 0 ≤ B) (hz_disc : ∀ i : m, |∑ j : n, A i j * (z j : ℝ)| ≤ B) :
    let S : Finset n := Finset.univ.filter fun j => z j ≠ 0
    matrixDiscrepancy (A.submatrix id (Subtype.val : S → n)) ≤ B := by
  intro S
  rw [matrixDiscrepancy_le_iff]
  refine ⟨fun j => decide (z j.val = 1), hB, fun i => ?_⟩
  have hsum_S :
      ∑ j : S, A.submatrix id (Subtype.val : S → n) i j *
          (if decide (z j.val = 1) then (1 : ℝ) else -1) =
        ∑ j : n, A i j * (z j : ℝ) := by
    have hsub : ∑ j : n, A i j * (z j : ℝ) = ∑ j ∈ S, A i j * (z j : ℝ) := by
      symm
      refine Finset.sum_subset (subset_univ _) fun j _ hnot => ?_
      have hz0 : z j = 0 := by
        by_contra hne
        exact hnot (mem_filter.2 ⟨mem_univ _, hne⟩)
      simp only [hz0, Int.cast_zero, mul_zero]
    rw [hsub, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : z j.val ≠ 0 := (mem_filter.1 j.property).2
    simp only [Matrix.submatrix_apply, id_eq]
    rcases hz_val j.val with hm1 | h0 | h1
    · rw [hm1]
      simp only [Int.reduceNeg, reduceCtorEq, decide_false, Bool.false_eq_true,
        ↓reduceIte, Int.cast_neg, Int.cast_one]
    · exact absurd h0 hne
    · rw [h1]
      simp only [decide_true, ↓reduceIte, Int.cast_one]
  rw [hsum_S]
  exact hz_disc i

/-- Monotonicity of `u ↦ u * (A + log (1 / u))` on `(0, 7 / 10]` when `1 ≤ A`. -/
private theorem mul_add_log_inv_le_seven_tenths {u A : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 7 / 10)
    (hA : 1 ≤ A) :
    u * (A + Real.log (1 / u)) ≤ (7 / 10 : ℝ) * (A + Real.log (10 / 7 : ℝ)) := by
  have hlog_inv : Real.log (1 / u) = Real.log (10 / 7 : ℝ) + Real.log ((7 / 10 : ℝ) / u) := by
    have heq : 1 / u = (10 / 7 : ℝ) * ((7 / 10 : ℝ) / u) := by field_simp [hu_pos.ne']
    rw [heq, Real.log_mul (by norm_num) (by positivity)]
  have hlog_step : u * Real.log ((7 / 10 : ℝ) / u) ≤ 7 / 10 - u := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 7 / 10) hu_pos)
    have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
    have hr : u * ((7 / 10 : ℝ) / u - 1) = 7 / 10 - u := by field_simp [hu_pos.ne']
    linarith
  have hlog107_nn : 0 ≤ Real.log (10 / 7 : ℝ) := Real.log_nonneg (by norm_num)
  rw [hlog_inv]
  nlinarith

/-- Geometric-shrinkage factor `7 / 8` on the uncolored remainder when `r ≤ (7 / 10) * k`. -/
private theorem spencer_rem_sqrt_le (M k r : ℕ) (hk_pos : 0 < k)
    (hr_le : (r : ℝ) ≤ (7 / 10 : ℝ) * (k : ℝ)) :
    Real.sqrt ((r : ℝ) * (Real.log (2 * (M : ℝ) / (r : ℝ) + Real.exp 1) + 7 / 2)) ≤
      (7 / 8 : ℝ) *
        Real.sqrt ((k : ℝ) * (Real.log (2 * (M : ℝ) / (k : ℝ) + Real.exp 1) + 7 / 2)) := by
  set L : ℝ := Real.log (2 * (M : ℝ) / (k : ℝ) + Real.exp 1)
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hL_ge1 : 1 ≤ L := one_le_log_two_mul_div_add_exp_one M k
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero]
    positivity
  · have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    let u : ℝ := (r : ℝ) / (k : ℝ)
    have hu_pos : 0 < u := div_pos hr_r hk_r
    have hu_le : u ≤ 7 / 10 := (div_le_iff₀ hk_r).2 hr_le
    have hinv_u : 1 / u = (k : ℝ) / (r : ℝ) := by
      dsimp only [u]
      field_simp [hk_r.ne', hr_r.ne']
    have hL'_le : Real.log (2 * (M : ℝ) / (r : ℝ) + Real.exp 1) ≤ L + Real.log (1 / u) := by
      rw [hinv_u]
      have harg : 2 * (M : ℝ) / (r : ℝ) + Real.exp 1 ≤
          (2 * (M : ℝ) / (k : ℝ) + Real.exp 1) * ((k : ℝ) / (r : ℝ)) := by
        rw [add_mul]
        have hdiv : 2 * (M : ℝ) / (k : ℝ) * ((k : ℝ) / (r : ℝ)) =
            2 * (M : ℝ) / (r : ℝ) := by field_simp [hk_r.ne', hr_r.ne']
        have hge1 : (1 : ℝ) ≤ (k : ℝ) / (r : ℝ) := (one_le_div hr_r).2 (by linarith)
        rw [hdiv]
        nlinarith [Real.exp_pos 1]
      calc Real.log (2 * (M : ℝ) / (r : ℝ) + Real.exp 1)
          ≤ Real.log ((2 * (M : ℝ) / (k : ℝ) + Real.exp 1) * ((k : ℝ) / (r : ℝ))) :=
            Real.log_le_log (by positivity) harg
        _ = L + Real.log ((k : ℝ) / (r : ℝ)) := Real.log_mul (by positivity) (by positivity)
    have hu_log := mul_add_log_inv_le_seven_tenths hu_pos hu_le (show 1 ≤ L + 7 / 2 by linarith)
    have hprod_le : (r : ℝ) * (Real.log (2 * (M : ℝ) / (r : ℝ) + Real.exp 1) + 7 / 2) ≤
        (49 / 64 : ℝ) * ((k : ℝ) * (L + 7 / 2)) := by
      have hku : (k : ℝ) * u = (r : ℝ) := by
        dsimp only [u]
        field_simp [hk_r.ne']
      have h1 : (r : ℝ) * (Real.log (2 * (M : ℝ) / (r : ℝ) + Real.exp 1) + 7 / 2) ≤
          (k : ℝ) * (u * (L + 7 / 2 + Real.log (1 / u))) := by
        rw [← mul_assoc, hku]
        exact mul_le_mul_of_nonneg_left (by linarith) hr_r.le
      have h2 : (7 / 10 : ℝ) * (L + 7 / 2 + Real.log (10 / 7 : ℝ)) ≤
          (49 / 64 : ℝ) * (L + 7 / 2) := by
        linarith [log_ten_div_seven_lt]
      calc _ ≤ (k : ℝ) * (u * (L + 7 / 2 + Real.log (1 / u))) := h1
        _ ≤ (k : ℝ) * ((7 / 10 : ℝ) * (L + 7 / 2 + Real.log (10 / 7 : ℝ))) :=
            mul_le_mul_of_nonneg_left hu_log hk_r.le
        _ ≤ (k : ℝ) * ((49 / 64 : ℝ) * (L + 7 / 2)) := mul_le_mul_of_nonneg_left h2 hk_r.le
        _ = (49 / 64 : ℝ) * ((k : ℝ) * (L + 7 / 2)) := by ring
    calc Real.sqrt ((r : ℝ) * (Real.log (2 * (M : ℝ) / (r : ℝ) + Real.exp 1) + 7 / 2))
        ≤ Real.sqrt ((49 / 64 : ℝ) * ((k : ℝ) * (L + 7 / 2))) := Real.sqrt_le_sqrt hprod_le
      _ = (7 / 8 : ℝ) * Real.sqrt ((k : ℝ) * (L + 7 / 2)) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt (49 / 64 : ℝ) = 7 / 8 by
              rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
              norm_num]

/-- One-step induction contraction for the `(27 / 2) * √(k * (L + 7 / 2))` master invariant. -/
private theorem spencer_step_contraction (M k r : ℕ) (hk_pos : 0 < k)
    (hr_le : (r : ℝ) ≤ (7 / 10 : ℝ) * (k : ℝ)) :
    let L : ℝ := Real.log (2 * (M : ℝ) / (k : ℝ) + Real.exp 1)
    let lam : ℝ := Real.sqrt ((8 / 3 : ℝ) * (L + 7 / 2))
    lam * Real.sqrt (k : ℝ) +
        (27 / 2 : ℝ) *
          Real.sqrt ((r : ℝ) * (Real.log (2 * (M : ℝ) / (r : ℝ) + Real.exp 1) + 7 / 2)) ≤
      (27 / 2 : ℝ) * Real.sqrt ((k : ℝ) * (L + 7 / 2)) := by
  intro L lam
  have hL_ge1 : 1 ≤ L := one_le_log_two_mul_div_add_exp_one M k
  have hlam_factor : lam * Real.sqrt (k : ℝ) =
      Real.sqrt (8 / 3 : ℝ) * Real.sqrt ((k : ℝ) * (L + 7 / 2)) := by
    dsimp only [lam]
    rw [Real.sqrt_mul (by norm_num), mul_assoc, ← Real.sqrt_mul (by linarith),
      mul_comm (L + 7 / 2)]
  have hsqrt83 : Real.sqrt (8 / 3 : ℝ) ≤ 41 / 25 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hrem := spencer_rem_sqrt_le M k r hk_pos hr_le
  rw [hlam_factor]
  nlinarith [Real.sqrt_nonneg ((k : ℝ) * (L + 7 / 2))]

/-- Strong-induction master form of Spencer's theorem with invariant `(27 / 2) * √(n * (L + 7/2))`.
-/
private theorem matrixDiscrepancy_le_spencer_aux :
    ∀ k : ℕ, ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n], Fintype.card n = k →
      ∀ (A : Matrix m n ℝ), (∀ i j, |A i j| ≤ 1) →
        matrixDiscrepancy A ≤
          (27 / 2 : ℝ) *
            Real.sqrt ((k : ℝ) *
              (Real.log (2 * (Fintype.card m : ℝ) / (k : ℝ) + Real.exp 1) + 7 / 2)) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m n _ _ _ hk A hA
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have : IsEmpty n := Fintype.card_eq_zero_iff.1 hk
      rw [matrixDiscrepancy_of_isEmpty_right A]
      simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, le_refl]
    · set M : ℕ := Fintype.card m
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      set L : ℝ := Real.log (2 * (M : ℝ) / (k : ℝ) + Real.exp 1)
      let lam : ℝ := Real.sqrt ((8 / 3 : ℝ) * (L + 7 / 2))
      obtain ⟨hlam_ge2, hbudget⟩ := spencer_budget_le M k hk_pos
      obtain ⟨z, hz_val, hz_supp, hz_disc⟩ :=
        exists_partialColoring_discrepancy_le (hk.symm ▸ hk_pos) A hA hlam_ge2 (by rwa [hk])
      let S : Finset n := Finset.univ.filter fun j => z j ≠ 0
      let R : Finset n := Sᶜ
      have hcard_split : #S + #R = k := by rw [Finset.card_add_card_compl, hk]
      have hR_lt : #R < k := by
        have hS_pos : 0 < #S := by
          have : (0 : ℝ) < (#S : ℝ) := by
            have := hz_supp
            rw [hk] at this
            linarith
          exact_mod_cast this
        omega
      have hR_le : (#R : ℝ) ≤ (7 / 10 : ℝ) * (k : ℝ) := by
        have h1 : (3 / 10 : ℝ) * (k : ℝ) < (#S : ℝ) := by rwa [hk] at hz_supp
        cast_linarith [h1, hcard_split]
      have hih_R := ih #R hR_lt (Fintype.card_coe R)
        (A.submatrix id (Subtype.val : R → n)) (fun i j => hA i j.val)
      have hS_disc :
          matrixDiscrepancy (A.submatrix id (Subtype.val : S → n)) ≤ lam * Real.sqrt (k : ℝ) :=
        matrixDiscrepancy_submatrix_support_le A z hz_val (by positivity) fun i => by
          simpa only [hk] using hz_disc i
      have hx_disc := (matrixDiscrepancy_le_add_of_compl A S).trans (add_le_add hS_disc hih_R)
      exact hx_disc.trans (spencer_step_contraction M k #R hk_pos hR_le)

/-- Rescaling helper converting the master invariant `(27 / 2) * √x` to `C * √y`. -/
private theorem spencer_scale_bound {x y c C : ℝ} (hc : 0 ≤ c) (hxy : x ≤ c * y)
    (hC : 0 ≤ C) (hsq : (27 / 2 : ℝ) ^ 2 * c ≤ C ^ 2) :
    (27 / 2 : ℝ) * Real.sqrt x ≤ C * Real.sqrt y := by
  have hsqrt : Real.sqrt x ≤ Real.sqrt c * Real.sqrt y := by
    rw [← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt hxy
  have hconst : (27 / 2 : ℝ) * Real.sqrt c ≤ C := by
    have h1 : Real.sqrt c ≤ C / (27 / 2 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith
  nlinarith [Real.sqrt_nonneg y]

end IterationHelpers

/-- **Spencer's discrepancy theorem** ([Spencer1985], [AlonSpencer2016]): for every finite real
matrix `A : Matrix m n ℝ` with entries in `[-1, 1]`,
`matrixDiscrepancy A ≤ 29 * √(|n| * ln (2 * |m| / |n| + e))` (explicit constant `29`). -/
theorem matrixDiscrepancy_le_mul_sqrt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    matrixDiscrepancy A ≤
      29 * Real.sqrt ((Fintype.card n : ℝ) *
        Real.log (2 * (Fintype.card m : ℝ) / (Fintype.card n : ℝ) + Real.exp 1)) := by
  have haux := matrixDiscrepancy_le_spencer_aux (Fintype.card n) rfl A hA
  set L : ℝ := Real.log (2 * (Fintype.card m : ℝ) / (Fintype.card n : ℝ) + Real.exp 1)
  have hL_ge1 : 1 ≤ L := one_le_log_two_mul_div_add_exp_one (Fintype.card m) (Fintype.card n)
  exact haux.trans (spencer_scale_bound (c := 9 / 2) (by norm_num)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]) (by norm_num) (by norm_num))

/-- **Spencer's `O(√n)` theorem for `|m| ≤ |n|`** ([Spencer1985], [AlonSpencer2016]): whenever
`Fintype.card m ≤ Fintype.card n` and `|A i j| ≤ 1`, `matrixDiscrepancy A ≤ 32 * √|n|` (proved
here with explicit constant `32` rather than Spencer's adaptive `6`). -/
theorem matrixDiscrepancy_le_mul_sqrt_of_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : ∀ i j, |A i j| ≤ 1) (hmn : Fintype.card m ≤ Fintype.card n) :
    matrixDiscrepancy A ≤ 32 * Real.sqrt (Fintype.card n : ℝ) := by
  have haux := matrixDiscrepancy_le_spencer_aux (Fintype.card n) rfl A hA
  set L : ℝ := Real.log (2 * (Fintype.card m : ℝ) / (Fintype.card n : ℝ) + Real.exp 1)
  have hL_le2 : L ≤ 2 := by
    dsimp only [L]
    have hdiv_le1 : (Fintype.card m : ℝ) / (Fintype.card n : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (Fintype.card n) with hn0 | hn_pos
      · simp only [hn0, Nat.cast_zero, div_zero, zero_le_one]
      · exact (div_le_one (by exact_mod_cast hn_pos)).2 (by exact_mod_cast hmn)
    have harg : 2 * (Fintype.card m : ℝ) / (Fintype.card n : ℝ) + Real.exp 1 ≤ Real.exp 2 := by
      have he_hi : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have he2 : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
        simpa only [Nat.cast_ofNat] using pow_27_div_10_lt_exp (k := 2) (by decide)
      rw [mul_div_assoc]
      linarith [show (2 : ℝ) + 272 / 100 ≤ (27 / 10 : ℝ) ^ 2 by norm_num]
    calc Real.log (2 * (Fintype.card m : ℝ) / (Fintype.card n : ℝ) + Real.exp 1)
        ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) harg
      _ = 2 := Real.log_exp 2
  exact haux.trans (spencer_scale_bound (c := 11 / 2) (by norm_num)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]) (by norm_num) (by norm_num))

/-- **Spencer's theorem for finite set systems** ([Spencer1985], [AlonSpencer2016]):
`(setSystemDiscrepancy F : ℝ) ≤ 29 * √(|n| * ln (2 * |m| / |n| + e))`. -/
theorem setSystemDiscrepancy_le_mul_sqrt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : m → Finset n) :
    (setSystemDiscrepancy F : ℝ) ≤
      29 * Real.sqrt ((Fintype.card n : ℝ) *
        Real.log (2 * (Fintype.card m : ℝ) / (Fintype.card n : ℝ) + Real.exp 1)) := by
  rw [← matrixDiscrepancy_incidenceMatrix_eq_setSystemDiscrepancy]
  refine matrixDiscrepancy_le_mul_sqrt (incidenceMatrix F) fun i j => ?_
  simp only [incidenceMatrix, Matrix.of_apply]
  by_cases hj : j ∈ F i <;> simp only [hj, ↓reduceIte, abs_one, abs_zero, le_refl, zero_le_one]

end Cslib.Combinatorics.Discrepancy
