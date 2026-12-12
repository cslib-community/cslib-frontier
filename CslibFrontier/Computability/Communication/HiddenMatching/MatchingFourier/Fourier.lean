/-
Copyright (c) 2026 Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Fourier level-weight bounds for Hidden Matching

Proves the pure Boolean-Fourier, Parseval, and real-analytic level-sum inequalities
(`sum_fourierCoeff_sq_indicator`, `levelWeight_two_indicator_le`, `expect_indicator_finset_eq`,
`bhm_levelWeight_pow_sum_le`) used by `MatchingFourier` to establish the `HM_n` and `BHM_{n, m}`
bias bounds [BarYossefJayramKerenidis2004], [GavinskyKempeKerenidisRazDeWolf2007],
[ODonnell2014].

## Main results

* `Cslib.Communication.sum_fourierCoeff_sq_indicator`: Parseval identity for Boolean indicators.
* `Cslib.Communication.levelWeight_two_indicator_le`: level-2 Fourier weight bound
  `W²[1_A] ≤ (9 * (log α⁻¹)² + 3) * α²`.
* `Cslib.Communication.expect_indicator_finset_eq`: density of a `Finset (BitString k)`.
* `Cslib.Communication.bhm_levelWeight_pow_sum_le`,
  `Cslib.Communication.bhm_levelWeight_indicator_pow_sum_le`: weighted level-sum bounds combining
  the low-degree Level-`2k` geometric sum and the high-degree Parseval tail bound.

## References

* [Z. Bar-Yossef, T. S. Jayram, I. Kerenidis, *Exponential Separation of Quantum and Classical
  One-Way Communication Complexity*][BarYossefJayramKerenidis2004]
* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Finset Real
open scoped BigOperators

section FourierHelpers

/-- Elementary tail inequality: `k * (3 / 4) ^ (k - 1) ≤ 2` for every `k ≥ 1`. -/
private theorem nat_mul_three_fourths_pow_le_two :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1) ≤ 2
  | 0, hk => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | 3, _ => by norm_num
  | 4, _ => by norm_num
  | k + 5, _ => by
    have ih := nat_mul_three_fourths_pow_le_two (k + 4) (by omega)
    have hstep : ((k + 5 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k + 4) ≤
        ((k + 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k + 3) := by
      rw [pow_succ]
      have hlin : ((k + 5 : ℕ) : ℝ) * (3 / 4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by
        cast_linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (k + 3)]
    exact hstep.trans ih

/-- Elementary bound `(e * k / (2 * n)) ^ k ≤ 3 / n` for all `1 ≤ k` with `2 * k ≤ n`. -/
private theorem exp_mul_div_pow_le_three_div {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (Real.exp 1 * k / (2 * n)) ^ k ≤ 3 / (n : ℝ) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hratio : Real.exp 1 * k / (2 * n) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    cast_nlinarith [hkn, he]
  have hsplit : (Real.exp 1 * k / (2 * n)) ^ k =
      (Real.exp 1 * k / (2 * n)) * (Real.exp 1 * k / (2 * n)) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  rw [hsplit]
  have hpow : (Real.exp 1 * k / (2 * n)) ^ (k - 1) ≤ (3 / 4 : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ (by positivity) hratio (k - 1)
  have hfirst : Real.exp 1 * k / (2 * n) ≤ 3 * k / (2 * n) := by
    gcongr
  calc (Real.exp 1 * k / (2 * n)) * (Real.exp 1 * k / (2 * n)) ^ (k - 1)
      ≤ (3 * k / (2 * n)) * (3 / 4 : ℝ) ^ (k - 1) :=
        mul_le_mul hfirst hpow (by positivity) (by positivity)
    _ = (3 / (2 * n)) * ((k : ℝ) * (3 / 4 : ℝ) ^ (k - 1)) := by ring
    _ ≤ (3 / (2 * n)) * 2 := by
        gcongr
        exact nat_mul_three_fourths_pow_le_two k hk
    _ = 3 / n := by ring

/-- Parseval bound on the sum of squared Fourier coefficients of an indicator `1_A`:
`∑ S, fourierCoeff (A.indicator 1) S ^ 2 = α`. -/
theorem sum_fourierCoeff_sq_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) :
    ∑ S : Finset ι, BitString.fourierCoeff (A.indicator 1) S ^ 2 =
      𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x := by
  rw [← BitString.expect_sq_eq_sum_fourierCoeff_sq]
  refine Finset.expect_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- Level-2 Fourier weight bound for any indicator `1_A` with positive density `α`:
`W²[1_A] ≤ (9 * (log α⁻¹) ^ 2 + 3) * α ^ 2`. -/
theorem levelWeight_two_indicator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) (hα : 0 < 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) :
    BitString.levelWeight 2 (A.indicator 1) ≤
      (9 * Real.log (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) ^ 2 := by
  set α := 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x
  set L := Real.log α⁻¹
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_cases hL : 1 ≤ L
  · have hkα : (2 : ℝ) ≤ 2 * L := by linarith
    have hA : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp only [α, h, Set.indicator_empty, expect_const_zero, lt_self_iff_false] at hα
    have hW := BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
      (k := 2) (by decide) A hA hkα
    have hsub : BitString.levelWeight 2 (A.indicator 1) ≤
        ∑ S with #S ≤ 2, BitString.fourierCoeff (A.indicator 1) S ^ 2 := by
      rw [BitString.levelWeight]
      refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => sq_nonneg _)
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      omega
    have hcoef : (2 * Real.exp 1 / (2 : ℕ) * L) ^ 2 ≤ 9 * L ^ 2 + 3 := by
      have hsimpl : (2 * Real.exp 1 / (2 : ℕ) * L) ^ 2 = Real.exp 1 ^ 2 * L ^ 2 := by
        push_cast; ring
      have hesq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      rw [hsimpl]
      nlinarith [sq_nonneg L]
    exact hsub.trans (hW.trans (by gcongr))
  · push Not at hL
    have hW_parseval : BitString.levelWeight 2 (A.indicator 1) ≤ α := by
      dsimp only [α]
      rw [BitString.levelWeight, ← sum_fourierCoeff_sq_indicator A]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hinv_lt : α⁻¹ < Real.exp 1 := by
      rw [← Real.exp_log (inv_pos.mpr hα)]
      exact Real.exp_strictMono hL
    have hα_le : α ≤ 3 * α ^ 2 := by
      have h1 : 1 < Real.exp 1 * α := by
        have := mul_lt_mul_of_pos_right hinv_lt hα
        rwa [inv_mul_cancel₀ hα.ne'] at this
      nlinarith
    have h3 : 3 * α ^ 2 ≤ (9 * L ^ 2 + 3) * α ^ 2 := by
      nlinarith [sq_nonneg L, sq_nonneg α]
    exact hW_parseval.trans (hα_le.trans h3)

/-- Density of a finset `A : Finset (BitString k)` equals `A.card / 2 ^ k`. -/
theorem expect_indicator_finset_eq {k : ℕ} (A : Finset (BitString k)) :
    𝔼 x, (A : Set (BitString k)).indicator (1 : BitString k → ℝ) x =
      (A.card : ℝ) / (2 ^ k : ℝ) := by
  classical
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  have hsum : (∑ x : BitString k, (A : Set (BitString k)).indicator (1 : BitString k → ℝ) x) =
      ∑ x ∈ A, (1 : ℝ) := by
    rw [← sum_subset (subset_univ A)]
    · refine sum_congr rfl fun x hx => ?_
      simp [Set.indicator, hx]
    · intro x _ hx
      simp [Set.indicator, hx]
  rw [hsum, sum_const, nsmul_eq_mul, mul_one]

/-- Low-degree geometric-series bound in `bhm_levelWeight_pow_sum_le`: for `k ≤ L` and `3 L ≤ √n`,
`∑_{k ∈ [1, m], k ≤ L} (k / (2 n)) ^ k * W k ≤ (9 L² / n) α²`. -/
private theorem bhm_levelWeight_low_le {n m : ℕ} (hn : 1 ≤ n) {α L : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : 3 * L ≤ Real.sqrt n) (W : ℕ → ℝ)
    (hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      W k ≤ (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2) :
    ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L), ((k : ℝ) / (2 * n)) ^ k * W k ≤
      (9 * L ^ 2 / n) * α ^ 2 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hesq : Real.exp 1 ^ 2 < 9 := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos 1]
  have hLsq : 9 * L ^ 2 ≤ n := by
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg n]) hL
    rw [Real.sq_sqrt hnr.le] at hsq
    nlinarith
  set r := 9 * L ^ 2 / (2 * n)
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm_le : ∀ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L),
      ((k : ℝ) / (2 * n)) ^ k * W k ≤ r ^ k * α ^ 2 := by
    intro k hk
    have hkIcc : k ∈ Icc 1 m := (mem_filter.mp hk).1
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hkIcc).1
    have hW' := hW_low k hkIcc (mem_filter.mp hk).2
    have hbase : ((k : ℝ) / (2 * n)) ^ k * (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) ≤
        r ^ k := by
      have h1 : (2 * Real.exp 1 / ((2 * k : ℕ) : ℝ) * L) ^ (2 * k) =
          ((Real.exp 1 * L / k) ^ 2) ^ k := by
        rw [← pow_mul, mul_comm 2 k]
        congr 1
        push_cast
        field_simp
      rw [h1, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [show ((k : ℝ) / (2 * n)) * (Real.exp 1 * L / k) ^ 2 =
          Real.exp 1 ^ 2 * L ^ 2 / (2 * n * k) by field_simp]
      dsimp only [r]
      calc Real.exp 1 ^ 2 * L ^ 2 / (2 * n * k)
          ≤ (9 * L ^ 2) / (2 * n * 1) :=
            div_le_div₀ (by positivity) (by nlinarith [sq_nonneg L, hesq]) (by positivity)
              (by nlinarith)
        _ = 9 * L ^ 2 / (2 * n) := by ring
    calc ((k : ℝ) / (2 * n)) ^ k * W k
        ≤ ((k : ℝ) / (2 * n)) ^ k * ((2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2) :=
          mul_le_mul_of_nonneg_left hW' (by positivity)
      _ = (((k : ℝ) / (2 * n)) ^ k * (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k)) * α ^ 2 := by
          ring
      _ ≤ r ^ k * α ^ 2 := mul_le_mul_of_nonneg_right hbase (sq_nonneg α)
  have hgeom : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L), r ^ k ≤ 2 * r := by
    have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k => r ^ k)
      (filter_subset (fun k : ℕ => (k : ℝ) ≤ L) (Icc 1 m))
      fun _ _ _ => pow_nonneg hr0 _
    have hIcc : ∑ k ∈ Icc 1 m, r ^ k = r * ∑ j ∈ range m, r ^ j := by
      have hbij : Icc 1 m = (range m).image (fun j => j + 1) := by
        ext k
        simp only [mem_Icc, mem_image, mem_range]
        exact ⟨fun hk => ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ => by omega⟩
      rw [hbij, sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
      exact sum_congr rfl fun j _ => by rw [pow_succ']
    have hsum_r : ∑ j ∈ range m, r ^ j ≤ 2 := by
      have hle : (∑ j ∈ range m, r ^ j) * (1 - r) ≤ 1 := by
        rw [geom_sum_mul_neg]
        linarith [pow_nonneg hr0 m]
      nlinarith [sum_nonneg fun j (_ : j ∈ range m) => pow_nonneg hr0 j]
    calc _ ≤ r * ∑ j ∈ range m, r ^ j := hsub.trans_eq hIcc
      _ ≤ r * 2 := mul_le_mul_of_nonneg_left hsum_r hr0
      _ = 2 * r := by ring
  calc _ ≤ (∑ k ∈ (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L), r ^ k) * α ^ 2 := by
        rw [Finset.sum_mul]
        exact sum_le_sum hterm_le
    _ ≤ (2 * r) * α ^ 2 := mul_le_mul_of_nonneg_right hgeom (sq_nonneg α)
    _ = (9 * L ^ 2 / n) * α ^ 2 := by
        dsimp only [r]
        ring

/-- Pure real-analytic level-sum bound combining the low-degree Level-`2k` geometric sum and the
high-degree Parseval tail bound. -/
theorem bhm_levelWeight_pow_sum_le {n m : ℕ} (hn : 1 ≤ n) (hmn : 2 * m ≤ n) {α L : ℝ}
    (hα_pos : 0 < α) (hL_def : L = Real.log α⁻¹) (hL_nonneg : 0 ≤ L)
    (hL : 3 * L ≤ Real.sqrt n) (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      W k ≤ (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2)
    (hW_high : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L), W k ≤ α) :
    (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m, ((k : ℝ) / (2 * n)) ^ k * W k ≤
      (9 * L ^ 2 + 3) / (4 * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let highK : Finset ℕ := (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L)
  have hsplitK := (sum_filter_add_sum_filter_not (Icc 1 m) (fun k : ℕ => (k : ℝ) ≤ L)
    (fun k => ((k : ℝ) / (2 * n)) ^ k * W k)).symm
  have hlow := bhm_levelWeight_low_le hn hL_nonneg hL W hW_low
  have hhigh : ∑ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k * W k ≤ (3 / n) * α ^ 2 := by
    have hterm_tail : ∀ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k ≤ (3 / n) * α := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
      have hkm : k ≤ m := (mem_Icc.mp (mem_filter.mp hk).1).2
      have hinv_le : α⁻¹ ≤ Real.exp k := by
        rw [← Real.exp_log (inv_pos.mpr hα_pos), ← hL_def]
        exact Real.exp_le_exp.mpr (not_le.mp (mem_filter.mp hk).2).le
      have hmul : α⁻¹ * ((k : ℝ) / (2 * n)) ^ k ≤ 3 / n :=
        calc α⁻¹ * ((k : ℝ) / (2 * n)) ^ k
            ≤ Real.exp k * ((k : ℝ) / (2 * n)) ^ k :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = (Real.exp 1 * k / (2 * n)) ^ k := by
              rw [← mul_one (k : ℝ), Real.exp_natCast_mul, ← mul_pow]; ring
          _ ≤ 3 / n := exp_mul_div_pow_le_three_div hk1 (by omega)
      have hmul' := mul_le_mul_of_nonneg_right hmul hα_pos.le
      rwa [mul_comm α⁻¹, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one] at hmul'
    calc ∑ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k * W k
        ≤ ((3 / n) * α) * ∑ k ∈ highK, W k := by
          rw [Finset.mul_sum]
          exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hterm_tail k hk) (hW0 k)
      _ ≤ ((3 / n) * α) * α := mul_le_mul_of_nonneg_left hW_high (by positivity)
      _ = (3 / n) * α ^ 2 := by ring
  have hcomb : ∑ k ∈ Icc 1 m, ((k : ℝ) / (2 * n)) ^ k * W k ≤ ((9 * L ^ 2 + 3) / n) * α ^ 2 := by
    have hsum := hsplitK.le.trans (add_le_add hlow hhigh)
    linarith [show (9 * L ^ 2 / (n : ℝ)) * α ^ 2 + (3 / n) * α ^ 2 =
      ((9 * L ^ 2 + 3) / n) * α ^ 2 by ring]
  calc (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m, ((k : ℝ) / (2 * n)) ^ k * W k
      ≤ (4 * α ^ 2)⁻¹ * (((9 * L ^ 2 + 3) / n) * α ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (9 * L ^ 2 + 3) / (4 * n) := by field_simp

/-- Indicator-function specialization of `bhm_levelWeight_pow_sum_le` using the Level-`2k`
inequality and Parseval's identity for a nonempty finset `A : Finset (BitString (2 * n))`. -/
theorem bhm_levelWeight_indicator_pow_sum_le {n m : ℕ} (hn : 1 ≤ n) (hmn : 2 * m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty)
    (hL : 3 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
        (1 : BitString (2 * n) → ℝ) x)⁻¹ ≤ Real.sqrt n) :
    let α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
    (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((k : ℝ) / (2 * n)) ^ k *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
      (9 * Real.log α⁻¹ ^ 2 + 3) / (4 * n) := by
  classical
  intro α
  set L := Real.log α⁻¹
  have hα_eq : α = (A.card : ℝ) / (2 ^ (2 * n) : ℝ) := expect_indicator_finset_eq A
  have hα_pos : 0 < α := by
    rw [hα_eq]
    have : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  have hL_nonneg : 0 ≤ L := by
    refine Real.log_nonneg ((one_le_inv₀ hα_pos).mpr ?_)
    rw [hα_eq, div_le_one (by positivity)]
    have hcard : A.card ≤ 2 ^ (2 * n) := by
      simpa [Fintype.card_fin, Fintype.card_bool] using card_le_univ A
    exact_mod_cast hcard
  have hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
        (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2 := by
    intro k hk hkL
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hW := BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
      (by omega : 0 < 2 * k) (A : Set (BitString (2 * n))) (Finset.coe_nonempty.mpr hA)
      (by cast_linarith [hkL])
    refine (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => sq_nonneg _).trans hW
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    omega
  have hW_high :
      ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L),
        BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤ α := by
    have hdisj : Set.PairwiseDisjoint
        (((Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L)) : Set ℕ)
        (fun k => Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2 * k) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun S h1 h2 => by
        have h1' := (mem_filter.mp h1).2
        have h2' := (mem_filter.mp h2).2
        omega
    dsimp only [α]
    rw [← sum_fourierCoeff_sq_indicator (A : Set (Fin (2 * n) → Bool))]
    simp_rw [BitString.levelWeight]
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  exact bhm_levelWeight_pow_sum_le hn hmn hα_pos rfl hL_nonneg hL
    (fun k => BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1))
    (fun k => BitString.levelWeight_nonneg _ _) hW_low hW_high

end FourierHelpers

end Cslib.Communication
