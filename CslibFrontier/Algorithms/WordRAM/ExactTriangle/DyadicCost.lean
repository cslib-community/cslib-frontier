/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.ParameterChoice
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.FixedPrime.Accounting
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PrimeSelection.Exec
import CslibFrontier.Algorithms.ExactTriangle.ParameterChoice.CostGeometry
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PrimeSelection
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aggregate finite charges and logarithmic asymptotics at the integer box parameters

Original estimates combine actual box-controller budgets with genuine selected-prime failure
accounting and native counter/selection costs. Products retain their degree-three depth factor,
and one global failed-scan reserve is charged. For each fixed original weight exponent `κ ≥ 1` and
each fixed real `ε > 0`, the complete degree-three logarithmic coefficient `costCoefficient κ n` is
eventually absorbed by `n ^ ε`.

## Main definitions

* `costCoefficient`: degree-three logarithmic coefficient retaining the finite native box charges.

## Main results

* `fixedPrime_timeBound_le`: bounds the halt-inclusive fixed-prime budget at the dyadic parameters.
* `selection_timeBound_le`: bounds the prime-selection budget on the common `n^3 / groups n` scale.
* `components_timeBound_le`: bounds the combined parameter, selector, and fixed-prime budgets.
* `costCoefficient_eventually_le_rpow`: every fixed positive real power eventually absorbs
  `costCoefficient κ n`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.DyadicCost

open Filter Cslib.Matrix
open Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open ParameterChoice

private theorem one_le_scale {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) ≤ (n : ℝ) ^ 3 / groups n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg1 : (1 : ℝ) ≤ groups n := by exact_mod_cast one_le_groups n
  exact (one_le_mul_of_one_le_of_one_le hn1 hg1).trans (group_work_le hn)

/-- All actual root, query and record bookkeeping fits one common cost scale. -/
theorem controller_le {n : ℕ} (hn : 0 < n) :
    (4 * (n : ℝ) * groups n) *
      ((5 * Nat.sqrt (window n) + 8 * queryCap n (window n) + 61 : ℕ) : ℝ) ≤
      296 * ((n : ℝ) ^ 3 / groups n) := by
  have hr := root_work_le hn
  have hq := query_work_le hn
  have hg := group_work_le hn
  cast_linarith only [hr, hq, hg]

/-- The actual finite box-product coefficient retains its degree-three depth factor. -/
theorem product_le {n : ℕ} (hn : 0 < n) :
    125829120 * ((21 * level n + 1 : ℕ) : ℝ) ^ 2 * ((level n + 1 : ℕ) : ℝ) *
        (window n : ℝ) ^ (-(8 / 125 : ℝ)) * (n : ℝ) ^ 3 * groups n ≤
      (125829120 * ((21 * level n + 1 : ℕ) : ℝ) ^ 2 * ((level n + 1 : ℕ) : ℝ)) *
        ((n : ℝ) ^ 3 / groups n) := by
  calc
    _ = (125829120 * ((21 * level n + 1 : ℕ) : ℝ) ^ 2 * ((level n + 1 : ℕ) : ℝ)) *
        ((n : ℝ) ^ 3 * groups n * (window n : ℝ) ^ (-(8 / 125 : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_work_le hn) (by positivity)

/-- The actual global scan charge, including its constant overhead per executed scan. -/
theorem scans_le {n p : ℕ} {κ : ℝ} (hf : 0 < blocks n) (hκ : 1 ≤ κ)
    (wAB wBC wAC : Fin n → Fin n → ℤ)
    (hv : WeightsBoundedBy wAB wBC wAC ((n : ℝ) ^ κ))
    (hp : IsSelectedPrime wAB wBC wAC (window n) p) :
    (((42 * pieceSize (window n) (groups n) + 28) *
        (falsePositiveCount wAB wBC wAC p + 1) : ℕ) : ℝ) ≤
      (140 * falsePositiveConst + 140) * κ * Real.log n * ((n : ℝ) ^ 3 / groups n) := by
  have hn := pos_of_blocks_pos hf
  have hD := window_ge_sixteen hf
  have hg1 := one_le_groups n
  have hg : (groups n : ℝ) ≤ Real.sqrt (window n) :=
    (le_self_pow₀ (by exact_mod_cast hg1) (by decide : 2 ≠ 0)).trans (groups_sq_le_sqrt n)
  have hb := falsePositiveCount_add_one_mul_pieceSize_le wAB wBC wAC hD (window_le hn)
    hg1 hg hκ hv hp
  push_cast
  calc
    _ ≤ (70 * (pieceSize (window n) (groups n) : ℝ)) *
        ((falsePositiveCount wAB wBC wAC p : ℝ) + 1) := by
      gcongr; cast_linarith only [pieceSize_pos hD hg1]
    _ = 70 * (((falsePositiveCount wAB wBC wAC p : ℝ) + 1) *
        pieceSize (window n) (groups n)) := by ring
    _ ≤ 70 * ((2 * falsePositiveConst + 2) *
        (κ * (n : ℝ) ^ 3 * Real.log n / groups n)) := by gcongr
    _ = _ := by ring

/-- The complete existing halt-inclusive fixed-prime budget at the actual dyadic parameters
and a selected prime. Original weights are bounded by n^κ; no execution/time law is assumed.
This is a cost theorem for that proved component, not yet the composed fast ET program. -/
theorem fixedPrime_timeBound_le {n p : ℕ} {κ : ℝ} (hf : 0 < blocks n) (hκ : 1 ≤ κ)
    (values : List ℤ) (mem : ℕ → ℕ)
    (hv : WeightsBoundedBy
      (fun u v : Fin n => values.getD (pairIndex (u, v)) 0)
      (fun u v => values.getD (n * n + pairIndex (u, v)) 0)
      (fun u v => values.getD (2 * (n * n) + pairIndex (u, v)) 0) ((n : ℝ) ^ κ))
    (hp : IsSelectedPrime
      (fun u v : Fin n => values.getD (pairIndex (u, v)) 0)
      (fun u v => values.getD (n * n + pairIndex (u, v)) 0)
      (fun u v => values.getD (2 * (n * n) + pairIndex (u, v)) 0) (window n) p) :
    (FixedPrime.timeBound (m := level n) (pos_of_blocks_pos hf) (groups n) p values mem : ℝ) ≤
      (993 + 125829120 * ((21 * level n + 1 : ℕ) : ℝ) ^ 2 * ((level n + 1 : ℕ) : ℝ) +
        (140 * falsePositiveConst + 140) * κ * Real.log n) *
          ((n : ℝ) ^ 3 / groups n) := by
  have hn := pos_of_blocks_pos hf
  have hlevel : 9 * (7 * blocks n) = level n := by unfold level; omega
  have hdepth : 189 * (7 * blocks n) = 21 * level n := by unfold level; omega
  have h := FixedPrime.timeBound_le (k := 7 * blocks n) hn values mem
    (by simpa only [hlevel, D, window] using window_ge_sixteen hf)
    (one_le_groups n) (by simpa only [hlevel, D, window] using hp.1)
    (by simpa only [hlevel, D, window] using geometry hn)
  rw [hlevel, hdepth] at h
  have hs := scans_le hf hκ _ _ _ hv hp
  have hc := controller_le hn
  have hprep := mul_le_mul_of_nonneg_left (preparation_le hn) (by norm_num : (0 : ℝ) ≤ 690)
  have hseven := mul_le_mul_of_nonneg_left (one_le_scale hn) (by norm_num : (0 : ℝ) ≤ 7)
  dsimp only at h
  rw [show D (level n) = window n from rfl] at h
  have hproduct := product_le hn
  cast_linarith only [h, hs, hc, hprep, hseven, hproduct]

private theorem padded_dimension_le {n : ℕ} (hn : 0 < n) :
    (n + 1 : ℝ) ^ (281 / 100 : ℝ) ≤ 8 * (n : ℝ) ^ (281 / 100 : ℝ) := by
  calc
    (n + 1 : ℝ) ^ (281 / 100 : ℝ) ≤ (2 * (n : ℝ)) ^ (281 / 100 : ℝ) := by
      gcongr; cast_linarith only [hn]
    _ = (2 : ℝ) ^ (281 / 100 : ℝ) * (n : ℝ) ^ (281 / 100 : ℝ) :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (2 : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (281 / 100 : ℝ) := by gcongr <;> norm_num
    _ = _ := by norm_num

private theorem selector_kernel_le {n : ℕ} (hn : 0 < n) :
    (Nat.sqrt (window n) + 1 : ℝ) ^ 3 * (n + 1 : ℝ) ^ (281 / 100 : ℝ) ≤
      64 * ((n : ℝ) ^ 3 / groups n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg0 : (0 : ℝ) < groups n := by exact_mod_cast groups_pos n
  have hgN : groups n ≤ Nat.sqrt (window n) := by
    apply Nat.le_sqrt'.mpr
    simp only [groups, window, level, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsN : 1 ≤ Nat.sqrt (window n) := Nat.sqrt_pos.mpr (window_pos n)
  have hroot : (Nat.sqrt (window n) + 1) ^ 3 * groups n ≤ 8 * window n ^ 2 := by
    calc
      _ ≤ (2 * Nat.sqrt (window n)) ^ 3 * Nat.sqrt (window n) := by gcongr; omega
      _ = 8 * (Nat.sqrt (window n) ^ 2) ^ 2 := by ring
      _ ≤ 8 * window n ^ 2 := by gcongr; exact Nat.sqrt_le' (window n)
  have hrootR : ((Nat.sqrt (window n) : ℝ) + 1) ^ 3 * groups n ≤ 8 * (window n : ℝ) ^ 2 := by
    exact_mod_cast hroot
  have hd : (window n : ℝ) ^ 2 ≤ (n : ℝ) ^ (19 / 100 : ℝ) := by
    have hh := window_rpow_le_rpow hn (show (0 : ℝ) ≤ 2 by norm_num)
    rw [Real.rpow_two] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have htotal : ((Nat.sqrt (window n) + 1 : ℝ) ^ 3 * groups n) *
      (n : ℝ) ^ (281 / 100 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    calc
      _ ≤ (8 * (window n : ℝ) ^ 2) * (n : ℝ) ^ (281 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hrootR (by positivity)
      _ ≤ (8 * (n : ℝ) ^ (19 / 100 : ℝ)) * (n : ℝ) ^ (281 / 100 : ℝ) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
  calc
    _ ≤ (Nat.sqrt (window n) + 1 : ℝ) ^ 3 * (8 * (n : ℝ) ^ (281 / 100 : ℝ)) := by
      gcongr; exact padded_dimension_le hn
    _ ≤ 64 * ((n : ℝ) ^ 3 / groups n) := by
      rw [← mul_div_assoc, le_div_iff₀ hg0]
      linarith only [htotal]

/-- Actual prime enumeration and all its concrete counters are cheaper than the common
scale. The explicit runtime-prime dependence is absorbed using the proved size reserve. -/
theorem selection_timeBound_le {n : ℕ} (hn : 0 < n) :
    ((PrimeSelection.timeBound n (window n) + 16 : ℕ) : ℝ) ≤
      237140 * ((n : ℝ) ^ 3 / groups n) := by
  have h := PrimeSelection.timeBound_le_subcubic n (window n)
  have hk := mul_le_mul_of_nonneg_left (selector_kernel_le hn) (by norm_num : (0 : ℝ) ≤ 3704)
  have hd : (window n : ℝ) ≤ (n : ℝ) ^ 3 / groups n :=
    ((Nat.cast_le.mpr (window_le hn)).trans (le_mul_of_one_le_right (Nat.cast_nonneg n)
      (Nat.one_le_cast.mpr (one_le_groups n)))).trans (group_work_le hn)
  have hunit := one_le_scale hn
  linarith only [h, hk, hd, hunit]

/-- Sum of the parameter-preparation allowance, the actual selector budget and the actual
selected fixed-prime budget. This adds proved component charges; execution composition,
callable adaptation and small-regime dispatch remain separate obligations. -/
theorem components_timeBound_le {n p : ℕ} {κ : ℝ} (hf : 0 < blocks n) (hκ : 1 ≤ κ)
    (values : List ℤ) (mem : ℕ → ℕ)
    (hv : WeightsBoundedBy
      (fun u v : Fin n => values.getD (pairIndex (u, v)) 0)
      (fun u v => values.getD (n * n + pairIndex (u, v)) 0)
      (fun u v => values.getD (2 * (n * n) + pairIndex (u, v)) 0) ((n : ℝ) ^ κ))
    (hp : IsSelectedPrime
      (fun u v : Fin n => values.getD (pairIndex (u, v)) 0)
      (fun u v => values.getD (n * n + pairIndex (u, v)) 0)
      (fun u v => values.getD (2 * (n * n) + pairIndex (u, v)) 0) (window n) p) :
    ((16 * Nat.log 2 n + 36 + (PrimeSelection.timeBound n (window n) + 16) +
        FixedPrime.timeBound (m := level n) (pos_of_blocks_pos hf)
          (groups n) p values mem : ℕ) : ℝ) ≤
      (238169 + 16 * (Nat.log 2 n : ℝ) +
        125829120 * ((21 * level n + 1 : ℕ) : ℝ) ^ 2 * ((level n + 1 : ℕ) : ℝ) +
        (140 * falsePositiveConst + 140) * κ * Real.log n) *
          ((n : ℝ) ^ 3 / groups n) := by
  have hn := pos_of_blocks_pos hf
  have hfixed := fixedPrime_timeBound_le hf hκ values mem hv hp
  have hselect := selection_timeBound_le hn
  have hparam := le_mul_of_one_le_right
    (show (0 : ℝ) ≤ (16 * Nat.log 2 n + 36 : ℕ) by positivity) (one_le_scale hn)
  cast_linarith only [hfixed, hselect, hparam]

/-- Degree-three logarithmic coefficient retaining the finite native box charges. -/
@[expose] noncomputable def costCoefficient (κ : ℝ) (n : ℕ) : ℝ :=
  238169 + 16 * (Nat.log 2 n : ℝ) +
    125829120 * ((21 * level n + 1 : ℕ) : ℝ) ^ 2 * ((level n + 1 : ℕ) : ℝ) +
      (140 * falsePositiveConst + 140) * κ * Real.log n

/-- Increasing the original weight exponent increases only the charged scan allowance. -/
theorem costCoefficient_mono {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (h : a ≤ b) :
    costCoefficient a n ≤ costCoefficient b n := by
  have hC : 0 ≤ falsePositiveConst := (by norm_num : (0 : ℝ) ≤ 1).trans one_le_falsePositiveConst
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hm := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (140 * falsePositiveConst + 140) * Real.log (n : ℝ) by positivity)
  unfold costCoefficient
  nlinarith only [hm]

private noncomputable def logCoefficient (κ : ℝ) : ℝ :=
  238169 + 16 + 441 * 125829120 + (140 * falsePositiveConst + 140) * κ

private theorem logCoefficient_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < logCoefficient κ := by
  have hC : 0 ≤ falsePositiveConst := (by norm_num : (0 : ℝ) ≤ 1).trans one_le_falsePositiveConst
  have hk : 0 ≤ κ := by linarith
  unfold logCoefficient
  positivity

private theorem coefficient_le_log_cube {n : ℕ} {κ : ℝ} (hn : 1 ≤ n) (hκ : 1 ≤ κ) :
    costCoefficient κ n ≤ logCoefficient κ * ((Nat.log 2 n : ℝ) + 1) ^ 3 := by
  let L : ℝ := (Nat.log 2 n : ℝ) + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hLcube : L ≤ L ^ 3 := le_self_pow₀ hL (by decide)
  have hunit : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le
  have hl : Real.log (n : ℝ) ≤ L * Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one, L] using Real.log_le_log hn0 hpow
  have hlog : Real.log (n : ℝ) ≤ L ^ 3 :=
    (hl.trans ((mul_le_mul_of_nonneg_left Real.log_two_lt_one.le (by positivity)).trans_eq
      (mul_one L))).trans hLcube
  have hleft : ((21 * level n + 1 : ℕ) : ℝ) ≤ 21 * L := by
    cast_linarith only [level_le_log n]
  have hright : ((level n + 1 : ℕ) : ℝ) ≤ L := by
    cast_linarith only [level_le_log n]
  have hdepth : ((21 * level n + 1 : ℕ) : ℝ) ^ 2 * ((level n + 1 : ℕ) : ℝ) ≤
      441 * L ^ 3 :=
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hleft 2) hright (by positivity)
      (by positivity)).trans_eq (by ring)
  have hprod := mul_le_mul_of_nonneg_left hdepth (by norm_num : (0 : ℝ) ≤ 125829120)
  have hconst := mul_le_mul_of_nonneg_left hunit (by norm_num : (0 : ℝ) ≤ 238169)
  have hlinear : 16 * (Nat.log 2 n : ℝ) ≤ 16 * L ^ 3 := by
    have hsmall : (Nat.log 2 n : ℝ) ≤ L := by dsimp only [L]; linarith
    exact mul_le_mul_of_nonneg_left (hsmall.trans hLcube) (by norm_num)
  have hC : 0 ≤ falsePositiveConst := (by norm_num : (0 : ℝ) ≤ 1).trans one_le_falsePositiveConst
  have hk : 0 ≤ κ := by linarith
  have hscan := mul_le_mul_of_nonneg_left hlog
    (show (0 : ℝ) ≤ (140 * falsePositiveConst + 140) * κ by positivity)
  dsimp only [costCoefficient, logCoefficient]
  change _ ≤ _ * L ^ 3
  nlinarith only [hprod, hconst, hlinear, hscan]

/-- Every fixed positive power eventually absorbs the complete degree-three coefficient. -/
theorem costCoefficient_eventually_le_rpow {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, costCoefficient κ n ≤ (n : ℝ) ^ ε := by
  have h := Nat.eventually_mul_log_add_pow_le_rpow (by decide : 1 < (2 : ℕ))
    0 1 3 (K := logCoefficient κ) (logCoefficient_pos hκ) hε
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hpos
  exact (coefficient_le_log_cube hpos hκ).trans
    (by simpa only [Nat.add_zero, Nat.cast_one] using hn)

end Cslib.Algorithms.WordRAM.ExactTriangle.DyadicCost
