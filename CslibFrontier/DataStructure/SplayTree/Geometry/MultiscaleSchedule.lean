/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted contraction accounting and doubly exponential multiscale schedule

This module provides the numerical telescoping, pair-charging, and absorption inequalities together
with the uniform doubly exponential scale schedule used in the multiscale grid-contraction
argument. The contraction coefficient, threshold base, and initial weight are powers of two fixed
before the input length is chosen, making the weighted polylogarithmic and boundary error sums
geometrically summable.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.weightExponent`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.weight`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.threshold`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.growthExponent`: doubly exponential schedule
  weights and thresholds.
* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.widthExponent`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.width`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.logFactor`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.bandCount`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.activeBands`: band widths, polylogarithmic
  factors, and active band counts.
* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.stepError`: total per-scale contraction error
  term.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.mul_sum_bundle_sizes_le`: interval-bundle
  counting inequality charging large bundles to unordered pairs.
* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.weighted_contraction_sum_bound`: telescoping
  unrolling of finitely many weighted contraction inequalities.
* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.linear_cost_of_group_bounds`: final
  absorption step yielding a linear bound.
* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.scheduled_contraction_bound`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.profile_contraction_bound`,
  `Cslib.DataStructure.SplayTree.Geometry.Multiscale.exists_linear_constant_of_grid_step`:
  uniform linear constant from any admissible multiscale grid-step recurrence.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Multiscale

/-! ### Weighted contraction accounting -/

/-- Large bundles can be charged to their unordered pairs. This division-free form is convenient
when summing integer counts. -/
theorem mul_bundle_size_le_four_mul_pairs {k q : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q) :
    k * q ≤ 4 * q.choose 2 := by
  have hq1 : 1 ≤ q := by omega
  have hchoose := Nat.add_one_mul_choose_eq (q - 1) 1
  simp only [Nat.choose_one_right, Nat.sub_add_cancel hq1] at hchoose
  have hfactor : k ≤ 2 * (q - 1) := by omega
  have hmul := Nat.mul_le_mul_left q hfactor
  nlinarith

/-- Small bundles cost `k` per retained representative; large bundles cost their pair count
divided by `k`. Both cases are combined here without natural-number rounding. -/
theorem mul_bundle_size_le_square_add_four_mul_pairs (k q : ℕ) (hk : 2 ≤ k) :
    k * q ≤ k * k + 4 * q.choose 2 := by
  by_cases hq : q < k
  · exact (Nat.mul_le_mul_left k (le_of_lt hq)).trans (Nat.le_add_right _ _)
  · exact (mul_bundle_size_le_four_mul_pairs hk (by omega : k ≤ q)).trans
      (Nat.le_add_left _ _)

/-- The interval-bundle counting inequality in the grid-step argument.
The geometric bound on the sum of pair counts remains a separate premise. -/
theorem mul_sum_bundle_sizes_le {I : Type*} (S : Finset I) (size : I → ℕ)
    (k : ℕ) (hk : 2 ≤ k) :
    k * (∑ i ∈ S, size i) ≤ k * k * S.card + 4 * ∑ i ∈ S, (size i).choose 2 := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) =>
    mul_bundle_size_le_square_add_four_mul_pairs k (size i) hk
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, (k * k + 4 * (size i).choose 2) := hsum
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- Unroll finitely many contraction inequalities with their actual multiplicative losses. -/
theorem weighted_contraction_sum_bound (E W loss error : ℕ → ℝ) (L : ℕ)
    (hW : ∀ i, 0 ≤ W i)
    (hstep : ∀ i < L, E i ≤ loss i * E (i + 1) + error i)
    (hweight : ∀ i < L, W (i + 1) = W i * loss i) :
    W 0 * E 0 ≤ W L * E L + ∑ i ∈ Finset.range L, W i * error i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprefix := ih (fun i hi => hstep i (by omega))
      (fun i hi => hweight i (by omega))
    have hlast := mul_le_mul_of_nonneg_left (hstep L (by omega)) (hW L)
    rw [mul_add, ← mul_assoc, ← hweight L (by omega)] at hlast
    rw [Finset.sum_range_succ]
    linarith

/-- Final absorption step deriving a linear bound from the two counting hypotheses. -/
theorem linear_cost_of_group_bounds {N m G C₀ A : ℝ}
    (hC : 0 < C₀) (hcount : N ≤ C₀ * (m + G))
    (hgroups : G ≤ A * m + N / (4 * C₀)) :
    N ≤ (4 * C₀ * (A + 1) / 3) * m := by
  have hmult := mul_le_mul_of_nonneg_left hgroups (by positivity : 0 ≤ 4 * C₀)
  have hcancel : 4 * C₀ * (N / (4 * C₀)) = N :=
    mul_div_cancel₀ N (ne_of_gt (by positivity : 0 < 4 * C₀))
  rw [mul_add, hcancel] at hmult
  nlinarith

/-! ### Doubly exponential schedule definitions -/

/-- Binary exponent of the contraction weight at scale `i`. -/
@[expose] def weightExponent (c b w : ℕ) : ℕ → ℕ
  | 0 => w
  | i + 1 => 2 * weightExponent c b w i + i + c + b

/-- Contraction weight `2 ^ weightExponent c b w i` at scale `i`. -/
@[expose] def weight (c b w i : ℕ) : ℕ := 2 ^ weightExponent c b w i

/-- Bundle-size threshold `2 ^ (b + i + weightExponent c b w i)` at scale `i`. -/
@[expose] def threshold (c b w i : ℕ) : ℕ := 2 ^ (b + i + weightExponent c b w i)

/-- Base growth exponent `w + c + b + 1` controlling the doubly exponential schedule. -/
@[expose] def growthExponent (c b w : ℕ) : ℕ := w + c + b + 1

/-- Auxiliary linear exponent `8 * (a + K + 3)` for the initial band width. -/
@[irreducible] def widthAux (K a : ℕ) : ℕ := 8 * (a + K + 3)

/-- Exponent `2 ^ widthAux K a` in the initial band width, independent of input length. -/
@[irreducible] def widthExponent (K a : ℕ) : ℕ := 2 ^ widthAux K a

/-- Band width `2 ^ (L * 2 ^ i)` at scale `i`. -/
@[expose] def width (L i : ℕ) : ℕ := 2 ^ (L * 2 ^ i)

/-- Polylogarithmic factor `(1 + log2 (2 * d)) ^ a` arising from a step of factor `d`. -/
@[expose] def logFactor (a d : ℕ) : ℕ := (1 + Nat.log2 (2 * d)) ^ a

/-- Ceiling number of bands `(m + D - 1) / D` covering `m` coordinates with width `D`. -/
@[expose] def bandCount (m D : ℕ) : ℕ := (m + D - 1) / D

/-- Per-band weighted matrix-error numerator at scale `i`. -/
@[expose] def matrixNumerator (c b w a L i : ℕ) : ℕ :=
  weight c b w i * threshold c b w i ^ 2 * logFactor a (width L i)

/-- Number of bands at a scale where contraction is still needed; terminal scales contribute no
error. -/
@[expose] def activeBands (m D : ℕ) : ℕ := if D < m then (m + D - 1) / D else 0

theorem weightExponent_identity (c b w i : ℕ) :
    weightExponent c b w i + c + b + i + 1 = growthExponent c b w * 2 ^ i := by
  induction i with
  | zero => simp [weightExponent, growthExponent]
  | succ i ih =>
    calc
      _ = 2 * (weightExponent c b w i + c + b + i + 1) := by
        simp only [weightExponent]
        ring
      _ = 2 * (growthExponent c b w * 2 ^ i) := by rw [ih]
      _ = _ := by rw [pow_succ]; ring

theorem weight_succ (c b w i : ℕ) :
    weight c b w (i + 1) = 2 ^ c * threshold c b w i * weight c b w i := by
  simp only [weight, threshold, weightExponent]
  rw [← pow_add, ← pow_add]
  congr 1
  ring

theorem threshold_eq (c b w i : ℕ) :
    threshold c b w i = 2 ^ b * 2 ^ i * weight c b w i := by
  simp only [threshold, weight, pow_add]

theorem weight_le_double_exponential (c b w i : ℕ) :
    weight c b w i ≤ 2 ^ (growthExponent c b w * 2 ^ i) := by
  apply Nat.pow_le_pow_right (by decide)
  have := weightExponent_identity c b w i
  omega

theorem threshold_le_double_exponential (c b w i : ℕ) :
    threshold c b w i ≤ 2 ^ (growthExponent c b w * 2 ^ i) := by
  apply Nat.pow_le_pow_right (by decide)
  have := weightExponent_identity c b w i
  omega

theorem width_pos (L i : ℕ) : 0 < width L i :=
  Nat.pow_pos (by decide)

theorem width_succ (L i : ℕ) : width L (i + 1) = width L i * width L i := by
  simp only [width, pow_succ]
  rw [← pow_add]
  congr 1
  ring

theorem widthExponent_large (K a : ℕ) :
    3 * K + a * (widthAux K a + 3) + 2 ≤ widthExponent K a := by
  let T := a + K + 3
  have ha : a ≤ T := by dsimp [T]; omega
  have hK : K ≤ T := by dsimp [T]; omega
  have hT : 3 ≤ T := by dsimp [T]; omega
  have hsquare := Nat.two_mul_sq_add_one_le_two_pow_two_mul (4 * T)
  have hexp : 2 * (4 * T) = 8 * T := by ring
  rw [hexp] at hsquare
  unfold widthExponent widthAux
  change 3 * K + a * (8 * T + 3) + 2 ≤ 2 ^ (8 * T)
  calc
    _ ≤ 3 * T + T * (8 * T + 3) + 2 := by
      have hmul := Nat.mul_le_mul_right (8 * T + 3) ha
      omega
    _ ≤ 2 * (4 * T) ^ 2 + 1 := by nlinarith
    _ ≤ _ := hsquare

theorem logFactor_le (K a i : ℕ) :
    logFactor a (width (widthExponent K a) i) ≤
      2 ^ (a * (widthAux K a + i + 2)) := by
  let M := widthAux K a
  let L := widthExponent K a
  have hlog : 1 + Nat.log2 (2 * width L i) = L * 2 ^ i + 2 := by
    have hpow : 2 * width L i = 2 ^ (L * 2 ^ i + 1) := by
      simp only [width, pow_succ, Nat.mul_comm]
    rw [hpow, Nat.log2_two_pow]
    omega
  have hi : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
  have hbase : L * 2 ^ i + 2 ≤ 2 ^ (M + i + 2) := by
    have hLbound : L + 2 ≤ 2 ^ (M + 2) := by
      change widthExponent K a + 2 ≤ 2 ^ (M + 2)
      unfold widthExponent
      change 2 ^ M + 2 ≤ 2 ^ (M + 2)
      have hpow : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by decide)
      simp only [pow_add]
      omega
    calc
      _ ≤ (L + 2) * 2 ^ i := by nlinarith
      _ ≤ 2 ^ (M + 2) * 2 ^ i := Nat.mul_le_mul_right _ hLbound
      _ = _ := by rw [← pow_add]; congr 1; omega
  unfold logFactor
  rw [hlog]
  calc
    _ ≤ (2 ^ (M + i + 2)) ^ a := Nat.pow_le_pow_left hbase a
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- A geometric factor pays for the entire weighted logarithmic error numerator.
The chosen initial width is independent of the input length. -/
theorem matrixNumerator_geometric_bound (c b w a i : ℕ) :
    2 ^ (i + 1) * matrixNumerator c b w a
      (widthExponent (growthExponent c b w) a) i ≤
        width (widthExponent (growthExponent c b w) a) i := by
  let K := growthExponent c b w
  let M := widthAux K a
  let L := widthExponent K a
  have hW := weight_le_double_exponential c b w i
  have hk := threshold_le_double_exponential c b w i
  have hlog := logFactor_le K a i
  have hpair : weight c b w i * threshold c b w i ^ 2 ≤ 2 ^ (3 * K * 2 ^ i) := by
    calc
      _ ≤ 2 ^ (K * 2 ^ i) * (2 ^ (K * 2 ^ i)) ^ 2 :=
        Nat.mul_le_mul hW (Nat.pow_le_pow_left hk 2)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hi : i + 1 ≤ 2 ^ i := by have := Nat.lt_two_pow_self (n := i); omega
  have hM : M + i + 2 ≤ (M + 3) * 2 ^ i := by
    have hmul := Nat.mul_le_mul_left (M + 2) (Nat.one_le_pow i 2 (by decide))
    nlinarith
  have hlogexp : a * (M + i + 2) ≤ a * (M + 3) * 2 ^ i := by
    simpa only [mul_assoc] using Nat.mul_le_mul_left a hM
  have hL : 3 * K + a * (M + 3) + 2 ≤ L := widthExponent_large K a
  have hexp : i + 1 + (3 * K * 2 ^ i + a * (M + i + 2)) ≤ L * 2 ^ i := by
    have hmul := Nat.mul_le_mul_right (2 ^ i) hL
    nlinarith
  change 2 ^ (i + 1) *
    (weight c b w i * threshold c b w i ^ 2 * logFactor a (width L i)) ≤ width L i
  calc
    _ ≤ 2 ^ (i + 1) * (2 ^ (3 * K * 2 ^ i) * 2 ^ (a * (M + i + 2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hpair hlog)
    _ = 2 ^ (i + 1 + (3 * K * 2 ^ i + a * (M + i + 2))) := by
      rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

theorem weight_pos (c b w i : ℕ) : 0 < weight c b w i :=
  Nat.pow_pos (by decide)

theorem threshold_pos (c b w i : ℕ) : 0 < threshold c b w i :=
  Nat.pow_pos (by decide)

theorem activeBands_mul_width_le (m D : ℕ) : activeBands m D * D ≤ 2 * m := by
  unfold activeBands
  split_ifs with hactive
  · exact (Nat.div_mul_le_self _ _).trans (by omega)
  · simp

theorem sum_inverse_two_pow_succ (J : ℕ) :
    ∑ i ∈ Finset.range J, (1 : ℝ) / 2 ^ (i + 1) = 1 - 1 / 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp; ring

theorem sum_inverse_two_pow_succ_le (J : ℕ) :
    ∑ i ∈ Finset.range J, (1 : ℝ) / 2 ^ (i + 1) ≤ 1 := by
  rw [sum_inverse_two_pow_succ]
  have hnonneg : (0 : ℝ) ≤ 1 / 2 ^ J := by positivity
  linarith

theorem weight_div_threshold (c b w i : ℕ) :
    (weight c b w i : ℝ) / threshold c b w i =
      (2 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ (i + 1)) := by
  have hW : (weight c b w i : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (weight_pos c b w i))
  rw [threshold_eq]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ]
  field_simp [hW]

/-- The weighted coefficients of the `N / k` errors are uniformly summable. -/
theorem sum_weight_div_threshold_le (c b w J : ℕ) :
    ∑ i ∈ Finset.range J, (weight c b w i : ℝ) / threshold c b w i ≤
      2 / (2 : ℝ) ^ b := by
  calc
    _ = ∑ i ∈ Finset.range J,
        (2 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact weight_div_threshold c b w i
    _ = (2 / (2 : ℝ) ^ b) *
        (∑ i ∈ Finset.range J, (1 : ℝ) / 2 ^ (i + 1)) := by rw [Finset.mul_sum]
    _ ≤ (2 / (2 : ℝ) ^ b) * 1 :=
      mul_le_mul_of_nonneg_left (sum_inverse_two_pow_succ_le J) (by positivity)
    _ = _ := mul_one _

/-- Normalized ratio `matrixNumerator / width` at scale `i`. -/
@[expose] noncomputable def matrixRatio (c b w a L i : ℕ) : ℝ :=
  (matrixNumerator c b w a L i : ℝ) / width L i

theorem matrixRatio_le_geometric (c b w a i : ℕ) :
    matrixRatio c b w a (widthExponent (growthExponent c b w) a) i ≤
      1 / (2 : ℝ) ^ (i + 1) := by
  have hD : (0 : ℝ) < (width (widthExponent (growthExponent c b w) a) i : ℝ) :=
    Nat.cast_pos.mpr (width_pos _ _)
  apply (div_le_div_iff₀ hD (by positivity)).mpr
  have h := (Nat.cast_le (α := ℝ)).mpr (matrixNumerator_geometric_bound c b w a i)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul, mul_comm] using h

theorem sum_matrixRatio_le_one (c b w a J : ℕ) :
    ∑ i ∈ Finset.range J,
      matrixRatio c b w a (widthExponent (growthExponent c b w) a) i ≤ 1 :=
  (Finset.sum_le_sum fun i _ => matrixRatio_le_geometric c b w a i).trans
    (sum_inverse_two_pow_succ_le J)

/-- Active-band weighted matrix-error contribution at scale `i`. -/
@[expose] def matrixError (m c b w a L i : ℕ) : ℕ :=
  activeBands m (width L i) * matrixNumerator c b w a L i

/-- The actual band-counted polynomial-logarithmic errors have total at most `2 * m` for every
finite number of scales. -/
theorem sum_matrixError_le (m c b w a J : ℕ) :
    ∑ i ∈ Finset.range J,
      (matrixError m c b w a (widthExponent (growthExponent c b w) a) i : ℝ) ≤
        2 * (m : ℝ) := by
  let L := widthExponent (growthExponent c b w) a
  have hpoint : ∀ i,
      (matrixError m c b w a L i : ℝ) ≤ 2 * (m : ℝ) * matrixRatio c b w a L i := by
    intro i
    have hD : (0 : ℝ) < (width L i : ℝ) := Nat.cast_pos.mpr (width_pos _ _)
    have hband : (activeBands m (width L i) : ℝ) * width L i ≤ 2 * (m : ℝ) := by
      exact_mod_cast activeBands_mul_width_le m (width L i)
    calc
      _ = (activeBands m (width L i) : ℝ) * matrixNumerator c b w a L i := by
        simp only [matrixError, Nat.cast_mul]
      _ ≤ (2 * (m : ℝ) / width L i) * matrixNumerator c b w a L i :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hD).mpr hband) (by positivity)
      _ = _ := by unfold matrixRatio; ring
  calc
    _ ≤ ∑ i ∈ Finset.range J, 2 * (m : ℝ) * matrixRatio c b w a L i :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = 2 * (m : ℝ) * (∑ i ∈ Finset.range J, matrixRatio c b w a L i) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (sum_matrixRatio_le_one c b w a J) (by positivity)
    _ = _ := mul_one _

/-- Weighted band-boundary error contribution at scale `i`. -/
@[expose] noncomputable def boundaryError (m c b w L i : ℕ) : ℝ :=
  ((weight c b w i * activeBands m (width L i) * width L i : ℕ) : ℝ) /
    threshold c b w i

/-- The weighted band-boundary errors are uniformly summable as well. -/
theorem sum_boundaryError_le (m c b w L J : ℕ) :
    ∑ i ∈ Finset.range J, boundaryError m c b w L i ≤
      4 * (m : ℝ) / (2 : ℝ) ^ b := by
  have hpoint : ∀ i, boundaryError m c b w L i ≤
      2 * (m : ℝ) * ((weight c b w i : ℝ) / threshold c b w i) := by
    intro i
    have hk : (0 : ℝ) < (threshold c b w i : ℝ) :=
      Nat.cast_pos.mpr (threshold_pos _ _ _ _)
    have hband := Nat.mul_le_mul_left (weight c b w i)
      (activeBands_mul_width_le m (width L i))
    have hbound : ((weight c b w i * activeBands m (width L i) * width L i : ℕ) : ℝ) ≤
        (weight c b w i : ℝ) * (2 * (m : ℝ)) := by
      exact_mod_cast (show weight c b w i * activeBands m (width L i) * width L i ≤
          weight c b w i * (2 * m) by simpa only [mul_assoc] using hband)
    calc
      _ ≤ ((weight c b w i : ℝ) * (2 * (m : ℝ))) / threshold c b w i :=
        div_le_div_of_nonneg_right hbound (le_of_lt hk)
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ Finset.range J,
        2 * (m : ℝ) * ((weight c b w i : ℝ) / threshold c b w i) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = 2 * (m : ℝ) *
        (∑ i ∈ Finset.range J, (weight c b w i : ℝ) / threshold c b w i) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (m : ℝ) * (2 / (2 : ℝ) ^ b) :=
      mul_le_mul_of_nonneg_left (sum_weight_div_threshold_le c b w J) (by positivity)
    _ = _ := by ring

/-- Total single-step error term at scale `i` in the doubly exponential schedule. -/
@[expose] noncomputable def stepError (m c b w a L : ℕ) (N : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ c *
    (N / threshold c b w i +
      (activeBands m (width L i) : ℝ) * (threshold c b w i : ℝ) ^ 2 *
        logFactor a (width L i) +
      (activeBands m (width L i) : ℝ) * width L i / threshold c b w i)

/-- Unrolling the actual scheduled contraction errors gives a uniform linear term and an
arbitrarily small coefficient of `N` as `b` grows. -/
theorem scheduled_contraction_bound (m c b w a J : ℕ) (N : ℝ) (E : ℕ → ℝ)
    (hN : 0 ≤ N)
    (hstep : ∀ i < J, E i ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) * E (i + 1) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i)
    (hterminal : E J = 0) :
    (2 : ℝ) ^ w * E 0 ≤ (2 : ℝ) ^ c *
      (2 * N / (2 : ℝ) ^ b + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) := by
  let L := widthExponent (growthExponent c b w) a
  let W : ℕ → ℝ := fun i => weight c b w i
  let loss : ℕ → ℝ := fun i => (2 : ℝ) ^ c * threshold c b w i
  let error := stepError m c b w a L N
  have hW : ∀ i, 0 ≤ W i := fun i => Nat.cast_nonneg _
  have hweight : ∀ i < J, W (i + 1) = W i * loss i := by
    intro i _
    change (weight c b w (i + 1) : ℝ) =
      (weight c b w i : ℝ) * ((2 : ℝ) ^ c * (threshold c b w i : ℝ))
    rw [weight_succ]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hunroll := weighted_contraction_sum_bound E W loss error J hW hstep hweight
  rw [hterminal, mul_zero, zero_add] at hunroll
  have hW0 : W 0 = (2 : ℝ) ^ w := by
    simp only [W, weight, weightExponent, Nat.cast_pow, Nat.cast_ofNat]
  rw [hW0] at hunroll
  have hpoint : ∀ i, W i * error i = (2 : ℝ) ^ c *
      (N * ((weight c b w i : ℝ) / threshold c b w i) +
        (matrixError m c b w a L i : ℝ) + boundaryError m c b w L i) := by
    intro i
    dsimp only [W, error, stepError, matrixError, matrixNumerator, boundaryError]
    simp only [Nat.cast_mul, Nat.cast_pow]
    ring
  have hsum : ∑ i ∈ Finset.range J, W i * error i = (2 : ℝ) ^ c *
      (N * (∑ i ∈ Finset.range J, (weight c b w i : ℝ) / threshold c b w i) +
        (∑ i ∈ Finset.range J, (matrixError m c b w a L i : ℝ)) +
        ∑ i ∈ Finset.range J, boundaryError m c b w L i) := by
    simp_rw [hpoint]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range J, W i * error i := hunroll
    _ = _ := hsum
    _ ≤ (2 : ℝ) ^ c *
        (N * (2 / (2 : ℝ) ^ b) + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (sum_weight_div_threshold_le c b w J) hN)
        (sum_matrixError_le m c b w a J)) (sum_boundaryError_le m c b w L J)
    _ = _ := by ring

theorem input_le_terminal_width (K a m : ℕ) : m ≤ width (widthExponent K a) m := by
  have hL : 1 ≤ widthExponent K a := by
    unfold widthExponent
    exact Nat.one_le_pow _ _ (by decide)
  have hm : m ≤ 2 ^ m := le_of_lt (Nat.lt_two_pow_self (n := m))
  have hexp : m ≤ widthExponent K a * 2 ^ m :=
    hm.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ m) hL)
  exact hm.trans (Nat.pow_le_pow_right (by decide) hexp)

theorem bandCount_covers (m D : ℕ) (hD : 0 < D) : m ≤ D * bandCount m D := by
  unfold bandCount
  have hmod := Nat.mod_lt (m + D - 1) hD
  have hdiv := Nat.div_add_mod (m + D - 1) D
  omega

theorem two_le_bandCount {m D : ℕ} (hD : 0 < D) (hDm : D < m) :
    2 ≤ bandCount m D := by
  unfold bandCount
  apply (Nat.le_div_iff_mul_le hD).mpr
  omega

theorem logFactor_mono (a : ℕ) {d e : ℕ} (hde : d ≤ e) :
    logFactor a d ≤ logFactor a e := by
  unfold logFactor
  simp only [Nat.log2_eq_log_two]
  exact Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.log_mono_right (Nat.mul_le_mul_left 2 hde)) 1) a

private theorem width_two_le (K a i : ℕ) : 2 ≤ width (widthExponent K a) i := by
  have hL : 1 ≤ widthExponent K a := by
    unfold widthExponent
    exact Nat.one_le_pow _ 2 (by decide)
  have hDi : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
  apply le_trans (by decide : 2 ≤ 2 ^ 1)
  apply Nat.pow_le_pow_right (by decide)
  simpa only [one_mul] using Nat.mul_le_mul hL hDi

private theorem profile_contraction_step_active (m c b w a : ℕ) (N : ℝ) (F : ℕ → ℝ)
    (hb : 1 ≤ b) (hF : ∀ D, 0 ≤ F D) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ bandCount m D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          (bandCount m D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          (bandCount m D : ℝ) * d / k))
    {i : ℕ} (hDm : width (widthExponent (growthExponent c b w) a) i < m) :
    F (width (widthExponent (growthExponent c b w) a) i) ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) *
          F (width (widthExponent (growthExponent c b w) a) (i + 1)) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i := by
  let L := widthExponent (growthExponent c b w) a
  let D := width L i
  let n := bandCount m D
  let k := threshold c b w i
  let d := min D n
  have hD : 0 < D := width_pos L i
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (threshold_pos c b w i)
  have hk2 : 2 ≤ k := by
    change 2 ≤ 2 ^ _
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd2 : 2 ≤ d := le_min (width_two_le (growthExponent c b w) a i) (two_le_bandCount hD hDm)
  have hdD : d ≤ D := min_le_left _ _
  have hFn : F (D * d) ≤ F (width L (i + 1)) := by
    by_cases hDn : D ≤ n
    · rw [show d = D from min_eq_left hDn, width_succ]
    · rw [show d = n from min_eq_right (le_of_lt (lt_of_not_ge hDn)),
        hterminal (D * n) (bandCount_covers m D hD)]
      exact hF _
  have hlog : (logFactor a d : ℝ) ≤ logFactor a D := by exact_mod_cast logFactor_mono a hdD
  have hlogmul := mul_le_mul_of_nonneg_left hlog
    (by positivity : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) ^ 2)
  have hFmul := mul_le_mul_of_nonneg_left hFn (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
  have hboundary : (n : ℝ) * d / k ≤ (n : ℝ) * D / k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdD) (Nat.cast_nonneg n)) hk.le
  calc
    F D ≤ (2 : ℝ) ^ c * ((k : ℝ) * F (D * d) + N / k +
        (n : ℝ) * (k : ℝ) ^ 2 * logFactor a d + (n : ℝ) * d / k) :=
      hgrid D d k hD hd2 (min_le_right _ _) hk2
    _ ≤ (2 : ℝ) ^ c * ((k : ℝ) * F (width L (i + 1)) + N / k +
        (n : ℝ) * (k : ℝ) ^ 2 * logFactor a D + (n : ℝ) * D / k) :=
      mul_le_mul_of_nonneg_left (by linarith only [hFmul, hlogmul, hboundary]) (by positivity)
    _ = _ := by
      dsimp only [stepError]
      rw [show activeBands m (width L i) = n from ite_eq_left hDm]
      dsimp only [k, D]
      ring

private theorem profile_contraction_step (m c b w a : ℕ) (N : ℝ) (F : ℕ → ℝ)
    (hb : 1 ≤ b) (hN : 0 ≤ N) (hF : ∀ D, 0 ≤ F D) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ bandCount m D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          (bandCount m D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          (bandCount m D : ℝ) * d / k)) (i : ℕ) :
    F (width (widthExponent (growthExponent c b w) a) i) ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) *
          F (width (widthExponent (growthExponent c b w) a) (i + 1)) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i := by
  let L := widthExponent (growthExponent c b w) a
  by_cases hDm : width L i < m
  · exact profile_contraction_step_active m c b w a N F hb hF hterminal hgrid hDm
  · rw [hterminal (width L i) (le_of_not_gt hDm)]
    have hnext : 0 ≤ F (width L (i + 1)) := hF _
    have herror : 0 ≤ stepError m c b w a L N i := by unfold stepError; positivity
    positivity

/-- A universal admissible grid-step inequality implies the scheduled profile bound.
The last step uses the number of remaining bands when it is smaller than the current width. -/
theorem profile_contraction_bound (m c b w a : ℕ) (N : ℝ) (F : ℕ → ℝ)
    (hb : 1 ≤ b) (hN : 0 ≤ N) (hF : ∀ D, 0 ≤ F D)
    (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ bandCount m D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          (bandCount m D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          (bandCount m D : ℝ) * d / k)) :
    (2 : ℝ) ^ w * F (width (widthExponent (growthExponent c b w) a) 0) ≤
      (2 : ℝ) ^ c *
        (2 * N / (2 : ℝ) ^ b + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) :=
  scheduled_contraction_bound m c b w a m N
    (fun i => F (width (widthExponent (growthExponent c b w) a) i)) hN
    (fun i _ => profile_contraction_step m c b w a N F hb hN hF hterminal hgrid i)
    (hterminal _ (input_le_terminal_width _ _ m))

private def scheduleB (c C₀ : ℕ) : ℕ := 16 * 2 ^ c * C₀

private def scheduleD0 (c a C₀ : ℕ) : ℕ :=
  let b := scheduleB c C₀
  width (widthExponent (growthExponent c b (c + b)) a) 0

private noncomputable def scheduleLinear (c a C₀ : ℕ) : ℝ :=
  let B : ℝ := ((2 ^ scheduleB c C₀ : ℕ) : ℝ)
  let D₀ := scheduleD0 c a C₀
  1 + (2 : ℝ) ^ c * (B ^ 2 * logFactor a D₀ + (D₀ : ℝ) / B + 2 + 4 / B)

private theorem exists_linear_constant_large_m (c a C₀ : ℕ) (hC₀ : 0 < C₀)
    (m : ℕ) (N G : ℝ) (F : ℕ → ℝ)
    (hN : 0 ≤ N) (hcount : N ≤ (C₀ : ℝ) * ((m : ℝ) + G)) (hG : G ≤ (m : ℝ) + F 1)
    (hF : ∀ D, 0 ≤ F D) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ bandCount m D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          (bandCount m D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          (bandCount m D : ℝ) * d / k))
    (hlarge : scheduleD0 c a C₀ < m) :
    N ≤ (4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3) * (m : ℝ) := by
  let b := scheduleB c C₀
  let B := 2 ^ b
  let w := c + b
  let D₀ := scheduleD0 c a C₀
  let linear := scheduleLinear c a C₀
  have hbpos : 0 < b :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hC₀
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hBcast : (B : ℝ) = (2 : ℝ) ^ b := by simp only [B, Nat.cast_pow, Nat.cast_ofNat]
  have hBlarge : 16 * (2 : ℝ) ^ c * C₀ ≤ (B : ℝ) := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := b))
  have hC₀real : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀
  have hD₂ : 2 ≤ D₀ := width_two_le (growthExponent c b w) a 0
  have hB₂ : 2 ≤ B := by
    simpa only [B, pow_one] using
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b by omega)
  have hadmissible : D₀ ≤ bandCount m 1 := by
    simpa only [bandCount, Nat.add_sub_cancel, Nat.div_one] using le_of_lt hlarge
  have hfirst : F 1 ≤ (2 : ℝ) ^ c *
      ((B : ℝ) * F D₀ + N / B + (m : ℝ) * (B : ℝ) ^ 2 * logFactor a D₀ +
        (m : ℝ) * D₀ / B) := by
    simpa only [bandCount, Nat.add_sub_cancel, Nat.div_one, one_mul] using
      hgrid 1 D₀ B (by decide) hD₂ hadmissible hB₂
  have htailraw := profile_contraction_bound m c b w a N F
    (by omega : 1 ≤ b) hN hF hterminal hgrid
  have hpoww : (2 : ℝ) ^ w = (2 : ℝ) ^ c * (B : ℝ) := by simp only [w, pow_add, hBcast]
  rw [hpoww, ← hBcast] at htailraw
  have htail : (2 : ℝ) ^ c * (B : ℝ) * F D₀ ≤
      (2 : ℝ) ^ c * (2 * N / B + 2 * (m : ℝ) + 4 * (m : ℝ) / B) := htailraw
  have hpre : G ≤ linear * (m : ℝ) + (3 * (2 : ℝ) ^ c / B) * N := by
    dsimp only [linear, scheduleLinear, b, B, D₀] at *
    simp only [div_eq_mul_inv] at hfirst htail ⊢
    nlinarith only [hG, hfirst, htail]
  have hcoef : 3 * (2 : ℝ) ^ c / B ≤ 1 / (4 * (C₀ : ℝ)) := by
    apply (div_le_div_iff₀ hB (by positivity)).mpr
    have hprod : (0 : ℝ) ≤ (2 : ℝ) ^ c * C₀ := by positivity
    nlinarith only [hBlarge, hprod]
  have hgroups : G ≤ linear * (m : ℝ) + N / (4 * (C₀ : ℝ)) := by
    calc
      G ≤ linear * (m : ℝ) + (3 * (2 : ℝ) ^ c / B) * N := hpre
      _ ≤ linear * (m : ℝ) + (1 / (4 * (C₀ : ℝ))) * N :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hN)
      _ = _ := by ring
  exact linear_cost_of_group_bounds hC₀real hcount hgroups

/-- A fixed grid-step coefficient, logarithm degree, and point-to-group coefficient yield a single
linear constant for every input length. -/
theorem exists_linear_constant_of_grid_step (c a C₀ : ℕ) (hC₀ : 0 < C₀) :
    ∃ A : ℝ, ∀ (m : ℕ) (N G : ℝ) (F : ℕ → ℝ),
      0 ≤ N → N ≤ (m : ℝ) ^ 2 →
      N ≤ (C₀ : ℝ) * ((m : ℝ) + G) → G ≤ (m : ℝ) + F 1 →
      (∀ D, 0 ≤ F D) → (∀ D, m ≤ D → F D = 0) →
      (∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ bandCount m D → 2 ≤ k →
        F D ≤ (2 : ℝ) ^ c *
          ((k : ℝ) * F (D * d) + N / k +
            (bandCount m D : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
            (bandCount m D : ℝ) * d / k)) →
      N ≤ A * (m : ℝ) := by
  let D₀ := scheduleD0 c a C₀
  refine ⟨max (D₀ : ℝ) (4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3), ?_⟩
  intro m N G F hN hquad hcount hG hF hterminal hgrid
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  by_cases hsmall : m ≤ D₀
  · have hmD : (m : ℝ) ≤ (D₀ : ℝ) := Nat.cast_le.mpr hsmall
    have hsquare : (m : ℝ) ^ 2 ≤ (D₀ : ℝ) * m := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hmD hm
    exact (hquad.trans hsquare).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  · have hbound := exists_linear_constant_large_m c a C₀ hC₀ m N G F hN hcount hG hF
      hterminal hgrid (lt_of_not_ge hsmall)
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)

end Cslib.DataStructure.SplayTree.Geometry.Multiscale
