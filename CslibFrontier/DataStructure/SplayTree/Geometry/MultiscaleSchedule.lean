/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform doubly exponential multiscale contraction schedule

This module provides a uniform doubly exponential contraction schedule for multiscale grid
recurrences. The contraction coefficient, threshold base, and initial width exponent are fixed
before the input length is chosen, making the weighted polylogarithmic and boundary error sums
geometrically summable.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.logFactor`: polylogarithmic factor
  `(1 + Nat.log 2 (2 * d)) ^ a` arising from a step of factor `d`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.exists_linear_constant_of_grid_step`: a
  uniform linear bound from any admissible multiscale grid-step recurrence.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Multiscale

/-! ### Public schedule parameter and private internals -/

/-- Polylogarithmic factor `(1 + Nat.log 2 (2 * d)) ^ a` arising from a step of factor `d`. -/
@[expose] def logFactor (a d : ℕ) : ℕ := (1 + Nat.log 2 (2 * d)) ^ a

private def width (L i : ℕ) : ℕ := 2 ^ (L * 2 ^ i)

private def activeBands (m D : ℕ) : ℕ := if D < m then m ⌈/⌉ D else 0

/-! ### Private accounting and doubly exponential schedule internals -/

private theorem weighted_contraction_sum_bound (E W loss error : ℕ → ℝ) (L : ℕ)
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

private theorem linear_cost_of_group_bounds {N m G C₀ A : ℝ}
    (hC : 0 < C₀) (hcount : N ≤ C₀ * (m + G))
    (hgroups : G ≤ A * m + N / (4 * C₀)) :
    N ≤ (4 * C₀ * (A + 1) / 3) * m := by
  have hmult := mul_le_mul_of_nonneg_left hgroups (by positivity : 0 ≤ 4 * C₀)
  have hcancel : 4 * C₀ * (N / (4 * C₀)) = N :=
    mul_div_cancel₀ N (ne_of_gt (by positivity : 0 < 4 * C₀))
  rw [mul_add, hcancel] at hmult
  nlinarith

private def weightExponent (c b w : ℕ) : ℕ → ℕ
  | 0 => w
  | i + 1 => 2 * weightExponent c b w i + i + c + b

private def weight (c b w i : ℕ) : ℕ := 2 ^ weightExponent c b w i

private def threshold (c b w i : ℕ) : ℕ := 2 ^ (b + i + weightExponent c b w i)

private def growthExponent (c b w : ℕ) : ℕ := w + c + b + 1

@[irreducible] private def widthAux (K a : ℕ) : ℕ := 8 * (a + K + 3)

@[irreducible] private def widthExponent (K a : ℕ) : ℕ := 2 ^ widthAux K a

private def matrixNumerator (c b w a L i : ℕ) : ℕ :=
  weight c b w i * threshold c b w i ^ 2 * logFactor a (width L i)

private theorem weightExponent_identity (c b w i : ℕ) :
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

private theorem weight_succ (c b w i : ℕ) :
    weight c b w (i + 1) = 2 ^ c * threshold c b w i * weight c b w i := by
  simp only [weight, threshold, weightExponent]
  rw [← pow_add, ← pow_add]
  congr 1
  ring

private theorem threshold_eq (c b w i : ℕ) :
    threshold c b w i = 2 ^ b * 2 ^ i * weight c b w i := by
  simp only [threshold, weight, pow_add]

private theorem weight_le_double_exponential (c b w i : ℕ) :
    weight c b w i ≤ 2 ^ (growthExponent c b w * 2 ^ i) := by
  apply Nat.pow_le_pow_right (by decide)
  have := weightExponent_identity c b w i
  omega

private theorem threshold_le_double_exponential (c b w i : ℕ) :
    threshold c b w i ≤ 2 ^ (growthExponent c b w * 2 ^ i) := by
  apply Nat.pow_le_pow_right (by decide)
  have := weightExponent_identity c b w i
  omega

private theorem width_pos (L i : ℕ) : 0 < width L i :=
  Nat.pow_pos (by decide)

private theorem width_succ (L i : ℕ) : width L (i + 1) = width L i * width L i := by
  simp only [width, pow_succ]
  rw [← pow_add]
  congr 1
  ring

private theorem widthExponent_large (K a : ℕ) :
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

private theorem logFactor_le (K a i : ℕ) :
    logFactor a (width (widthExponent K a) i) ≤ 2 ^ (a * (widthAux K a + i + 2)) := by
  let M := widthAux K a
  let L := widthExponent K a
  have hlog : 1 + Nat.log 2 (2 * width L i) = L * 2 ^ i + 2 := by
    have hpow : 2 * width L i = 2 ^ (L * 2 ^ i + 1) := by
      simp only [width, pow_succ, Nat.mul_comm]
    rw [hpow, Nat.log_pow (by decide : 1 < 2)]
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

private theorem matrixNumerator_geometric_bound (c b w a i : ℕ) :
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

private theorem weight_pos (c b w i : ℕ) : 0 < weight c b w i :=
  Nat.pow_pos (by decide)

private theorem threshold_pos (c b w i : ℕ) : 0 < threshold c b w i :=
  Nat.pow_pos (by decide)

private theorem activeBands_mul_width_le (m D : ℕ) : activeBands m D * D ≤ 2 * m := by
  unfold activeBands
  split_ifs with hactive
  · by_cases h0 : D = 0
    · subst h0; simp
    · exact (Nat.ceilDiv_mul_lt (Nat.pos_of_ne_zero h0)).le.trans (by omega)
  · simp

private theorem sum_inverse_two_pow_succ_le (J : ℕ) :
    ∑ i ∈ Finset.range J, (1 : ℝ) / 2 ^ (i + 1) ≤ 1 := by
  have hgeom := geom_sum_eq (by linarith : (1 / 2 : ℝ) ≠ 1) J
  have hrewrite : ∑ i ∈ Finset.range J, (1 : ℝ) / 2 ^ (i + 1) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_div_pow, pow_succ]; field_simp
  have hclosed : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ J := by
    ring
  rw [hrewrite, hgeom, hclosed]
  have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  linarith

private theorem weight_div_threshold (c b w i : ℕ) :
    (weight c b w i : ℝ) / threshold c b w i =
      (2 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ (i + 1)) := by
  have hW : (weight c b w i : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (weight_pos c b w i))
  rw [threshold_eq]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ]
  field_simp [hW]

private theorem sum_weight_div_threshold_le (c b w J : ℕ) :
    ∑ i ∈ Finset.range J, (weight c b w i : ℝ) / threshold c b w i ≤
      2 / (2 : ℝ) ^ b := by
  calc
    _ = ∑ i ∈ Finset.range J, (2 / (2 : ℝ) ^ b) * (1 / (2 : ℝ) ^ (i + 1)) :=
      Finset.sum_congr rfl fun i _ => weight_div_threshold c b w i
    _ = (2 / (2 : ℝ) ^ b) * (∑ i ∈ Finset.range J, (1 : ℝ) / 2 ^ (i + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ (2 / (2 : ℝ) ^ b) * 1 :=
      mul_le_mul_of_nonneg_left (sum_inverse_two_pow_succ_le J) (by positivity)
    _ = _ := mul_one _

private noncomputable def matrixRatio (c b w a L i : ℕ) : ℝ :=
  (matrixNumerator c b w a L i : ℝ) / width L i

private theorem matrixRatio_le_geometric (c b w a i : ℕ) :
    matrixRatio c b w a (widthExponent (growthExponent c b w) a) i ≤
      1 / (2 : ℝ) ^ (i + 1) := by
  have hD : (0 : ℝ) < (width (widthExponent (growthExponent c b w) a) i : ℝ) :=
    Nat.cast_pos.mpr (width_pos _ _)
  apply (div_le_div_iff₀ hD (by positivity)).mpr
  have h := (Nat.cast_le (α := ℝ)).mpr (matrixNumerator_geometric_bound c b w a i)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul, mul_comm] using h

private theorem sum_matrixRatio_le_one (c b w a J : ℕ) :
    ∑ i ∈ Finset.range J,
      matrixRatio c b w a (widthExponent (growthExponent c b w) a) i ≤ 1 :=
  (Finset.sum_le_sum fun i _ => matrixRatio_le_geometric c b w a i).trans
    (sum_inverse_two_pow_succ_le J)

private def matrixError (m c b w a L i : ℕ) : ℕ :=
  activeBands m (width L i) * matrixNumerator c b w a L i

private theorem sum_matrixError_le (m c b w a J : ℕ) :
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

private noncomputable def boundaryError (m c b w L i : ℕ) : ℝ :=
  ((weight c b w i * activeBands m (width L i) * width L i : ℕ) : ℝ) /
    threshold c b w i

private theorem sum_boundaryError_le (m c b w L J : ℕ) :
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

private noncomputable def stepError (m c b w a L : ℕ) (N : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ c *
    (N / threshold c b w i +
      (activeBands m (width L i) : ℝ) * (threshold c b w i : ℝ) ^ 2 *
        logFactor a (width L i) +
      (activeBands m (width L i) : ℝ) * width L i / threshold c b w i)

private theorem scheduled_contraction_bound (m c b w a J : ℕ) (N : ℝ) (E : ℕ → ℝ)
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

private theorem input_le_terminal_width (K a m : ℕ) : m ≤ width (widthExponent K a) m := by
  have hL : 1 ≤ widthExponent K a := by
    unfold widthExponent
    exact Nat.one_le_pow _ _ (by decide)
  have hm : m ≤ 2 ^ m := le_of_lt (Nat.lt_two_pow_self (n := m))
  have hexp : m ≤ widthExponent K a * 2 ^ m :=
    hm.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ m) hL)
  exact hm.trans (Nat.pow_le_pow_right (by decide) hexp)

private theorem two_le_ceilDiv {m D : ℕ} (hD : 0 < D) (hDm : D < m) : 2 ≤ m ⌈/⌉ D := by
  by_contra hlt
  have hle : m ⌈/⌉ D ≤ 1 := by omega
  have hcov := Nat.le_ceilDiv_mul (a := m) hD
  nlinarith

private theorem logFactor_mono (a : ℕ) {d e : ℕ} (hde : d ≤ e) :
    logFactor a d ≤ logFactor a e :=
  Nat.pow_le_pow_left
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
    (hb : 1 ≤ b) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k))
    {i : ℕ} (hDm : width (widthExponent (growthExponent c b w) a) i < m) :
    F (width (widthExponent (growthExponent c b w) a) i) ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) *
          F (width (widthExponent (growthExponent c b w) a) (i + 1)) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i := by
  let L := widthExponent (growthExponent c b w) a
  let D := width L i
  let n := m ⌈/⌉ D
  let k := threshold c b w i
  let d := min D n
  have hD : 0 < D := width_pos L i
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (threshold_pos c b w i)
  have hk2 : 2 ≤ k := by
    change 2 ≤ 2 ^ _
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd2 : 2 ≤ d := le_min (width_two_le (growthExponent c b w) a i) (two_le_ceilDiv hD hDm)
  have hdD : d ≤ D := min_le_left _ _
  have hFn : F (D * d) ≤ F (width L (i + 1)) := by
    by_cases hDn : D ≤ n
    · rw [show d = D from min_eq_left hDn, width_succ]
    · have hmDn : m ≤ D * n := Nat.mul_comm D n ▸ Nat.le_ceilDiv_mul hD
      have hmD2 : m ≤ width L (i + 1) := by
        rw [width_succ]
        exact hmDn.trans (Nat.mul_le_mul_left D (le_of_not_ge hDn))
      rw [show d = n from min_eq_right (le_of_lt (lt_of_not_ge hDn)),
        hterminal (D * n) hmDn, hterminal (width L (i + 1)) hmD2]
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
    (hb : 1 ≤ b) (hN : 0 ≤ N) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) (i : ℕ) :
    F (width (widthExponent (growthExponent c b w) a) i) ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) *
          F (width (widthExponent (growthExponent c b w) a) (i + 1)) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i := by
  let L := widthExponent (growthExponent c b w) a
  by_cases hDm : width L i < m
  · exact profile_contraction_step_active m c b w a N F hb hterminal hgrid hDm
  · have hle : width L i ≤ width L (i + 1) := by
      rw [width_succ]
      exact Nat.le_mul_of_pos_right _ (width_pos L i)
    rw [hterminal (width L i) (le_of_not_gt hDm),
      hterminal (width L (i + 1)) ((le_of_not_gt hDm).trans hle)]
    have herror : 0 ≤ stepError m c b w a L N i := by unfold stepError; positivity
    linarith

private theorem profile_contraction_bound (m c b w a : ℕ) (N : ℝ) (F : ℕ → ℝ)
    (hb : 1 ≤ b) (hN : 0 ≤ N) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) :
    (2 : ℝ) ^ w * F (width (widthExponent (growthExponent c b w) a) 0) ≤
      (2 : ℝ) ^ c *
        (2 * N / (2 : ℝ) ^ b + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) :=
  scheduled_contraction_bound m c b w a m N
    (fun i => F (width (widthExponent (growthExponent c b w) a) i)) hN
    (fun i _ => profile_contraction_step m c b w a N F hb hN hterminal hgrid i)
    (hterminal _ (input_le_terminal_width _ _ m))

private def scheduleB (c C₀ : ℕ) : ℕ := 16 * 2 ^ c * C₀

private def scheduleD0 (c a C₀ : ℕ) : ℕ :=
  let b := scheduleB c C₀
  width (widthExponent (growthExponent c b (c + b)) a) 0

private noncomputable def scheduleLinear (c a C₀ : ℕ) : ℝ :=
  let B : ℝ := ((2 ^ scheduleB c C₀ : ℕ) : ℝ)
  let D₀ := scheduleD0 c a C₀
  1 + (2 : ℝ) ^ c * (B ^ 2 * logFactor a D₀ + (D₀ : ℝ) / B + 2 + 4 / B)

private theorem linear_bound_from_step_coef {c C₀ : ℕ} (hC₀ : 0 < C₀)
    {m : ℕ} {N G linear : ℝ} (hN : 0 ≤ N)
    (hcount : N ≤ (C₀ : ℝ) * ((m : ℝ) + G))
    (hpre : G ≤ linear * (m : ℝ) + (3 * (2 : ℝ) ^ c / (2 ^ scheduleB c C₀ : ℕ)) * N) :
    N ≤ (4 * (C₀ : ℝ) * (linear + 1) / 3) * (m : ℝ) := by
  let b := scheduleB c C₀
  let B := 2 ^ b
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hBlarge : 16 * (2 : ℝ) ^ c * C₀ ≤ (B : ℝ) := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := b))
  have hC₀real : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀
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

private theorem exists_linear_constant_medium_m (c a C₀ : ℕ) (hC₀ : 0 < C₀)
    (m : ℕ) (N G : ℝ) (F : ℕ → ℝ)
    (hN : 0 ≤ N) (hcount : N ≤ (C₀ : ℝ) * ((m : ℝ) + G)) (hG : G ≤ (m : ℝ) + F 1)
    (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k))
    (hm2 : 2 ≤ m) (hmD₀ : m ≤ scheduleD0 c a C₀) :
    N ≤ (4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3) * (m : ℝ) := by
  let b := scheduleB c C₀
  let B := 2 ^ b
  let D₀ := scheduleD0 c a C₀
  have hbpos : 0 < b :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hC₀
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hB₂ : 2 ≤ B := by
    simpa only [B, pow_one] using
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b by omega)
  have hfirst := hgrid 1 m B (by decide) hm2 (by simpa only [ceilDiv_one] using le_rfl) hB₂
  rw [one_mul, hterminal m le_rfl, mul_zero, zero_add] at hfirst
  simp only [ceilDiv_one] at hfirst
  have hlog : (logFactor a m : ℝ) ≤ logFactor a D₀ := by exact_mod_cast logFactor_mono a hmD₀
  have hmD₀R : (m : ℝ) ≤ (D₀ : ℝ) := Nat.cast_le.mpr hmD₀
  have hstep : F 1 ≤ (2 : ℝ) ^ c *
      (N / B + (m : ℝ) * (B : ℝ) ^ 2 * logFactor a D₀ + (m : ℝ) * D₀ / B) := by
    refine hfirst.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    gcongr
  have hpre : G ≤ scheduleLinear c a C₀ * (m : ℝ) + (3 * (2 : ℝ) ^ c / B) * N := by
    dsimp only [scheduleLinear, b, B, D₀] at *
    simp only [div_eq_mul_inv] at hstep ⊢
    have hnonnegN : 0 ≤ (2 : ℝ) ^ c * ((B : ℝ)⁻¹ * N) := by positivity
    have hnonnegM : 0 ≤ (2 : ℝ) ^ c * (2 + 4 * (B : ℝ)⁻¹) * (m : ℝ) := by positivity
    nlinarith only [hG, hstep, hnonnegN, hnonnegM]
  exact linear_bound_from_step_coef hC₀ hN hcount hpre

private theorem exists_linear_constant_large_m (c a C₀ : ℕ) (hC₀ : 0 < C₀)
    (m : ℕ) (N G : ℝ) (F : ℕ → ℝ)
    (hN : 0 ≤ N) (hcount : N ≤ (C₀ : ℝ) * ((m : ℝ) + G)) (hG : G ≤ (m : ℝ) + F 1)
    (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k))
    (hlarge : scheduleD0 c a C₀ < m) :
    N ≤ (4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3) * (m : ℝ) := by
  let b := scheduleB c C₀
  let B := 2 ^ b
  let w := c + b
  let D₀ := scheduleD0 c a C₀
  have hbpos : 0 < b :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hC₀
  have hBcast : (B : ℝ) = (2 : ℝ) ^ b := by simp only [B, Nat.cast_pow, Nat.cast_ofNat]
  have hD₂ : 2 ≤ D₀ := width_two_le (growthExponent c b w) a 0
  have hB₂ : 2 ≤ B := by
    simpa only [B, pow_one] using
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b by omega)
  have hadmissible : D₀ ≤ m ⌈/⌉ 1 := by simpa only [ceilDiv_one] using le_of_lt hlarge
  have hfirst : F 1 ≤ (2 : ℝ) ^ c *
      ((B : ℝ) * F D₀ + N / B + (m : ℝ) * (B : ℝ) ^ 2 * logFactor a D₀ +
        (m : ℝ) * D₀ / B) := by
    simpa only [ceilDiv_one, one_mul] using
      hgrid 1 D₀ B (by decide) hD₂ hadmissible hB₂
  have htailraw := profile_contraction_bound m c b w a N F
    (by omega : 1 ≤ b) hN hterminal hgrid
  have hpoww : (2 : ℝ) ^ w = (2 : ℝ) ^ c * (B : ℝ) := by simp only [w, pow_add, hBcast]
  rw [hpoww, ← hBcast] at htailraw
  have htail : (2 : ℝ) ^ c * (B : ℝ) * F D₀ ≤
      (2 : ℝ) ^ c * (2 * N / B + 2 * (m : ℝ) + 4 * (m : ℝ) / B) := htailraw
  have hpre : G ≤ scheduleLinear c a C₀ * (m : ℝ) + (3 * (2 : ℝ) ^ c / B) * N := by
    dsimp only [scheduleLinear, b, B, D₀] at *
    simp only [div_eq_mul_inv] at hfirst htail ⊢
    nlinarith only [hG, hfirst, htail]
  exact linear_bound_from_step_coef hC₀ hN hcount hpre

/-- A fixed grid-step coefficient, logarithm degree, and point-to-group coefficient yield a single
linear constant for every input length. -/
theorem exists_linear_constant_of_grid_step (c a C₀ : ℕ) :
    ∃ A : ℝ, ∀ (m : ℕ) (N G : ℝ) (F : ℕ → ℝ),
      N ≤ (C₀ : ℝ) * ((m : ℝ) + G) → G ≤ (m : ℝ) + F 1 →
      (∀ D, m ≤ D → F D = 0) →
      (∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
        F D ≤ (2 : ℝ) ^ c *
          ((k : ℝ) * F (D * d) + N / k +
            ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
            ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) →
      N ≤ A * (m : ℝ) := by
  by_cases hC₀ : C₀ = 0
  · subst hC₀
    refine ⟨0, fun m N G F hcount _ _ _ => ?_⟩
    simpa only [Nat.cast_zero, zero_mul] using hcount
  have hC₀pos : 0 < C₀ := Nat.pos_of_ne_zero hC₀
  refine ⟨4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3,
    fun m N G F hcount hG hterminal hgrid => ?_⟩
  have hlin1 : 1 ≤ scheduleLinear c a C₀ := by
    unfold scheduleLinear
    have hnonneg : 0 ≤ (2 : ℝ) ^ c * (((2 ^ scheduleB c C₀ : ℕ) : ℝ) ^ 2 *
        logFactor a (scheduleD0 c a C₀) + (scheduleD0 c a C₀ : ℝ) /
          ((2 ^ scheduleB c C₀ : ℕ) : ℝ) + 2 + 4 / ((2 ^ scheduleB c C₀ : ℕ) : ℝ)) := by
      positivity
    linarith
  by_cases hN : 0 ≤ N
  · rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      have hF1 : F 1 = 0 := hterminal 1 (Nat.zero_le 1)
      have hG0 : G ≤ 0 := by
        simp only [Nat.cast_zero, hF1, add_zero] at hG
        exact hG
      have hC₀nn : (0 : ℝ) ≤ (C₀ : ℝ) := Nat.cast_nonneg C₀
      have hN0 : N ≤ 0 := hcount.trans (by
        simp only [Nat.cast_zero, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hC₀nn hG0)
      simpa only [Nat.cast_zero, mul_zero] using hN0
    · have hF1 : F 1 = 0 := hterminal 1 le_rfl
      have hG1 : G ≤ 1 := by
        simp only [Nat.cast_one, hF1, add_zero] at hG
        exact hG
      have hC₀nn : (0 : ℝ) ≤ (C₀ : ℝ) := Nat.cast_nonneg C₀
      have hN2 : N ≤ 2 * (C₀ : ℝ) := hcount.trans (by
        simp only [Nat.cast_one]
        nlinarith only [hG1, hC₀nn])
      simp only [Nat.cast_one, mul_one]
      nlinarith only [hN2, hlin1, hC₀nn]
    · by_cases hmD₀ : m ≤ scheduleD0 c a C₀
      · exact exists_linear_constant_medium_m c a C₀ hC₀pos m N G F
          hN hcount hG hterminal hgrid hm2 hmD₀
      · exact exists_linear_constant_large_m c a C₀ hC₀pos m N G F
          hN hcount hG hterminal hgrid (lt_of_not_ge hmD₀)
  · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hC₀nn : (0 : ℝ) ≤ (C₀ : ℝ) := Nat.cast_nonneg C₀
    have hA : 0 ≤ 4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3 := by nlinarith only [hlin1, hC₀nn]
    exact (le_of_not_ge hN).trans (mul_nonneg hA hm)

end Cslib.DataStructure.SplayTree.Geometry.Multiscale
