/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MetricReplacement
public import CslibFrontier.Foundations.Combinatorics.Expander.Loops
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Squared-distance comparisons for spectral expanders and superposed graphs

A spectral gap bounds the squared-distance Poincaré constant of any finite-dimensional
Euclidean target. Superposing graphs preserves the comparison for either constituent,
up to the ratio of degrees, as used in [OpenAI2026HamiltonianPermanent, Section 6].
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.RotationMap

variable {V D E : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

private theorem spectralGap_mul_pair_real_le (G : RotationMap V D) (f : V → ℝ) :
    (1 - G.spectralExpansion) * (𝔼 i, 𝔼 j, (f i - f j) ^ 2) ≤
      𝔼 p : V × D, (f p.1 - f (G.neighbor p.1 p.2)) ^ 2 := by
  let g (i : V) := f i - 𝔼 j, f j
  have mean : 𝔼 i, g i = 0 := by simp [g, expect_sub_distrib]
  have sub (i j : V) : f i - f j = g i - g j := by simp [g]
  simp_rw [sub]
  have pair : (𝔼 i, 𝔼 j, (g i - g j) ^ 2) = 2 * (𝔼 i, g i ^ 2) := by
    simp only [sub_sq', expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
      ← mul_expect, mean, mul_zero, sub_zero]
    ring
  have edges : (𝔼 p : V × D, (g p.1 - g (G.neighbor p.1 p.2)) ^ 2) =
      2 * ((𝔼 i, g i ^ 2) - 𝔼 i, g i * G.walk g i) := by
    rw [Fintype.expect_prod_type]
    have expand (x y : ℝ) : (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y) := by ring
    simp only [expand, expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
      ← mul_expect, G.expect_expect_neighbor (fun i => g i ^ 2), walk_apply]
    ring
  rw [pair, edges]
  have bound := (le_abs_self _).trans (G.abs_expect_mul_walk_le mean)
  linarith

/-- A spectral gap gives the same squared-distance Poincaré bound in all finite-dimensional
Euclidean spaces, by summing the scalar comparison over orthonormal coordinates. -/
theorem hasPoincareBound_euclidean (G : RotationMap V D) {γ : ℝ} (hγ : 0 < γ)
    (hG : G.spectralExpansion ≤ 1 - γ) (I : Type*) [Fintype I] :
    G.HasPoincareBound (EuclideanSpace ℝ I) γ⁻¹ := by
  intro f
  have bound (k : I) := G.spectralGap_mul_pair_real_le (fun i => f i k)
  have coord (k : I) : γ * (𝔼 i, 𝔼 j, (f i k - f j k) ^ 2) ≤
      𝔼 p : V × D, (f p.1 k - f (G.neighbor p.1 p.2) k) ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _)).trans (bound k)
  rw [← div_eq_inv_mul, le_div_iff₀ hγ, mul_comm]
  simp only [dist_eq_norm, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs, expect_sum_comm, mul_sum]
  exact sum_le_sum fun k _ => coord k

private noncomputable def arcMean {I : Type*} [Fintype I] (T : RotationMap V I) (F : V → V → ℝ) :=
  𝔼 i, 𝔼 k, F i (T.neighbor i k)

omit [Nonempty V] [Nonempty D] in
private theorem arcMean_union [Fintype E] (G : RotationMap V D) (H : RotationMap V E)
    (F : V → V → ℝ) :
    (Fintype.card D + Fintype.card E : ℝ) * arcMean (G.union H) F =
      Fintype.card D * arcMean G F + Fintype.card E * arcMean H F := by
  have splitAt (i : V) :
      (Fintype.card D + Fintype.card E : ℝ) * (𝔼 k, F i ((G.union H).neighbor i k)) =
        Fintype.card D * (𝔼 k, F i (G.neighbor i k)) +
          Fintype.card E * (𝔼 k, F i (H.neighbor i k)) := by
    rw [← Nat.cast_add, ← Fintype.card_sum, Fintype.card_mul_expect, Fintype.sum_sum_type,
      Fintype.card_mul_expect, Fintype.card_mul_expect]
    rfl
  simp only [arcMean, mul_expect, splitAt, expect_add_distrib]

omit [Nonempty V] [Nonempty D] in
private theorem hasPoincareBound_of_weightedArcMean_le [Fintype E]
    (G : RotationMap V D) (U : RotationMap V E) {X : Type*} [PseudoMetricSpace X]
    {b d total : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hG : G.HasPoincareBound X b)
    (hweighted : ∀ f : V → X,
      d * arcMean G (fun i j => dist (f i) (f j) ^ 2) ≤
        total * arcMean U (fun i j => dist (f i) (f j) ^ 2)) :
    U.HasPoincareBound X (b * (total / d)) := by
  intro f
  let F (i j : V) := dist (f i) (f j) ^ 2
  have h := hG f
  rw [Fintype.expect_prod_type] at h
  rw [Fintype.expect_prod_type, mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hb)
  change arcMean G F ≤ total / d * arcMean U F
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm (arcMean G F)]
  exact hweighted f

omit [Nonempty V] in
/-- A squared-distance comparison on either constituent gives a comparison on the union.
The factor is the combined degree divided by that constituent's degree. -/
theorem hasPoincareBound_union [Fintype E] [Nonempty E] (G : RotationMap V D)
    (H : RotationMap V E) {X : Type*} [PseudoMetricSpace X] {b : ℝ} (hb : 0 ≤ b) :
    (G.HasPoincareBound X b →
      (G.union H).HasPoincareBound X
        (b * ((Fintype.card D + Fintype.card E) / Fintype.card D))) ∧
    (H.HasPoincareBound X b →
      (G.union H).HasPoincareBound X
        (b * ((Fintype.card D + Fintype.card E) / Fintype.card E))) := by
  have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hG
    refine hasPoincareBound_of_weightedArcMean_le G (G.union H) hb hd hG fun f => ?_
    rw [arcMean_union]
    exact le_add_of_nonneg_right (mul_nonneg he.le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  · intro hH
    refine hasPoincareBound_of_weightedArcMean_le H (G.union H) hb he hH fun f => ?_
    rw [arcMean_union]
    exact le_add_of_nonneg_left (mul_nonneg hd.le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))

end Cslib.RotationMap
