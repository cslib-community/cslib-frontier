/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Foundations.Geometry.DiagonalRate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate

/-! # The diagonal rate of points in a ball

The normalization of the mean width: a unit segment, in any dimension, has mean width `1`, so the
patch formula gives a two-point set the length of the segment between its points. The
hypotheses `Cslib.DiagonalRate.Axioms` hold together: the zero function on the finite sets of a
one-point space satisfies them, since an isometric copy of a convex set in a point is a point,
whose mean width is `0`.
-/

public section

namespace CslibFrontierTests.DiagonalRate

open Cslib.DiagonalRate ProbabilityTheory MeasureTheory Real Finset
open scoped RealInnerProductSpace

-- A unit segment has mean width `1`: `√(2π) 𝔼 max(0, ⟨u, G⟩) = √(2π) φ(0) = 1`.
example {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) : meanWidth {0, u} = 1 := by
  have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun x => ⟪u, x⟫) =
      gaussianReal 0 1 := by
    rw [stdGaussian_map_inner]
    congr
    ext
    simp [hu]
  rw [meanWidth, dite_eq_left (insert_nonempty _ _)]
  simp only [sup'_insert (H := singleton_nonempty u), sup'_singleton, inner_zero_left]
  rw [← integral_map (f := fun y => max 0 y) (by fun_prop) (by fun_prop), hlaw]
  have h := integral_max_sub_gaussianReal 0
  simp only [sub_zero, zero_mul, gaussianPDFReal_def] at h
  simp only [max_comm (0 : ℝ), h, NNReal.coe_one, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero]
  exact mul_inv_cancel₀ (sqrt_pos.2 (by positivity)).ne'

-- The hypotheses hold together: the zero function on a one-point space.
example : Axioms (X := Unit) fun _ => 0 where
  mono _ _ _ _ := le_rfl
  submod _ _ _ := by simp
  patch k C _ e he V hV hVC := by
    obtain ⟨v, hv⟩ := hV
    have hV1 : V = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => dist_eq_zero.1 <| by
      rw [← he w (hVC hw) v (hVC hv), Subsingleton.elim (e w) (e v), dist_self]⟩
    subst hV1
    rw [meanWidth, dite_eq_left (singleton_nonempty v)]
    simp only [sup'_singleton]
    have h0 : ∫ x, ⟪v, x⟫ ∂stdGaussian _ = 0 := by
      simpa using integral_strongDual_stdGaussian (innerSL ℝ v)
    rw [h0, mul_zero]

end CslibFrontierTests.DiagonalRate
