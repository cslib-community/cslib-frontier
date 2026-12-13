/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Cone
public import CslibFrontier.Foundations.Geometry.CAT0.ProdLp
public import CslibFrontier.Foundations.Geometry.CAT0.Geodesic
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue

/-!
# A Euclidean cone as a cone of supplier sites

The cone distance law determines the distance between any two points on a ray.
It gives continuous multiplicative dilations, and inside the unit interval those
dilations are exactly the CAT(0) geodesic from the tip. The supplier interface
takes real scalars, so its dilation at a negative argument uses the absolute value.
-/

public section

namespace Cslib.CAT0.EuclideanCone

section

variable {Y : Type*} [PseudoMetricSpace Y] (C : EuclideanCone Y)

/-- Two points of a dilation ray are separated by the difference of scales times its radius. -/
theorem dist_dilate_ray {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Y) :
    dist (C.dilate s y) (C.dilate t y) = |s - t| * dist C.tip y := by
  apply (pow_left_inj₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg) two_ne_zero).mp
  rw [C.dist_dilate_sq t ht, C.dist_tip_dilate hs, C.pairing_dilate_left hs,
    pairing_self]
  simp only [mul_pow, sq_abs]
  ring

/-- Adjoining real Hilbert coordinates preserves the Euclidean cone distance law. -/
@[expose] noncomputable def withHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    EuclideanCone (WithLp 2 (Y × H)) where
  tip := WithLp.toLp 2 (C.tip, 0)
  dilate t x := WithLp.toLp 2 (C.dilate t x.fst, t • x.snd)
  dist_dilate_sq t ht x y := by
    simp only [pairing, WithLp.prod_dist_sq_eq_add, WithLp.toLp_fst, WithLp.toLp_snd,
      C.dist_dilate_sq t ht, dist_zero_left]
    rw [dist_eq_norm x.snd, dist_eq_norm x.snd, norm_sub_sq_real, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    ring

end

variable {Y : Type*} [MetricSpace Y] (C : EuclideanCone Y)

private theorem dilate_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Y) :
    C.dilate s (C.dilate t y) = C.dilate (s * t) y := by
  apply dist_eq_zero.mp
  have h := C.dist_dilate_sq (s * t) (mul_nonneg hs ht) (C.dilate s (C.dilate t y)) y
  rw [C.dist_tip_dilate hs, C.dist_tip_dilate ht, C.pairing_dilate_left hs,
    C.pairing_dilate_left ht, pairing_self] at h
  nlinarith only [h, dist_nonneg (x := C.dilate s (C.dilate t y)) (y := C.dilate (s * t) y)]

private theorem dilate_one (y : Y) : C.dilate 1 y = y := by
  have h := C.dist_dilate_sq 1 zero_le_one y y
  rw [pairing_self] at h
  exact (dist_eq_zero.mp (by nlinarith only [h, dist_nonneg (x := y) (y := C.dilate 1 y)])).symm

variable [CompleteCAT0Space Y]

/-- A supplier site cone with the given Euclidean tip and radial dilations. -/
@[expose] noncomputable def toSiteCone : SubspaceExpr.SiteCone Y where
  tip := C.tip
  dil t y := C.dilate |t| y
  dil_one y := by rw [abs_one, C.dilate_one]
  dil_zero y := by
    apply (dist_eq_zero.mp _).symm
    rw [abs_zero, C.dist_tip_dilate le_rfl, zero_mul]
  dil_mul s t y := by rw [abs_mul, C.dilate_mul (abs_nonneg _) (abs_nonneg _)]
  continuous_dil y := by
    apply Metric.continuous_iff.mpr
    intro t ε hε
    refine ⟨ε / (dist C.tip y + 1), by positivity, fun t' ht' => ?_⟩
    rw [C.dist_dilate_ray (abs_nonneg _) (abs_nonneg _)]
    have h := abs_abs_sub_abs_le_abs_sub t' t
    rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at ht'
    nlinarith [mul_le_mul_of_nonneg_right h (dist_nonneg (x := C.tip) (y := y)),
      abs_nonneg (t' - t)]
  geo x y t := open Classical in
    if x = C.tip then C.dilate |t| y else geod x y t
  geo_self x t := by
    split_ifs with hx
    · subst x
      apply (dist_eq_zero.mp _).symm
      rw [C.dist_tip_dilate (abs_nonneg _), dist_self, mul_zero]
    · exact geod_self x t
  geo_tip y t := by simp

/-- Throughout the interpolation interval the supplier operation is the metric geodesic. -/
theorem toSiteCone_geo {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x y : Y) :
    C.toSiteCone.geo x y t = geod x y t := by
  classical
  change (if x = C.tip then _ else _) = _
  split_ifs with hx
  · subst x
    rw [abs_of_nonneg h0]
    apply eq_geod_of_dist h0 h1 (C.dist_tip_dilate h0 _)
    conv_lhs => rhs; rw [← C.dilate_one y]
    rw [C.dist_dilate_ray h0 zero_le_one, abs_of_nonpos (sub_nonpos.mpr h1)]
    ring
  · rfl

end Cslib.CAT0.EuclideanCone
