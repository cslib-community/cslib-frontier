/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.QualityAndPeikert
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers
import CslibFrontier.Foundations.Probability.Gaussian.PeikertSample
import CslibFrontier.Foundations.Probability.Gaussian.Periodization
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds

/-!
# Ellipsoidal Gaussian Riemann-Sum Bound (Internal)

Riemann-sum upper bound for ellipsoidal Gaussians along unimodular slices, used in the uniform
`extLWE` reduction (`UnifReduction.lean`).
-/

open scoped Matrix BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.ProbabilityTheory

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
/-! ## Ellipsoidal Riemann-Sum Bound -/

/-- Subspace Riemann-sum domination for shifted `q⁻¹ ℤ^{m - 1}` points. -/
private lemma ellipsoid_sub_riemann_sum_le {m q : ℕ} [NeZero q]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (c' : Fin (m - 1) → ℝ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    ∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
        ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w')))
          ∂volume := by
  intro t U'
  have _ : IsZLattice ℝ (gridLattice (m - 1) q) := isZLattice_gridLattice (NeZero.pos q)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_gt : ξ * α < t := Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hs_p])
  have hpos := gaussianWeight_mulVec_eigenvalues_pos U' (dropFirstCol_mulVec_inj hU.left)
  let I₀ : ℝ := ∏ k : Fin (m - 1),
    t / √((Matrix.isHermitian_conjTranspose_mul_self U').eigenvalues k)
  have hI0_pos : 0 < I₀ := Finset.prod_pos fun k _ => div_pos ht (Real.sqrt_pos.mpr (hpos k))
  obtain ⟨μ_Q, hμ_Q, hconv⟩ := gaussianWeight_mulVec_conv U' hpos hξ hα ht_gt hU.right.right
  rw [gaussianWeight_mulVec_integral U' hpos ht]
  have hmeas (y' : Fin (m - 1) → ℤ) : Measurable fun δ : Fin (m - 1) → ℝ => ENNReal.ofReal
      (gaussianWeight α (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) / α ^ (m - 1)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_gaussianWeight α).measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_const.sub measurable_id))).div_const _)
  refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hI0_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp ?_
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    tsum_congr fun y' => by rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hI0_pos, hconv],
    ← lintegral_tsum fun y' => (hmeas y').aemeasurable]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)))
    fun δ => ?_).trans_eq (by simp [hμ_Q.measure_univ])
  let eL : (Fin (m - 1) → ℤ) ≃ ↥(gridLattice (m - 1) q) :=
    { toFun := fun y' => ⟨fracVecLin q y', (ModulusSwitch.mem_gridLattice_iff _).mpr ⟨y', rfl⟩⟩
      invFun := fun v => gridCoord q v.val
      left_inv := gridCoord_fracVecLin q
      right_inv := fun v => Subtype.ext (fracVecLin_gridCoord_of_mem q v.property) }
  have hterm (y' : Fin (m - 1) → ℤ) :
      gaussianWeight α (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) =
        gaussianWeight α ((eL y').val - WithLp.toLp 2 (δ - c')) := by
    congr 1
    ext j
    simp [eL, fracVecLin]
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y' =>
        div_nonneg (gaussianWeight_pos _ _).le (pow_nonneg hα.le _))
      ((eL.summable_iff.mpr
        (ZLattice.summable_gaussianWeight (gridLattice (m - 1) q) α hα _)).div_const _),
    tsum_div_const, eL.tsum_eq (f := fun y : ↥(gridLattice (m - 1) q) =>
      gaussianWeight α (y.val - WithLp.toLp 2 (δ - c'))), ← ZLattice.gaussianMass]
  have hbd := (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le (gridLattice (m - 1) q)
    α hα ε hε hη_α (WithLp.toLp 2 (δ - c'))).2
  rw [covolume_gridLattice_eq (m - 1) q, finrank_euclideanSpace_fin] at hbd
  refine ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right hbd (pow_nonneg hα.le _)).trans_eq ?_)
  rw [inv_pow, div_inv_eq_mul]
  field_simp [hα.ne']

-- game-spelling: exempt[ennreal-in-signature] (internal Gaussian lintegral bound for UnifReduction)
/-- Ellipsoidal Riemann-sum upper bound for `gaussianWeight t` along a unimodular slice `m_0`
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.7 proof, pp. 15-16). -/
lemma ellipsoid_riemann_sum_le {m q : ℕ} [NeZero m] [NeZero q]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (m_0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    ∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
        ∫⁻ w' : Fin (m - 1) → ℝ,
          ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
  intro t col0 U'
  let T : EuclideanSpace ℝ (Fin (m - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ U'.mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (m - 1) → ℝ)).toLinearMap
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range T
  let v0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0)
  obtain ⟨c_euc, hc_eq⟩ := (K.orthogonalProjectionOnto v0).property
  let c' : Fin (m - 1) → ℝ := c_euc.ofLp
  let v_perp : EuclideanSpace ℝ (Fin m) := v0 - (K.orthogonalProjectionOnto v0).val
  have hsplit (w' : Fin (m - 1) → ℝ) :
      gaussianWeight t (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w')) =
        gaussianWeight t v_perp * gaussianWeight t (WithLp.toLp 2 (U' *ᵥ (w' + c'))) := by
    have hvec : WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w') =
        v_perp + T (WithLp.toLp 2 (w' + c')) := by
      ext i
      dsimp only [v_perp]
      rw [← hc_eq]
      simp [v0, T, c', Matrix.mulVec_add]
    have horth : inner ℝ v_perp (T (WithLp.toLp 2 (w' + c'))) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal v0) _
        (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    rw [hvec, gaussianWeight, gaussianWeight, gaussianWeight, norm_add_sq_real, horth, mul_zero,
      add_zero, show ‖T (WithLp.toLp 2 (w' + c'))‖ = ‖WithLp.toLp 2 (U' *ᵥ (w' + c'))‖ from rfl,
      mul_add, add_div, Real.exp_add]
  have hpt (y' : Fin (m - 1) → ℤ) :
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')))) =
        ENNReal.ofReal (gaussianWeight t v_perp) * ENNReal.ofReal
          (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) := by
    rw [show fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')) =
        WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ fun j => (y' j : ℝ) / q) from by
      ext i
      change (q : ℝ)⁻¹ * ((∑ j : Fin m, U i j * finProdTailSplit m (m_0, y') j : ℤ) : ℝ) = _
      rw [sum_mul_finProdTailSplit m (fun j => U i j) m_0 y']
      push_cast
      simp [col0, U', Matrix.mulVec, dotProduct, dropFirstCol, ← div_eq_inv_mul, add_div,
        Finset.sum_div, mul_div_assoc]
      ring, hsplit, ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]
    rfl
  have hm_f : Measurable fun w' : Fin (m - 1) → ℝ =>
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w'))) :=
    ENNReal.measurable_ofReal.comp ((continuous_gaussianWeight t).measurable.comp
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (LinearMap.continuous_on_pi U'.mulVecLin).measurable))
  simp_rw [hpt, ENNReal.tsum_mul_left, hsplit, ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]
  rw [lintegral_const_mul _ (show Measurable fun w' : Fin (m - 1) → ℝ =>
        ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ (w' + c')))) from
        hm_f.comp (measurable_add_const c')),
    (measurePreserving_add_right (volume : Measure (Fin (m - 1) → ℝ)) c').lintegral_comp hm_f,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (ellipsoid_sub_riemann_sum_le hξ hα hs_p hε hη_α hU c') zero_le

end

end Cslib.Crypto.LWE.ExtendedLWE
