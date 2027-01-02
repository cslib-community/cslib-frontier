/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurPosDef
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted-`L^p` Upper Bound for Rotated Symmetric Positive Definite Gaussian Atoms

Extends the one-dimensional singular weighted-`L^p` Gaussian bound to arbitrary non-diagonal
symmetric positive definite (SPD) covariance matrices `Y ≻ 0` in dimension `D` and arbitrary
frequency shift `ξ ∈ ℝ^D`. Using the 1D bathtub rearrangement inequality from `Basic.lean`
together with Schur-complement elimination (`A / A₀₀`) on the first coordinate, we prove by
induction on `D` that for all `0 < p < 1`:
`∫ θ : Fin D → ℝ, ((√ det Y)⁻¹ * exp (-π * ⟨θ - ξ, Y⁻¹ (θ - ξ)⟩)) ^ p * ∏ r, |θ r| ^ (p - 1) ≤
  (lpGaussianConst p) ^ D`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.spd_gaussian_weighted_lp_le`: weighted-`L^p` upper
  bound parameterized by covariance matrix `Y ≻ 0`.

## References

Original Schur-complement induction and layer-cake rearrangement proof over Mathlib's
`Matrix.PosDef`, `MeasureTheory.lintegral_eq_lintegral_meas_le`, and Gamma-integral libraries.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter BigOperators
open scoped Real Nat Topology

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

/-! ### One-dimensional shifted Gaussian moment and bathtub bound -/

private lemma lintegral_exp_neg_mul_sq_abs_rpow_eq {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) =
      ENNReal.ofReal (α ^ (-(p / 2)) * Real.Gamma (p / 2)) := by
  let g : ℝ → ENNReal := fun t => ENNReal.ofReal (Real.exp (-α * t ^ 2) * |t| ^ (p - 1))
  have hIoi : ∫⁻ t in Ioi (0 : ℝ), g t =
      ENNReal.ofReal (α ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2)) := by
    rw [← lintegral_exp_neg_mul_sq_rpow_Ioi hα hp0]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by simp [g, abs_of_pos ht]
  have hIic : ∫⁻ t in Iic (0 : ℝ), g t = ∫⁻ t in Ioi (0 : ℝ), g t := by
    rw [← setLIntegral_congr MeasureTheory.Iio_ae_eq_Iic]
    have hcomp := (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      measurableEmbedding_neg g (Ioi (0 : ℝ))
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext t; simp] at hcomp
    exact (setLIntegral_congr_fun measurableSet_Iio fun t _ => by simp [g]).trans hcomp
  rw [← setLIntegral_univ, ← Set.Iic_union_Ioi,
    lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), hIic, hIoi, ← two_mul,
    show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

private lemma set_exp_ge_eq_Icc {α u μ : ℝ} (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    {t : ℝ | u ≤ Real.exp (-α * (t - μ) ^ 2)} =
      Icc (μ - Real.sqrt (-Real.log u / α)) (μ + Real.sqrt (-Real.log u / α)) := by
  have hsqR : 0 ≤ -Real.log u / α :=
    div_nonneg (by linarith [Real.log_nonpos hu0.le hu1]) hα.le
  ext t
  have hmem : u ≤ Real.exp (-α * (t - μ) ^ 2) ↔
      |t - μ| ≤ Real.sqrt (-Real.log u / α) := by
    rw [← Real.log_le_iff_le_exp hu0,
      show Real.log u ≤ -α * (t - μ) ^ 2 ↔ (t - μ) ^ 2 * α ≤ -Real.log u by
        constructor <;> intro h <;> linarith,
      ← le_div_iff₀ hα]
    exact ⟨Real.abs_le_sqrt, fun h => by
      simpa [sq_abs] using (Real.le_sqrt (abs_nonneg (t - μ)) hsqR).mp h⟩
  change (u ≤ Real.exp (-α * (t - μ) ^ 2)) ↔
    μ - Real.sqrt (-Real.log u / α) ≤ t ∧ t ≤ μ + Real.sqrt (-Real.log u / α)
  rw [hmem, abs_le]
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

private lemma lintegral_exp_neg_mul_sq_abs_rpow_shift_le {α p : ℝ} (hα : 0 < α)
    (hp1 : p < 1) (μ : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * (t - μ) ^ 2) * |t| ^ (p - 1)) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-α * t ^ 2) * |t| ^ (p - 1)) := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  rw [lintegral_mul_abs_rpow_eq_layercake (by measurability) (fun _ => (Real.exp_pos _).le),
    lintegral_mul_abs_rpow_eq_layercake (by measurability) (fun _ => (Real.exp_pos _).le)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu_pos
  by_cases hu1 : u ≤ 1
  · rw [withDensity_apply w (measurableSet_le measurable_const (by measurability)),
      withDensity_apply w (measurableSet_le measurable_const (by measurability)),
      set_exp_ge_eq_Icc hα hu_pos hu1]
    have hset0 := set_exp_ge_eq_Icc (μ := 0) hα hu_pos hu1
    simp only [sub_zero, zero_sub, zero_add] at hset0
    rw [hset0]
    refine setLIntegral_rpow_abs_le_of_volume_le hp1 (Real.sqrt_nonneg _) measurableSet_Icc ?_
    rw [Real.volume_Icc, Real.volume_Icc]
    exact le_of_eq (by congr 1; ring)
  · have hempty : ∀ s : ℝ, {t : ℝ | u ≤ Real.exp (-α * (t - s) ^ 2)} = ∅ := fun s =>
      Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
        not_le_of_gt (lt_of_not_ge hu1)
          (ht.trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - s)])))
    rw [hempty μ, show {t : ℝ | u ≤ Real.exp (-α * t ^ 2)} = ∅ by simpa using hempty 0]

private lemma lintegral_one_dim_factor_le {a p : ℝ} (ha : 0 < a)
    (hp0 : 0 < p) (hp1 : p < 1) (μ : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal
        ((Real.sqrt a * Real.exp (-Real.pi * a * (t - μ) ^ 2)) ^ p * |t| ^ (p - 1)) ≤
      ENNReal.ofReal (lpGaussianConst p) := by
  have hα : 0 < p * Real.pi * a := mul_pos (mul_pos hp0 Real.pi_pos) ha
  have hfac : ∀ t : ℝ,
      ENNReal.ofReal ((Real.sqrt a * Real.exp (-Real.pi * a * (t - μ) ^ 2)) ^ p *
          |t| ^ (p - 1)) =
        ENNReal.ofReal (a ^ (p / 2)) *
          ENNReal.ofReal (Real.exp (-(p * Real.pi * a) * (t - μ) ^ 2) * |t| ^ (p - 1)) := by
    intro t
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
    congr 1
    rw [Real.mul_rpow (Real.sqrt_nonneg a) (Real.exp_pos _).le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ha.le, ← Real.exp_mul, show 1 / 2 * p = p / 2 by ring,
      show -Real.pi * a * (t - μ) ^ 2 * p = -(p * Real.pi * a) * (t - μ) ^ 2 by ring]
    ring
  rw [lintegral_congr hfac, lintegral_const_mul _ (by measurability)]
  have hbound := (lintegral_exp_neg_mul_sq_abs_rpow_shift_le hα hp1 μ).trans_eq
    (lintegral_exp_neg_mul_sq_abs_rpow_eq hα hp0)
  refine (mul_le_mul_of_nonneg_left hbound zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
  congr 1
  dsimp [lpGaussianConst]
  have hπp : 0 < p * Real.pi := mul_pos hp0 Real.pi_pos
  rw [Real.rpow_neg hα.le, Real.mul_rpow hπp.le ha.le]
  field_simp [(Real.rpow_pos_of_pos ha _).ne', (Real.rpow_pos_of_pos hπp _).ne']

/-! ### Schur-complement block elimination via `SchurPosDef` -/

/-- Index equivalence splitting `Fin (D + 1)` into its leading coordinate `Fin 1` and tail `Fin D`.
-/
private def splitFirst (D : ℕ) : Fin 1 ⊕ Fin D ≃ Fin (D + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    cases x with
    | inl i => fin_cases i; rfl
    | inr j => rfl
  right_inv i := Fin.cases rfl (fun _ => rfl) i

private lemma spd_integrand_cons_factor {D : ℕ} (A : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (hA : A.PosDef) (ξ : Fin (D + 1) → ℝ) {p : ℝ} (t : ℝ) (x' : Fin D → ℝ) :
    let Ω : Matrix (Fin 1 ⊕ Fin D) (Fin 1 ⊕ Fin D) ℝ :=
      A.submatrix (splitFirst D) (splitFirst D)
    let S : Matrix (Fin D) (Fin D) ℝ := Cslib.ForMathlib.Matrix.schurComplement Ω
    let ξ' : Fin D → ℝ := fun j => ξ j.succ
    let μx : ℝ := ξ 0 - ((Cslib.ForMathlib.Matrix.blockRegr Ω).mulVec (x' - ξ')) 0
    ENNReal.ofReal ((Real.sqrt A.det *
        Real.exp (-Real.pi * dotProduct (Fin.cons t x' - ξ)
          (A.mulVec (Fin.cons t x' - ξ)))) ^ p *
        (∏ r : Fin (D + 1), |(Fin.cons t x' : Fin (D + 1) → ℝ) r| ^ (p - 1))) =
      ENNReal.ofReal ((Real.sqrt (A 0 0) *
          Real.exp (-Real.pi * A 0 0 * (t - μx) ^ 2)) ^ p * |t| ^ (p - 1)) *
        ENNReal.ofReal ((Real.sqrt S.det *
          Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
          (∏ j : Fin D, |x' j| ^ (p - 1))) := by
  intro Ω S ξ' μx
  have hΩ : Ω.PosDef := hA.submatrix (splitFirst D).injective
  have h11 : IsUnit Ω.toBlocks₁₁.det := (hΩ.submatrix Sum.inl_injective).det_pos.ne'.isUnit
  let v : Fin (D + 1) → ℝ := Fin.cons t x' - ξ
  have hquad_eq : dotProduct v (A.mulVec v) =
      dotProduct (v ∘ splitFirst D) (Ω.mulVec (v ∘ splitFirst D)) := by
    simp only [dotProduct, Matrix.mulVec, Ω, Matrix.submatrix_apply, Function.comp_apply]
    have hinner : ∀ a, (∑ b, A (splitFirst D a) (splitFirst D b) * v (splitFirst D b)) =
        ∑ j, A (splitFirst D a) j * v j := fun a =>
      Equiv.sum_comp (splitFirst D) fun j => A (splitFirst D a) j * v j
    simp_rw [hinner]
    exact (Equiv.sum_comp (splitFirst D) fun i => v i * ∑ j, A i j * v j).symm
  have hQ : dotProduct v (A.mulVec v) =
      A 0 0 * (t - μx) ^ 2 + dotProduct (x' - ξ') (S.mulVec (x' - ξ')) := by
    rw [hquad_eq, Cslib.ForMathlib.Matrix.quad_eq_add_quad_schurComplement
      hΩ.isHermitian.isSymm h11 (v ∘ splitFirst D)]
    have hvr : (v ∘ splitFirst D) ∘ Sum.inr = x' - ξ' := funext fun j => by
      simp [v, splitFirst, ξ']
    have hvl : ((v ∘ splitFirst D) ∘ Sum.inl +
        (Cslib.ForMathlib.Matrix.blockRegr Ω).mulVec (x' - ξ')) 0 = t - μx := by
      simp [v, splitFirst, μx]
      ring
    rw [hvr]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    rw [hvl]
    have h11_0 : Ω.toBlocks₁₁ 0 0 = A 0 0 := rfl
    rw [h11_0]
    ring
  have hdet : Real.sqrt A.det = Real.sqrt (A 0 0) * Real.sqrt S.det := by
    have hΩdet : Ω.det = A.det := Matrix.det_submatrix_equiv_self (splitFirst D) A
    have h11det : Ω.toBlocks₁₁.det = A 0 0 := by
      rw [Matrix.det_fin_one]
      rfl
    rw [← hΩdet, Cslib.ForMathlib.Matrix.det_eq_mul_det_schurComplement h11, h11det,
      Real.sqrt_mul (hA.diag_pos (i := 0)).le]
  have hprod : (∏ r : Fin (D + 1), |(Fin.cons t x' : Fin (D + 1) → ℝ) r| ^ (p - 1)) =
      |t| ^ (p - 1) * ∏ j : Fin D, |x' j| ^ (p - 1) := by
    rw [Fin.prod_univ_succ]
    simp
  rw [hQ, hdet, hprod,
    show Real.exp (-Real.pi * (A 0 0 * (t - μx) ^ 2 + dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) =
        Real.exp (-Real.pi * A 0 0 * (t - μx) ^ 2) *
          Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ'))) by
      rw [← Real.exp_add]
      congr 1
      ring,
    show Real.sqrt (A 0 0) * Real.sqrt S.det *
        (Real.exp (-Real.pi * A 0 0 * (t - μx) ^ 2) *
          Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) =
        (Real.sqrt (A 0 0) * Real.exp (-Real.pi * A 0 0 * (t - μx) ^ 2)) *
        (Real.sqrt S.det * Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) by ring,
    Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
    show ((Real.sqrt (A 0 0) * Real.exp (-Real.pi * A 0 0 * (t - μx) ^ 2)) ^ p *
        (Real.sqrt S.det * Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p) *
        (|t| ^ (p - 1) * ∏ j : Fin D, |x' j| ^ (p - 1)) =
      ((Real.sqrt (A 0 0) * Real.exp (-Real.pi * A 0 0 * (t - μx) ^ 2)) ^ p * |t| ^ (p - 1)) *
      ((Real.sqrt S.det * Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
        ∏ j : Fin D, |x' j| ^ (p - 1)) by ring,
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) _) (Real.rpow_nonneg (abs_nonneg t) _))]

/-! ### Main Schur-complement weighted-`L^p` induction -/

private lemma spd_inv_gaussian_weighted_lp_lintegral_le (D : ℕ) :
    ∀ (A : Matrix (Fin D) (Fin D) ℝ), A.PosDef → ∀ (ξ : Fin D → ℝ) {p : ℝ},
      0 < p → p < 1 →
      ∫⁻ θ : Fin D → ℝ, ENNReal.ofReal ((Real.sqrt A.det *
        Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
        (∏ r : Fin D, |θ r| ^ (p - 1))) ≤
      ENNReal.ofReal ((lpGaussianConst p) ^ D) := by
  induction D with
  | zero =>
      intro A _ ξ p _ _
      simp [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_empty_univ]
  | succ D ih =>
      intro A hA ξ p hp0 hp1
      let Ω : Matrix (Fin 1 ⊕ Fin D) (Fin 1 ⊕ Fin D) ℝ :=
        A.submatrix (splitFirst D) (splitFirst D)
      let S : Matrix (Fin D) (Fin D) ℝ := Cslib.ForMathlib.Matrix.schurComplement Ω
      let ξ' : Fin D → ℝ := fun j => ξ j.succ
      have ha_pos : 0 < A 0 0 := hA.diag_pos (i := 0)
      have hS : S.PosDef :=
        Cslib.ForMathlib.Matrix.posDef_schurComplement (hA.submatrix (splitFirst D).injective)
      let F : (Fin (D + 1) → ℝ) → ENNReal := fun θ =>
        ENNReal.ofReal ((Real.sqrt A.det *
          Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
          (∏ r : Fin (D + 1), |θ r| ^ (p - 1)))
      let e : (Fin (D + 1) → ℝ) ≃ᵐ ℝ × (Fin D → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0
      have hesym : ∀ q : ℝ × (Fin D → ℝ), e.symm q = Fin.cons q.1 q.2 := fun q =>
        funext fun i => Fin.cases (by simp [e]) (by simp [e]) i
      have hvar : ∫⁻ θ : Fin (D + 1) → ℝ, F θ =
          ∫⁻ x' : Fin D → ℝ, ∫⁻ t : ℝ, F (Fin.cons t x') := by
        rw [MeasureTheory.MeasurePreserving.lintegral_map_equiv F e.symm
            (volume_preserving_piFinSuccAbove (fun _ : Fin (D + 1) => ℝ) 0).symm,
          lintegral_congr (fun q => by rw [hesym q])]
        refine lintegral_prod_symm _ ?_
        rw [show (fun q : ℝ × (Fin D → ℝ) => F (Fin.cons q.1 q.2)) = F ∘ e.symm from
          funext fun q => by rw [Function.comp_apply, hesym q]]
        exact ((by dsimp [F]; measurability : Measurable F).comp e.symm.measurable).aemeasurable
      calc ∫⁻ θ : Fin (D + 1) → ℝ, F θ
          = ∫⁻ x' : Fin D → ℝ,
              (∫⁻ t : ℝ, ENNReal.ofReal ((Real.sqrt (A 0 0) *
                Real.exp (-Real.pi * A 0 0 * (t - (ξ 0 -
                  ((Cslib.ForMathlib.Matrix.blockRegr Ω).mulVec (x' - ξ')) 0)) ^ 2)) ^ p *
                |t| ^ (p - 1))) *
              ENNReal.ofReal ((Real.sqrt S.det *
                Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
                (∏ j : Fin D, |x' j| ^ (p - 1))) := by
            rw [hvar]
            refine lintegral_congr fun x' => ?_
            let μx : ℝ := ξ 0 - ((Cslib.ForMathlib.Matrix.blockRegr Ω).mulVec (x' - ξ')) 0
            rw [lintegral_congr (fun t => spd_integrand_cons_factor A hA ξ t x')]
            exact lintegral_mul_const _
              (show Measurable fun t : ℝ => ENNReal.ofReal ((Real.sqrt (A 0 0) *
                Real.exp (-Real.pi * A 0 0 * (t - μx) ^ 2)) ^ p * |t| ^ (p - 1)) by measurability)
        _ ≤ ∫⁻ x' : Fin D → ℝ, ENNReal.ofReal (lpGaussianConst p) *
              ENNReal.ofReal ((Real.sqrt S.det *
                Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
                (∏ j : Fin D, |x' j| ^ (p - 1))) :=
            lintegral_mono fun x' => mul_le_mul_of_nonneg_right
              (lintegral_one_dim_factor_le ha_pos hp0 hp1 _) zero_le
        _ = ENNReal.ofReal (lpGaussianConst p) *
              ∫⁻ x' : Fin D → ℝ, ENNReal.ofReal ((Real.sqrt S.det *
                Real.exp (-Real.pi * dotProduct (x' - ξ') (S.mulVec (x' - ξ')))) ^ p *
                (∏ j : Fin D, |x' j| ^ (p - 1))) := lintegral_const_mul _ (by measurability)
        _ ≤ ENNReal.ofReal (lpGaussianConst p) * ENNReal.ofReal ((lpGaussianConst p) ^ D) := by
            gcongr
            exact ih S hS ξ' hp0 hp1
        _ = ENNReal.ofReal ((lpGaussianConst p) ^ (D + 1)) := by
            rw [← ENNReal.ofReal_mul (lpGaussianConst_pos hp0).le, pow_succ']

/-- Weighted-`L^p` upper bound for arbitrary SPD precision matrices `A ≻ 0`. -/
private lemma spd_inv_gaussian_weighted_lp_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (hA : A.PosDef)
    (ξ : Fin D → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ θ : Fin D → ℝ,
      (Real.sqrt A.det *
        Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
        (∏ r : Fin D, |θ r| ^ (p - 1)) ≤
      (lpGaussianConst p) ^ D := by
  let f : (Fin D → ℝ) → ℝ := fun θ =>
    (Real.sqrt A.det *
      Real.exp (-Real.pi * dotProduct (θ - ξ) (A.mulVec (θ - ξ)))) ^ p *
      (∏ r : Fin D, |θ r| ^ (p - 1))
  have hf_nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun θ =>
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) _)
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hf_meas : AEStronglyMeasurable f volume :=
    (by dsimp [f]; measurability : Measurable f).aestronglyMeasurable
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas,
    ← ENNReal.toReal_ofReal (pow_nonneg (lpGaussianConst_pos hp0).le D)]
  dsimp only [f]
  have hle := spd_inv_gaussian_weighted_lp_lintegral_le D A hA ξ hp0 hp1
  ennreal_to_real using hle

/-- **Weighted-`L^p` upper bound for arbitrary rotated SPD Gaussian atoms `Y ≻ 0`**: for every `D`,
every symmetric positive definite covariance `Y : Matrix (Fin D) (Fin D) ℝ`, every frequency shift
`ξ : Fin D → ℝ`, and every `0 < p < 1`,
`∫ θ, ((√(det Y))⁻¹ * exp (-π ⟨θ - ξ, Y⁻¹ (θ - ξ)⟩)) ^ p * ∏ r, |θ r| ^ (p - 1) ≤
  (lpGaussianConst p) ^ D`. -/
theorem spd_gaussian_weighted_lp_le {D : ℕ} (Y : Matrix (Fin D) (Fin D) ℝ) (hY : Y.PosDef)
    (ξ : Fin D → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ θ : Fin D → ℝ,
      ((Real.sqrt Y.det)⁻¹ *
        Real.exp (-Real.pi * dotProduct (θ - ξ) (Y⁻¹.mulVec (θ - ξ)))) ^ p *
        (∏ r : Fin D, |θ r| ^ (p - 1)) ≤
      (lpGaussianConst p) ^ D := by
  have hdet : Real.sqrt (Y⁻¹).det = (Real.sqrt Y.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.sqrt_inv]
  rw [← hdet]
  exact spd_inv_gaussian_weighted_lp_le Y⁻¹ hY.inv ξ hp0 hp1

/-! ### Non-vacuity and boundary witnesses -/

section NonVacuity

/-- Non-diagonal rotated 2×2 SPD covariance witness (`Y 0 1 = 1 ≠ 0`, `p = 1 / 2`, `ξ = ![1, -1]`).
-/
private example :
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    Y 0 1 ≠ 0 ∧
      ∫ θ : Fin 2 → ℝ,
        ((Real.sqrt Y.det)⁻¹ *
          Real.exp (-Real.pi * dotProduct (θ - ![1, -1]) (Y⁻¹.mulVec (θ - ![1, -1])))) ^
            (1 / 2 : ℝ) *
          (∏ r : Fin 2, |θ r| ^ ((1 / 2 : ℝ) - 1)) ≤
        (lpGaussianConst (1 / 2)) ^ 2 := by
  dsimp only
  have hHerm : (!![(2 : ℝ), 1; 1, 2]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hY : (!![(2 : ℝ), 1; 1, 2]).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
    have hq : star x ⬝ᵥ (!![(2 : ℝ), 1; 1, 2]).mulVec x =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 ∧ x 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i => by fin_cases i <;> simp [h0.1, h0.2])
  exact ⟨by norm_num, spd_gaussian_weighted_lp_le _ hY ![1, -1] (by norm_num) (by norm_num)⟩

/-- Zero-dimensional boundary witness (`D = 0`, `Y = 1`). -/
private example :
    ∫ θ : Fin 0 → ℝ,
      ((Real.sqrt (1 : Matrix (Fin 0) (Fin 0) ℝ).det)⁻¹ *
        Real.exp (-Real.pi * dotProduct (θ - 0)
          ((1 : Matrix (Fin 0) (Fin 0) ℝ)⁻¹.mulVec (θ - 0)))) ^ (1 / 2 : ℝ) *
        (∏ r : Fin 0, |θ r| ^ ((1 / 2 : ℝ) - 1)) ≤
      (lpGaussianConst (1 / 2)) ^ 0 :=
  spd_gaussian_weighted_lp_le (1 : Matrix (Fin 0) (Fin 0) ℝ) Matrix.PosDef.one 0
    (by norm_num) (by norm_num)

end NonVacuity

end Cslib.Analysis.Fourier.WeightedLpGaussian
