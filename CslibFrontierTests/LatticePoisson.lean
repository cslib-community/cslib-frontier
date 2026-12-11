/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Analysis.Lattice.Fourier
import CslibFrontier.Foundations.Probability.Gaussian.Poisson

/-!
# Lattice Fourier, periodization, and Poisson summation: boundary regressions

Checks a nonorthogonal sheared lattice of covolume `2` (including a non-dual coordinate frequency
counterexample and opposite phase signs `±i`), a rank-zero lattice `⊥`, and zero-dimensional
(`Fin 0`) Poisson summation.
-/

open MeasureTheory Module ProbabilityTheory
open scoped FourierTransform RealInnerProductSpace

noncomputable section

namespace CslibFrontierTests.LatticePoisson

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def shear : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![2 * x 0 + x 1 / 2, x 1]
  invFun x := ![(x 0 - x 1 / 2) / 2, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> dsimp; ring
  map_add' x y := by ext i; fin_cases i <;> dsimp; ring
  map_smul' c x := by ext i; fin_cases i <;> dsimp; ring

private def skewBasis : Basis (Fin 2) ℝ Plane :=
  ((Pi.basisFun ℝ (Fin 2)).map shear).map
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv

private abbrev skewLattice : Submodule ℤ Plane := Submodule.span ℤ (Set.range skewBasis)
private def skewBasisInt : Basis (Fin 2) ℤ skewLattice := skewBasis.restrictScalars ℤ

private theorem covolume_skew : ZLattice.covolume skewLattice = 2 := by
  rw [ZLattice.covolume_eq_det_mul_measureReal skewLattice volume skewBasisInt
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
  have hv : volume.real (parallelepiped ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) = 1 := by
    rw [measureReal_def, OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
  change |_| * volume.real (parallelepiped ℝ (EuclideanSpace.basisFun (Fin 2) ℝ)) = 2
  rw [hv]
  norm_num [skewBasisInt, skewBasis, shear, Basis.det_apply, Matrix.det_fin_two,
    Function.comp_def, Basis.toMatrix_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis_repr]

private def frequency : Plane := WithLp.toLp 2 ![1 / 2, -1 / 4]
private def center : Plane := WithLp.toLp 2 ![1 / 2, 0]

private theorem pairing : ⟪center, frequency⟫ = (1 / 4 : ℝ) := by
  norm_num [center, frequency, PiLp.inner_apply, Fin.sum_univ_two]

-- The standard coordinate vector `(1, 0)` is NOT dual to the sheared lattice (`⟨b₁, e₁⟩ = 1/2`).
example : WithLp.toLp 2 ![1, 0] ∉
    LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice := by
  intro hw
  have h := ZLattice.fourierChar_inner_eq_one hw
    (⟨skewBasis 1, Submodule.subset_span ⟨1, rfl⟩⟩ : skewLattice)
  have hi : ⟪skewBasis 1, WithLp.toLp 2 ![1, 0]⟫ = (1 / 2 : ℝ) := by
    norm_num [skewBasis, shear, PiLp.inner_apply, Fin.sum_univ_two]
  change Real.fourierChar ⟪skewBasis 1, WithLp.toLp 2 ![1, 0]⟫ = 1 at h
  rw [hi, Real.fourierChar_apply', show 2 * Real.pi * (1 / 2) = Real.pi by ring] at h
  exact Circle.exp_pi_ne_one h

-- Phase signs distinguish `+⟪c, w⟫` (`i`) from `-⟪c, w⟫` (`-i`).
example :
    (Real.fourierChar ⟪center, frequency⟫ : ℂ) = Complex.I ∧
    (Real.fourierChar (-⟪center, frequency⟫) : ℂ) = -Complex.I := by
  refine ⟨?_, ?_⟩
  · rw [pairing, Real.fourierChar_apply]
    convert Complex.exp_pi_div_two_mul_I using 1; congr 1; push_cast; ring
  · rw [pairing, Real.fourierChar_apply]
    convert Complex.exp_neg_pi_div_two_mul_I using 1; congr 1; push_cast; ring

-- Nonunit covolume prefactor `2 ^ 2 / 2 = 2` for width 2 on the sheared lattice.
example : (ZLattice.gaussianMass skewLattice 2 center : ℂ) = 2 *
    ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ Plane) skewLattice,
      (gaussianWeight (1 / 2) (w : Plane) : ℂ) *
        (Real.fourierChar (-⟪center, (w : Plane)⟫) : ℂ) := by
  have h := ZLattice.gaussianMass_eq_tsum_dual skewLattice 2 (by norm_num) center
  norm_num [covolume_skew] at h
  exact h

-- Rank-zero lattice `⊥` requires no full-rank hypothesis.
example :
    Continuous (ZLattice.gaussianMass (⊥ : Submodule ℤ ℝ) 2) ∧
    Summable (fun w : (⊥ : Submodule ℤ ℝ) =>
      𝓕 (fun x : ℝ => (gaussianWeight 2 x : ℂ)) (w : ℝ)) :=
  ⟨ZLattice.continuous_gaussianMass _ _ (by norm_num),
   ZLattice.summable_fourier_gaussianWeight ⊥ 2 (by norm_num)⟩

-- Zero-dimensional (`Fin 0`) Poisson summation and Gaussian mass `= 1`.
private abbrev Point := EuclideanSpace ℝ (Fin 0)
private def pointBasis : Basis (Fin 0) ℝ Point := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
private abbrev pointLattice : Submodule ℤ Point := Submodule.span ℤ (Set.range pointBasis)

private theorem covolume_point : ZLattice.covolume pointLattice = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain pointLattice volume
    (ZSpan.isAddFundamentalDomain pointBasis volume)]
  have hf : ZSpan.fundamentalDomain pointBasis = Set.univ := by
    ext x; simp [ZSpan.fundamentalDomain]
  rw [hf, measureReal_def, volume_euclideanSpace_eq_dirac]; simp

example (f : SchwartzMap Point ℂ) (s : ℝ) (hs : 0 < s) :
    (∑' z : pointLattice, f z) =
      (∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ Point) pointLattice,
        𝓕 (f : Point → ℂ) w) ∧
    (ZLattice.gaussianMass pointLattice s 0 : ℂ) = 1 := by
  refine ⟨by simpa [covolume_point] using f.tsum_eq_tsum_fourier_lattice pointLattice 0, ?_⟩
  have h := ZLattice.gaussianMass_eq_tsum_dual pointLattice s hs 0
  have ht : (∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ Point) pointLattice,
      (gaussianWeight (1 / s) (w : Point) : ℂ) *
        (Real.fourierChar (-⟪(0 : Point), (w : Point)⟫) : ℂ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [gaussianWeight]
    · intro w hw; exact False.elim (hw (Subsingleton.elim _ _))
  rw [ht] at h
  simpa [covolume_point] using h

end CslibFrontierTests.LatticePoisson
