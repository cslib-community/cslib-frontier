/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.Divergence.Mixture

/-!
# Mixing input laws and channels

For a fixed channel the golden formula writes information as a minimum
of affine joint-law divergences without requiring a measurable row divergence.
For a fixed input marginal, joint convexity of divergence
applies to both the joint law and the product of its marginals.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {a b : ℝ≥0∞}

/-- Fixed-input convexity, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 5.3, p. 92. Mixing channels with the same input law mixes their joint
laws with exactly the same weights. -/
theorem measureMutualInfo_smul_add_smul_le (P Q : Measure (X × Y))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P.fst = Q.fst) (hab : a + b = 1) :
    measureMutualInfo (a • P + b • Q) ≤ a * measureMutualInfo P + b * measureMutualInfo Q := by
  have he : (a • P + b • Q).fst = Q.fst := by
    simp only [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable]
    change a • P.fst + b • Q.fst = Q.fst
    rw [h, ← add_smul, hab, one_smul]
  have hs : (a • P + b • Q).snd = a • P.snd + b • Q.snd := by
    simp only [Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable]
  simp only [measureMutualInfo, he, hs, h, Measure.prod_add, Measure.prod_smul_right]
  exact klDiv_smul_add_smul_le _ _ _ _ hab

-- A pointwise mixture of two channels induces the corresponding mixture
-- of joint laws, giving the channel formulation of Theorem 5.3.
private example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (K L M : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    [IsMarkovKernel M] {a b : ℝ≥0∞} (hab : a + b = 1)
    (hm : ∀ x, M x = a • K x + b • L x) :
    measureMutualInfo (μ ⊗ₘ M) ≤
      a * measureMutualInfo (μ ⊗ₘ K) + b * measureMutualInfo (μ ⊗ₘ L) := by
  have he : μ ⊗ₘ M = a • (μ ⊗ₘ K) + b • (μ ⊗ₘ L) := by
    ext s hs
    simp only [add_apply, smul_apply, Measure.compProd_apply hs, hm, smul_eq_mul]
    have hk := Kernel.measurable_kernel_prodMk_left (κ := K) hs
    rw [lintegral_add_left (hk.const_mul a), lintegral_const_mul _ hk,
      lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left (κ := L) hs)]
  rw [he]
  exact measureMutualInfo_smul_add_smul_le _ _ (by simp) hab

/-- Fixed-channel concavity, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 5.3, p. 92. Both input laws enter the lower bound, correcting the
repeated first input in the displayed inequality in the first proof. -/
theorem le_measureMutualInfo_smul_add_smul_compProd
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel X Y) [IsMarkovKernel κ] (hab : a + b = 1) :
    a * measureMutualInfo (P ⊗ₘ κ) + b * measureMutualInfo (Q ⊗ₘ κ) ≤
      measureMutualInfo ((a • P + b • Q) ⊗ₘ κ) := by
  let μ := a • P + b • Q
  have : IsProbabilityMeasure μ := ⟨by simp [μ, hab]⟩
  let ν := κ ∘ₘ μ
  have h (R : Measure X) [IsProbabilityMeasure R] :
      measureMutualInfo (R ⊗ₘ κ) ≤ klDiv (R ⊗ₘ κ) (R.prod ν) :=
    (isLeast_klDiv_prod (R ⊗ₘ κ)).2 ⟨R, ν, inferInstance, inferInstance, rfl⟩
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hab.trans_ne ENNReal.one_ne_top)
  have : IsFiniteMeasure (a • P) := P.smul_finite ha
  have : IsFiniteMeasure (b • Q) := Q.smul_finite hb
  conv_rhs => unfold measureMutualInfo
  rw [Measure.fst_compProd, Measure.snd_compProd,
    ← Measure.compProd_const, klDiv_compProd_add_left, klDiv_compProd_smul_left ha,
    klDiv_compProd_smul_left hb,
    Measure.compProd_const, Measure.compProd_const]
  exact add_le_add (mul_le_mul_of_nonneg_left (h P) zero_le)
    (mul_le_mul_of_nonneg_left (h Q) zero_le)

end Cslib.Probability
