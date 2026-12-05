/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Real continuous linear functionals on a compact space

A real continuous linear functional on continuous functions is represented by the
difference of two finite Borel measures. To reduce to the positive Riesz–Markov theorem,
extend the functional from pairs `(f, -f)` using Hahn–Banach with a sublinear bound that
vanishes on nonpositive pairs. The two coordinate restrictions are positive.

## Main results

* `Cslib.exists_measures_sub_integral`: every real continuous linear functional on the
  continuous real functions of a compact Hausdorff space is a difference of integrals
  against two finite measures on the Borel measurable space.
-/

public section

open MeasureTheory
open scoped CompactlySupported

namespace Cslib

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  have hf := (f ⊔ 0).norm_coe_le_norm x
  have hg := (g ⊔ 0).norm_coe_le_norm x
  change |max (f x) 0| ≤ _ at hf
  change |max (g x) 0| ≤ _ at hg
  change |max (f x + g x) 0| ≤ _
  grind

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 < c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    simp [mul_max_of_nonneg _ _ hc.le]
  rw [h, norm_smul, Real.norm_of_nonneg hc.le]

/-- A real continuous functional on a compact Hausdorff space is the difference of
integration against two finite Borel measures. -/
theorem exists_measures_sub_integral [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ f : C(X, ℝ), L f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  let B := C(X, ℝ)
  let F := LinearMap.fst ℝ B B
  let G := LinearMap.snd ℝ B B
  let T := (F + G).ker
  let l : (B × B) →ₗ.[ℝ] ℝ := ⟨T, (L.toLinearMap.comp F).comp T.subtype⟩
  let N (p : B × B) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖p.2 ⊔ 0‖)
  have hhom (c : ℝ) (hc : 0 < c) (p : B × B) : N (c • p) = c * N p := by
    simp only [N, Prod.smul_fst, Prod.smul_snd, norm_sup_zero_smul _ hc]
    ring
  have hadd (p q : B × B) : N (p + q) ≤ N p + N q := by
    dsimp only [N, Prod.fst_add, Prod.snd_add]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
    linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le p.2 q.2]
  have hdom (p : l.domain) : l p ≤ N p := by
    obtain ⟨⟨f, g⟩, hp⟩ := p
    change f + g = 0 at hp
    have hg : g = -f := eq_neg_of_add_eq_zero_right hp
    subst g
    change L f ≤ ‖L‖ * (‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖)
    refine (le_abs_self _).trans ((L.le_opNorm f).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
    have he : f = (f ⊔ 0) - ((-f) ⊔ 0) := by
      ext x
      change f x = max (f x) 0 - max (-(f x)) 0
      grind
    exact (congrArg norm he).le.trans (norm_sub_le ..)
  obtain ⟨g, he, hle⟩ := exists_extension_of_le_sublinear l N hhom hadd hdom
  have hpos (p : B × B) (hp : 0 ≤ p) : 0 ≤ g p := by
    have h := hle (-p)
    have hx : -p.1 ⊔ 0 = 0 := sup_eq_right.mpr fun x => neg_nonpos.mpr (hp.1 x)
    have hy : -p.2 ⊔ 0 = 0 := sup_eq_right.mpr fun x => neg_nonpos.mpr (hp.2 x)
    simpa [N, hx, hy] using h
  let lift : C_c(X, ℝ) →ₗ[ℝ] B :=
    { toFun := fun f => f.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (g.comp ((LinearMap.inl ℝ B B).comp lift)) (fun f hf => hpos _ ⟨hf, le_rfl⟩)
  let Q : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (g.comp ((LinearMap.inr ℝ B B).comp lift)) (fun f hf => hpos _ ⟨le_rfl, hf⟩)
  refine ⟨RealRMK.rieszMeasure P, RealRMK.rieszMeasure Q, inferInstance, inferInstance, ?_⟩
  intro f
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  change L f = (∫ x, fc x ∂_) - ∫ x, fc x ∂_
  rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
  change L f = g (f, 0) - g (0, f)
  rw [← map_sub]
  exact (he ⟨(f, -f), show f + -f = 0 from add_neg_cancel _⟩).symm.trans (by simp)

end Cslib
