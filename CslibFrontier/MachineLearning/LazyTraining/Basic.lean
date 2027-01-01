/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
import CslibFrontier.Foundations.Analysis.ODE.Autonomous
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lazy Training in Differentiable Programming: Foundations and Rescaled Gradient Flows

Formalizes the foundational setup, inverse relative scale, tangent kernel, energy dissipation,
global existence and uniqueness, and scale invariance of rescaled and linearized gradient flows,
following Chizat, Oyallon, and Bach [ChizatOyallonBach2019] (no specific theorem number or
locator claimed).

## Main definitions

* `Cslib.MachineLearning.LazyTraining.kappa`: inverse relative scale
  `‖h w₀ - y*‖ * ‖D²h(w₀)‖ / ‖Dh(w₀)‖²`.
* `Cslib.MachineLearning.LazyTraining.linModel`, `scaledObj`, `linScaledObj`: tangent model
  `h̄(w) = h(w₀) + Dh(w₀)(w - w₀)` and rescaled objectives `α⁻² R(α h(w))`, `α⁻² R(α h̄(w))`.
* `Cslib.MachineLearning.LazyTraining.tangentKernel`, `flowVel`, `linFlowVel`: tangent kernel
  `Dh(w) ∘ Dh(w)*` and negative gradient fields of `scaledObj` and `linScaledObj`.
* `Cslib.MachineLearning.LazyTraining.BasicAssumptions`, `IsFlowOn`, `IsFlow`, `IsLinFlowOn`,
  `IsLinFlow`: standing regularity assumptions and gradient-flow predicates on `[0, T]` / `[0, ∞)`.

## Main results

* `Cslib.MachineLearning.LazyTraining.kappa_smul`, `kappa_posHomog`: scaling laws for `kappa`.
* `Cslib.MachineLearning.LazyTraining.scaledObj_hasGradientAt`, `linScaledObj_hasGradientAt`,
  `output_hasDerivWithinAt`, `lin_output_hasDerivWithinAt`, `energy_hasDerivWithinAt`,
  `flow_displacement_le_sqrt`: differential and energy-dissipation identities.
* `Cslib.MachineLearning.LazyTraining.flow_existsUnique_Icc`, `flow_existsUnique`,
  `linFlow_existsUnique`, `linFlow_renorm_invariant`: global existence, uniqueness, and
  `α`-invariance of the renormalized linearized flow.

## References

* [L. Chizat, E. Oyallon, and F. Bach, *On Lazy Training in Differentiable
  Programming*][ChizatOyallonBach2019], NeurIPS 2019.
-/

public noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Cslib.MachineLearning.LazyTraining

/-! ## Inverse relative scale -/

section InverseRelativeScale

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inverse relative scale `‖h(w₀) - y*‖ * ‖D²h(w₀)‖ / ‖Dh(w₀)‖²`, following
[ChizatOyallonBach2019]. Evaluates to `0` by Lean's total-function conventions when `fderiv ℝ h w₀`
vanishes or `h` (resp. `fderiv ℝ h`) is not Fréchet differentiable at `w₀`. -/
def kappa (h : E → F) (ystar : F) (w₀ : E) : ℝ :=
  ‖h w₀ - ystar‖ * ‖fderiv ℝ (fderiv ℝ h) w₀‖ / ‖fderiv ℝ h w₀‖ ^ 2

theorem kappa_def (h : E → F) (ystar : F) (w₀ : E) :
    kappa h ystar w₀ = ‖h w₀ - ystar‖ * ‖fderiv ℝ (fderiv ℝ h) w₀‖ / ‖fderiv ℝ h w₀‖ ^ 2 := by
  rw [kappa]

private theorem norm_smul_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : ℝ) (T : E →L[ℝ] G) : ‖c • T‖ = |c| * ‖T‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm (by simpa [Real.norm_eq_abs] using T.opNorm_smul_le c) ?_
    have h := (c • T).opNorm_smul_le c⁻¹
    rw [inv_smul_smul₀ hc, Real.norm_eq_abs, abs_inv] at h
    calc |c| * ‖T‖ ≤ |c| * (|c|⁻¹ * ‖c • T‖) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = ‖c • T‖ := by field_simp [abs_ne_zero.mpr hc]

/-- Output-rescaling identity for `kappa`: for `α ≥ 0`,
`kappa (fun w => α • h w) y* w₀ = (1 / α) * ‖α • h w₀ - y*‖ * (‖D²h(w₀)‖ / ‖Dh(w₀)‖²)`.
At `α = 0`, both sides evaluate to `0`. -/
theorem kappa_smul (h : E → F) (ystar : F) (w₀ : E) {α : ℝ} (hα : 0 ≤ α) :
    kappa (fun w => α • h w) ystar w₀ =
      (1 / α) * ‖α • h w₀ - ystar‖ * (‖fderiv ℝ (fderiv ℝ h) w₀‖ / ‖fderiv ℝ h w₀‖ ^ 2) := by
  rcases hα.eq_or_lt with rfl | hαpos
  · simp [kappa]
  have hd1 : fderiv ℝ (fun w => α • h w) = fun w => α • fderiv ℝ h w :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := h) α
  have hd2 : fderiv ℝ (fun w => α • fderiv ℝ h w) w₀ = α • fderiv ℝ (fderiv ℝ h) w₀ :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ h) α) w₀
  unfold kappa
  rw [hd1, hd2]
  dsimp only
  rw [norm_smul_clm, norm_smul_clm, abs_of_nonneg hα]
  by_cases h0 : ‖fderiv ℝ h w₀‖ = 0
  · simp [h0]
  · field_simp [hαpos.ne', h0]

/-- Positive-homogeneity scaling identity for `kappa`: if `lam > 0`, `h (lam • w) = lam ^ q • h w`,
`h` is differentiable near `w₀`, and `fderiv ℝ h` is differentiable at `w₀`, then
`kappa h y* (lam • w₀) = (1 / lam ^ q) * ‖lam ^ q • h w₀ - y*‖ * (‖D²h(w₀)‖ / ‖Dh(w₀)‖²)`. -/
theorem kappa_posHomog {h : E → F} (ystar : F) (w₀ : E) {q lam : ℝ} (hlam : 0 < lam)
    (hhom : ∀ w : E, h (lam • w) = lam ^ q • h w)
    (hd1 : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℝ h w)
    (hd2 : DifferentiableAt ℝ (fderiv ℝ h) w₀) :
    kappa h ystar (lam • w₀) =
      (1 / lam ^ q) * ‖lam ^ q • h w₀ - ystar‖ *
        (‖fderiv ℝ (fderiv ℝ h) w₀‖ / ‖fderiv ℝ h w₀‖ ^ 2) := by
  have hfd1_ev : ∀ᶠ w in 𝓝 w₀, fderiv ℝ h (lam • w) = (lam ^ q / lam) • fderiv ℝ h w := by
    refine hd1.mono fun w hdw => ?_
    have hs := (hasFDerivAt_id (𝕜 := ℝ) (lam • w)).const_smul lam⁻¹
    have hdw' : HasFDerivAt h (fderiv ℝ h w) (lam⁻¹ • (lam • w)) := by
      simpa only [inv_smul_smul₀ hlam.ne'] using hdw.hasFDerivAt
    have hc := (hdw'.comp (lam • w) hs).const_smul (lam ^ q)
    have heq : (fun y : E => lam ^ q • h (lam⁻¹ • y)) = h := funext fun y => by
      rw [← hhom (lam⁻¹ • y), smul_inv_smul₀ hlam.ne']
    change HasFDerivAt (fun y : E => lam ^ q • h (lam⁻¹ • y)) _ (lam • w) at hc
    rw [heq] at hc
    refine (hc.congr_fderiv ?_).fderiv
    ext v
    simp [smul_smul, div_eq_mul_inv]
  have hfd2 : fderiv ℝ (fderiv ℝ h) (lam • w₀) =
      (lam ^ q / lam ^ 2) • fderiv ℝ (fderiv ℝ h) w₀ := by
    have hinv_tend : Tendsto (fun y : E => lam⁻¹ • y) (𝓝 (lam • w₀)) (𝓝 w₀) := by
      simpa only [inv_smul_smul₀ hlam.ne'] using (continuous_const_smul lam⁻¹).tendsto (lam • w₀)
    have hev : fderiv ℝ h =ᶠ[𝓝 (lam • w₀)]
        fun y : E => (lam ^ q / lam) • fderiv ℝ h (lam⁻¹ • y) :=
      (hinv_tend.eventually hfd1_ev).mono fun y hy => by
        simpa only [smul_inv_smul₀ hlam.ne'] using hy
    have hd2' : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) w₀) (lam⁻¹ • (lam • w₀)) := by
      simpa only [inv_smul_smul₀ hlam.ne'] using hd2.hasFDerivAt
    have hc := ((hd2'.comp (lam • w₀)
        ((hasFDerivAt_id (𝕜 := ℝ) (lam • w₀)).const_smul lam⁻¹)).const_smul
      (lam ^ q / lam)).congr_of_eventuallyEq hev
    have hcoeff : lam ^ q / lam * lam⁻¹ = lam ^ q / lam ^ 2 := by
      field_simp [hlam.ne']
    refine (hc.congr_fderiv ?_).fderiv
    ext v
    simp [smul_smul, hcoeff]
  have hqpos : 0 < lam ^ q := Real.rpow_pos_of_pos hlam q
  unfold kappa
  rw [hhom w₀, hfd1_ev.self_of_nhds, hfd2, norm_smul_clm, norm_smul_clm,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  by_cases h0 : ‖fderiv ℝ h w₀‖ = 0
  · simp [h0]
  · field_simp [hlam.ne', hqpos.ne', h0]

end InverseRelativeScale

/-! ## Rescaled objectives, tangent kernel, and gradient flows -/

section Models

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linearized (tangent) model `h̄(w) = h(w₀) + Dh(w₀)(w - w₀)` around `w₀`. -/
def linModel (h : E → F) (w₀ w : E) : F :=
  h w₀ + fderiv ℝ h w₀ (w - w₀)

/-- Rescaled objective `F_α(w) = α⁻² R(α h(w))`. At `α = 0`, evaluates to `0`. -/
def scaledObj (R : F → ℝ) (h : E → F) (α : ℝ) (w : E) : ℝ :=
  (α ^ 2)⁻¹ * R (α • h w)

/-- Rescaled linearized objective `F̄_α(w) = α⁻² R(α h̄(w))`. -/
def linScaledObj (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (w : E) : ℝ :=
  scaledObj R (linModel h w₀) α w

theorem linModel_def (h : E → F) (w₀ w : E) :
    linModel h w₀ w = h w₀ + fderiv ℝ h w₀ (w - w₀) := by
  rw [linModel]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem scaledObj_def (R : F → ℝ) (h : E → F) (α : ℝ) (w : E) :
    scaledObj R h α w = (α ^ 2)⁻¹ * R (α • h w) := by
  rw [scaledObj]

theorem linScaledObj_def (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (w : E) :
    linScaledObj R h w₀ α w = scaledObj R (linModel h w₀) α w := by
  rw [linScaledObj]

/-- Value of the linearized model at the base point `w₀`. -/
@[simp] theorem linModel_self (h : E → F) (w₀ : E) : linModel h w₀ w₀ = h w₀ := by
  simp [linModel]

/-- Fréchet derivative of `linModel h w₀` is constantly `fderiv ℝ h w₀`. -/
theorem linModel_hasFDerivAt (h : E → F) (w₀ w : E) :
    HasFDerivAt (linModel h w₀) (fderiv ℝ h w₀) w := by
  have h1 : HasFDerivAt (fun z : E => z - w₀) (ContinuousLinearMap.id ℝ E) w :=
    (hasFDerivAt_id w).sub_const w₀
  exact (((fderiv ℝ h w₀).hasFDerivAt.comp w h1).const_add (h w₀)).congr_fderiv
    (ContinuousLinearMap.comp_id _)

end Models

section Setup

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Tangent kernel operator `Σ(w) = Dh(w) ∘ Dh(w)* : F →L[ℝ] F` on real Hilbert spaces. -/
def tangentKernel (h : E → F) (w : E) : F →L[ℝ] F :=
  (fderiv ℝ h w).comp (ContinuousLinearMap.adjoint (fderiv ℝ h w))

/-- Negative gradient vector field `-α⁻¹ Dh(w)* ∇R(α h(w))` of the rescaled objective `F_α`. -/
def flowVel (R : F → ℝ) (h : E → F) (α : ℝ) (w : E) : E :=
  -(α⁻¹ • ContinuousLinearMap.adjoint (fderiv ℝ h w) (gradient R (α • h w)))

/-- Negative gradient vector field `-α⁻¹ Dh(w₀)* ∇R(α h̄(w))` of the linearized objective `F̄_α`. -/
def linFlowVel (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (w : E) : E :=
  -(α⁻¹ • ContinuousLinearMap.adjoint (fderiv ℝ h w₀) (gradient R (α • linModel h w₀ w)))

theorem tangentKernel_def (h : E → F) (w : E) :
    tangentKernel h w = (fderiv ℝ h w).comp (ContinuousLinearMap.adjoint (fderiv ℝ h w)) := by
  rw [tangentKernel]

theorem flowVel_def (R : F → ℝ) (h : E → F) (α : ℝ) (w : E) :
    flowVel R h α w =
      -(α⁻¹ • ContinuousLinearMap.adjoint (fderiv ℝ h w) (gradient R (α • h w))) := by
  rw [flowVel]

theorem linFlowVel_def (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (w : E) :
    linFlowVel R h w₀ α w =
      -(α⁻¹ • ContinuousLinearMap.adjoint (fderiv ℝ h w₀)
        (gradient R (α • linModel h w₀ w))) := by
  rw [linFlowVel]

/-- Standing regularity assumptions for lazy training, following [ChizatOyallonBach2019]:
`h` is everywhere Fréchet differentiable with locally Lipschitz `fderiv ℝ h`, and `R ≥ 0` is
everywhere Fréchet differentiable with globally Lipschitz `gradient R`. -/
structure BasicAssumptions {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (R : F → ℝ) (h : E → F) : Prop where
  /-- `h` is everywhere Fréchet differentiable. -/
  h_diff : Differentiable ℝ h
  /-- `fderiv ℝ h` is locally Lipschitz in operator norm. -/
  h_fderiv_locLip : LocallyLipschitz (fderiv ℝ h)
  /-- `R` is everywhere nonnegative. -/
  R_nonneg : ∀ y : F, 0 ≤ R y
  /-- `R` is everywhere Fréchet differentiable. -/
  R_diff : Differentiable ℝ R
  /-- `gradient R` is globally Lipschitz. -/
  R_grad_lip : ∃ L : ℝ≥0, LipschitzWith L (gradient R)

/-- `w` solves the rescaled gradient flow `w' = flowVel R h α w` on `[0, T]` with `w 0 = w₀`. -/
def IsFlowOn (R : F → ℝ) (h : E → F) (w₀ : E) (α T : ℝ) (w : ℝ → E) : Prop :=
  w 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (flowVel R h α (w t)) (Icc 0 T) t

/-- `w` solves the rescaled gradient flow `w' = flowVel R h α w` on `[0, ∞)` with `w 0 = w₀`. -/
def IsFlow (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (w : ℝ → E) : Prop :=
  w 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (flowVel R h α (w t)) (Ici 0) t

/-- `wbar` solves the linearized gradient flow on `[0, T]` with `wbar 0 = w₀`. -/
def IsLinFlowOn (R : F → ℝ) (h : E → F) (w₀ : E) (α T : ℝ) (wbar : ℝ → E) : Prop :=
  wbar 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt wbar (linFlowVel R h w₀ α (wbar t)) (Icc 0 T) t

/-- `wbar` solves the linearized gradient flow on `[0, ∞)` with `wbar 0 = w₀`. -/
def IsLinFlow (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (wbar : ℝ → E) : Prop :=
  wbar 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt wbar (linFlowVel R h w₀ α (wbar t)) (Ici 0) t

theorem isFlowOn_iff (R : F → ℝ) (h : E → F) (w₀ : E) (α T : ℝ) (w : ℝ → E) :
    IsFlowOn R h w₀ α T w ↔
      w 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (flowVel R h α (w t)) (Icc 0 T) t := by
  rw [IsFlowOn]

theorem isFlow_iff (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (w : ℝ → E) :
    IsFlow R h w₀ α w ↔
      w 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (flowVel R h α (w t)) (Ici 0) t := by
  rw [IsFlow]

theorem isLinFlowOn_iff (R : F → ℝ) (h : E → F) (w₀ : E) (α T : ℝ) (wbar : ℝ → E) :
    IsLinFlowOn R h w₀ α T wbar ↔
      wbar 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt wbar (linFlowVel R h w₀ α (wbar t)) (Icc 0 T) t := by
  rw [IsLinFlowOn]

theorem isLinFlow_iff (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (wbar : ℝ → E) :
    IsLinFlow R h w₀ α wbar ↔
      wbar 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt wbar (linFlowVel R h w₀ α (wbar t)) (Ici 0) t := by
  rw [IsLinFlow]

/-- Restricting a global rescaled gradient flow to `[0, T]`. -/
theorem IsFlow.on_Icc {R : F → ℝ} {h : E → F} {w₀ : E} {α : ℝ} {w : ℝ → E}
    (hw : IsFlow R h w₀ α w) (T : ℝ) : IsFlowOn R h w₀ α T w :=
  ⟨hw.1, fun t ht => (hw.2 t ht.1).mono Icc_subset_Ici_self⟩

/-- Restricting a global linearized gradient flow to `[0, T]`. -/
theorem IsLinFlow.on_Icc {R : F → ℝ} {h : E → F} {w₀ : E} {α : ℝ} {wbar : ℝ → E}
    (hw : IsLinFlow R h w₀ α wbar) (T : ℝ) : IsLinFlowOn R h w₀ α T wbar :=
  ⟨hw.1, fun t ht => (hw.2 t ht.1).mono Icc_subset_Ici_self⟩

/-- `linFlowVel` agrees with `flowVel` applied to `linModel h w₀`. -/
theorem linFlowVel_eq_flowVel (R : F → ℝ) (h : E → F) (w₀ : E) (α : ℝ) (w : E) :
    linFlowVel R h w₀ α w = flowVel R (linModel h w₀) α w := by
  simp [linFlowVel, flowVel, (linModel_hasFDerivAt h w₀ w).fderiv]

/-- Gradient of `scaledObj R h α` equals `-flowVel R h α w` for all `α : ℝ`. -/
theorem scaledObj_hasGradientAt {R : F → ℝ} {h : E → F} {α : ℝ} {w : E}
    (hh : DifferentiableAt ℝ h w) (hR : DifferentiableAt ℝ R (α • h w)) :
    HasGradientAt (scaledObj R h α) (-flowVel R h α w) w := by
  by_cases hα : α = 0
  · subst hα
    have hzero : scaledObj R h 0 = fun _ => (0 : ℝ) := funext fun _ => by simp [scaledObj]
    rw [hzero, flowVel, hasGradientAt_iff_hasFDerivAt]
    simp only [inv_zero, zero_smul, neg_zero, map_zero]
    exact hasFDerivAt_const (0 : ℝ) w
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z => α • h z) (α • fderiv ℝ h w) w :=
    hh.hasFDerivAt.const_smul α
  have hR_grad : HasFDerivAt R (InnerProductSpace.toDual ℝ F (gradient R (α • h w))) (α • h w) :=
    (hasGradientAt_iff_hasFDerivAt.mp hR.hasGradientAt)
  have h2 : HasFDerivAt (fun z => R (α • h z))
      ((InnerProductSpace.toDual ℝ F (gradient R (α • h w))).comp (α • fderiv ℝ h w)) w :=
    hR_grad.comp w h1
  refine (h2.const_mul (α ^ 2)⁻¹).congr_fderiv ?_
  ext v
  simp only [flowVel, neg_neg, InnerProductSpace.toDual_apply_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    smul_eq_mul]
  field_simp [hα]

/-- Gradient of `linScaledObj R h w₀ α` equals `-linFlowVel R h w₀ α w` for all `α : ℝ`. -/
theorem linScaledObj_hasGradientAt {R : F → ℝ} (h : E → F) (w₀ : E) {α : ℝ} {w : E}
    (hR : DifferentiableAt ℝ R (α • linModel h w₀ w)) :
    HasGradientAt (linScaledObj R h w₀ α) (-linFlowVel R h w₀ α w) w := by
  rw [linFlowVel_eq_flowVel]
  exact scaledObj_hasGradientAt (linModel_hasFDerivAt h w₀ w).differentiableAt hR

/-- `tangentKernel h w` is symmetric. -/
theorem tangentKernel_symm (h : E → F) (w : E) (u v : F) :
    ⟪tangentKernel h w u, v⟫_ℝ = ⟪u, tangentKernel h w v⟫_ℝ := by
  simp only [tangentKernel, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic form of `tangentKernel h w` equals `‖Dh(w)* v‖²`. -/
theorem tangentKernel_inner_self (h : E → F) (w : E) (v : F) :
    ⟪tangentKernel h w v, v⟫_ℝ = ‖ContinuousLinearMap.adjoint (fderiv ℝ h w) v‖ ^ 2 := by
  rw [tangentKernel, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Operator norm bound `‖Σ(w)‖ ≤ ‖Dh(w)‖²`. -/
theorem tangentKernel_norm_le (h : E → F) (w : E) :
    ‖tangentKernel h w‖ ≤ ‖fderiv ℝ h w‖ ^ 2 := by
  calc ‖tangentKernel h w‖
      ≤ ‖fderiv ℝ h w‖ * ‖ContinuousLinearMap.adjoint (fderiv ℝ h w)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ h w‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, sq]

/-- Perturbation bound `‖Σ(w₁) - Σ(w₂)‖ ≤ (‖Dh(w₁)‖ + ‖Dh(w₂)‖) * ‖Dh(w₁) - Dh(w₂)‖`. -/
theorem tangentKernel_norm_sub_le (h : E → F) (w₁ w₂ : E) :
    ‖tangentKernel h w₁ - tangentKernel h w₂‖ ≤
      (‖fderiv ℝ h w₁‖ + ‖fderiv ℝ h w₂‖) * ‖fderiv ℝ h w₁ - fderiv ℝ h w₂‖ := by
  set A := fderiv ℝ h w₁
  set B := fderiv ℝ h w₂
  have hsplit : tangentKernel h w₁ - tangentKernel h w₂ =
      (A - B).comp (ContinuousLinearMap.adjoint A) +
      B.comp (ContinuousLinearMap.adjoint (A - B)) := by
    simp only [tangentKernel, A, B, map_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
    abel
  rw [hsplit]
  calc ‖(A - B).comp (ContinuousLinearMap.adjoint A) +
        B.comp (ContinuousLinearMap.adjoint (A - B))‖
      ≤ ‖(A - B).comp (ContinuousLinearMap.adjoint A)‖ +
        ‖B.comp (ContinuousLinearMap.adjoint (A - B))‖ := norm_add_le _ _
    _ ≤ ‖A - B‖ * ‖ContinuousLinearMap.adjoint A‖ +
        ‖B‖ * ‖ContinuousLinearMap.adjoint (A - B)‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = (‖A‖ + ‖B‖) * ‖A - B‖ := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        ring

/-- Output-space ODE `d/dt (α h(w(t))) = -Σ(w(t)) ∇R(α h(w(t)))` for `α ≠ 0`. -/
theorem output_hasDerivWithinAt {R : F → ℝ} {h : E → F} {α : ℝ} (hα : α ≠ 0) {w : ℝ → E}
    {s : Set ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h (w t))
    (hw : HasDerivWithinAt w (flowVel R h α (w t)) s t) :
    HasDerivWithinAt (fun r => α • h (w r))
      (-tangentKernel h (w t) (gradient R (α • h (w t)))) s t := by
  refine ((hh.hasFDerivAt.const_smul α).comp_hasDerivWithinAt t hw).congr_deriv ?_
  simp only [flowVel, tangentKernel, smul_apply, ContinuousLinearMap.comp_apply, map_neg,
    map_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Output-space ODE `d/dt (α h̄(w̄(t))) = -Σ(w₀) ∇R(α h̄(w̄(t)))` for `α ≠ 0`. -/
theorem lin_output_hasDerivWithinAt {R : F → ℝ} {h : E → F} {w₀ : E} {α : ℝ} (hα : α ≠ 0)
    {wbar : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt wbar (linFlowVel R h w₀ α (wbar t)) s t) :
    HasDerivWithinAt (fun r => α • linModel h w₀ (wbar r))
      (-tangentKernel h w₀ (gradient R (α • linModel h w₀ (wbar t)))) s t := by
  have hc := ((linModel_hasFDerivAt h w₀ (wbar t)).const_smul α).comp_hasDerivWithinAt t hw
  refine hc.congr_deriv ?_
  simp only [linFlowVel, tangentKernel, smul_apply, ContinuousLinearMap.comp_apply, map_neg,
    map_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Instantaneous energy dissipation `d/dt F_α(w(t)) = -‖flowVel R h α (w t)‖²` for all `α : ℝ`. -/
theorem energy_hasDerivWithinAt {R : F → ℝ} {h : E → F} {α : ℝ} {w : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (w t)) (hR : DifferentiableAt ℝ R (α • h (w t)))
    (hw : HasDerivWithinAt w (flowVel R h α (w t)) s t) :
    HasDerivWithinAt (fun r => scaledObj R h α (w r)) (-‖flowVel R h α (w t)‖ ^ 2) s t := by
  have hg := scaledObj_hasGradientAt (α := α) hh hR
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  refine (hg.comp_hasDerivWithinAt t hw).congr_deriv ?_
  simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_self_eq_norm_sq]

private theorem flowVel_continuousOn {R : F → ℝ} {h : E → F} {s : Set E} (α : ℝ)
    (hh : ContinuousOn h s) (hDh : ContinuousOn (fderiv ℝ h) s)
    (hR : Continuous (gradient R)) :
    ContinuousOn (flowVel R h α) s := by
  have hadj : ContinuousOn (fun w => ContinuousLinearMap.adjoint (fderiv ℝ h w)) s :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_continuousOn hDh
  exact ((hadj.clm_apply (hR.comp_continuousOn (hh.const_smul α))).const_smul α⁻¹).neg

/-- Energy-dissipation displacement bound `‖w(t) - w₀‖ ≤ √(t F_α(w₀))` on `[0, T]`, holding for
all `α : ℝ`. -/
theorem flow_displacement_le_sqrt {R : F → ℝ} {h : E → F} {w₀ : E} {α T : ℝ} {w : ℝ → E}
    (hRnn : ∀ y, 0 ≤ R y) (hh : Differentiable ℝ h) (hDh : Continuous (fderiv ℝ h))
    (hR : Differentiable ℝ R) (hRg : Continuous (gradient R))
    (hw : IsFlowOn R h w₀ α T w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w t - w₀‖ ≤ Real.sqrt (t * scaledObj R h α w₀) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hwc : ContinuousOn w (Icc 0 t) :=
    fun s hs => (hw.2 s (hsub hs)).continuousWithinAt.mono hsub
  have hvc : ContinuousOn (fun s => flowVel R h α (w s)) (Icc 0 t) :=
    (flowVel_continuousOn α hh.continuous.continuousOn hDh.continuousOn hRg).comp hwc
      (fun _ _ => mem_univ _)
  have hftc_w : ∫ s in (0 : ℝ)..t, flowVel R h α (w s) = w t - w₀ := by
    rw [← hw.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hwc
      (fun s hs => (hw.2 s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (hvc.intervalIntegrable_of_Icc ht.1)
  have hnb : ‖w t - w₀‖ ≤ ∫ s in (0 : ℝ)..t, ‖flowVel R h α (w s)‖ := by
    rw [← hftc_w]
    exact intervalIntegral.norm_integral_le_integral_norm ht.1
  have hcs : (∫ s in (0 : ℝ)..t, ‖flowVel R h α (w s)‖) ^ 2 ≤
      t * ∫ s in (0 : ℝ)..t, ‖flowVel R h α (w s)‖ ^ 2 := by
    have h1 := MeasureTheory.sq_integral_mul_le (P := volume.restrict (Ioc 0 t))
      (f := fun _ => (1 : ℝ)) (g := fun s => ‖flowVel R h α (w s)‖)
      (by simp)
      ((hvc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (by simpa only [one_mul] using
        (hvc.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable)
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    simpa [Real.volume_Ioc, ENNReal.toReal_ofReal ht.1, max_eq_left ht.1] using h1
  have hed : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => scaledObj R h α (w r))
        (-‖flowVel R h α (w s)‖ ^ 2) (Icc 0 t) s := fun s hs =>
    energy_hasDerivWithinAt (hh (w s)) (hR _) ((hw.2 s (hsub hs)).mono hsub)
  have hftc_e : ∫ s in (0 : ℝ)..t, (-‖flowVel R h α (w s)‖ ^ 2) =
      scaledObj R h α (w t) - scaledObj R h α w₀ := by
    rw [← hw.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs => (hed s hs).continuousWithinAt)
      (fun s hs => (hed s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((hvc.norm.pow 2).neg.intervalIntegrable_of_Icc ht.1)
  have hint_sq : ∫ s in (0 : ℝ)..t, ‖flowVel R h α (w s)‖ ^ 2 ≤ scaledObj R h α w₀ := by
    rw [intervalIntegral.integral_neg] at hftc_e
    have hFnn : 0 ≤ scaledObj R h α (w t) :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg α)) (hRnn _)
    linarith
  exact Real.le_sqrt_of_sq_le
    ((pow_le_pow_left₀ (norm_nonneg _) hnb 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hint_sq ht.1)))

/-- Global Lipschitz bound for `linFlowVel R h w₀ α`, valid for all `α : ℝ`. -/
theorem linFlowVel_lipschitz {R : F → ℝ} (h : E → F) (w₀ : E) (α : ℝ) {LR : ℝ≥0}
    (hRlip : LipschitzWith LR (gradient R)) :
    LipschitzWith (⟨‖fderiv ℝ h w₀‖ ^ 2, sq_nonneg _⟩ * LR) (linFlowVel R h w₀ α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hα : α = 0
  · subst hα
    simp only [linFlowVel, inv_zero, zero_smul, neg_zero, sub_self, norm_zero]
    exact mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  set A := fderiv ℝ h w₀
  have hdiff : linFlowVel R h w₀ α x - linFlowVel R h w₀ α y =
      -(α⁻¹ • ContinuousLinearMap.adjoint A
        (gradient R (α • linModel h w₀ x) - gradient R (α • linModel h w₀ y))) := by
    simp only [linFlowVel, A, map_sub, smul_sub]
    abel
  have hlin : α • linModel h w₀ x - α • linModel h w₀ y = α • A (x - y) := by
    simp only [linModel, A, ← smul_sub, add_sub_add_left_eq_sub, ← map_sub]
    congr 2
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv]
  have h1 : ‖ContinuousLinearMap.adjoint A
      (gradient R (α • linModel h w₀ x) - gradient R (α • linModel h w₀ y))‖ ≤
      ‖A‖ * (LR * (|α| * (‖A‖ * ‖x - y‖))) := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint A‖ *
            ‖gradient R (α • linModel h w₀ x) - gradient R (α • linModel h w₀ y)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ * (LR * ‖α • linModel h w₀ x - α • linModel h w₀ y‖) := by
          rw [LinearIsometryEquiv.norm_map]
          have hR := hRlip.dist_le_mul (α • linModel h w₀ x) (α • linModel h w₀ y)
          rw [dist_eq_norm, dist_eq_norm] at hR
          exact mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ ≤ ‖A‖ * (LR * (|α| * (‖A‖ * ‖x - y‖))) := by
          rw [hlin, norm_smul, Real.norm_eq_abs]
          gcongr
          exact A.le_opNorm (x - y)
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg α))).trans_eq ?_
  have hαabs : |α| ≠ 0 := abs_ne_zero.mpr hα
  change |α|⁻¹ * (‖A‖ * ((LR : ℝ) * (|α| * (‖A‖ * ‖x - y‖)))) = (‖A‖ ^ 2 * (LR : ℝ)) * ‖x - y‖
  field_simp [hαabs]

/-- Extract uniform derivative and Lipschitz bounds on `closedBall w₀ r` from
`BasicAssumptions` in a finite-dimensional parameter space. -/
theorem ball_bounds_of_basic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {R : F → ℝ} {h : E → F} (hA : BasicAssumptions R h) (w₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Lh LDh : ℝ, 0 ≤ Lh ∧ 0 ≤ LDh ∧
      (∀ x ∈ closedBall w₀ r, ‖fderiv ℝ h x‖ ≤ Lh) ∧
      (∀ x ∈ closedBall w₀ r, ∀ y ∈ closedBall w₀ r, ‖h x - h y‖ ≤ Lh * ‖x - y‖) ∧
      (∀ x ∈ closedBall w₀ r, ∀ y ∈ closedBall w₀ r,
        ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ LDh * ‖x - y‖) := by
  obtain ⟨K, hK⟩ := hA.h_fderiv_locLip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall w₀ r)
  let Lh : ℝ := ‖fderiv ℝ h w₀‖ + (K : ℝ) * r
  have hDhlip : ∀ x ∈ closedBall w₀ r, ∀ y ∈ closedBall w₀ r,
      ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ (K : ℝ) * ‖x - y‖ := fun x hx y hy => by
    simpa [dist_eq_norm] using hK.dist_le_mul x hx y hy
  have hDhbdd : ∀ x ∈ closedBall w₀ r, ‖fderiv ℝ h x‖ ≤ Lh := fun x hx => by
    have hd := hDhlip x hx w₀ (mem_closedBall_self hr)
    have hxr : ‖x - w₀‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hx
    nlinarith [norm_le_norm_sub_add (fderiv ℝ h x) (fderiv ℝ h w₀), K.coe_nonneg]
  exact ⟨Lh, K, by positivity, K.coe_nonneg, hDhbdd,
    fun x hx y hy => (convex_closedBall w₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hA.h_diff z) hDhbdd hy hx, hDhlip⟩

end Setup

/-! ## Global existence, uniqueness, and scale invariance -/

section ExistenceUniqueness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Shared existence helper on `[0, T]` for an autonomous ODE on a real Hilbert space that is
Lipschitz on `closedBall w₀ r` with strict a priori confinement `‖w s - w₀‖ < r`. -/
private theorem exists_Icc_of_lipschitzOn_closedBall {G : E → E} {w₀ : E} {r T : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hT : 0 ≤ T) (hGlip : LipschitzOnWith K G (closedBall w₀ r))
    (hbound : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : ℝ → E, w 0 = w₀ →
      (∀ u ∈ Icc 0 s, HasDerivWithinAt w (G (w u)) (Icc 0 s) u) → ‖w s - w₀‖ < r) :
    ∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (G (w t)) (Icc 0 T) t := by
  have hne : (closedBall w₀ r).Nonempty := ⟨w₀, mem_closedBall_self hr.le⟩
  have hcomp : IsComplete (closedBall w₀ r) := isClosed_closedBall.isComplete
  have hconv : Convex ℝ (closedBall w₀ r) := convex_closedBall w₀ r
  let P : E → E := Cslib.metricProjection (closedBall w₀ r)
  let Gc : E → E := fun x => G (P x)
  have hGc_lip : LipschitzWith K Gc := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hGlip.dist_le_mul (P x) (Cslib.metricProjection_mem hne hcomp hconv x)
      (P y) (Cslib.metricProjection_mem hne hcomp hconv y)
    have h2 := (Cslib.lipschitzWith_metricProjection hne hcomp hconv).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  let L : ℝ≥0 := ⟨‖G w₀‖ + (K : ℝ) * r, by positivity⟩
  have hGc_bdd : ∀ x : E, ‖Gc x‖ ≤ L := fun x => by
    have hPx : P x ∈ closedBall w₀ r := Cslib.metricProjection_mem hne hcomp hconv x
    have h1 := hGlip.dist_le_mul (P x) hPx w₀ (mem_closedBall_self hr.le)
    rw [dist_eq_norm] at h1
    have hmul : (K : ℝ) * dist (P x) w₀ ≤ (K : ℝ) * r :=
      mul_le_mul_of_nonneg_left (mem_closedBall.mp hPx) K.coe_nonneg
    have hL : (L : ℝ) = ‖G w₀‖ + (K : ℝ) * r := rfl
    change ‖G (P x)‖ ≤ (L : ℝ)
    linarith [norm_le_norm_sub_add (G (P x)) (G w₀)]
  obtain ⟨w, hw0, hwd⟩ := exists_isIntegralCurve_of_norm_le_of_lipschitzWith hGc_bdd hGc_lip w₀
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hwd t).continuousAt
  have hlt : ∀ t ∈ Icc (0 : ℝ) T, ‖w t - w₀‖ < r := fun t ht => by
    have h := ContinuousOn.lt_of_firstExit (f := fun s => ‖w (min s T) - w₀‖) (δ := r)
      ((hwc.comp (continuous_id.min continuous_const)).sub continuous_const).norm.continuousOn
      (by simpa [min_eq_left hT, hw0] using hr.le)
      (fun u hu hle => by
        refine hbound (min u T) ⟨le_min hu hT, min_le_right _ _⟩ w hw0 fun s hs => ?_
        have hs' : ‖w s - w₀‖ ≤ r := by
          have := hle s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          rwa [min_eq_left (hs.2.trans (min_le_right _ _))] at this
        have hmem : w s ∈ closedBall w₀ r := by
          rwa [mem_closedBall, dist_eq_norm]
        simpa only [Gc, P, Cslib.metricProjection_eq_self hcomp hconv hmem] using
          (hwd s).hasDerivWithinAt) ht.1
    simpa [min_eq_left ht.2] using h
  refine ⟨w, hw0, fun t ht => ?_⟩
  have hmem : w t ∈ closedBall w₀ r := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hlt t ht).le
  simpa only [Gc, P, Cslib.metricProjection_eq_self hcomp hconv hmem] using
    (hwd t).hasDerivWithinAt

omit [CompleteSpace E] in
/-- Shared uniqueness helper on `[0, T]` via `ODE_solution_unique_of_mem_Icc_right`. -/
private theorem unique_Icc_of_lipschitzOn {G : E → E} {s : Set E} {K : ℝ≥0} {T : ℝ}
    (hGlip : LipschitzOnWith K G s) {w₁ w₂ : ℝ → E} (h0 : w₁ 0 = w₂ 0)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) T, w₁ t ∈ s) (hm₂ : ∀ t ∈ Icc (0 : ℝ) T, w₂ t ∈ s)
    (hd₁ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w₁ (G (w₁ t)) (Icc 0 T) t)
    (hd₂ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w₂ (G (w₂ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, w₁ t = w₂ t :=
  ODE_solution_unique_of_mem_Icc_right (s := fun _ => s) (fun _ _ => hGlip)
    (fun t ht => (hd₁ t ht).continuousWithinAt)
    (fun t ht => (hd₁ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hm₁ t (Ico_subset_Icc_self ht))
    (fun t ht => (hd₂ t ht).continuousWithinAt)
    (fun t ht => (hd₂ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => hm₂ t (Ico_subset_Icc_self ht)) h0

omit [CompleteSpace E] in
/-- Glues unique `[0, T]` ODE solutions onto `[0, ∞)`. -/
private theorem glue_Ici_of_Icc {G : E → E} {w₀ : E}
    (hIcc : ∀ T : ℝ, 0 ≤ T →
      (∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (G (w t)) (Icc 0 T) t) ∧
      (∀ w₁ w₂ : ℝ → E,
        (w₁ 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w₁ (G (w₁ t)) (Icc 0 T) t) →
        (w₂ 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w₂ (G (w₂ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc (0 : ℝ) T, w₁ t = w₂ t)) :
    (∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (G (w t)) (Ici 0) t) ∧
    (∀ w₁ w₂ : ℝ → E,
      (w₁ 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w₁ (G (w₁ t)) (Ici 0) t) →
      (w₂ 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w₂ (G (w₂ t)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), w₁ t = w₂ t) := by
  choose wn hwn using fun n : ℕ => (hIcc n (Nat.cast_nonneg n)).1
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) m, wn m t = wn n t := fun m n hmn =>
    (hIcc m (Nat.cast_nonneg m)).2 (wn m) (wn n) (hwn m)
      ⟨(hwn n).1, fun s hs => ((hwn n).2 s ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hmn)⟩).mono
        (Icc_subset_Icc_right (Nat.cast_le.mpr hmn))⟩
  let w : ℝ → E := fun t => wn (Nat.ceil t + 1) t
  have hw_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) n → w t = wn n t := fun n t ht => by
    let k := max (Nat.ceil t + 1) n
    have h1 : t ≤ (Nat.ceil t + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil t]
    exact (hagree _ k (le_max_left _ _) t ⟨ht.1, h1⟩).trans
      (hagree _ k (le_max_right _ _) t ht).symm
  refine ⟨⟨w, ?_, fun t ht => ?_⟩, fun w₁ w₂ hw₁ hw₂ t ht => ?_⟩
  · rw [hw_eq 1 ⟨le_rfl, by norm_num⟩, (hwn 1).1]
  · let n : ℕ := Nat.ceil t + 1
    have htn : t < (n : ℝ) := by
      dsimp only [n]
      push_cast
      linarith [Nat.le_ceil t]
    have htmem : t ∈ Icc (0 : ℝ) n := ⟨ht, htn.le⟩
    have hd : HasDerivWithinAt w (G (w t)) (Icc 0 (n : ℝ)) t := by
      rw [hw_eq n htmem]
      exact ((hwn n).2 t htmem).congr (fun s hs => hw_eq n hs) (hw_eq n htmem)
    have hnhds : Icc (0 : ℝ) n =ᶠ[𝓝 t] Ici 0 := by
      filter_upwards [Iio_mem_nhds htn] with s hs
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hs⟩⟩
    exact hd.congr_set hnhds
  · exact (hIcc t ht).2 w₁ w₂
      ⟨hw₁.1, fun s hs => (hw₁.2 s hs.1).mono Icc_subset_Ici_self⟩
      ⟨hw₂.1, fun s hs => (hw₂.2 s hs.1).mono Icc_subset_Ici_self⟩ t (right_mem_Icc.mpr ht)

private theorem flowVel_lipschitzOn_closedBall {R : F → ℝ} {h : E → F} {w₀ : E} {r Lh LDh : ℝ}
    {LR : ℝ≥0} (α : ℝ) (hLh : 0 ≤ Lh) (hLDh : 0 ≤ LDh)
    (hh_lip : ∀ x ∈ closedBall w₀ r, ∀ y ∈ closedBall w₀ r, ‖h x - h y‖ ≤ Lh * ‖x - y‖)
    (hDh_bdd : ∀ x ∈ closedBall w₀ r, ‖fderiv ℝ h x‖ ≤ Lh)
    (hDh_lip : ∀ x ∈ closedBall w₀ r, ∀ y ∈ closedBall w₀ r,
      ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ LDh * ‖x - y‖)
    (hRlip : LipschitzWith LR (gradient R)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (flowVel R h α) (closedBall w₀ r) := by
  let B : ℝ := ‖gradient R (α • h w₀)‖ + (LR : ℝ) * |α| * Lh * max r 0
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hKnn : 0 ≤ |α|⁻¹ * (LDh * B) + Lh ^ 2 * (LR : ℝ) :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (mul_nonneg hLDh hB))
      (mul_nonneg (sq_nonneg _) LR.coe_nonneg)
  refine ⟨⟨|α|⁻¹ * (LDh * B) + Lh ^ 2 * (LR : ℝ), hKnn⟩,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hα : α = 0
  · subst hα
    simp only [flowVel, inv_zero, zero_smul, neg_zero, sub_self, norm_zero]
    exact mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  have hR_le : ∀ a b : E, a ∈ closedBall w₀ r → b ∈ closedBall w₀ r →
      ‖gradient R (α • h a) - gradient R (α • h b)‖ ≤ (LR : ℝ) * |α| * Lh * ‖a - b‖ :=
    fun a b ha hb => by
      have hR := hRlip.dist_le_mul (α • h a) (α • h b)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs] at hR
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hh_lip a ha b hb) (abs_nonneg α)) LR.coe_nonneg
      nlinarith
  have hgx : ‖gradient R (α • h x)‖ ≤ B := by
    have hxr : ‖x - w₀‖ ≤ max r 0 :=
      (by simpa [dist_eq_norm] using mem_closedBall.mp hx : ‖x - w₀‖ ≤ r).trans (le_max_left _ _)
    have hw0 : w₀ ∈ closedBall w₀ r :=
      mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hx))
    have h1 := (hR_le x w₀ hx hw0).trans (mul_le_mul_of_nonneg_left hxr (by positivity))
    dsimp only [B]
    linarith [norm_le_norm_sub_add (gradient R (α • h x)) (gradient R (α • h w₀))]
  set Ax := ContinuousLinearMap.adjoint (fderiv ℝ h x)
  set Ay := ContinuousLinearMap.adjoint (fderiv ℝ h y)
  have hdiff : flowVel R h α x - flowVel R h α y =
      -(α⁻¹ • ((Ax - Ay) (gradient R (α • h x)) +
        Ay (gradient R (α • h x) - gradient R (α • h y)))) := by
    simp only [flowVel, Ax, Ay, sub_apply, map_sub, smul_sub, smul_add]
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv]
  have ht1 : ‖(Ax - Ay) (gradient R (α • h x))‖ ≤ LDh * B * ‖x - y‖ := by
    have hsub_adj : Ax - Ay = ContinuousLinearMap.adjoint (fderiv ℝ h x - fderiv ℝ h y) :=
      (map_sub _ _ _).symm
    have h1 := (Ax - Ay).le_opNorm (gradient R (α • h x))
    rw [hsub_adj, LinearIsometryEquiv.norm_map] at h1
    rw [hsub_adj]
    nlinarith [hDh_lip x hx y hy, hgx, norm_nonneg (gradient R (α • h x)),
      norm_nonneg (fderiv ℝ h x - fderiv ℝ h y)]
  have ht2 : ‖Ay (gradient R (α • h x) - gradient R (α • h y))‖ ≤
      |α| * Lh ^ 2 * (LR : ℝ) * ‖x - y‖ := by
    have h1 := Ay.le_opNorm (gradient R (α • h x) - gradient R (α • h y))
    rw [LinearIsometryEquiv.norm_map] at h1
    have h2 := mul_le_mul (hDh_bdd y hy) (hR_le x y hx hy) (norm_nonneg _) hLh
    nlinarith
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2))
    (inv_nonneg.mpr (abs_nonneg α))).trans_eq ?_
  have hαabs : |α| ≠ 0 := abs_ne_zero.mpr hα
  change |α|⁻¹ * (LDh * B * ‖x - y‖ + |α| * Lh ^ 2 * (LR : ℝ) * ‖x - y‖) =
    (|α|⁻¹ * (LDh * B) + Lh ^ 2 * (LR : ℝ)) * ‖x - y‖
  field_simp [hαabs]

/-- Existence and uniqueness of the rescaled gradient flow on `[0, T]` under `BasicAssumptions`,
for any finite-dimensional parameter space `E`, any `α : ℝ`, and any `T ≥ 0`. -/
theorem flow_existsUnique_Icc [FiniteDimensional ℝ E] {R : F → ℝ} {h : E → F}
    (hA : BasicAssumptions R h) (w₀ : E) (α : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∃ w : ℝ → E, IsFlowOn R h w₀ α T w) ∧
    (∀ w₁ w₂ : ℝ → E, IsFlowOn R h w₀ α T w₁ → IsFlowOn R h w₀ α T w₂ →
      ∀ t ∈ Icc 0 T, w₁ t = w₂ t) := by
  obtain ⟨LR, hRlip⟩ := hA.R_grad_lip
  let r : ℝ := Real.sqrt (T * scaledObj R h α w₀) + 1
  have hr : 0 < r := by positivity
  obtain ⟨Lh, LDh, hLh, hLDh, hDhbdd, hhlip, hDhlip⟩ := ball_bounds_of_basic hA w₀ hr.le
  obtain ⟨K, hK⟩ := flowVel_lipschitzOn_closedBall α hLh hLDh hhlip hDhbdd hDhlip hRlip
  have hF0 : 0 ≤ scaledObj R h α w₀ := mul_nonneg (inv_nonneg.mpr (sq_nonneg α)) (hA.R_nonneg _)
  have hconf : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : ℝ → E, IsFlowOn R h w₀ α s w →
      ‖w s - w₀‖ < r := fun s hs w hw => by
    have hbd := flow_displacement_le_sqrt hA.R_nonneg hA.h_diff hA.h_fderiv_locLip.continuous
      hA.R_diff hRlip.continuous hw (right_mem_Icc.mpr hs.1)
    have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs.2 hF0)
    dsimp only [r]
    linarith
  refine ⟨exists_Icc_of_lipschitzOn_closedBall hr hT hK fun s hs w hw0 hwd =>
      hconf s hs w ⟨hw0, hwd⟩, fun w₁ w₂ hw₁ hw₂ => ?_⟩
  have hmem : ∀ w, IsFlowOn R h w₀ α T w → ∀ t ∈ Icc 0 T, w t ∈ closedBall w₀ r :=
    fun w hw t ht => by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      exact (hconf t ht w ⟨hw.1, fun s hs => (hw.2 s (hsub hs)).mono hsub⟩).le
  exact unique_Icc_of_lipschitzOn hK (hw₁.1.trans hw₂.1.symm)
    (hmem w₁ hw₁) (hmem w₂ hw₂) hw₁.2 hw₂.2

/-- Global existence and uniqueness on `[0, ∞)` of the rescaled gradient flow under
`BasicAssumptions`, for any finite-dimensional parameter space `E` and any `α : ℝ`. -/
theorem flow_existsUnique [FiniteDimensional ℝ E] {R : F → ℝ} {h : E → F}
    (hA : BasicAssumptions R h) (w₀ : E) (α : ℝ) :
    (∃ w : ℝ → E, IsFlow R h w₀ α w) ∧
    (∀ w₁ w₂ : ℝ → E, IsFlow R h w₀ α w₁ → IsFlow R h w₀ α w₂ →
      ∀ t ∈ Ici (0 : ℝ), w₁ t = w₂ t) :=
  glue_Ici_of_Icc fun _ hT => flow_existsUnique_Icc hA w₀ α hT

/-- Global existence and uniqueness on `[0, ∞)` of the linearized gradient flow on any real
Hilbert space `E`, whenever `gradient R` is globally Lipschitz, for all `α : ℝ`. -/
theorem linFlow_existsUnique {R : F → ℝ} (h : E → F) (w₀ : E) (α : ℝ) {LR : ℝ≥0}
    (hRlip : LipschitzWith LR (gradient R)) :
    (∃ wbar : ℝ → E, IsLinFlow R h w₀ α wbar) ∧
    (∀ w₁ w₂ : ℝ → E, IsLinFlow R h w₀ α w₁ → IsLinFlow R h w₀ α w₂ →
      ∀ t ∈ Ici (0 : ℝ), w₁ t = w₂ t) := by
  have hGlip := linFlowVel_lipschitz h w₀ α hRlip
  set K : ℝ≥0 := ⟨‖fderiv ℝ h w₀‖ ^ 2, sq_nonneg _⟩ * LR
  refine glue_Ici_of_Icc fun T hT => ⟨?_, fun w₁ w₂ hw₁ hw₂ =>
    unique_Icc_of_lipschitzOn hGlip.lipschitzOnWith (hw₁.1.trans hw₂.1.symm)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hw₁.2 hw₂.2⟩
  let r : ℝ := gronwallBound 0 (K : ℝ) ‖linFlowVel R h w₀ α w₀‖ T + 1
  have hr_nn : 0 ≤ gronwallBound 0 (K : ℝ) ‖linFlowVel R h w₀ α w₀‖ T := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl (norm_nonneg _) K.coe_nonneg hT
  have hr : 0 < r := by
    dsimp only [r]
    linarith
  refine exists_Icc_of_lipschitzOn_closedBall hr hT hGlip.lipschitzOnWith fun s hs w hw0 hwd => ?_
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun u => w u - w₀)
    (f' := fun u => linFlowVel R h w₀ α (w u)) (δ := 0) (K := (K : ℝ))
    (ε := ‖linFlowVel R h w₀ α w₀‖) (a := 0) (b := s)
    (fun u hu => ((hwd u hu).continuousWithinAt).sub continuousWithinAt_const)
    (fun u hu => ((hwd u (Ico_subset_Icc_self hu)).sub_const w₀).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hw0])
    (fun u _ => by
      have h1 := hGlip.dist_le_mul (w u) w₀
      rw [dist_eq_norm, dist_eq_norm] at h1
      linarith [norm_le_norm_sub_add (linFlowVel R h w₀ α (w u)) (linFlowVel R h w₀ α w₀)])
    s (right_mem_Icc.mpr hs.1)
  rw [sub_zero] at hgr
  have hmono := gronwallBound_mono (δ := 0) (K := (K : ℝ)) (ε := ‖linFlowVel R h w₀ α w₀‖)
    le_rfl (norm_nonneg _) K.coe_nonneg hs.2
  dsimp only [r]
  linarith

/-- Scale invariance of the renormalized linearized gradient flow: when `h w₀ = 0` and `α ≠ 0`,
`z(t) = w₀ + α • (w̄_α(t) - w₀)` satisfies the `α = 1` linearized gradient flow. -/
theorem linFlow_renorm_invariant {R : F → ℝ} {h : E → F} {w₀ : E} {α : ℝ} {wbar : ℝ → E}
    (hα : α ≠ 0) (hh0 : h w₀ = 0) (hw : IsLinFlow R h w₀ α wbar) :
    IsLinFlow R h w₀ 1 (fun t => w₀ + α • (wbar t - w₀)) := by
  refine ⟨by simp [hw.1], fun t ht => ?_⟩
  have hd := (((hw.2 t ht).sub_const w₀).const_smul α).const_add w₀
  refine hd.congr_deriv ?_
  simp only [linFlowVel, linModel, hh0, zero_add, add_sub_cancel_left, map_smul,
    one_smul, inv_one, smul_neg, smul_smul, mul_inv_cancel₀ hα, one_mul]

end ExistenceUniqueness

/-! ## Non-vacuity witness -/

private example :
    let R : ℝ → ℝ := fun y => (1 / 2 : ℝ) * (y - 1) ^ 2
    let h : ℝ → ℝ := fun w => w + w ^ 2
    BasicAssumptions R h ∧ h 0 = 0 ∧
      (∃ w : ℝ → ℝ, IsFlow R h 0 2 w) ∧
      (∃ wbar : ℝ → ℝ, IsLinFlow R h 0 2 wbar) := by
  intro R h
  have hh_deriv : ∀ w : ℝ, HasDerivAt h (1 + 2 * w) w := fun w => by
    simpa [h] using (hasDerivAt_id' w).fun_add (hasDerivAt_pow 2 w)
  have hh_fderiv : fderiv ℝ h = fun w => (1 + 2 * w) • ContinuousLinearMap.id ℝ ℝ := by
    ext w
    rw [(hh_deriv w).hasFDerivAt.fderiv]
    simp [mul_comm]
  have hR_grad : ∀ y : ℝ, HasGradientAt R (y - 1) y := fun y => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasDerivAt R (y - 1) y := by
      simpa [R] using
        ((((hasDerivAt_id' y).sub_const (1 : ℝ)).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
          (by norm_num; ring)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [InnerProductSpace.toDual_apply_apply, mul_comm]
  have hRlip : LipschitzWith 1 (gradient R) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [(hR_grad x).gradient, (hR_grad y).gradient]
      simp [dist_eq_norm]
  have hA : BasicAssumptions R h :=
    { h_diff := fun w => (hh_deriv w).differentiableAt
      h_fderiv_locLip := by
        rw [hh_fderiv]
        refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y => ?_).locallyLipschitz
        rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul,
          ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
        have heq : 1 + 2 * x - (1 + 2 * y) = 2 * (x - y) := by ring
        rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      R_nonneg := fun y => by positivity
      R_diff := fun y => (hR_grad y).differentiableAt
      R_grad_lip := ⟨1, hRlip⟩ }
  exact ⟨hA, by simp [h], (flow_existsUnique hA 0 2).1, (linFlow_existsUnique h 0 2 hRlip).1⟩

end Cslib.MachineLearning.LazyTraining
