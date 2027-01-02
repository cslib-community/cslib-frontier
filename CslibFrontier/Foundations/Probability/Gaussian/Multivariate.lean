/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/Multivariate.lean`)

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projections of the standard Gaussian measure

Let `X` be a standard Gaussian vector of a finite-dimensional real inner product space `E`
(`stdGaussian E`). Its covariance is the inner product, so:

* the projection `⟪u, X⟫` is a centered Gaussian of variance `‖u‖ ^ 2`
  (`stdGaussian_map_inner`);
* projections onto orthogonal vectors are uncorrelated, and since they are jointly Gaussian,
  independent (`indepFun_inner_stdGaussian`), so their joint law is the product of their laws
  (`stdGaussian_map_inner_prod`).

Hence the projection onto a nonzero `u` lands in a set `s` with probability at most
`volume s / (√(2π) ‖u‖)` (`stdGaussian_inner_mem_le`), and has absolute value at least `c > 0`
with probability at most `‖u‖ ^ 2 / c ^ 2` (`stdGaussian_le_abs_inner_le`).

The standard Gaussian vector of `EuclideanSpace ℝ ι` is a vector of independent standard Gaussian
coordinates (`measurePreserving_toLp_pi_gaussianReal`), which transfers these facts to the
product measure `Measure.pi fun _ : ι => gaussianReal 0 1` on `ι → ℝ`; for instance `a ⬝ᵥ ·` is
a centered Gaussian of variance `‖WithLp.toLp 2 a‖ ^ 2`, the squared Euclidean norm, there
(`pi_gaussianReal_map_dotProduct`).

## Main results

* `ProbabilityTheory.stdGaussian_map_inner`: the law of a projection.
* `ProbabilityTheory.indepFun_inner_stdGaussian`: projections onto orthogonal vectors are
  independent.
* `ProbabilityTheory.stdGaussian_map_inner_prod`: the joint law of projections onto orthogonal
  vectors.
* `ProbabilityTheory.stdGaussian_inner_mem_le`, `ProbabilityTheory.stdGaussian_le_abs_inner_le`:
  window and tail bounds for a projection.
* `ProbabilityTheory.measurePreserving_toLp_pi_gaussianReal`: independent standard Gaussian
  coordinates form a standard Gaussian vector of `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.pi_gaussianReal_map_dotProduct`,
  `ProbabilityTheory.pi_gaussianReal_map_dotProduct_eq_map_const_mul`: the law of a projection of
  independent standard Gaussian coordinates.
* `ProbabilityTheory.sqrt_dotProduct_self_eq_norm`, `ProbabilityTheory.sqrt_dotProduct_self_pos`:
  `√(a ⬝ᵥ a)` is the Euclidean norm of `a`, positive for `a ≠ 0`.
* `ProbabilityTheory.measureReal_pi_gaussianReal_eq`: the product measure of standard Gaussians
  carries events to the standard Gaussian measure on `EuclideanSpace ℝ ι`.
* `Cslib.ForMathlib.ProbabilityTheory.measurePreserving_rot_prod_gaussianReal`,
  `Cslib.ForMathlib.ProbabilityTheory.gaussianReal_prod_map_rot`: rotational invariance of 2D
  unit-variance Gaussian products.
* `Cslib.ForMathlib.ProbabilityTheory.integrable_norm_pow_stdGaussian`,
  `Cslib.ForMathlib.ProbabilityTheory.stdGaussian_inner_unit_moments`,
  `Cslib.ForMathlib.ProbabilityTheory.stdGaussian_norm_sq_moments`: norm-power integrability,
  unit-direction moments, and squared-norm moments of `stdGaussian`.
-/

public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The law of a projection.** Under the standard Gaussian measure, `⟪u, ·⟫` is a centered
Gaussian of variance `‖u‖ ^ 2`. -/
theorem stdGaussian_map_inner (u : E) :
    (stdGaussian E).map (fun x => ⟪u, x⟫) = gaussianReal 0 (‖u‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm,
    Real.toNNReal_pow (norm_nonneg u), norm_toNNReal] at h
  exact h

/-- Under `stdGaussian E`, a unit vector projects to `gaussianReal 0 1`. -/
theorem stdGaussian_map_inner_unit {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun x => ⟪u, x⟫) = gaussianReal 0 1 := by
  have hn : ‖u‖₊ = 1 := NNReal.eq hu
  simp [stdGaussian_map_inner, hn]

/-- **Orthogonal projections are independent.** Under the standard Gaussian measure, `⟪u, ·⟫`
and `⟪v, ·⟫` are jointly Gaussian with covariance `⟪u, v⟫`, so they are independent when `u` and
`v` are orthogonal. -/
theorem indepFun_inner_stdGaussian {u v : E} (huv : ⟪u, v⟫ = 0) :
    IndepFun (fun x => ⟪u, x⟫) (fun x => ⟪v, x⟫) (stdGaussian E) := by
  have hlaw : HasGaussianLaw (fun x => (innerSL ℝ u x, innerSL ℝ v x)) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ u).prod (innerSL ℝ v))
  have hcov : cov[innerSL ℝ u, innerSL ℝ v; stdGaussian E] = 0 := by
    have h := covarianceBilin_apply_eq_cov (μ := stdGaussian E) IsGaussian.memLp_two_id u v
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply ℝ] at h
    exact h.symm.trans huv
  exact hlaw.indepFun_of_covariance_eq_zero hcov

/-- The joint law of the projections onto orthogonal vectors `u` and `v` is the product of
centered Gaussians of variances `‖u‖ ^ 2` and `‖v‖ ^ 2`. -/
theorem stdGaussian_map_inner_prod {u v : E} (huv : ⟪u, v⟫ = 0) :
    (stdGaussian E).map (fun x => (⟪u, x⟫, ⟪v, x⟫)) =
      (gaussianReal 0 (‖u‖₊ ^ 2)).prod (gaussianReal 0 (‖v‖₊ ^ 2)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1
      (indepFun_inner_stdGaussian huv), stdGaussian_map_inner, stdGaussian_map_inner]

/-- **Window bound.** The projection of a standard Gaussian vector onto a nonzero vector `u` lands
in a measurable set `s` with probability at most `volume s / (√(2π) ‖u‖)`. -/
theorem stdGaussian_inner_mem_le {u : E} (hu : u ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) :
    stdGaussian E {x | ⟪u, x⟫ ∈ s} ≤ ENNReal.ofReal (√(2 * Real.pi) * ‖u‖)⁻¹ * volume s := by
  have hv : ‖u‖₊ ^ 2 ≠ 0 := pow_ne_zero 2 (nnNorm_ne_zero_iff.2 hu)
  have h := gaussianReal_le_ofReal_mul_volume 0 hv s
  rw [← stdGaussian_map_inner, Measure.map_apply (by fun_prop) hs, NNReal.coe_pow, coe_nnNorm,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)] at h
  exact h

/-- **Tail bound.** The projection of a standard Gaussian vector onto `u` has absolute value at
least `c > 0` with probability at most `‖u‖ ^ 2 / c ^ 2`. -/
theorem stdGaussian_le_abs_inner_le (u : E) {c : ℝ} (hc : 0 < c) :
    stdGaussian E {x | c ≤ |⟪u, x⟫|} ≤ ENNReal.ofReal (‖u‖ ^ 2 / c ^ 2) := by
  have h := gaussianReal_meas_ge_le 0 (‖u‖₊ ^ 2) hc
  rw [← stdGaussian_map_inner, Measure.map_apply (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop)), NNReal.coe_pow, coe_nnNorm] at h
  simp only [sub_zero] at h
  exact h

/-- Independent standard Gaussian coordinates form a standard Gaussian vector of
`EuclideanSpace ℝ ι`. -/
theorem measurePreserving_toLp_pi_gaussianReal (ι : Type*) [Fintype ι] :
    MeasurePreserving (WithLp.toLp 2) (Measure.pi fun _ : ι => gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

/-- Projection of independent standard Gaussian coordinates along a unit vector preserves the
standard Gaussian law. -/
theorem measurePreserving_inner_toLp_pi_gaussianReal_of_norm_eq_one {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun ω : ι → ℝ => ⟪u, WithLp.toLp 2 ω⟫)
      (Measure.pi fun _ : ι => gaussianReal 0 1) (gaussianReal 0 1) :=
  MeasurePreserving.comp ⟨by fun_prop, stdGaussian_map_inner_unit hu⟩
    (measurePreserving_toLp_pi_gaussianReal ι)

/-- Under independent standard Gaussian coordinates, the projection `a ⬝ᵥ ·` is a centered
Gaussian of variance `‖WithLp.toLp 2 a‖ ^ 2`, the squared Euclidean norm of `a` (the plain
`‖a‖` on `ι → ℝ` is the sup norm). -/
theorem pi_gaussianReal_map_dotProduct {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (a ⬝ᵥ ·) =
      gaussianReal 0 (‖WithLp.toLp 2 a‖₊ ^ 2) := by
  have h : (a ⬝ᵥ ·) = (fun x : EuclideanSpace ℝ ι => ⟪WithLp.toLp 2 a, x⟫) ∘ WithLp.toLp 2 := by
    funext z
    simp only [Function.comp_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
      dotProduct_comm]
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_toLp_pi_gaussianReal ι).map_eq, stdGaussian_map_inner]

/-- The square root of `a ⬝ᵥ a` is the Euclidean norm of `a` (the plain `‖a‖` on `ι → ℝ` is the
sup norm). -/
theorem sqrt_dotProduct_self_eq_norm {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    √(a ⬝ᵥ a) = ‖WithLp.toLp 2 a‖ := by
  rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp, star_trivial]

/-- The Euclidean norm `√(a ⬝ᵥ a)` of a nonzero `a` is positive. -/
theorem sqrt_dotProduct_self_pos {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : a ≠ 0) :
    0 < √(a ⬝ᵥ a) :=
  Real.sqrt_pos.2 (by simpa using Matrix.dotProduct_self_star_pos_iff.2 ha)

/-- Under independent standard Gaussian coordinates, the projection `a ⬝ᵥ ·` is a standard
Gaussian scaled by the Euclidean norm `√(a ⬝ᵥ a)`. -/
theorem pi_gaussianReal_map_dotProduct_eq_map_const_mul {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (a ⬝ᵥ ·) =
      (gaussianReal 0 1).map (√(a ⬝ᵥ a) * ·) := by
  rw [pi_gaussianReal_map_dotProduct, gaussianReal_map_const_mul, mul_zero, mul_one,
    sqrt_dotProduct_self_eq_norm]
  congr 1

/-- The product of standard Gaussians on `ι → ℝ` carries an event to the same event under the
standard Gaussian measure of `EuclideanSpace ℝ ι`. -/
theorem measureReal_pi_gaussianReal_eq {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {ω | WithLp.toLp 2 ω ∈ s} =
      (stdGaussian (EuclideanSpace ℝ ι)).real s :=
  (measurePreserving_toLp_pi_gaussianReal ι).measureReal_preimage hs.nullMeasurableSet

end ProbabilityTheory

open ProbabilityTheory

namespace Cslib.ForMathlib.ProbabilityTheory

/-- **2D rotational invariance of standard Gaussians.** Any planar rotation
`(x, y) ↦ (c * x + s * y, -s * x + c * y)` with `c ^ 2 + s ^ 2 = 1` preserves
`(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem measurePreserving_rot_prod_gaussianReal {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => (c * p.1 + s * p.2, -s * p.1 + c * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, s]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-s, c]
  have huv : ⟪u, v⟫ = 0 := by
    simp only [u, v, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hu : ‖u‖₊ ^ 2 = 1 := NNReal.eq <| by
    simp only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_one, ← real_inner_self_eq_norm_sq, u,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hv : ‖v‖₊ ^ 2 = 1 := NNReal.eq <| by
    simp only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_one, ← real_inner_self_eq_norm_sq, v,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have mp3 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) => (⟪u, x⟫, ⟪v, x⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, by rw [stdGaussian_map_inner_prod huv, hu, hv]⟩
  convert mp3.comp ((measurePreserving_toLp_pi_gaussianReal (Fin 2)).comp
    (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).symm) using 1
  funext p
  ext <;>
    simp [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      MeasurableEquiv.piFinTwo, mul_comm]

/-- **Rotational invariance of shifted 2D unit-variance Gaussians.** An orthogonal rotation
`(x, y) ↦ (c * x + s * y, -s * x + c * y)` with `c ^ 2 + s ^ 2 = 1` pushes
`𝒩(a, 1) × 𝒩(b, 1)` forward to `𝒩(c * a + s * b, 1) × 𝒩(-s * a + c * b, 1)`. -/
theorem gaussianReal_prod_map_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b : ℝ) :
    ((gaussianReal a 1).prod (gaussianReal b 1)).map
        (fun p : ℝ × ℝ => (c * p.1 + s * p.2, -s * p.1 + c * p.2)) =
      (gaussianReal (c * a + s * b) 1).prod (gaussianReal (-s * a + c * b) 1) := by
  let rotFn : ℝ × ℝ → ℝ × ℝ := fun p => (c * p.1 + s * p.2, -s * p.1 + c * p.2)
  have hrot_m : Measurable rotFn := by
    unfold rotFn
    fun_prop
  have hshift : ∀ u v : ℝ, (gaussianReal u 1).prod (gaussianReal v 1) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map (· + u) (· + v)) := fun u v => by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_add_const,
      gaussianReal_map_add_const, zero_add, zero_add]
  calc ((gaussianReal a 1).prod (gaussianReal b 1)).map rotFn
      = (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (Prod.map (· + a) (· + b))).map rotFn := by rw [hshift a b]
    _ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (rotFn ∘ Prod.map (· + a) (· + b)) := Measure.map_map hrot_m (by fun_prop)
    _ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (Prod.map (· + (c * a + s * b)) (· + (-s * a + c * b)) ∘ rotFn) := by
        congr 1
        funext ⟨x, y⟩
        simp only [Function.comp_apply, Prod.map_apply, rotFn]
        ext <;> ring
    _ = (((gaussianReal 0 1).prod (gaussianReal 0 1)).map rotFn).map
          (Prod.map (· + (c * a + s * b)) (· + (-s * a + c * b))) :=
        (Measure.map_map (by fun_prop) hrot_m).symm
    _ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (Prod.map (· + (c * a + s * b)) (· + (-s * a + c * b))) := by
        rw [(measurePreserving_rot_prod_gaussianReal hcs).map_eq]
    _ = (gaussianReal (c * a + s * b) 1).prod (gaussianReal (-s * a + c * b) 1) :=
        (hshift _ _).symm

/-- Every nonnegative integer power `‖g‖ ^ k` is integrable under `stdGaussian E`. -/
theorem integrable_norm_pow_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) : Integrable (fun g : E => ‖g‖ ^ k) (stdGaussian E) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (IsGaussian.memLp_id (stdGaussian E) (k : ENNReal) (by simp)).integrable_norm_pow
      (Nat.cast_ne_zero.mpr hk)

/-- Standard Gaussian directional moments on `E`: for every unit vector `u` (`‖u‖ = 1`),
`g ↦ ⟪u, g⟫` lies in `L²(stdGaussian E)` with `E[⟪u, g⟫] = 0` and `E[⟪u, g⟫²] = 1`. -/
theorem stdGaussian_inner_unit_moments {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    MemLp (fun g : E => ⟪u, g⟫) 2 (stdGaussian E) ∧
    (∫ g : E, ⟪u, g⟫ ∂stdGaussian E = 0) ∧
    (∫ g : E, ⟪u, g⟫ ^ 2 ∂stdGaussian E = 1) := by
  have hproj : MeasurePreserving (fun g : E => ⟪u, g⟫) (stdGaussian E) (gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_unit hu⟩
  refine ⟨by simpa [Function.comp_def] using
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).comp_measurePreserving hproj,
    (integral_map hproj.aemeasurable (f := id) (by fun_prop)).symm.trans (by
      rw [hproj.map_eq]
      simp),
    (integral_map hproj.aemeasurable (f := fun t : ℝ => t ^ 2) (by fun_prop)).symm.trans (by
      rw [hproj.map_eq, integral_sq_gaussianReal])⟩

/-- First, second, and centered squared moments of `‖u‖² / d` under
`stdGaussian (EuclideanSpace ℝ (Fin d))` (`1 ≤ d`): `E[‖u‖²] = d`, `E[‖u‖² / d - 1] = 0`, and
`E[(‖u‖² / d - 1)²] = 2 / d`. -/
theorem stdGaussian_norm_sq_moments {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) => ‖u‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    (∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (d : ℝ)) ∧
    Integrable (fun u : EuclideanSpace ℝ (Fin d) => ‖u‖ ^ 2 / (d : ℝ) - 1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    (∫ u : EuclideanSpace ℝ (Fin d), (‖u‖ ^ 2 / (d : ℝ) - 1)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0) ∧
    Integrable (fun u : EuclideanSpace ℝ (Fin d) => (‖u‖ ^ 2 / (d : ℝ) - 1) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    (∫ u : EuclideanSpace ℝ (Fin d), (‖u‖ ^ 2 / (d : ℝ) - 1) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 2 / (d : ℝ)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h2i := integrable_norm_pow_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 2
  have h4i := integrable_norm_pow_stdGaussian (E := EuclideanSpace ℝ (Fin d)) 4
  have hnorm (u : EuclideanSpace ℝ (Fin d)) : ‖u‖ ^ 2 = ∑ i : Fin d, ⟪e i, u⟫ ^ 2 := by
    simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.real_norm_sq_eq]
  have h4i1 : Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  have hmp (i : Fin d) : MeasurePreserving (fun u => ⟪e i, u⟫) μ (gaussianReal 0 1) :=
    ⟨by fun_prop, stdGaussian_map_inner_unit (by simp [e])⟩
  have hci (i : Fin d) := stdGaussian_inner_unit_moments (u := e i) (by simp [e])
  have h2 : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 ∂μ = (d : ℝ) := by
    simp_rw [hnorm]
    rw [integral_finsetSum _ fun i _ => (hci i).1.integrable_sq]
    simp [fun i => (hci i).2.2]
  have hprod_int (i j : Fin d) :
      Integrable (fun u : EuclideanSpace ℝ (Fin d) => ⟪e i, u⟫ ^ 2 * ⟪e j, u⟫ ^ 2) μ :=
    (((hmp i).integrable_comp_of_integrable h4i1).add
      ((hmp j).integrable_comp_of_integrable h4i1)).mono' (by fun_prop) (ae_of_all _ fun u => by
        dsimp only [Pi.add_apply, Function.comp_apply]
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (⟪e i, u⟫ ^ 2 - ⟪e j, u⟫ ^ 2)])
  have h4 : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 4 ∂μ = (d : ℝ) * ((d : ℝ) + 2) := by
    rw [show (fun u : EuclideanSpace ℝ (Fin d) => ‖u‖ ^ 4) =
        fun u => ∑ i : Fin d, ∑ j : Fin d, ⟪e i, u⟫ ^ 2 * ⟪e j, u⟫ ^ 2 from funext fun u => by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hnorm, sq, Finset.sum_mul_sum],
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
    trans ∑ i : Fin d, ∑ j : Fin d, (1 + if j = i then (2 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hprod_int i j).trans
        (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hji : j = i
      · subst hji
        simpa [show ∀ t : ℝ, t ^ 2 * t ^ 2 = t ^ 4 from fun _ => by ring] using
          ((integral_map (hmp j).aemeasurable (f := fun t : ℝ => t ^ 4) (by fun_prop)).symm.trans
            (by rw [(hmp j).map_eq, integral_pow_four_gaussianReal])).trans (by norm_num)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hji), add_zero,
          ← integral_map (φ := fun u => (⟪e i, u⟫, ⟪e j, u⟫))
            (f := fun p : ℝ × ℝ => p.1 ^ 2 * p.2 ^ 2) (by fun_prop) (by fun_prop),
          stdGaussian_map_inner_prod (by simp [e, EuclideanSpace.inner_single_left, hji]),
          show ‖e i‖₊ ^ 2 = 1 by simp [e], show ‖e j‖₊ ^ 2 = 1 by simp [e],
          integral_prod_mul (f := fun t : ℝ => t ^ 2) (g := fun t : ℝ => t ^ 2),
          integral_sq_gaussianReal, mul_one]
    · simp [Finset.sum_add_distrib, mul_add]
  have hsubi : Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
      ‖u‖ ^ 4 / (d : ℝ) ^ 2 - 2 / (d : ℝ) * ‖u‖ ^ 2) μ := (h4i.div_const _).sub (h2i.const_mul _)
  have hexp : (fun u : EuclideanSpace ℝ (Fin d) => (‖u‖ ^ 2 / (d : ℝ) - 1) ^ 2) =
      fun u => ‖u‖ ^ 4 / (d : ℝ) ^ 2 - 2 / (d : ℝ) * ‖u‖ ^ 2 + 1 := funext fun _ => by ring
  refine ⟨by simpa only [pow_one] using integrable_norm_pow_stdGaussian (E := _) 1,
    h2, (h2i.div_const _).sub (integrable_const 1), by
      rw [integral_sub (h2i.div_const _) (integrable_const 1), integral_div, h2, div_self hd0]
      simp,
    hexp ▸ hsubi.add (integrable_const 1), by
      rw [hexp, integral_add hsubi (integrable_const 1),
        integral_sub (h4i.div_const _) (h2i.const_mul _), integral_div, integral_const_mul, h4, h2]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      field_simp [hd0]
      ring⟩

end Cslib.ForMathlib.ProbabilityTheory
