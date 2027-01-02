/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Transformers.GLPR.Energy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
import CslibFrontier.Foundations.Analysis.Calculus.SecondDerivTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict-saddle landscape analysis of spherical self-attention on `(S^{d-1})^n`

Formalizes the product-sphere Riemannian calculus, explicit interaction Hessian, global-maximum
characterization, and benign strict-saddle landscape for `d ≥ 3` of the pairwise interaction
energy `interactionEnergy g` and softmax self-attention energy `saEnergy β` on `(S^{d-1})^n`,
following the setting of Geshkovski, Letrouit, Polyanskiy, and Rigollet [Geshkovski2025] (no
specific theorem number or locator claimed):

* **Product-sphere calculus and second variation:** coordinatewise Euclidean gradient
  `euclidGrad`, spherical gradient `sphericalGrad`, Riemannian Hessian `sphericalHess`, criticality
  `IsSphericalCrit`, strict-saddle predicate `IsStrictSaddle`, spherical geodesics
  `sphereGeodesic`, exact second variation `second_deriv_energy_sphereGeodesic`, and the local
  maximum optimality test `isSphericalCrit_and_not_isStrictSaddle_of_isLocalMaxOn`.
* **Interaction energy Hessian and maximizers:** exact Euclidean gradient
  `euclidGrad_interactionEnergy`, first-order criticality characterization
  `isSphericalCrit_interactionEnergy_iff`, explicit Riemannian Hessian
  `sphericalHess_interactionEnergy`, and global-maximum consensus characterizations
  `interactionEnergy_eq_max_iff_consensus` and `saEnergy_eq_max_iff_consensus`.
* **Benign landscape for `d ≥ 3`:** for every `d ≥ 3` and every `C²` potential with `g' > 0` and
  `g'' ≥ 0` on `[-1, 1]`, every non-consensus spherical critical point is a strict saddle
  (`interactionEnergy_strict_saddle_dim_ge_three`), specialized to `saEnergy β` for all `β > 0`
  (`saEnergy_strict_saddle_dim_ge_three`, `saEnergy_localMax_is_consensus_dim_ge_three`).

## References

* [B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on
  Transformers*][Geshkovski2025], Bull. AMS 62(3), 427–479.
-/

public noncomputable section

namespace Cslib.MachineLearning.Transformers.GLPR

open Cslib.ForMathlib Filter Set
open scoped RealInnerProductSpace BigOperators Topology

/-! ### Product-sphere calculus and geodesic second variation -/

private def singleCoordCLM (n d : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (LinearMap.single ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) i).toContinuousLinearMap

private def gradExtractCLM (n d : ℕ) (i : Fin n) :
    ((Fin n → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L =>
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (L.comp (singleCoordCLM n d i))
      map_add' := fun _ _ => by rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun _ _ => by
        simp only [RingHom.id_apply, ContinuousLinearMap.smul_comp, map_smul] }

private lemma inner_gradExtractCLM {n d : ℕ} (i : Fin n)
    (L : (Fin n → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪gradExtractCLM n d i L, u⟫ = L (Pi.single i u) := by
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (L.comp (singleCoordCLM n d i)), u⟫ = L (Pi.single i u)
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

private lemma sum_pi_single_eq {n d : ℕ} (h : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin n, Pi.single (M := fun _ : Fin n => EuclideanSpace ℝ (Fin d)) i (h i)) = h := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Coordinatewise Euclidean gradient of `E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ` at `x`. -/
def euclidGrad {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  gradExtractCLM n d i (fderiv ℝ E x)

/-- Product-sphere Riemannian gradient of `E` at `x`: `sphereProj (x i) (euclidGrad E x i)`. -/
def sphericalGrad {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  sphereProj (x i) (euclidGrad E x i)

/-- Defining formula for `sphericalGrad`. -/
theorem sphericalGrad_def {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    sphericalGrad E x i = sphereProj (x i) (euclidGrad E x i) := by
  rw [sphericalGrad]

/-- On the unit sphere, `sphericalGrad E x i` is tangent to `S^{d-1}` at `x i`. -/
theorem inner_sphericalGrad_self {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} (hxi : ‖x i‖ = 1) :
    ⟪x i, sphericalGrad E x i⟫ = 0 :=
  inner_sphereProj_self hxi (euclidGrad E x i)

/-- Riemannian Hessian bilinear form of `E` on `(S^{d-1})^n` at `x`:
`D²E(x)[v, w] - ∑ i, ⟪x i, euclidGrad E x i⟫ * ⟪v i, w i⟫`. -/
def sphericalHess {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x v w : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fderiv ℝ E) x v w -
    ∑ i : Fin n, ⟪x i, euclidGrad E x i⟫ * ⟪v i, w i⟫

/-- Defining formula for `sphericalHess`. -/
theorem sphericalHess_def {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    sphericalHess E x v w =
      fderiv ℝ (fderiv ℝ E) x v w -
        ∑ i : Fin n, ⟪x i, euclidGrad E x i⟫ * ⟪v i, w i⟫ := by
  rw [sphericalHess]

/-- `x` lies on `(S^{d-1})^n` and is a spherical critical point of `E`. -/
def IsSphericalCrit {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin n, ‖x i‖ = 1) ∧ ∀ i : Fin n, sphericalGrad E x i = 0

/-- Defining equivalence for `IsSphericalCrit`. -/
theorem isSphericalCrit_iff {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSphericalCrit E x ↔ (∀ i : Fin n, ‖x i‖ = 1) ∧ ∀ i : Fin n, sphericalGrad E x i = 0 := by
  rw [IsSphericalCrit]

/-- `x` is a strict saddle point (gradient-ascent convention) of `E` on `(S^{d-1})^n`: `x` is a
spherical critical point with strictly positive Riemannian Hessian along some tangent vector `v`. -/
def IsStrictSaddle {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSphericalCrit E x ∧
    ∃ v : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin n, ⟪x i, v i⟫ = 0) ∧ 0 < sphericalHess E x v v

/-- Defining equivalence for `IsStrictSaddle`. -/
theorem isStrictSaddle_iff {n d : ℕ} (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsStrictSaddle E x ↔
      IsSphericalCrit E x ∧
        ∃ v : Fin n → EuclideanSpace ℝ (Fin d),
          (∀ i : Fin n, ⟪x i, v i⟫ = 0) ∧ 0 < sphericalHess E x v v := by
  rw [IsStrictSaddle]

/-- `fderiv ℝ E x` is represented by `euclidGrad E x` under the sum of Euclidean inner products. -/
theorem fderiv_eq_sum_inner_euclidGrad {n d : ℕ}
    (E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x h : Fin n → EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ E x h = ∑ i : Fin n, ⟪euclidGrad E x i, h i⟫ := by
  simp only [euclidGrad, inner_gradExtractCLM]
  rw [← map_sum, sum_pi_single_eq]

/-- Uniqueness characterization of `euclidGrad E x`: if `fderiv ℝ E x v = ∑ i, ⟪g i, v i⟫` for all
`v`, then `euclidGrad E x i = g i`. -/
theorem euclidGrad_eq_of_forall_inner {n d : ℕ}
    {E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x g : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : ∀ v : Fin n → EuclideanSpace ℝ (Fin d),
      fderiv ℝ E x v = ∑ i : Fin n, ⟪g i, v i⟫) (i : Fin n) :
    euclidGrad E x i = g i := by
  refine ext_inner_right ℝ fun u => ?_
  rw [euclidGrad, inner_gradExtractCLM, h (Pi.single i u), Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For a `C²` energy `E` at `x`, `sphericalHess E x` is symmetric. -/
theorem sphericalHess_symm {n d : ℕ}
    {E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hE : ContDiffAt ℝ 2 E x)
    (v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    sphericalHess E x v w = sphericalHess E x w v := by
  unfold sphericalHess
  rw [hE.isSymmSndFDerivAt (by simp) v w]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (v i) (w i)]

/-- Product-sphere geodesic `t ↦ cos(t ‖v_i‖) x_i + (sin(t ‖v_i‖) / ‖v_i‖) v_i` starting at `x`
with initial velocity `v`. -/
def sphereGeodesic {n d : ℕ} (x v : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  Real.cos (t * ‖v i‖) • x i + (Real.sin (t * ‖v i‖) * ‖v i‖⁻¹) • v i

/-- Defining formula for `sphereGeodesic`. -/
theorem sphereGeodesic_def {n d : ℕ} (x v : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin n) :
    sphereGeodesic x v t i =
      Real.cos (t * ‖v i‖) • x i + (Real.sin (t * ‖v i‖) * ‖v i‖⁻¹) • v i := by
  rw [sphereGeodesic]

/-- At `t = 0`, `sphereGeodesic x v 0 = x`. -/
theorem sphereGeodesic_zero {n d : ℕ} (x v : Fin n → EuclideanSpace ℝ (Fin d)) :
    sphereGeodesic x v 0 = x := by
  funext i
  simp [sphereGeodesic]

/-- A spherical geodesic starting on `(S^{d-1})^n` with tangent velocity stays on `(S^{d-1})^n`. -/
theorem norm_sphereGeodesic {n d : ℕ} {x v : Fin n → EuclideanSpace ℝ (Fin d)}
    {i : Fin n} (hxi : ‖x i‖ = 1) (hvi : ⟪x i, v i⟫ = 0) (t : ℝ) :
    ‖sphereGeodesic x v t i‖ = 1 := by
  by_cases hv0 : v i = 0
  · simp [sphereGeodesic, hv0, hxi]
  · have hpos : 0 < ‖v i‖ := norm_pos_iff.mpr hv0
    have hsq : ‖sphereGeodesic x v t i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, sphereGeodesic]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hxi,
        real_inner_comm (x i) (v i), hvi]
      have h1 : Real.sin (t * ‖v i‖) * ‖v i‖⁻¹ *
          (Real.sin (t * ‖v i‖) * ‖v i‖⁻¹ * ‖v i‖ ^ 2) = Real.sin (t * ‖v i‖) ^ 2 := by
        field_simp [hpos.ne']
      nlinarith [Real.sin_sq_add_cos_sq (t * ‖v i‖)]
    nlinarith [norm_nonneg (sphereGeodesic x v t i)]

private def sphereGeodesicVel {n d : ℕ} (x v : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (-(‖v i‖ * Real.sin (t * ‖v i‖))) • x i + Real.cos (t * ‖v i‖) • v i

private lemma hasDerivAt_sphereGeodesic {n d : ℕ} (x v : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    HasDerivAt (sphereGeodesic x v) (sphereGeodesicVel x v t) t := by
  have h : ∀ i, HasDerivAt (fun s => sphereGeodesic x v s i) (sphereGeodesicVel x v t i) t := by
    intro i
    by_cases hvi : v i = 0
    · have hfun : (fun s => sphereGeodesic x v s i) = fun _ => x i := by
        funext s
        simp [sphereGeodesic, hvi]
      rw [hfun]
      simpa [sphereGeodesicVel, hvi] using hasDerivAt_const t (x i)
    · have hne : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr hvi
      have hlin : HasDerivAt (fun s : ℝ => s * ‖v i‖) ‖v i‖ t := by
        simpa using (hasDerivAt_id t).mul_const ‖v i‖
      have hc : HasDerivAt (fun s => Real.cos (s * ‖v i‖))
          (-(‖v i‖ * Real.sin (t * ‖v i‖))) t :=
        hlin.cos.congr_deriv (by ring)
      have hs : HasDerivAt (fun s => Real.sin (s * ‖v i‖) * ‖v i‖⁻¹)
          (Real.cos (t * ‖v i‖)) t :=
        (hlin.sin.mul_const ‖v i‖⁻¹).congr_deriv (by field_simp [hne])
      exact (hc.smul_const (x i)).add (hs.smul_const (v i))
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt using 1
  ext s i
  simp

private lemma hasDerivAt_sphereGeodesicVel_zero {n d : ℕ}
    (x v : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (sphereGeodesicVel x v) (fun i => (-(‖v i‖ ^ 2)) • x i) 0 := by
  have h : ∀ i, HasDerivAt (fun s => sphereGeodesicVel x v s i) ((-(‖v i‖ ^ 2)) • x i) 0 := by
    intro i
    have hlin : HasDerivAt (fun s : ℝ => s * ‖v i‖) ‖v i‖ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖v i‖
    have h1 : HasDerivAt (fun s => -(‖v i‖ * Real.sin (s * ‖v i‖))) (-(‖v i‖ ^ 2)) 0 :=
      ((hlin.sin.const_mul ‖v i‖).neg).congr_deriv (by simp [sq])
    have h2 : HasDerivAt (fun s => Real.cos (s * ‖v i‖)) 0 0 :=
      hlin.cos.congr_deriv (by simp)
    exact ((h1.smul_const (x i)).add (h2.smul_const (v i))).congr_deriv (by simp)
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt using 1
  ext s i
  simp

/-- **First and second variation along a spherical geodesic:** if `E` is `C²` at `x`, then
`t ↦ E (sphereGeodesic x v t)` has first derivative `fderiv ℝ E x v` and second derivative
`sphericalHess E x v v` at `t = 0`. -/
theorem second_deriv_energy_sphereGeodesic {n d : ℕ}
    {E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hE : ContDiffAt ℝ 2 E x) :
    (∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s => E (sphereGeodesic x v s)) t) ∧
    HasDerivAt (fun s => E (sphereGeodesic x v s)) (fderiv ℝ E x v) 0 ∧
    HasDerivAt (deriv (fun s => E (sphereGeodesic x v s))) (sphericalHess E x v v) 0 := by
  let γ := sphereGeodesic x v
  let γ' := sphereGeodesicVel x v
  have hγ0 : γ 0 = x := sphereGeodesic_zero x v
  have hγ'0 : γ' 0 = v := by
    funext i
    simp [γ', sphereGeodesicVel]
  have hγ_cont : ContinuousAt γ 0 := (hasDerivAt_sphereGeodesic x v 0).continuousAt
  obtain ⟨U, hUx, hEU⟩ := hE.contDiffOn (m := 2) le_rfl (by simp)
  have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ E y := by
    filter_upwards [interior_mem_nhds.mpr hUx] with y hy
    exact (hEU.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).differentiableAt (by simp)
  have hfirst : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => E (γ s)) (fderiv ℝ E (γ t) (γ' t)) t := by
    have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ E (γ t) :=
      hγ_cont.tendsto.eventually (by rwa [hγ0])
    filter_upwards [hpre] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sphereGeodesic x v t)
  have hfd_d : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) x) (γ 0) := by
    rw [hγ0]
    exact ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasDerivAt (fun t => fderiv ℝ E (γ t)) (fderiv ℝ (fderiv ℝ E) x v) 0 := by
    have hc := hfd_d.comp_hasDerivAt 0 (hasDerivAt_sphereGeodesic x v 0)
    change HasDerivAt (fun t => fderiv ℝ E (γ t)) (fderiv ℝ (fderiv ℝ E) x (γ' 0)) 0 at hc
    rwa [hγ'0] at hc
  have happ : HasDerivAt (fun t => fderiv ℝ E (γ t) (γ' t)) (sphericalHess E x v v) 0 := by
    refine (hL.clm_apply (hasDerivAt_sphereGeodesicVel_zero x v)).congr_deriv ?_
    rw [hγ0, show sphereGeodesicVel x v 0 = v from hγ'0, sphericalHess,
      fderiv_eq_sum_inner_euclidGrad E x]
    have hsum : ∑ i : Fin n, ⟪euclidGrad E x i, (-(‖v i‖ ^ 2)) • x i⟫ =
        -(∑ i : Fin n, ⟪x i, euclidGrad E x i⟫ * ⟪v i, v i⟫) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (x i) (euclidGrad E x i)]
      ring
    rw [hsum]
    ring
  refine ⟨hfirst.mono fun _ ht => ht.differentiableAt, ?_, ?_⟩
  · have h0 := hfirst.self_of_nhds
    rwa [hγ0, hγ'0] at h0
  · exact happ.congr_of_eventuallyEq (hfirst.mono fun _ ht => ht.deriv)

/-- Every local maximizer of a `C²` energy `E` on `(S^{d-1})^n` is a spherical critical point
and is not a strict saddle. -/
theorem isSphericalCrit_and_not_isStrictSaddle_of_isLocalMaxOn {n d : ℕ}
    {E : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ = 1) (hE : ContDiffAt ℝ 2 E x)
    (hmax : IsLocalMaxOn E {z | ∀ i, ‖z i‖ = 1} x) :
    IsSphericalCrit E x ∧ ¬ IsStrictSaddle E x := by
  have htest : ∀ v : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, ⟪x i, v i⟫ = 0) →
      fderiv ℝ E x v = 0 ∧ sphericalHess E x v v ≤ 0 := by
    intro v hv
    have hγ_tend : Tendsto (sphereGeodesic x v) (𝓝 0) (𝓝[{z | ∀ i, ‖z i‖ = 1}] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [sphereGeodesic_zero] using (hasDerivAt_sphereGeodesic x v 0).continuousAt.tendsto
      · exact Eventually.of_forall fun t i => norm_sphereGeodesic (hx i) (hv i) t
    have hlmax : IsLocalMax (fun t => E (sphereGeodesic x v t)) 0 := by
      simpa [IsLocalMax, IsMaxFilter, sphereGeodesic_zero] using hγ_tend.eventually hmax
    obtain ⟨_, h1, h2⟩ := second_deriv_energy_sphereGeodesic (v := v) hE
    exact ⟨hlmax.hasDerivAt_eq_zero h1,
      h2.deriv ▸ second_deriv_nonpos_of_isLocalMax h1.continuousAt hlmax⟩
  have hcrit : IsSphericalCrit E x := by
    refine ⟨hx, fun i => ?_⟩
    have htan : ∀ j, ⟪x j, sphericalGrad E x j⟫ = 0 :=
      fun j => inner_sphereProj_self (hx j) (euclidGrad E x j)
    have h0 := (htest (sphericalGrad E x) htan).1
    rw [fderiv_eq_sum_inner_euclidGrad] at h0
    have hrew : (∑ j : Fin n, ⟪euclidGrad E x j, sphericalGrad E x j⟫) =
        ∑ j : Fin n, ‖sphericalGrad E x j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm, sphericalGrad, inner_sphereProj_eq_norm_sq (hx j)]
    rw [hrew] at h0
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0 i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  refine ⟨hcrit, ?_⟩
  rintro ⟨_, v, hv, hpos⟩
  exact not_lt_of_ge (htest v hv).2 hpos

/-! ### Pairwise interaction energy gradient, Hessian, and maximizers -/

private lemma interactionEnergy_eq_fin (n d : ℕ) (g : ℝ → ℝ) :
    interactionEnergy (E := EuclideanSpace ℝ (Fin d)) (ι := Fin n) g =
      fun y => (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, g ⟪y i, y j⟫ := by
  funext y
  simp [interactionEnergy_def]

private lemma contDiffAt_interactionEnergy {n d : ℕ} {g : ℝ → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i j : Fin n, ContDiffAt ℝ 2 g ⟪x i, x j⟫) :
    ContDiffAt ℝ 2 (interactionEnergy g) x := by
  rw [interactionEnergy_eq_fin]
  refine contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_)
  exact (hg i j).comp x
    ((contDiff_apply ℝ _ i).contDiffAt.inner ℝ (contDiff_apply ℝ _ j).contDiffAt)

private lemma hasFDerivAt_interactionEnergy {n d : ℕ} {g g' : ℝ → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i j : Fin n, HasDerivAt g (g' ⟪x i, x j⟫) ⟪x i, x j⟫) :
    HasFDerivAt (interactionEnergy g)
      (((n : ℝ) ^ 2)⁻¹ • ∑ i : Fin n,
        (innerSL ℝ (∑ j : Fin n, g' ⟪x i, x j⟫ • x j)).comp (ContinuousLinearMap.proj i)) x := by
  rw [interactionEnergy_eq_fin]
  have hpair (i j : Fin n) :
      HasFDerivAt (fun y : Fin n → EuclideanSpace ℝ (Fin d) => g ⟪y i, y j⟫)
        (g' ⟪x i, x j⟫ • ((fderivInnerCLM ℝ (x i, x j)).comp
          ((ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj j)))) x :=
    (hg i j).comp_hasFDerivAt x
      (((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)).inner ℝ
        ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt (x := x)))
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hpair i j).const_mul (2 * (n : ℝ) ^ 2)⁻¹
  refine hsum.congr_fderiv ?_
  ext v
  simp only [mul_inv_rev, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, fderivInnerCLM_apply,
    smul_eq_mul, map_sum, map_smul, coe_innerSL_apply]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, g' ⟪x i, x j⟫ * ⟪x i, v j⟫) =
        ∑ i : Fin n, ∑ j : Fin n, g' ⟪x i, x j⟫ * ⟪v i, x j⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (x j) (x i), real_inner_comm (x j) (v i)]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, g' ⟪x i, x j⟫ * (⟪x i, v j⟫ + ⟪v i, x j⟫)) =
        2 * ∑ i : Fin n, ⟪∑ j : Fin n, g' ⟪x i, x j⟫ • x j, v i⟫ := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hswap, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_comm (x j) (v i)]
  rw [hsplit]
  simp only [sum_inner, real_inner_smul_left]
  ring

/-- Exact coordinatewise Euclidean gradient of `interactionEnergy g`. -/
theorem euclidGrad_interactionEnergy {n d : ℕ} {g g' : ℝ → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i j : Fin n, HasDerivAt g (g' ⟪x i, x j⟫) ⟪x i, x j⟫) (i : Fin n) :
    euclidGrad (interactionEnergy g) x i =
      ((n : ℝ) ^ 2)⁻¹ • ∑ j : Fin n, g' ⟪x i, x j⟫ • x j := by
  refine euclidGrad_eq_of_forall_inner
    (g := fun k => ((n : ℝ) ^ 2)⁻¹ • ∑ j : Fin n, g' ⟪x k, x j⟫ • x j) (fun v => ?_) i
  rw [(hasFDerivAt_interactionEnergy hg).fderiv]
  simp [Finset.mul_sum, sum_inner, real_inner_smul_left]

/-- First-order criticality equation for `interactionEnergy g` on `(S^{d-1})^n`. -/
theorem isSphericalCrit_interactionEnergy_iff {n d : ℕ} {g : ℝ → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ g s) :
    IsSphericalCrit (interactionEnergy g) x ↔
      (∀ i, ‖x i‖ = 1) ∧
        ∀ i : Fin n,
          ∑ j : Fin n, deriv g ⟪x i, x j⟫ • x j =
            (∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪x i, x j⟫) • x i := by
  constructor
  · rintro ⟨hx, h0⟩
    refine ⟨hx, fun i => ?_⟩
    have hi := h0 i
    rw [sphericalGrad, euclidGrad_interactionEnergy (g' := deriv g)
      (fun a b => (hg _ (real_inner_mem_Icc_of_norm_eq_one (hx a) (hx b))).hasDerivAt) i,
      sphereProj_smul] at hi
    have hn2 : ((n : ℝ) ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr i.pos.ne'))
    have hsp : sphereProj (x i) (∑ j : Fin n, deriv g ⟪x i, x j⟫ • x j) = 0 :=
      (smul_eq_zero.mp hi).resolve_left hn2
    simpa only [inner_sum, real_inner_smul_right] using sub_eq_zero.mp hsp
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun i => ?_⟩
    rw [sphericalGrad, euclidGrad_interactionEnergy (g' := deriv g)
      (fun a b => (hg _ (real_inner_mem_Icc_of_norm_eq_one (hx a) (hx b))).hasDerivAt) i,
      sphereProj_smul, sphereProj, inner_sum]
    simp only [real_inner_smul_right]
    rw [heq i, sub_self, smul_zero]

private lemma sum_symm_mul_add_eq_half_sq {n : ℕ} {c a : Fin n → Fin n → ℝ}
    (hc : ∀ i j, c i j = c j i) :
    (∑ i : Fin n, ∑ j : Fin n, c i j * (a i j + a j i) * a j i) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c i j * (a i j + a j i) ^ 2 := by
  have hswap : (∑ i : Fin n, ∑ j : Fin n, c i j * (a i j + a j i) * a j i) =
      ∑ i : Fin n, ∑ j : Fin n, c i j * (a i j + a j i) * a i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hc j i]
    ring
  have hadd : 2 * (∑ i : Fin n, ∑ j : Fin n, c i j * (a i j + a j i) * a j i) =
      ∑ i : Fin n, ∑ j : Fin n, c i j * (a i j + a j i) ^ 2 := by
    rw [two_mul]
    conv_lhs =>
      arg 1
      rw [hswap]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma hasDerivAt_pair_line {d : ℕ} {g : ℝ → ℝ}
    {xi xj vi vj : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffAt ℝ 2 g ⟪xi, xj⟫) :
    HasDerivAt
      (fun t : ℝ => deriv g ⟪xi + t • vi, xj + t • vj⟫ * ⟪xj + t • vj, vi⟫)
      (deriv (deriv g) ⟪xi, xj⟫ * (⟪xi, vj⟫ + ⟪vi, xj⟫) * ⟪xj, vi⟫ +
        deriv g ⟪xi, xj⟫ * ⟪vj, vi⟫) 0 := by
  have hli : HasDerivAt (fun t : ℝ => xi + t • vi) vi 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const vi).const_add xi).congr_deriv (one_smul ℝ vi)
  have hlj : HasDerivAt (fun t : ℝ => xj + t • vj) vj 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const vj).const_add xj).congr_deriv (one_smul ℝ vj)
  have hin : HasDerivAt (fun t : ℝ => ⟪xi + t • vi, xj + t • vj⟫) (⟪xi, vj⟫ + ⟪vi, xj⟫) 0 :=
    (hli.inner ℝ hlj).congr_deriv (by simp)
  have hdg : HasDerivAt (deriv g) (deriv (deriv g) ⟪xi, xj⟫)
      ⟪xi + (0 : ℝ) • vi, xj + (0 : ℝ) • vj⟫ := by
    simpa only [zero_smul, add_zero] using
      ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => ⟪xj + t • vj, vi⟫) ⟪vj, vi⟫ 0 :=
    (hlj.inner ℝ (hasDerivAt_const 0 vi)).congr_deriv (by simp)
  simpa only [Function.comp_def, zero_smul, add_zero] using (hdg.comp 0 hin).fun_mul h2

/-- **Explicit Riemannian Hessian quadratic form of `interactionEnergy g`** on `(S^{d-1})^n`. -/
theorem sphericalHess_interactionEnergy {n d : ℕ} {g : ℝ → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i j : Fin n, ContDiffAt ℝ 2 g ⟪x i, x j⟫)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    sphericalHess (interactionEnergy g) x v v =
      ((n : ℝ) ^ 2)⁻¹ *
        ((∑ i : Fin n, ∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪v i, v j⟫) -
         (∑ i : Fin n, (∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪x i, x j⟫) * ‖v i‖ ^ 2) +
         (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
           deriv (deriv g) ⟪x i, x j⟫ * (⟪x i, v j⟫ + ⟪v i, x j⟫) ^ 2) := by
  let E := interactionEnergy (E := EuclideanSpace ℝ (Fin d)) (ι := Fin n) g
  let line : ℝ → Fin n → EuclideanSpace ℝ (Fin d) := fun t => x + t • v
  have hline_d : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hline0 : line 0 = x := by simp [line]
  have hfd_line : HasDerivAt (fun t => fderiv ℝ E (line t) v)
      (fderiv ℝ (fderiv ℝ E) x v v) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) x) (line 0) := by
      rw [hline0]
      exact (((contDiffAt_interactionEnergy hg).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
      (h1.comp_hasDerivAt 0 hline_d)
  have hg_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin n,
      HasDerivAt g (deriv g ⟪line t i, line t j⟫) ⟪line t i, line t j⟫ := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    obtain ⟨U, hU, hgU⟩ := (hg i j).contDiffOn (m := 2) le_rfl (by simp)
    have hcont : ContinuousAt (fun t => ⟪line t i, line t j⟫) 0 :=
      ((continuous_apply i).continuousAt.comp hline_d.continuousAt).inner
        ((continuous_apply j).continuousAt.comp hline_d.continuousAt)
    have hmem : interior U ∈ 𝓝 ⟪line 0 i, line 0 j⟫ := by
      rw [hline0]
      exact interior_mem_nhds.mpr hU
    filter_upwards [hcont.tendsto.eventually hmem] with t ht
    exact ((hgU.contDiffAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
      (by simp)).hasDerivAt
  have heq_ev : (fun t => fderiv ℝ E (line t) v) =ᶠ[𝓝 0]
      fun t => ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        deriv g ⟪line t i, line t j⟫ * ⟪line t j, v i⟫ := by
    filter_upwards [hg_ev] with t ht
    rw [(hasFDerivAt_interactionEnergy ht).fderiv]
    simp
  have h2eq := hfd_line.unique (((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    hasDerivAt_pair_line (hg i j)).const_mul _).congr_of_eventuallyEq heq_ev)
  have hsym_g2 := sum_symm_mul_add_eq_half_sq (c := fun i j => deriv (deriv g) ⟪x i, x j⟫)
    (a := fun i j => ⟪x i, v j⟫) (fun i j => by rw [real_inner_comm (x i) (x j)])
  have hgrad_term : (∑ i : Fin n, ⟪x i, euclidGrad E x i⟫ * ⟪v i, v i⟫) =
      ((n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, (∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪x i, x j⟫) * ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [euclidGrad_interactionEnergy (g' := deriv g)
      (fun a b => ((hg a b).differentiableAt (by simp)).hasDerivAt) i]
    simp only [real_inner_smul_right, inner_sum, real_inner_self_eq_norm_sq]
    ring
  change fderiv ℝ (fderiv ℝ E) x v v - ∑ i : Fin n, ⟪x i, euclidGrad E x i⟫ * ⟪v i, v i⟫ = _
  rw [h2eq, hgrad_term]
  simp only [Finset.sum_add_distrib, real_inner_comm (v _) (v _), real_inner_comm (x _) (v _)]
    at hsym_g2 ⊢
  rw [hsym_g2]
  ring

private lemma interaction_hess_nonpos {n d : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 g s)
    (hcrit : IsSphericalCrit (interactionEnergy g) x)
    (hns : ¬ IsStrictSaddle (interactionEnergy g) x)
    {v : Fin n → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ⟪x i, v i⟫ = 0) :
    (∑ i : Fin n, ∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪v i, v j⟫) -
      (∑ i : Fin n, (∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪x i, x j⟫) * ‖v i‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        deriv (deriv g) ⟪x i, x j⟫ * (⟪x i, v j⟫ + ⟪v i, x j⟫) ^ 2) ≤ 0 := by
  have hle : sphericalHess (interactionEnergy g) x v v ≤ 0 := by
    by_contra! hpos
    exact hns ⟨hcrit, v, hv, hpos⟩
  rw [sphericalHess_interactionEnergy
    (fun i j => hg _ (real_inner_mem_Icc_of_norm_eq_one (hcrit.1 i) (hcrit.1 j))) v] at hle
  exact nonpos_of_mul_nonpos_right hle (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hn)))

/-- **Global maximizers of `interactionEnergy g` are consensus states:** for a nonempty finite
index type `ι` and `g` strictly increasing on `[-1, 1]`, `interactionEnergy g x ≤ g 1 / 2` for unit
vectors `x : ι → E`, with equality if and only if all tokens coincide. -/
theorem interactionEnergy_eq_max_iff_consensus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Icc (-1 : ℝ) 1)) {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    interactionEnergy g x ≤ g 1 / 2 ∧
      (interactionEnergy g x = g 1 / 2 ↔ ∀ i j : ι, x i = x j) := by
  have h1mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hle_pt : ∀ s ∈ Icc (-1 : ℝ) 1, g s ≤ g 1 := fun s hs => hg.monotoneOn hs h1mem hs.2
  refine ⟨interactionEnergy_le_of_bound hle_pt hx, ?_⟩
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff : g 1 / 2 - interactionEnergy g x =
      (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ i : ι, ∑ j : ι, (g 1 - g ⟪x i, x j⟫) := by
    rw [interactionEnergy_def]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  constructor
  · intro heq i j
    have h0 : (2 * (Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ a : ι, ∑ b : ι, (g 1 - g ⟪x a, x b⟫) = 0 := by
      linarith
    have hsum0 : ∑ a : ι, ∑ b : ι, (g 1 - g ⟪x a, x b⟫) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    have hnn : ∀ a b : ι, 0 ≤ g 1 - g ⟪x a, x b⟫ := fun a b =>
      sub_nonneg.mpr (hle_pt _ (real_inner_mem_Icc_of_norm_eq_one (hx a) (hx b)))
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hnn a b).mp hsum0 i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn i b).mp hi0 j
      (Finset.mem_univ j)
    have hmem := real_inner_mem_Icc_of_norm_eq_one (hx i) (hx j)
    have hin1 : ⟪x i, x j⟫ = 1 := by
      by_contra hne
      have hlt := hg hmem h1mem (lt_of_le_of_ne hmem.2 hne)
      linarith
    exact (inner_eq_one_iff_of_norm_eq_one (hx i) (hx j)).mp hin1
  · intro hall
    have hsum0 : ∑ i : ι, ∑ j : ι, (g 1 - g ⟪x i, x j⟫) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [hall i j, real_inner_self_eq_norm_sq, hx j, one_pow, sub_self]
    rw [hsum0, mul_zero] at hdiff
    linarith

/-- **Global maximizers of `saEnergy β` (`β ≠ 0`) are consensus states.** -/
theorem saEnergy_eq_max_iff_consensus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : β ≠ 0)
    {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    saEnergy β x ≤ Real.exp β / (2 * β) ∧
      (saEnergy β x = Real.exp β / (2 * β) ↔ ∀ i j : ι, x i = x j) := by
  have hsm : StrictMonoOn (fun s => β⁻¹ * Real.exp (β * s)) (Icc (-1 : ℝ) 1) := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos
    · exact mul_lt_mul_of_neg_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab hβ_neg)) (inv_lt_zero.mpr hβ_neg)
    · exact mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hβ_pos)) (inv_pos.mpr hβ_pos)
  have hval : (β⁻¹ * Real.exp (β * 1)) / 2 = Real.exp β / (2 * β) := by
    rw [mul_one]
    field_simp [hβ]
  rw [saEnergy_eq_interactionEnergy, ← hval]
  exact interactionEnergy_eq_max_iff_consensus hsm hx

/-! ### Benign landscape on `S^{d-1}` for `d ≥ 3` -/

private lemma sum_inner_sphereProj_single {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ a : Fin d, ⟪sphereProj u (EuclideanSpace.single a (1 : ℝ)),
        sphereProj v (EuclideanSpace.single a (1 : ℝ))⟫ =
      (d : ℝ) - 2 + ⟪u, v⟫ ^ 2 := by
  have hterm (a : Fin d) :
      ⟪sphereProj u (EuclideanSpace.single a (1 : ℝ)),
        sphereProj v (EuclideanSpace.single a (1 : ℝ))⟫ =
        1 - (u a) ^ 2 - (v a) ^ 2 + ⟪u, v⟫ * (u a * v a) := by
    simp only [sphereProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, PiLp.smul_apply, ite_true, one_mul, conj_trivial, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hnorm_sq (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ = 1) :
      ∑ a : Fin d, (w a) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h
    simpa [sq] using h
  have huv : ∑ a : Fin d, u a * v a = ⟪u, v⟫ := by simp [PiLp.inner_apply, mul_comm]
  rw [hnorm_sq u hu, hnorm_sq v hv, huv]
  ring

/-- **Benign landscape on `S^{d-1}` for `d ≥ 3` ([Geshkovski2025]):** for every `d ≥ 3` and every
`C²` potential `g` with `g' > 0` and `g'' ≥ 0` on `[-1, 1]`, every non-consensus spherical critical
point of `interactionEnergy g` is a strict saddle. -/
theorem interactionEnergy_strict_saddle_dim_ge_three {n d : ℕ} (hd : 3 ≤ d) {g : ℝ → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 g s)
    (hg' : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < deriv g s)
    (hg'' : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ deriv (deriv g) s)
    (hcrit : IsSphericalCrit (interactionEnergy g) x)
    (hnc : ¬ ∀ i j : Fin n, x i = x j) :
    IsStrictSaddle (interactionEnergy g) x := by
  by_contra hns
  have hn : 0 < n := by
    by_contra! h0
    exact hnc fun i => absurd i.pos (not_lt.mpr h0)
  have hx := hcrit.1
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun a => EuclideanSpace.single a (1 : ℝ)
  have hsum : (∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        deriv g ⟪x i, x j⟫ * ⟪sphereProj (x i) (e a), sphereProj (x j) (e a)⟫) -
      (∑ a : Fin d, ∑ i : Fin n,
        (∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪x i, x j⟫) * ‖sphereProj (x i) (e a)‖ ^ 2) ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun a _ => ?_
    have hh := interaction_hess_nonpos hn hg hcrit hns (fun i => inner_sphereProj_self (hx i) (e a))
    have hg2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, deriv (deriv g) ⟪x i, x j⟫ *
        (⟪x i, sphereProj (x j) (e a)⟫ + ⟪sphereProj (x i) (e a), x j⟫) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hg'' _ (real_inner_mem_Icc_of_norm_eq_one (hx i) (hx j))) (sq_nonneg _)
    linarith
  have hs1 : (∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        deriv g ⟪x i, x j⟫ * ⟪sphereProj (x i) (e a), sphereProj (x j) (e a)⟫) =
      ∑ i : Fin n, ∑ j : Fin n, deriv g ⟪x i, x j⟫ * ((d : ℝ) - 2 + ⟪x i, x j⟫ ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_inner_sphereProj_single (hx i) (hx j)]
  have hs2 : (∑ a : Fin d, ∑ i : Fin n,
        (∑ j : Fin n, deriv g ⟪x i, x j⟫ * ⟪x i, x j⟫) * ‖sphereProj (x i) (e a)‖ ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, deriv g ⟪x i, x j⟫ * (⟪x i, x j⟫ * ((d : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have hni : ∑ a : Fin d, ‖sphereProj (x i) (e a)‖ ^ 2 = (d : ℝ) - 1 := by
      simp_rw [← real_inner_self_eq_norm_sq]
      rw [sum_inner_sphereProj_single (hx i) (hx i), real_inner_self_eq_norm_sq, hx i]
      ring
    rw [hni, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfac : ∑ i : Fin n, ∑ j : Fin n,
      deriv g ⟪x i, x j⟫ * ((1 - ⟪x i, x j⟫) * ((d : ℝ) - 2 - ⟪x i, x j⟫)) ≤ 0 := by
    rw [hs1, hs2, ← Finset.sum_sub_distrib] at hsum
    refine (le_of_eq ?_).trans hsum
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hnn (i j : Fin n) :
      0 ≤ deriv g ⟪x i, x j⟫ * ((1 - ⟪x i, x j⟫) * ((d : ℝ) - 2 - ⟪x i, x j⟫)) := by
    have hm := real_inner_mem_Icc_of_norm_eq_one (hx i) (hx j)
    exact mul_nonneg (hg' _ hm).le (mul_nonneg (by linarith [hm.2]) (by linarith [hm.2]))
  have hzero := le_antisymm hfac (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j)
  refine hnc fun i j => ?_
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnn a b).mp hzero i (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn i b).mp hi j (Finset.mem_univ j)
  have hm := real_inner_mem_Icc_of_norm_eq_one (hx i) (hx j)
  have hp := (mul_eq_zero.mp hij).resolve_left (hg' _ hm).ne'
  have hin1 : ⟪x i, x j⟫ = 1 := by rcases mul_eq_zero.mp hp with h | h <;> linarith [hm.2]
  exact (inner_eq_one_iff_of_norm_eq_one (hx i) (hx j)).mp hin1

private lemma deriv_exp_potential {β : ℝ} (hβ : β ≠ 0) :
    deriv (fun s => β⁻¹ * Real.exp (β * s)) = fun s => Real.exp (β * s) :=
  funext fun s => by
    have h : HasDerivAt (fun r => β⁻¹ * Real.exp (β * r)) (Real.exp (β * s)) s := by
      refine ((((hasDerivAt_id s).const_mul β).exp).const_mul β⁻¹).congr_deriv ?_
      simp only [id_eq, mul_one]
      field_simp [hβ]
    exact h.deriv

private lemma contDiff_exp_potential (β : ℝ) : ContDiff ℝ 2 (fun s => β⁻¹ * Real.exp (β * s)) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- **Benign landscape of `saEnergy β` for `d ≥ 3` and all `β > 0` ([Geshkovski2025]):** every
non-consensus spherical critical point of `saEnergy β` is a strict saddle. -/
theorem saEnergy_strict_saddle_dim_ge_three {n d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hcrit : IsSphericalCrit (saEnergy β) x)
    (hnc : ¬ ∀ i j : Fin n, x i = x j) :
    IsStrictSaddle (saEnergy β) x := by
  have heq : saEnergy (E := EuclideanSpace ℝ (Fin d)) (ι := Fin n) β =
      interactionEnergy (fun s => β⁻¹ * Real.exp (β * s)) :=
    funext (saEnergy_eq_interactionEnergy β)
  rw [heq] at hcrit ⊢
  refine interactionEnergy_strict_saddle_dim_ge_three hd
    (fun _ _ => (contDiff_exp_potential β).contDiffAt)
    (fun s _ => by
      rw [deriv_exp_potential hβ.ne']
      exact Real.exp_pos _)
    (fun s _ => by
      rw [deriv_exp_potential hβ.ne']
      have h : HasDerivAt (fun r : ℝ => Real.exp (β * r)) (Real.exp (β * s) * β) s := by
        simpa using ((hasDerivAt_id s).const_mul β).exp
      rw [h.deriv]
      exact mul_nonneg (Real.exp_pos _).le hβ.le)
    hcrit hnc

/-- Every local maximizer of `saEnergy β` (`β > 0`) on `(S^{d-1})^n` (`d ≥ 3`) is a consensus
configuration. -/
theorem saEnergy_localMax_is_consensus_dim_ge_three {n d : ℕ} (hd : 3 ≤ d)
    {β : ℝ} (hβ : 0 < β) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ = 1)
    (hmax : IsLocalMaxOn (saEnergy β) {z | ∀ i, ‖z i‖ = 1} x) :
    ∀ i j : Fin n, x i = x j := by
  have heq : saEnergy (E := EuclideanSpace ℝ (Fin d)) (ι := Fin n) β =
      interactionEnergy (fun s => β⁻¹ * Real.exp (β * s)) :=
    funext (saEnergy_eq_interactionEnergy β)
  obtain ⟨hcrit, hns⟩ := isSphericalCrit_and_not_isStrictSaddle_of_isLocalMaxOn hx
    (heq ▸ contDiffAt_interactionEnergy fun _ _ => (contDiff_exp_potential β).contDiffAt) hmax
  by_contra hnc
  exact hns (saEnergy_strict_saddle_dim_ge_three hd hβ hcrit hnc)

/-! ### Non-vacuity witness -/

/-- Witness: a constant unit-vector configuration in `ℝ³` attains the global maximum of
`saEnergy β` for every `β ≠ 0`. -/
private example {β : ℝ} (hβ : β ≠ 0) :
    saEnergy β (fun _ : Fin 2 => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      Real.exp β / (2 * β) := by
  have hu : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp
  exact (saEnergy_eq_max_iff_consensus hβ (fun _ => hu)).2.mpr fun _ _ => rfl

end Cslib.MachineLearning.Transformers.GLPR
