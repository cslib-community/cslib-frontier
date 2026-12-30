/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Measure
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Probability.Gaussian.Poincare
import CslibFrontier.Privacy.DifferentialPrivacy.ContinuousGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Measure-theoretic Gaussian convex and SDP projection mechanism

This module formalizes the geometric Gaussian projection mechanism, its Gaussian mean width error
analysis, its counting-query polytope instantiation, and its semidefinite-programming (SDP) /
Gram-matrix relaxation for 2-way parities and even `t`-way conjunctions via Grothendieck's
inequality, inspired by the proof of [Vadhan2016, §7.3, Theorem 7.7, printed pp. 62–65 / PDF
pp. 63–66].

## Scope and model notes

* **Independent measure-theoretic formulation (Theorem 7.7 remains open):** [Vadhan2016, §7.3,
  Theorem 7.7] asserts a *polynomial-time* `(ε, δ)`-differentially private algorithm achieving
  simultaneous *worst-case* (`ℓ∞`) error `α = (Õ(d^{t/4}) · √(log (1 / δ)) / (ε n))^{1/2}` on all
  `t`-way conjunctions `𝒬_t^{conj}(d)` for even constant `t`. This module does **not** formalize
  Theorem 7.7's polynomial-time computational efficiency claim (it uses exact noncomputable
  `Cslib.metricProjection` and exact analytic `ProbabilityTheory.gaussianReal` measures, without
  modeling approximate SDP solvers or finite-precision sampling) and does **not** formalize
  differentially private boosting from average-case per-query error to simultaneous worst-case
  error.
* **What is formalized:**
  1. **Deterministic projection inequality (`norm_metricProjection_sub_sq_le_inner`,
     `norm_metricProjection_sub_sq_le_two_mul_symmSupport`):** for any complete convex set
     `K ⊆ E`, `y ∈ K`, and noisy vector `yt : E`, the projection `yh = metricProjection K yt`
     satisfies `‖yh - y‖² ≤ ⟪yh - y, yt - y⟫` and (for bounded `K`)
     `‖yh - y‖² ≤ 2 · symmSupport K (yt - y)`.
  2. **General Gaussian projection mechanism (`gaussianProjectionMechanism`):** adds independent
     `𝒩(0, σ²)` noise to each coordinate of `f x : EuclideanSpace ℝ Q` and projects onto `K`.
     It satisfies `(Δ² / (2 σ²))`-zCDP (`measureZeroConcentratedDP_gaussianProjectionMechanism`)
     and `(ε, ofReal δ)`-measure-DP (`measureDifferentiallyPrivate_gaussianProjectionMechanism`)
     via `zcdpBudgetOfApproxDP`, with expected squared `ℓ₂` error at most
     `2 · σ · gaussianMeanWidth K` (`integral_norm_sq_gaussianProjectionMechanism_le`) and
     expected average `ℓ₁` error at most `√(2 · σ · gaussianMeanWidth K / |Q|)`
     (`integral_avg_l1_gaussianProjectionMechanism_le`).
  3. **Counting-query polytope instantiation (`countingQueryProjectionMechanism`):** for any finite
     counting-query family `q : Q → X → Bool`,
     `gaussianMeanWidth (countingQueryPolytope q) ≤ √(2 |Q| log (2 |X|))`, giving
     `(ε, ofReal δ)`-measure-DP and expected average per-query error
     `≤ √(4 √2 · √(log (2 |X|) · log (1 / δ)) / (ε |ι|))` whenever `0 < ε ≤ log (1 / δ)` (alongside
     the unconditional formula for all `ε > 0`, `0 < δ ≤ 1`).
  4. **SDP / Gram relaxation and Grothendieck's inequality (`sdpRelaxation`):** for any finite
     index type `κ`, the off-diagonal block projection `sdpRelaxation κ ⊆ EuclideanSpace ℝ (κ × κ)`
     of the PSD elliptope `{M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ | M.PosSemidef ∧ ∀ a, M a a = 1}` is
     nonempty, compact, and convex, coincides with `{V | ∃ unit u, v, V (i, j) = ⟪u i, v j⟫}`
     (`mem_sdpRelaxation_iff_exists_unit_vectors`), contains every `[-1, 1]`-bounded outer product
     and `signOuterPolytope κ`, and satisfies
     `symmSupport (sdpRelaxation κ) g ≤ krivineConstant · symmSupport (signOuterPolytope κ) g`
     by `Cslib.ForMathlib.Matrix.grothendieck_inequality`, hence
     `gaussianMeanWidth (sdpRelaxation κ) ≤ krivineConstant · |κ| · √(2 (2 |κ| + 1) log 2)`.
  5. **2-way parities and even `(2 k)`-way conjunctions (`twoWayParityMechanism`,
     `evenMonotoneConjMechanism`, `evenSignedConjMechanism`):** instantiating the general
     `[-1, 1]`-bounded product-feature SDP mechanism (`sdpProjectionMechanism`) gives
     `(ε, ofReal δ)`-measure-DP and expected average per-query error
     `O((√d · √(log (1 / δ)) / (ε n))^{1/2})` for all `d²` 2-way `±1` parities,
     `O((d^{k / 2} · √(log (1 / δ)) / (ε n))^{1/2})` for pair-indexed monotone `(2 k)`-way
     conjunctions (with every `2 k`-subset realized as a pair via
     `exists_union_eq_of_card_eq_two_mul`), and
     `O(((2 d)^{k / 2} · √(log (1 / δ)) / (ε n))^{1/2})` for pair-indexed general signed
     `(2 k)`-way conjunctions (with every `2 k`-literal `PartialAssignment` realized as a pair via
     `exists_split_partialAssignment_of_card_eq_two_mul`).

## Main definitions

* `Cslib.Privacy.symmSupport`: symmetric support function `sSup { |⟪z, g⟫| | z ∈ K }`.
* `Cslib.Privacy.gaussianMeanWidth`: Gaussian mean width `∫ g, symmSupport K g ∂stdGaussian`.
* `Cslib.Privacy.gaussianProjectionScale`: inverse-zCDP calibrated Gaussian noise scale
  `Δ / √(2 · zcdpBudgetOfApproxDP ε δ)`.
* `Cslib.Privacy.gaussianProjectionMechanism`: isotropic Gaussian noise followed by
  `Cslib.metricProjection K`.
* `Cslib.Privacy.countingQueryProjectionMechanism`: projection mechanism on the counting-query
  polytope `countingQueryPolytope q`.
* `Cslib.Privacy.signOuterPolytope`, `Cslib.Privacy.sdpRelaxation`: the `±1` outer-product
  polytope `L₀` and its PSD / Gram elliptope relaxation `L`.
* `Cslib.Privacy.sdpProjectionMechanism`, `Cslib.Privacy.twoWayParityMechanism`,
  `Cslib.Privacy.evenMonotoneConjMechanism`, `Cslib.Privacy.evenSignedConjMechanism`: SDP
  projection mechanisms for bounded product features, 2-way parities, and even-order conjunctions.

## Main results

* `Cslib.Privacy.norm_metricProjection_sub_sq_le_inner`,
  `Cslib.Privacy.norm_metricProjection_sub_sq_le_two_mul_symmSupport`: deterministic convex
  projection error bounds.
* `Cslib.Privacy.gaussianMeanWidth_convexHull_range_le`: finite-generator Gaussian mean width
  bound `≤ √(2 R log (2 |α|))`.
* `Cslib.Privacy.measureZeroConcentratedDP_gaussianProjectionMechanism`,
  `Cslib.Privacy.measureDifferentiallyPrivate_gaussianProjectionMechanism`,
  `Cslib.Privacy.integral_norm_sq_gaussianProjectionMechanism_le`,
  `Cslib.Privacy.integral_avg_l1_gaussianProjectionMechanism_le`: privacy and expected `ℓ₂²` /
  average `ℓ₁` accuracy of the general Gaussian projection mechanism.
* `Cslib.Privacy.measureDifferentiallyPrivate_countingQueryProjectionMechanism`,
  `Cslib.Privacy.integral_avg_l1_countingQueryProjectionMechanism_le_of_le_log`: privacy and
  average accuracy on arbitrary counting-query polytopes.
* `Cslib.Privacy.mem_sdpRelaxation_iff_exists_unit_vectors`,
  `Cslib.Privacy.symmSupport_sdpRelaxation_le`,
  `Cslib.Privacy.gaussianMeanWidth_sdpRelaxation_le`: SDP relaxation characterization and
  Grothendieck Gaussian mean width bound.
* `Cslib.Privacy.measureDifferentiallyPrivate_twoWayParityMechanism`,
  `Cslib.Privacy.integral_avg_l1_twoWayParityMechanism_le_of_le_log`,
  `Cslib.Privacy.measureDifferentiallyPrivate_evenMonotoneConjMechanism`,
  `Cslib.Privacy.integral_avg_l1_evenMonotoneConjMechanism_le_of_le_log`,
  `Cslib.Privacy.measureDifferentiallyPrivate_evenSignedConjMechanism`,
  `Cslib.Privacy.integral_avg_l1_evenSignedConjMechanism_le_of_le_log`: privacy and average error
  bounds for 2-way parities and even `(2 k)`-way conjunctions.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §7.3, printed pp. 62–65
  (background inspiration; polynomial-time SDP computation and boosting in Theorem 7.7 remain open).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Pointwise

public section

namespace Cslib.Privacy

/-! ### Section 1: Symmetric support function, projection inequality, and Gaussian mean width -/

section SupportAndProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric support function `sSup { |⟪z, g⟫| | z ∈ K }` of a set `K ⊆ E` in direction `g`.
Equals `0` when `K` is empty or the image is unbounded above; meaningful when `K` is bounded. -/
@[expose] noncomputable def symmSupport (K : Set E) (g : E) : ℝ :=
  sSup ((fun z => |⟪z, g⟫|) '' K)

/-- The symmetric support function is always nonnegative. -/
theorem symmSupport_nonneg (K : Set E) (g : E) : 0 ≤ symmSupport K g :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ => hz ▸ abs_nonneg _

/-- Every point `z ∈ K` of a bounded set satisfies `|⟪z, g⟫| ≤ symmSupport K g`. -/
theorem abs_inner_le_symmSupport {K : Set E} (hbdd : Bornology.IsBounded K) {z : E} (hz : z ∈ K)
    (g : E) : |⟪z, g⟫| ≤ symmSupport K g := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  refine le_csSup ⟨R * ‖g‖, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
  exact (abs_real_inner_le_norm w g).trans (mul_le_mul_of_nonneg_right hwR (norm_nonneg g))

/-- Upper-bound characterization of `symmSupport K g` for a nonempty bounded set `K`. -/
theorem symmSupport_le_iff {K : Set E} (hne : K.Nonempty) (hbdd : Bornology.IsBounded K) {g : E}
    {C : ℝ} : symmSupport K g ≤ C ↔ ∀ z ∈ K, |⟪z, g⟫| ≤ C := by
  refine ⟨fun h z hz => (abs_inner_le_symmSupport hbdd hz g).trans h, fun h => ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- Positive homogeneity of `symmSupport` under arbitrary real scaling. -/
theorem symmSupport_smul (K : Set E) (c : ℝ) (g : E) :
    symmSupport K (c • g) = |c| * symmSupport K g := by
  have himg : (fun z => |⟪z, c • g⟫|) '' K = |c| • ((fun z => |⟪z, g⟫|) '' K) := by
    ext t
    simp only [Set.mem_image, Set.mem_smul_set, inner_smul_right, abs_mul, smul_eq_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨|⟪z, g⟫|, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [symmSupport, symmSupport, himg]
  exact Real.sSup_smul_of_nonneg (abs_nonneg c) ((fun z => |⟪z, g⟫|) '' K)

/-- Monotonicity of `symmSupport` under set inclusion. -/
theorem symmSupport_mono {K₁ K₂ : Set E} (hsub : K₁ ⊆ K₂)
    (hbdd : Bornology.IsBounded K₂) (g : E) : symmSupport K₁ g ≤ symmSupport K₂ g := by
  by_cases hne : K₁.Nonempty
  · exact (symmSupport_le_iff hne (hbdd.subset hsub)).mpr fun _ hz =>
      abs_inner_le_symmSupport hbdd (hsub hz) g
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simpa [symmSupport] using symmSupport_nonneg K₂ g

/-- Lipschitz continuity of `symmSupport K` for a nonempty bounded set `K ⊆ closedBall 0 R`. -/
private theorem lipschitzWith_symmSupport {K : Set E} (hne : K.Nonempty) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ K, ‖z‖ ≤ R) : LipschitzWith ⟨R, hR0⟩ (symmSupport K) := by
  have hbdd : Bornology.IsBounded K :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR z hz
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_
  have hstep (a b : E) : symmSupport K a - symmSupport K b ≤ R * ‖a - b‖ := by
    rw [sub_le_iff_le_add']
    refine (symmSupport_le_iff hne hbdd).mpr fun z hz => ?_
    have hdiff : |⟪z, a⟫| - |⟪z, b⟫| ≤ R * ‖a - b‖ :=
      calc |⟪z, a⟫| - |⟪z, b⟫|
          ≤ |⟪z, a⟫ - ⟪z, b⟫| := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)
        _ = |⟪z, a - b⟫| := by rw [← inner_sub_right]
        _ ≤ ‖z‖ * ‖a - b‖ := abs_real_inner_le_norm z (a - b)
        _ ≤ R * ‖a - b‖ := mul_le_mul_of_nonneg_right (hR z hz) (norm_nonneg _)
    linarith [abs_inner_le_symmSupport hbdd hz b]
  rw [Real.dist_eq, dist_eq_norm]
  change |symmSupport K g₁ - symmSupport K g₂| ≤ R * ‖g₁ - g₂‖
  have h21 : symmSupport K g₂ - symmSupport K g₁ ≤ R * ‖g₁ - g₂‖ := by
    simpa [norm_sub_rev] using hstep g₂ g₁
  exact abs_le.mpr ⟨by linarith, hstep g₁ g₂⟩

/-- On the convex hull of a nonempty finite family `v : α → E`, the symmetric support function
attains its supremum at the generators. -/
theorem symmSupport_convexHull_range {α : Type*} [Fintype α] [Nonempty α] (v : α → E) (g : E) :
    symmSupport (convexHull ℝ (Set.range v)) g =
      Finset.univ.sup' Finset.univ_nonempty (fun w => |⟪v w, g⟫|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun w => |⟪v w, g⟫|)
  have hconv : Convex ℝ {z : E | |⟪z, g⟫| ≤ M} := fun x hx y hy a b ha hb hab => by
    change |⟪a • x + b • y, g⟫| ≤ M
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc |a * ⟪x, g⟫ + b * ⟪y, g⟫|
        ≤ |a * ⟪x, g⟫| + |b * ⟪y, g⟫| := abs_add_le _ _
      _ = a * |⟪x, g⟫| + b * |⟪y, g⟫| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  have hsub : convexHull ℝ (Set.range v) ⊆ {z : E | |⟪z, g⟫| ≤ M} :=
    convexHull_min (by
      rintro _ ⟨w, rfl⟩
      exact Finset.le_sup' (fun u => |⟪v u, g⟫|) (Finset.mem_univ w)) hconv
  have hne : (convexHull ℝ (Set.range v)).Nonempty := (Set.range_nonempty v).convexHull
  have hbdd : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
    ((Set.finite_range v).isBounded.subset_closedBall (0 : E)).elim fun R hR =>
      Metric.isBounded_closedBall.subset (convexHull_min hR (convex_closedBall (0 : E) R))
  refine le_antisymm ((symmSupport_le_iff hne hbdd).mpr fun z hz => hsub hz) ?_
  exact Finset.sup'_le _ _ fun w _ =>
    abs_inner_le_symmSupport hbdd (subset_convexHull ℝ _ ⟨w, rfl⟩) g

/-- **Deterministic convex projection inequality (inner-product form)** (cf. [Vadhan2016, §7.3,
p. 63]): for any complete convex `K ⊆ E`, `y ∈ K`, and `yt : E`, the Euclidean projection
`yh = metricProjection K yt` satisfies `‖yh - y‖² ≤ ⟪yh - y, yt - y⟫`. -/
theorem norm_metricProjection_sub_sq_le_inner {K : Set E} (hc : IsComplete K) (hK : Convex ℝ K)
    {y : E} (hy : y ∈ K) (yt : E) :
    ‖Cslib.metricProjection K yt - y‖ ^ 2 ≤ ⟪Cslib.metricProjection K yt - y, yt - y⟫ := by
  set yh := Cslib.metricProjection K yt
  have hvi : ⟪yt - yh, y - yh⟫ ≤ 0 := Cslib.inner_sub_metricProjection_le_zero hc hK yt hy
  have h1 : ⟪yh - y, yt - yh⟫ = -⟪yt - yh, y - yh⟫ := by
    rw [real_inner_comm, show yh - y = -(y - yh) by abel, inner_neg_right]
  have hdecomp : ⟪yh - y, yt - y⟫ = ‖yh - y‖ ^ 2 - ⟪yt - yh, y - yh⟫ := by
    rw [← real_inner_self_eq_norm_sq, show yt - y = (yh - y) + (yt - yh) by abel, inner_add_right,
      h1]
    ring
  linarith

/-- **Deterministic convex projection inequality (support-function form)** (cf. [Vadhan2016, §7.3,
p. 63]): for any complete, convex, bounded `K ⊆ E`, `y ∈ K`, and `yt : E`,
`‖metricProjection K yt - y‖² ≤ 2 · symmSupport K (yt - y)`. -/
theorem norm_metricProjection_sub_sq_le_two_mul_symmSupport {K : Set E} (hc : IsComplete K)
    (hK : Convex ℝ K) (hbdd : Bornology.IsBounded K) {y : E} (hy : y ∈ K) (yt : E) :
    ‖Cslib.metricProjection K yt - y‖ ^ 2 ≤ 2 * symmSupport K (yt - y) := by
  set yh := Cslib.metricProjection K yt
  have hyh : yh ∈ K := Cslib.metricProjection_mem ⟨y, hy⟩ hc hK yt
  calc ‖yh - y‖ ^ 2
      ≤ ⟪yh - y, yt - y⟫ := norm_metricProjection_sub_sq_le_inner hc hK hy yt
    _ = ⟪yh, yt - y⟫ - ⟪y, yt - y⟫ := inner_sub_left yh y (yt - y)
    _ ≤ |⟪yh, yt - y⟫| + |⟪y, yt - y⟫| := by
        linarith [le_abs_self ⟪yh, yt - y⟫, neg_abs_le ⟪y, yt - y⟫]
    _ ≤ symmSupport K (yt - y) + symmSupport K (yt - y) :=
        add_le_add (abs_inner_le_symmSupport hbdd hyh _) (abs_inner_le_symmSupport hbdd hy _)
    _ = 2 * symmSupport K (yt - y) := by ring

end SupportAndProjection

section GaussianMeanWidth

variable {Q : Type*} [Fintype Q]

/-- The **Gaussian mean width** `ℓ*(K) = 𝔼_{g ~ 𝒩(0, I)} [sSup_{z ∈ K} |⟪z, g⟫|]` of a subset
`K ⊆ EuclideanSpace ℝ Q` [Vadhan2016, §7.3, p. 63]. -/
@[expose] noncomputable def gaussianMeanWidth (K : Set (EuclideanSpace ℝ Q)) : ℝ :=
  ∫ g, symmSupport K g ∂stdGaussian (EuclideanSpace ℝ Q)

/-- Gaussian mean width is always nonnegative. -/
theorem gaussianMeanWidth_nonneg (K : Set (EuclideanSpace ℝ Q)) : 0 ≤ gaussianMeanWidth K :=
  integral_nonneg fun g => symmSupport_nonneg K g

/-- For any nonempty bounded `K ⊆ EuclideanSpace ℝ Q`, `symmSupport K` is integrable under
`stdGaussian (EuclideanSpace ℝ Q)`. -/
private theorem integrable_symmSupport_stdGaussian {K : Set (EuclideanSpace ℝ Q)} (hne : K.Nonempty)
    (hbdd : Bornology.IsBounded K) :
    Integrable (symmSupport K) (stdGaussian (EuclideanSpace ℝ Q)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ Q)
  have hR' : ∀ z ∈ K, ‖z‖ ≤ max R 0 := fun z hz => by
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    exact hzR.trans (le_max_left R 0)
  have hlip := lipschitzWith_symmSupport hne (le_max_right R 0) hR'
  have hnorm : Integrable (fun g : EuclideanSpace ℝ Q => max R 0 * ‖g‖)
      (stdGaussian (EuclideanSpace ℝ Q)) :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ Q))).norm.integrable
      one_le_two).const_mul (max R 0)
  refine hnorm.mono' hlip.continuous.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (symmSupport_nonneg K g)]
  exact (symmSupport_le_iff hne hbdd).mpr fun z hz =>
    (abs_real_inner_le_norm z g).trans (mul_le_mul_of_nonneg_right (hR' z hz) (norm_nonneg g))

/-- Monotonicity of Gaussian mean width under set inclusion for bounded sets. -/
theorem gaussianMeanWidth_mono {K₁ K₂ : Set (EuclideanSpace ℝ Q)} (hsub : K₁ ⊆ K₂)
    (hbdd : Bornology.IsBounded K₂) :
    gaussianMeanWidth K₁ ≤ gaussianMeanWidth K₂ := by
  by_cases hne : K₁.Nonempty
  · exact integral_mono (integrable_symmSupport_stdGaussian hne (hbdd.subset hsub))
      (integrable_symmSupport_stdGaussian (hne.mono hsub) hbdd)
      fun g => symmSupport_mono hsub hbdd g
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simpa [gaussianMeanWidth, symmSupport] using gaussianMeanWidth_nonneg K₂

/-- **Finite-generator Gaussian mean width bound** (cf. [Vadhan2016, §7.3, p. 63]): if
`v : α → EuclideanSpace ℝ Q` is a nonempty finite family of vectors with `‖v w‖² ≤ R` for all `w`,
then `gaussianMeanWidth (convexHull ℝ (Set.range v)) ≤ √(2 · R · log (2 · |α|))`. -/
theorem gaussianMeanWidth_convexHull_range_le {α : Type*} [Fintype α] [Nonempty α]
    (v : α → EuclideanSpace ℝ Q) {R : ℝ} (hv : ∀ w, ‖v w‖ ^ 2 ≤ R) :
    gaussianMeanWidth (convexHull ℝ (Set.range v)) ≤
      Real.sqrt (2 * R * Real.log (2 * Fintype.card α)) := by
  let v' : α ⊕ α → EuclideanSpace ℝ Q := Sum.elim v (fun w => -v w)
  have hsup (g : EuclideanSpace ℝ Q) :
      symmSupport (convexHull ℝ (Set.range v)) g =
        Finset.univ.sup' Finset.univ_nonempty (fun s : α ⊕ α => ⟪v' s, g⟫) := by
    rw [symmSupport_convexHull_range]
    refine le_antisymm (Finset.sup'_le _ _ fun w _ => ?_) (Finset.sup'_le _ _ fun s _ => ?_)
    · rw [abs_eq_max_neg]
      have hpos : ⟪v w, g⟫ ≤ Finset.univ.sup' Finset.univ_nonempty (fun s : α ⊕ α => ⟪v' s, g⟫) :=
        Finset.le_sup' (f := fun s : α ⊕ α => ⟪v' s, g⟫) (Finset.mem_univ (Sum.inl w))
      have hneg : -⟪v w, g⟫ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun s : α ⊕ α => ⟪v' s, g⟫) := by
        simpa only [v', Sum.elim_inr, inner_neg_left] using
          Finset.le_sup' (f := fun s : α ⊕ α => ⟪v' s, g⟫) (Finset.mem_univ (Sum.inr w))
      exact max_le hpos hneg
    · cases s with
      | inl w =>
        exact (le_abs_self _).trans
          (Finset.le_sup' (f := fun u => |⟪v u, g⟫|) (Finset.mem_univ w))
      | inr w =>
        have h1 : ⟪v' (.inr w), g⟫ ≤ |⟪v w, g⟫| := by
          simpa only [v', Sum.elim_inr, inner_neg_left] using neg_le_abs ⟪v w, g⟫
        exact h1.trans (Finset.le_sup' (f := fun u => |⟪v u, g⟫|) (Finset.mem_univ w))
  have hv' : ∀ s ∈ (Finset.univ : Finset (α ⊕ α)), ‖v' s‖ ^ 2 ≤ R := by
    intro s _
    cases s with
    | inl w => exact hv w
    | inr w => simpa only [v', Sum.elim_inr, norm_neg] using hv w
  have hle := Cslib.Probability.Gaussian.integral_sup'_inner_stdGaussian_le
    (S := (Finset.univ : Finset (α ⊕ α))) Finset.univ_nonempty v' hv'
  have hcard : ((Finset.univ : Finset (α ⊕ α)).card : ℝ) = 2 * Fintype.card α := by
    simp only [Finset.card_univ, Fintype.card_sum, Nat.cast_add, two_mul]
  rw [hcard] at hle
  simpa only [gaussianMeanWidth, hsup] using hle

end GaussianMeanWidth

/-! ### Section 2: Calibrated Gaussian scale and general Gaussian projection mechanism -/

section ProjectionMechanism

/-- Inverse-zCDP calibrated Gaussian noise standard deviation `Δ / √(2 · zcdpBudgetOfApproxDP ε δ)`
guaranteeing `(ε, ofReal δ)`-DP for queries of `ℓ₂`-sensitivity at most `Δ`. -/
@[expose] noncomputable def gaussianProjectionScale (Δ ε δ : ℝ) : ℝ :=
  Δ / Real.sqrt (2 * zcdpBudgetOfApproxDP ε δ)

/-- Positivity of `gaussianProjectionScale Δ ε δ` for `0 < Δ`, `0 < ε`, `0 < δ ≤ 1`. -/
theorem gaussianProjectionScale_pos {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) : 0 < gaussianProjectionScale Δ ε δ :=
  div_pos hΔ (Real.sqrt_pos.mpr (mul_pos two_pos (zcdpBudgetOfApproxDP_pos hε hδ0 hδ1)))

/-- Explicit rationalized formula for `gaussianProjectionScale`: for `0 < ε` and `0 < δ ≤ 1`,
`gaussianProjectionScale Δ ε δ = Δ · (√(ε + log (1 / δ)) + √(log (1 / δ))) / (√2 · ε)`. -/
theorem gaussianProjectionScale_eq (Δ : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    gaussianProjectionScale Δ ε δ =
      Δ * (Real.sqrt (ε + Real.log (1 / δ)) + Real.sqrt (Real.log (1 / δ))) /
        (Real.sqrt 2 * ε) := by
  set L := Real.log (1 / δ)
  have hL : 0 ≤ L := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  set a := Real.sqrt (ε + L) - Real.sqrt L
  set b := Real.sqrt (ε + L) + Real.sqrt L
  have ha : 0 < a := sub_pos.mpr (Real.sqrt_lt_sqrt hL (by linarith))
  have hab : a * b = ε := by
    dsimp only [a, b]
    have h1 : Real.sqrt (ε + L) ^ 2 = ε + L := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
    nlinarith
  have hden : Real.sqrt (2 * zcdpBudgetOfApproxDP ε δ) = Real.sqrt 2 * a := by
    rw [zcdpBudgetOfApproxDP, Real.sqrt_mul zero_le_two, Real.sqrt_sq ha.le]
  rw [gaussianProjectionScale, hden, div_eq_div_iff (mul_pos (Real.sqrt_pos.mpr two_pos) ha).ne'
    (mul_pos (Real.sqrt_pos.mpr two_pos) hε).ne', ← hab]
  ring

/-- In the standard regime `0 < ε ≤ log (1 / δ)` (which automatically implies `δ < 1`),
`gaussianProjectionScale Δ ε δ ≤ 2 · Δ · √(log (1 / δ)) / ε` for every `0 ≤ Δ`. -/
theorem gaussianProjectionScale_le_two_mul_sqrt_log {Δ ε δ : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hreg : ε ≤ Real.log (1 / δ)) :
    gaussianProjectionScale Δ ε δ ≤ 2 * Δ * Real.sqrt (Real.log (1 / δ)) / ε := by
  set L := Real.log (1 / δ)
  have hLpos : 0 < L := hε.trans_le hreg
  have hδ1 : δ ≤ 1 := by
    have h1 : 1 < 1 / δ := (Real.log_pos_iff (one_div_pos.mpr hδ0).le).mp hLpos
    exact ((one_lt_div hδ0).mp h1).le
  rw [gaussianProjectionScale_eq Δ hε hδ0 hδ1]
  have hsq1 : Real.sqrt (ε + L) ≤ Real.sqrt 2 * Real.sqrt L := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  have hnum : Real.sqrt (ε + L) + Real.sqrt L ≤ Real.sqrt 2 * (2 * Real.sqrt L) := by
    nlinarith [Real.sqrt_nonneg L]
  have hden_pos : 0 < Real.sqrt 2 * ε := mul_pos (Real.sqrt_pos.mpr two_pos) hε
  rw [div_le_div_iff₀ hden_pos hε]
  calc Δ * (Real.sqrt (ε + L) + Real.sqrt L) * ε
      ≤ Δ * (Real.sqrt 2 * (2 * Real.sqrt L)) * ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hΔ) hε.le
    _ = 2 * Δ * Real.sqrt L * (Real.sqrt 2 * ε) := by ring

/-- The **Gaussian projection mechanism** (cf. [Vadhan2016, §7.3, p. 62]): adds independent
`𝒩(0, σ²)` noise to each coordinate of `f x : EuclideanSpace ℝ Q` and projects the noisy vector
onto `K` via `Cslib.metricProjection`. -/
@[expose] noncomputable def gaussianProjectionMechanism {D Q : Type*} [Fintype Q]
    (K : Set (EuclideanSpace ℝ Q)) (f : D → EuclideanSpace ℝ Q) (σ : ℝ) (x : D) :
    Measure (EuclideanSpace ℝ Q) :=
  (Measure.pi fun q : Q => gaussianReal (f x q) ⟨σ ^ 2, sq_nonneg σ⟩).map
    (Cslib.metricProjection K ∘ WithLp.toLp 2)

variable {D Q : Type*} [Fintype Q]

/-- Measurability of `Cslib.metricProjection K` on a nonempty complete convex set `K`. -/
private theorem measurable_metricProjection {K : Set (EuclideanSpace ℝ Q)} (hne : K.Nonempty)
    (hc : IsComplete K) (hK : Convex ℝ K) : Measurable (Cslib.metricProjection K) :=
  (Cslib.lipschitzWith_metricProjection hne hc hK).continuous.measurable

/-- `gaussianProjectionMechanism K f σ x` is a probability measure whenever `K` is nonempty,
complete, and convex. -/
theorem isProbabilityMeasure_gaussianProjectionMechanism {K : Set (EuclideanSpace ℝ Q)}
    (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (f : D → EuclideanSpace ℝ Q)
    (σ : ℝ) (x : D) : IsProbabilityMeasure (gaussianProjectionMechanism K f σ x) := by
  have : IsProbabilityMeasure
      (Measure.pi fun q : Q => gaussianReal (f x q) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    @Measure.pi.instIsProbabilityMeasure Q (fun _ => ℝ) _ _ _
      (fun q => instIsProbabilityMeasureGaussianReal (f x q) _)
  refine ⟨?_⟩
  rw [gaussianProjectionMechanism,
    Measure.map_apply ((measurable_metricProjection hne hc hK).comp (by fun_prop))
      MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Standard-Gaussian pushforward representation of `gaussianProjectionMechanism`:
`gaussianProjectionMechanism K f σ x` is the pushforward of `stdGaussian` by
`g ↦ metricProjection K (f x + σ • g)`. -/
theorem gaussianProjectionMechanism_eq_map_stdGaussian {K : Set (EuclideanSpace ℝ Q)}
    (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (f : D → EuclideanSpace ℝ Q)
    (σ : ℝ) (x : D) :
    gaussianProjectionMechanism K f σ x =
      (stdGaussian (EuclideanSpace ℝ Q)).map (fun g => Cslib.metricProjection K (f x + σ • g)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hcoord (q : Q) :
      gaussianReal (f x q) v = (gaussianReal 0 1).map (fun t => f x q + σ * t) := by
    have hmul : (gaussianReal 0 1).map (fun t => σ * t) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      rfl
    have hcomp : (fun t : ℝ => f x q + σ * t) = (fun t => f x q + t) ∘ (fun t => σ * t) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmul,
      show (fun t : ℝ => f x q + t) = (f x q + ·) from rfl, gaussianReal_map_const_add, zero_add]
  have (q : Q) : SigmaFinite ((gaussianReal 0 1).map (fun t => f x q + σ * t)) := by
    rw [← hcoord q]
    have : IsProbabilityMeasure (gaussianReal (f x q) v) :=
      instIsProbabilityMeasureGaussianReal _ _
    infer_instance
  have hpi : (Measure.pi fun q : Q => gaussianReal (f x q) v) =
      (Measure.pi fun _ : Q => gaussianReal 0 1).map (fun z q => f x q + σ * z q) := by
    rw [Measure.pi_map_pi (f := fun q t => f x q + σ * t) fun _ => by fun_prop]
    exact congrArg Measure.pi (funext hcoord)
  have hmeas_proj : Measurable (Cslib.metricProjection K) :=
    measurable_metricProjection hne hc hK
  have hmeas_aff : Measurable (fun (z : Q → ℝ) (q : Q) => f x q + σ * z q) :=
    measurable_pi_iff.mpr fun _ => by fun_prop
  calc gaussianProjectionMechanism K f σ x
      = ((Measure.pi fun _ : Q => gaussianReal 0 1).map (fun z q => f x q + σ * z q)).map
          (Cslib.metricProjection K ∘ WithLp.toLp 2) := by rw [gaussianProjectionMechanism, hpi]
    _ = (Measure.pi fun _ : Q => gaussianReal 0 1).map
          ((Cslib.metricProjection K ∘ WithLp.toLp 2) ∘ fun z q => f x q + σ * z q) :=
        Measure.map_map (hmeas_proj.comp (by fun_prop)) hmeas_aff
    _ = (Measure.pi fun _ : Q => gaussianReal 0 1).map
          ((fun g => Cslib.metricProjection K (f x + σ • g)) ∘ WithLp.toLp 2) := rfl
    _ = ((Measure.pi fun _ : Q => gaussianReal 0 1).map (WithLp.toLp 2)).map
          (fun g => Cslib.metricProjection K (f x + σ • g)) :=
        (Measure.map_map (hmeas_proj.comp (by fun_prop)) (by fun_prop)).symm
    _ = (stdGaussian (EuclideanSpace ℝ Q)).map
          (fun g => Cslib.metricProjection K (f x + σ • g)) := by
        rw [(measurePreserving_toLp_pi_gaussianReal Q).map_eq]

/-- **zCDP of the Gaussian projection mechanism:** for any nonempty complete convex `K`, `0 < σ`,
and query `f : D → EuclideanSpace ℝ Q` with `ℓ₂`-sensitivity `‖f x - f y‖² ≤ Δ²`,
`gaussianProjectionMechanism K f σ` satisfies `(Δ² / (2 σ²))`-zCDP by post-processing of the
isotropic continuous Gaussian mechanism. -/
theorem measureZeroConcentratedDP_gaussianProjectionMechanism {Adj : D → D → Prop}
    {K : Set (EuclideanSpace ℝ Q)} (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    {f : D → EuclideanSpace ℝ Q} {σ Δ : ℝ} (hσ : 0 < σ)
    (hf : ∀ ⦃x y⦄, Adj x y → ‖f x - f y‖ ^ 2 ≤ Δ ^ 2) :
    MeasureZeroConcentratedDP Adj (gaussianProjectionMechanism K f σ) (Δ ^ 2 / (2 * σ ^ 2)) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have : (σ ^ 2 : ℝ) = 0 := congrArg NNReal.toReal h0
    exact (sq_pos_of_pos hσ).ne' this
  have hgauss : MeasureZeroConcentratedDP Adj
      (fun x => Measure.pi fun q : Q => gaussianReal (f x q) ⟨σ ^ 2, sq_nonneg σ⟩)
      (Δ ^ 2 / (2 * σ ^ 2)) :=
    measureZeroConcentratedDP_pi_gaussianReal_isotropic hv fun x y hxy => by
      simpa only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply] using hf hxy
  have : ∀ x : D, IsProbabilityMeasure
      (Measure.pi fun q : Q => gaussianReal (f x q) ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun x => @Measure.pi.instIsProbabilityMeasure Q (fun _ => ℝ) _ _ _
      (fun q => instIsProbabilityMeasureGaussianReal (f x q) _)
  exact hgauss.map ((measurable_metricProjection hne hc hK).comp (by fun_prop))

/-- **`(ε, δ)`-DP of the calibrated Gaussian projection mechanism** (cf. [Vadhan2016, §7.3,
p. 62]): for any nonempty complete convex `K`, `0 < Δ`, `0 < ε`, `0 < δ ≤ 1`, and query
`f : D → EuclideanSpace ℝ Q` with `ℓ₂`-sensitivity `‖f x - f y‖ ≤ Δ`, running
`gaussianProjectionMechanism` at scale `gaussianProjectionScale Δ ε δ` satisfies
`(ε, ofReal δ)`-measure-DP. -/
theorem measureDifferentiallyPrivate_gaussianProjectionMechanism {Adj : D → D → Prop}
    {K : Set (EuclideanSpace ℝ Q)} (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    {f : D → EuclideanSpace ℝ Q} {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hf : ∀ ⦃x y⦄, Adj x y → ‖f x - f y‖ ≤ Δ) :
    MeasureDifferentiallyPrivate Adj
      (gaussianProjectionMechanism K f (gaussianProjectionScale Δ ε δ))
      ε (ENNReal.ofReal δ) := by
  have hσ : 0 < gaussianProjectionScale Δ ε δ := gaussianProjectionScale_pos hΔ hε hδ0 hδ1
  have : ∀ x : D, IsProbabilityMeasure
      (gaussianProjectionMechanism K f (gaussianProjectionScale Δ ε δ) x) :=
    fun x => isProbabilityMeasure_gaussianProjectionMechanism hne hc hK f _ x
  have hzcdp := measureZeroConcentratedDP_gaussianProjectionMechanism (Adj := Adj) (f := f)
    hne hc hK hσ (fun _ _ hxy => pow_le_pow_left₀ (norm_nonneg _) (hf hxy) 2)
  have hρpos : 0 < zcdpBudgetOfApproxDP ε δ := zcdpBudgetOfApproxDP_pos hε hδ0 hδ1
  have hbudget : Δ ^ 2 / (2 * gaussianProjectionScale Δ ε δ ^ 2) = zcdpBudgetOfApproxDP ε δ := by
    rw [gaussianProjectionScale, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hΔ.ne', hρpos.ne']
  rw [hbudget] at hzcdp
  exact hzcdp.measureDifferentiallyPrivate_of_zcdpBudgetOfApproxDP hε.le hδ0

/-- Squared projection error `g ↦ ‖metricProjection K (y + σ • g) - y‖²` is integrable under
`stdGaussian` whenever `K` is complete, convex, bounded, and `y ∈ K`. -/
private theorem integrable_norm_metricProjection_sub_sq {K : Set (EuclideanSpace ℝ Q)}
    (hc : IsComplete K) (hK : Convex ℝ K) (hbdd : Bornology.IsBounded K)
    {y : EuclideanSpace ℝ Q} (hy : y ∈ K) (σ : ℝ) :
    Integrable (fun g : EuclideanSpace ℝ Q => ‖Cslib.metricProjection K (y + σ • g) - y‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ Q)) := by
  have hne : K.Nonempty := ⟨y, hy⟩
  have hcont_proj : Continuous (Cslib.metricProjection K) :=
    (Cslib.lipschitzWith_metricProjection hne hc hK).continuous
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ Q)
  have hR' (z : EuclideanSpace ℝ Q) (hz : z ∈ K) : ‖z‖ ≤ max R 0 := by
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    exact hzR.trans (le_max_left R 0)
  refine (integrable_const ((2 * max R 0) ^ 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hmem := Cslib.metricProjection_mem hne hc hK (y + σ • g)
  have h1 : ‖Cslib.metricProjection K (y + σ • g) - y‖ ≤ 2 * max R 0 :=
    (norm_sub_le _ _).trans (by linarith [hR' _ hmem, hR' _ hy])
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- **Expected squared `ℓ₂` error of the Gaussian projection mechanism** (cf. [Vadhan2016, §7.3,
p. 63]): if `K` is complete, convex, and bounded, `f x ∈ K`, and `0 ≤ σ`, then
`𝔼_{yh ~ M x}[‖yh - f x‖²] ≤ 2 · σ · gaussianMeanWidth K`. -/
theorem integral_norm_sq_gaussianProjectionMechanism_le {K : Set (EuclideanSpace ℝ Q)}
    (hc : IsComplete K) (hK : Convex ℝ K) (hbdd : Bornology.IsBounded K)
    (f : D → EuclideanSpace ℝ Q) {σ : ℝ} (hσ : 0 ≤ σ) {x : D} (hx : f x ∈ K) :
    ∫ yh, ‖yh - f x‖ ^ 2 ∂gaussianProjectionMechanism K f σ x ≤ 2 * σ * gaussianMeanWidth K := by
  have hne : K.Nonempty := ⟨f x, hx⟩
  have hcont_proj : Continuous (Cslib.metricProjection K) :=
    (Cslib.lipschitzWith_metricProjection hne hc hK).continuous
  rw [gaussianProjectionMechanism_eq_map_stdGaussian hne hc hK f σ x,
    integral_map (by fun_prop) (by fun_prop)]
  have hint_lhs := integrable_norm_metricProjection_sub_sq hc hK hbdd hx σ
  have hint_rhs : Integrable (fun g : EuclideanSpace ℝ Q => 2 * σ * symmSupport K g)
      (stdGaussian (EuclideanSpace ℝ Q)) :=
    (integrable_symmSupport_stdGaussian hne hbdd).const_mul (2 * σ)
  calc ∫ g, ‖Cslib.metricProjection K (f x + σ • g) - f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ Q)
      ≤ ∫ g, 2 * σ * symmSupport K g ∂stdGaussian (EuclideanSpace ℝ Q) := by
        refine integral_mono hint_lhs hint_rhs fun g => ?_
        have hpt := norm_metricProjection_sub_sq_le_two_mul_symmSupport hc hK hbdd hx (f x + σ • g)
        rw [add_sub_cancel_left, symmSupport_smul, abs_of_nonneg hσ, ← mul_assoc] at hpt
        exact hpt
    _ = 2 * σ * gaussianMeanWidth K := integral_const_mul _ _

/-- **Expected average `ℓ₁` error of the Gaussian projection mechanism** (cf. [Vadhan2016, §7.3,
p. 64]): for nonempty `Q`, complete convex bounded `K`, `f x ∈ K`, and `0 ≤ σ`,
`𝔼_{yh ~ M x}[|Q|⁻¹ ∑_{q ∈ Q} |yh q - f x q|] ≤ √(2 · σ · gaussianMeanWidth K / |Q|)`. -/
theorem integral_avg_l1_gaussianProjectionMechanism_le [Nonempty Q] {K : Set (EuclideanSpace ℝ Q)}
    (hc : IsComplete K) (hK : Convex ℝ K) (hbdd : Bornology.IsBounded K)
    (f : D → EuclideanSpace ℝ Q) {σ : ℝ} (hσ : 0 ≤ σ) {x : D} (hx : f x ∈ K) :
    ∫ yh, (Fintype.card Q : ℝ)⁻¹ * ∑ q : Q, |yh q - f x q| ∂gaussianProjectionMechanism K f σ x ≤
      Real.sqrt (2 * σ * gaussianMeanWidth K / Fintype.card Q) := by
  have hne : K.Nonempty := ⟨f x, hx⟩
  have hcont_proj : Continuous (Cslib.metricProjection K) :=
    (Cslib.lipschitzWith_metricProjection hne hc hK).continuous
  have hQpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  set P : EuclideanSpace ℝ Q → EuclideanSpace ℝ Q := fun g => Cslib.metricProjection K (f x + σ • g)
  set F : EuclideanSpace ℝ Q → ℝ := fun g => (Fintype.card Q : ℝ)⁻¹ * ∑ q : Q, |P g q - f x q|
  have hcs (g : EuclideanSpace ℝ Q) : F g ^ 2 ≤ (Fintype.card Q : ℝ)⁻¹ * ‖P g - f x‖ ^ 2 := by
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
      (fun q => |P g q - f x q|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hnorm : ∑ q : Q, (P g q - f x q) ^ 2 = ‖P g - f x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    rw [hnorm] at hsum
    dsimp only [F]
    rw [mul_pow, inv_pow, sq (Fintype.card Q : ℝ), mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((inv_mul_le_iff₀ hQpos).mpr (by linarith)) (inv_nonneg.mpr hQpos.le)
  have hint_norm2 := integrable_norm_metricProjection_sub_sq hc hK hbdd hx σ
  have hcont_F : Continuous F := by
    dsimp only [F, P]
    fun_prop
  have hint_Fsq : Integrable (fun g => F g ^ 2) (stdGaussian (EuclideanSpace ℝ Q)) :=
    (hint_norm2.const_mul (Fintype.card Q : ℝ)⁻¹).mono'
      (hcont_F.pow 2).aestronglyMeasurable
      (ae_of_all _ fun g => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hcs g)
  have hint_F : Integrable F (stdGaussian (EuclideanSpace ℝ Q)) := by
    refine ((integrable_const (1 : ℝ)).add hint_Fsq).mono'
      hcont_F.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    have hF0 : 0 ≤ F g :=
      mul_nonneg (inv_nonneg.mpr hQpos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [Real.norm_of_nonneg hF0]
    change F g ≤ 1 + F g ^ 2
    nlinarith [sq_nonneg (F g - 1)]
  rw [gaussianProjectionMechanism_eq_map_stdGaussian hne hc hK f σ x,
    integral_map (by fun_prop) (by fun_prop)]
  have hjensen := (convexOn_pow 2).map_integral_le (μ := stdGaussian (EuclideanSpace ℝ Q))
    (continuous_pow 2).continuousOn isClosed_Ici
    (ae_of_all _ fun g => mul_nonneg (inv_nonneg.mpr hQpos.le)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hint_F hint_Fsq
  have hl2 : ∫ g, ‖P g - f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ Q) ≤
      2 * σ * gaussianMeanWidth K := by
    have hbase := integral_norm_sq_gaussianProjectionMechanism_le hc hK hbdd f hσ hx
    rwa [gaussianProjectionMechanism_eq_map_stdGaussian hne hc hK f σ x,
      integral_map (by fun_prop) (by fun_prop)] at hbase
  refine Real.le_sqrt_of_sq_le (hjensen.trans ?_)
  calc ∫ g, F g ^ 2 ∂stdGaussian (EuclideanSpace ℝ Q)
      ≤ ∫ g, (Fintype.card Q : ℝ)⁻¹ * ‖P g - f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ Q) :=
        integral_mono hint_Fsq (hint_norm2.const_mul _) hcs
    _ = (Fintype.card Q : ℝ)⁻¹ * ∫ g, ‖P g - f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ Q) :=
        integral_const_mul _ _
    _ ≤ (Fintype.card Q : ℝ)⁻¹ * (2 * σ * gaussianMeanWidth K) :=
        mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr hQpos.le)
    _ = 2 * σ * gaussianMeanWidth K / Fintype.card Q := by rw [inv_mul_eq_div]

end ProjectionMechanism

/-! ### Section 3: Counting-query polytope instantiation -/

section CountingQueryPolytope

variable {X Q ι : Type*}

/-- Empirical counting-query answer vector in `EuclideanSpace ℝ Q` [Vadhan2016, §7.3, p. 62]. -/
@[expose] noncomputable def countingQueryEuclid [Fintype ι] (q : Q → X → Bool) (x : ι → X) :
    EuclideanSpace ℝ Q :=
  WithLp.toLp 2 (countingQueryVec q x)

/-- The counting-query polytope `K = convexHull ℝ {a_w : w ∈ X} ⊆ EuclideanSpace ℝ Q`
[Vadhan2016, §7.3, p. 62]. -/
@[expose] def countingQueryPolytope (q : Q → X → Bool) : Set (EuclideanSpace ℝ Q) :=
  convexHull ℝ (Set.range fun w : X => WithLp.toLp 2 (vertexVec q w))

/-- A uniform finite average of points in a convex set lies in that set. -/
private theorem uniformAvg_mem_of_convex {ι V : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup V] [Module ℝ V] {K : Set V} (hK : Convex ℝ K) {v : ι → V}
    (hv : ∀ i, v i ∈ K) : (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i ∈ K := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  have hcm := hK.centerMass_mem (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (z := v) (fun _ _ => by positivity) (hsum ▸ zero_lt_one) (fun i _ => hv i)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum, ← Finset.smul_sum] at hcm

/-- Every empirical counting-query answer vector lies in `countingQueryPolytope q`. -/
theorem countingQueryEuclid_mem_countingQueryPolytope [Fintype ι] [Nonempty ι]
    (q : Q → X → Bool) (x : ι → X) :
    countingQueryEuclid q x ∈ countingQueryPolytope q := by
  have heq : (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, WithLp.toLp 2 (vertexVec q (x i)) =
      countingQueryEuclid q x := by
    ext j
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      countingQueryEuclid, countingQueryVec, vertexVec, inv_mul_eq_div]
    congr 1
    simp [Finset.sum_boole]
  rw [← heq]
  exact uniformAvg_mem_of_convex (convex_convexHull ℝ _) fun i => subset_convexHull ℝ _ ⟨x i, rfl⟩

/-- `ℓ₂`-sensitivity of `countingQueryEuclid q` under `HammingAdjacent` is at most
`√|Q| / |ι|`. -/
theorem norm_countingQueryEuclid_sub_le [Fintype Q] [Fintype ι] [Nonempty ι]
    (q : Q → X → Bool) {x y : ι → X} (hxy : HammingAdjacent x y) :
    ‖countingQueryEuclid q x - countingQueryEuclid q y‖ ≤
      Real.sqrt (Fintype.card Q) / Fintype.card ι := by
  have hcoord (j : Q) : |countingQueryVec q x j - countingQueryVec q y j| ≤ 1 / Fintype.card ι := by
    have hqeq (z : ι → X) :
        countingQueryVec q z j = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if q j (z i) then 1 else 0 := by
      simp [countingQueryVec, Finset.sum_boole, inv_mul_eq_div]
    rw [hqeq x, hqeq y]
    exact sensitivity_average_unit (f := fun w => if q j w then (1 : ℝ) else 0)
      (fun w => by cases q j w <;> norm_num) (fun w => by cases q j w <;> norm_num) hxy
  have hsq : ‖countingQueryEuclid q x - countingQueryEuclid q y‖ ^ 2 ≤
      (Real.sqrt (Fintype.card Q) / Fintype.card ι) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ j : Q, (countingQueryEuclid q x j - countingQueryEuclid q y j) ^ 2
        ≤ ∑ _j : Q, (1 / (Fintype.card ι : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = Fintype.card Q / (Fintype.card ι : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Gaussian mean width of the counting-query polytope** (cf. [Vadhan2016, §7.3, p. 63]):
`gaussianMeanWidth (countingQueryPolytope q) ≤ √(2 · |Q| · log (2 · |X|))`. -/
theorem gaussianMeanWidth_countingQueryPolytope_le [Fintype Q] [Fintype X] [Nonempty X]
    (q : Q → X → Bool) :
    gaussianMeanWidth (countingQueryPolytope q) ≤
      Real.sqrt (2 * Fintype.card Q * Real.log (2 * Fintype.card X)) := by
  refine gaussianMeanWidth_convexHull_range_le (fun w => WithLp.toLp 2 (vertexVec q w)) fun w => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ j : Q, (vertexVec q w j) ^ 2
      ≤ ∑ _j : Q, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        unfold vertexVec
        cases q j w <;> norm_num
    _ = Fintype.card Q := by simp

/-- The calibrated Gaussian projection mechanism on the counting-query polytope
`countingQueryPolytope q` (cf. [Vadhan2016, §7.3, pp. 62–64]). -/
@[expose] noncomputable def countingQueryProjectionMechanism [Fintype Q] [Fintype ι]
    (q : Q → X → Bool) (ε δ : ℝ) : (ι → X) → Measure (EuclideanSpace ℝ Q) :=
  gaussianProjectionMechanism (countingQueryPolytope q) (countingQueryEuclid q)
    (gaussianProjectionScale (Real.sqrt (Fintype.card Q) / Fintype.card ι) ε δ)

/-- Compactness of `countingQueryPolytope q` for any universe `X` (since `{0, 1}^Q` is finite). -/
private theorem isCompact_countingQueryPolytope [Finite Q] (q : Q → X → Bool) :
    IsCompact (countingQueryPolytope q) := by
  have : Fintype Q := Fintype.ofFinite Q
  have hfin : (Set.range fun w : X => WithLp.toLp 2 (vertexVec q w)).Finite := by
    have hsub : (Set.range fun w : X => WithLp.toLp 2 (vertexVec q w)) ⊆
        Set.range fun b : Q → Bool => WithLp.toLp 2 fun j => if b j then (1 : ℝ) else 0 := by
      rintro _ ⟨w, rfl⟩
      exact ⟨fun j => q j w, rfl⟩
    exact (Set.finite_range _).subset hsub
  exact hfin.isCompact_convexHull ℝ

/-- **`(ε, δ)`-DP of `countingQueryProjectionMechanism`** (cf. [Vadhan2016, §7.3, p. 62]), holding
for arbitrary nonempty universe `X` (finite or infinite). -/
theorem measureDifferentiallyPrivate_countingQueryProjectionMechanism
    [Fintype Q] [Nonempty Q] [Nonempty X] [Fintype ι] [Nonempty ι]
    (q : Q → X → Bool) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasureDifferentiallyPrivate HammingAdjacent
      (countingQueryProjectionMechanism (ι := ι) q ε δ) ε (ENNReal.ofReal δ) := by
  have hne : (countingQueryPolytope q).Nonempty := (Set.range_nonempty _).convexHull
  have hΔ : 0 < Real.sqrt (Fintype.card Q) / Fintype.card ι :=
    div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (Nat.cast_pos.mpr Fintype.card_pos)
  exact measureDifferentiallyPrivate_gaussianProjectionMechanism hne
    (isCompact_countingQueryPolytope q).isComplete (convex_convexHull ℝ _) hΔ hε hδ0 hδ1
    fun _ _ hxy => norm_countingQueryEuclid_sub_le q hxy

/-- **Average per-query error of `countingQueryProjectionMechanism`** (structural bound in terms of
`gaussianProjectionScale`; cf. [Vadhan2016, §7.3, pp. 63–64]). -/
theorem integral_avg_l1_countingQueryProjectionMechanism_le
    [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] [Fintype ι] [Nonempty ι]
    (q : Q → X → Bool) (ε δ : ℝ) (x : ι → X) :
    ∫ yh, (Fintype.card Q : ℝ)⁻¹ * ∑ j : Q, |yh j - countingQueryVec q x j|
        ∂countingQueryProjectionMechanism q ε δ x ≤
      Real.sqrt (2 * gaussianProjectionScale (Real.sqrt (Fintype.card Q) / Fintype.card ι) ε δ *
        Real.sqrt (2 * Fintype.card Q * Real.log (2 * Fintype.card X)) / Fintype.card Q) := by
  have hcmp := isCompact_countingQueryPolytope q
  have hσ : 0 ≤ gaussianProjectionScale (Real.sqrt (Fintype.card Q) / Fintype.card ι) ε δ :=
    div_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hbase := integral_avg_l1_gaussianProjectionMechanism_le hcmp.isComplete
    (convex_convexHull ℝ _) hcmp.isBounded (countingQueryEuclid q) hσ
    (countingQueryEuclid_mem_countingQueryPolytope q x)
  refine hbase.trans (Real.sqrt_le_sqrt ?_)
  gcongr
  exact gaussianMeanWidth_countingQueryPolytope_le q

/-- **Average per-query error of `countingQueryProjectionMechanism` in the `ε ≤ log (1 / δ)`
regime** (cf. [Vadhan2016, §7.3, p. 64]):
`𝔼_{yh ~ M x}[|Q|⁻¹ ∑_j |yh j - q_j(x)|] ≤ √(4 √2 · √(log (2 |X|) · log (1 / δ)) / (ε |ι|))`. -/
theorem integral_avg_l1_countingQueryProjectionMechanism_le_of_le_log
    [Fintype Q] [Nonempty Q] [Fintype X] [Nonempty X] [Fintype ι] [Nonempty ι]
    (q : Q → X → Bool) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hreg : ε ≤ Real.log (1 / δ))
    (x : ι → X) :
    ∫ yh, (Fintype.card Q : ℝ)⁻¹ * ∑ j : Q, |yh j - countingQueryVec q x j|
        ∂countingQueryProjectionMechanism q ε δ x ≤
      Real.sqrt (4 * Real.sqrt 2 *
        Real.sqrt (Real.log (2 * Fintype.card X) * Real.log (1 / δ)) / (ε * Fintype.card ι)) := by
  have hQpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hXpos : (1 : ℝ) ≤ 2 * Fintype.card X := by
    have : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.mpr Fintype.card_pos
    linarith
  have hlogX : 0 ≤ Real.log (2 * Fintype.card X) := Real.log_nonneg hXpos
  have hbase := integral_avg_l1_countingQueryProjectionMechanism_le q ε δ x
  have hσle := gaussianProjectionScale_le_two_mul_sqrt_log
    (Δ := Real.sqrt (Fintype.card Q) / Fintype.card ι)
    (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hε hδ0 hreg
  refine hbase.trans (Real.sqrt_le_sqrt ?_)
  have hstep : 2 * gaussianProjectionScale (Real.sqrt (Fintype.card Q) / Fintype.card ι) ε δ *
      Real.sqrt (2 * Fintype.card Q * Real.log (2 * Fintype.card X)) / Fintype.card Q ≤
      2 * (2 * (Real.sqrt (Fintype.card Q) / Fintype.card ι) * Real.sqrt (Real.log (1 / δ)) / ε) *
        Real.sqrt (2 * Fintype.card Q * Real.log (2 * Fintype.card X)) / Fintype.card Q := by
    gcongr
  refine hstep.trans_eq ?_
  have hsqrt1 : Real.sqrt (2 * Fintype.card Q * Real.log (2 * Fintype.card X)) =
      Real.sqrt 2 * Real.sqrt (Fintype.card Q) * Real.sqrt (Real.log (2 * Fintype.card X)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  have hsqrt2 : Real.sqrt (Real.log (2 * Fintype.card X) * Real.log (1 / δ)) =
      Real.sqrt (Real.log (2 * Fintype.card X)) * Real.sqrt (Real.log (1 / δ)) :=
    Real.sqrt_mul hlogX _
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsqrt1, hsqrt2]
  field_simp [hQpos.ne', hn0, hε.ne']
  rw [Real.sq_sqrt hQpos.le]
  ring

end CountingQueryPolytope

/-! ### Section 4: SDP / Gram relaxation and Grothendieck Gaussian mean width bound -/

section SDPRelaxation

variable {κ : Type*}

/-- The `±1` outer-product polytope `L₀ = convexHull ℝ {σ ⊗ τ : σ, τ ∈ {±1}^κ}` in
`EuclideanSpace ℝ (κ × κ)` [Vadhan2016, §7.3, p. 64]. -/
@[expose] def signOuterPolytope (κ : Type*) : Set (EuclideanSpace ℝ (κ × κ)) :=
  convexHull ℝ (Set.range fun p : (κ → Bool) × (κ → Bool) =>
    WithLp.toLp 2 fun ij : κ × κ =>
      (if p.1 ij.1 then (1 : ℝ) else -1) * (if p.2 ij.2 then 1 else -1))

/-- The **SDP / Gram relaxation** `L ⊆ EuclideanSpace ℝ (κ × κ)` [Vadhan2016, §7.3, p. 65]:
off-diagonal blocks `V_{ij} = M (.inl i) (.inr j)` of positive semidefinite `(κ ⊕ κ) × (κ ⊕ κ)`
correlation matrices (`M.PosSemidef`, `∀ a, M a a = 1`). -/
@[expose] def sdpRelaxation (κ : Type*) : Set (EuclideanSpace ℝ (κ × κ)) :=
  {V | ∃ M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ,
    M.PosSemidef ∧ (∀ a, M a a = 1) ∧ ∀ i j, M (.inl i) (.inr j) = V (i, j)}

/-- Exact equivalence between the PSD block-matrix definition `sdpRelaxation κ` and Vadhan's
unit-vector Gram characterization [Vadhan2016, §7.3, p. 65]:
`V ∈ sdpRelaxation κ ↔ ∃ u v : κ → EuclideanSpace ℝ (κ ⊕ κ), (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧
∀ i j, V (i, j) = ⟪u i, v j⟫`. -/
theorem mem_sdpRelaxation_iff_exists_unit_vectors [Fintype κ] (V : EuclideanSpace ℝ (κ × κ)) :
    V ∈ sdpRelaxation κ ↔
      ∃ (u v : κ → EuclideanSpace ℝ (κ ⊕ κ)),
        (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ ∀ i j, V (i, j) = ⟪u i, v j⟫ := by
  constructor
  · rintro ⟨M, hM, hdiag, hoff⟩
    obtain ⟨w, hw⟩ := hM.exists_gram_vectors (Equiv.refl (κ ⊕ κ))
    refine ⟨fun i => w (.inl i), fun j => w (.inr j), fun i => ?_, fun j => ?_, fun i j => ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hw, hdiag]
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hw, hdiag]
    · rw [hw, hoff]
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨Matrix.gram ℝ (Sum.elim u v), Matrix.posSemidef_gram ℝ _, fun a => ?_, fun i j => ?_⟩
    · cases a with
      | inl i => simp [Matrix.gram_apply, hu i]
      | inr j => simp [Matrix.gram_apply, hv j]
    · simp [Matrix.gram_apply, huv i j]

/-- Any rank-1 outer product of real vectors in `[-1, 1]^κ` belongs to `sdpRelaxation κ` (by
lifting each scalar `c ∈ [-1, 1]` to a unit vector in `ℝ³`). -/
theorem outerProduct_mem_sdpRelaxation {u v : κ → ℝ} (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    WithLp.toLp 2 (fun ij : κ × κ => u ij.1 * v ij.2) ∈ sdpRelaxation κ := by
  let liftL (i : κ) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![u i, Real.sqrt (1 - u i ^ 2), 0]
  let liftR (j : κ) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![v j, 0, Real.sqrt (1 - v j ^ 2)]
  have hu2 (i : κ) : u i ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [hu i, abs_nonneg (u i)]
  have hv2 (j : κ) : v j ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [hv j, abs_nonneg (v j)]
  refine ⟨Matrix.gram ℝ (Sum.elim liftL liftR), Matrix.posSemidef_gram ℝ _, fun a => ?_,
    fun i j => ?_⟩
  · cases a with
    | inl i =>
      simp only [Matrix.gram_apply, Sum.elim_inl, liftL, EuclideanSpace.inner_toLp_toLp,
        star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsq := Real.mul_self_sqrt (sub_nonneg.mpr (hu2 i))
      nlinarith [sq (u i)]
    | inr j =>
      simp only [Matrix.gram_apply, Sum.elim_inr, liftR, EuclideanSpace.inner_toLp_toLp,
        star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsq := Real.mul_self_sqrt (sub_nonneg.mpr (hv2 j))
      nlinarith [sq (v j)]
  · simp [Matrix.gram_apply, liftL, liftR, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Fin.sum_univ_three, mul_comm]

/-- `sdpRelaxation κ` is nonempty (contains the all-ones matrix). -/
theorem nonempty_sdpRelaxation : (sdpRelaxation κ).Nonempty :=
  ⟨WithLp.toLp 2 fun _ => (1 : ℝ), by
    simpa using outerProduct_mem_sdpRelaxation (u := fun _ : κ => (1 : ℝ))
      (v := fun _ : κ => (1 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)⟩

/-- `sdpRelaxation κ` is convex. -/
theorem convex_sdpRelaxation : Convex ℝ (sdpRelaxation κ) := by
  rintro V₁ ⟨M₁, hM₁, hd₁, ho₁⟩ V₂ ⟨M₂, hM₂, hd₂, ho₂⟩ a b ha hb hab
  refine ⟨a • M₁ + b • M₂, (hM₁.smul ha).add (hM₂.smul hb), fun x => ?_, fun i j => ?_⟩
  · simp [hd₁ x, hd₂ x, hab]
  · simp [ho₁ i j, ho₂ i j]

/-- `sdpRelaxation κ` is compact (hence complete and bounded), as the continuous linear image of
the compact PSD elliptope `{M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ | M.PosSemidef ∧ ∀ a, M a a = 1}`. -/
theorem isCompact_sdpRelaxation : IsCompact (sdpRelaxation κ) := by
  set S : Set (Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) := {M | M.PosSemidef ∧ ∀ a, M a a = 1}
  have hS_closed : IsClosed S := by
    change IsClosed ({M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ | M.PosSemidef} ∩
      {M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ | ∀ a, M a a = 1})
    refine (isClosed_setOfPred_posSemidef (n := κ ⊕ κ) (R := ℝ)).inter ?_
    have heq : {M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ | ∀ a, M a a = 1} =
        ⋂ a : κ ⊕ κ, {M : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ | M a a = 1} := by
      ext M
      simp
    rw [heq]
    exact isClosed_iInter fun a => isClosed_eq ((continuous_apply a).comp (continuous_apply a))
      continuous_const
  have hbox : IsCompact (Set.univ.pi fun _ : κ ⊕ κ => Set.univ.pi fun _ : κ ⊕ κ =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hS_sub : S ⊆ Set.univ.pi fun _ : κ ⊕ κ => Set.univ.pi fun _ : κ ⊕ κ =>
      Set.Icc (-1 : ℝ) 1 := by
    intro M ⟨hM, hdiag⟩ a _ b _
    have hcs := hM.norm_apply_le_sqrt_mul_sqrt a b
    rw [RCLike.re_to_real, RCLike.re_to_real, hdiag a, hdiag b, Real.sqrt_one, mul_one,
      Real.norm_eq_abs, abs_le] at hcs
    exact hcs
  have hS_compact : IsCompact S := hbox.of_isClosed_subset hS_closed hS_sub
  let proj : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ → EuclideanSpace ℝ (κ × κ) :=
    fun M => WithLp.toLp 2 fun ij => M (Sum.inl ij.1) (Sum.inr ij.2)
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij =>
      (continuous_apply (Sum.inr ij.2)).comp (continuous_apply (Sum.inl ij.1)))
  have himg : sdpRelaxation κ = proj '' S := by
    ext V
    simp only [sdpRelaxation, Set.mem_ofPred_eq, Set.mem_image, S, proj]
    constructor
    · rintro ⟨M, hM, hd, ho⟩
      refine ⟨M, ⟨hM, hd⟩, ?_⟩
      ext ij
      exact ho ij.1 ij.2
    · rintro ⟨M, ⟨hM, hd⟩, rfl⟩
      exact ⟨M, hM, hd, fun _ _ => rfl⟩
  rw [himg]
  exact hS_compact.image hproj_cont

/-- `sdpRelaxation κ` is bounded (every entry has magnitude at most `1`, so `‖V‖ ≤ |κ|`). -/
theorem isBounded_sdpRelaxation [Finite κ] : Bornology.IsBounded (sdpRelaxation κ) := by
  have : Fintype κ := Fintype.ofFinite κ
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (κ × κ)))
    (r := Fintype.card κ)).subset fun V hV => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨u, v, hu, hv, huv⟩ := (mem_sdpRelaxation_iff_exists_unit_vectors V).mp hV
  refine (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ p : κ × κ, (V p) ^ 2
      ≤ ∑ _p : κ × κ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        rw [huv p.1 p.2, ← sq_abs]
        have h1 : |⟪u p.1, v p.2⟫| ≤ 1 := by
          simpa [hu p.1, hv p.2] using abs_real_inner_le_norm (u p.1) (v p.2)
        nlinarith [abs_nonneg ⟪u p.1, v p.2⟫]
    _ = (Fintype.card κ : ℝ) ^ 2 := by
        simp [Fintype.card_prod, sq]

/-- `signOuterPolytope κ ⊆ sdpRelaxation κ`. -/
theorem signOuterPolytope_subset_sdpRelaxation : signOuterPolytope κ ⊆ sdpRelaxation κ := by
  refine convexHull_min ?_ convex_sdpRelaxation
  rintro _ ⟨⟨σ, τ⟩, rfl⟩
  exact outerProduct_mem_sdpRelaxation
    (u := fun i => if σ i then (1 : ℝ) else -1)
    (v := fun j => if τ j then (1 : ℝ) else -1)
    (fun i => by cases σ i <;> norm_num) (fun j => by cases τ j <;> norm_num)

/-- The symmetric support function of `signOuterPolytope κ` at `g` equals the `ℓ∞ → ℓ₁` matrix norm
`Cslib.ForMathlib.Matrix.inftyToOneNorm` of `g`. -/
theorem symmSupport_signOuterPolytope_eq_inftyToOneNorm [Fintype κ]
    (g : EuclideanSpace ℝ (κ × κ)) :
    symmSupport (signOuterPolytope κ) g =
      Cslib.ForMathlib.Matrix.inftyToOneNorm (Matrix.of fun i j => g (i, j)) := by
  classical
  let A : Matrix κ κ ℝ := Matrix.of fun i j => g (i, j)
  rw [signOuterPolytope, symmSupport_convexHull_range]
  refine le_antisymm (Finset.sup'_le _ _ fun ⟨σ, τ⟩ _ => ?_)
    ((Cslib.ForMathlib.Matrix.inftyToOneNorm_le_iff A).mpr fun σ τ => ?_)
  · have hinner : ⟪WithLp.toLp 2 (fun ij : κ × κ =>
        (if σ ij.1 then (1 : ℝ) else -1) * (if τ ij.2 then 1 else -1)), g⟫ =
        ∑ i, ∑ j, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then 1 else -1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [star_trivial, Matrix.of_apply, A]
      ring
    rw [hinner]
    exact Cslib.ForMathlib.Matrix.abs_sum_sign_le_inftyToOneNorm A σ τ
  · have hinner : ∑ i, ∑ j, A i j * (if σ i then (1 : ℝ) else -1) * (if τ j then 1 else -1) =
        ⟪WithLp.toLp 2 (fun ij : κ × κ =>
          (if σ ij.1 then (1 : ℝ) else -1) * (if τ ij.2 then 1 else -1)), g⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [star_trivial, Matrix.of_apply, A]
      ring
    rw [hinner]
    exact Finset.le_sup' (f := fun p : (κ → Bool) × (κ → Bool) =>
      |⟪WithLp.toLp 2 (fun ij : κ × κ =>
        (if p.1 ij.1 then (1 : ℝ) else -1) * (if p.2 ij.2 then 1 else -1)), g⟫|)
      (Finset.mem_univ (σ, τ))

/-- **Grothendieck support-function bound** (cf. [Vadhan2016, §7.3, p. 65]):
for every direction `g : EuclideanSpace ℝ (κ × κ)`,
`symmSupport (sdpRelaxation κ) g ≤ krivineConstant · symmSupport (signOuterPolytope κ) g`. -/
theorem symmSupport_sdpRelaxation_le [Fintype κ] (g : EuclideanSpace ℝ (κ × κ)) :
    symmSupport (sdpRelaxation κ) g ≤
      Cslib.ForMathlib.Matrix.krivineConstant * symmSupport (signOuterPolytope κ) g := by
  rw [symmSupport_signOuterPolytope_eq_inftyToOneNorm]
  refine (symmSupport_le_iff nonempty_sdpRelaxation isBounded_sdpRelaxation).mpr fun V hV => ?_
  obtain ⟨u, v, hu, hv, huv⟩ := (mem_sdpRelaxation_iff_exists_unit_vectors V).mp hV
  let A : Matrix κ κ ℝ := Matrix.of fun i j => g (i, j)
  have hinner : ⟪V, g⟫ = ∑ i, ∑ j, A i j * ⟪u i, v j⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_trivial, Matrix.of_apply, A, huv i j]
  rw [hinner]
  exact Cslib.ForMathlib.Matrix.grothendieck_inequality A u v
    (fun i => (hu i).le) (fun j => (hv j).le)

/-- **Gaussian mean width of `signOuterPolytope κ`** (cf. [Vadhan2016, §7.3, p. 65]):
`gaussianMeanWidth (signOuterPolytope κ) ≤ |κ| · √(2 · (2 |κ| + 1) · log 2)`. -/
theorem gaussianMeanWidth_signOuterPolytope_le [Fintype κ] :
    gaussianMeanWidth (signOuterPolytope κ) ≤
      Fintype.card κ * Real.sqrt (2 * (2 * Fintype.card κ + 1) * Real.log 2) := by
  classical
  have hle := gaussianMeanWidth_convexHull_range_le
    (fun p : (κ → Bool) × (κ → Bool) => WithLp.toLp 2 fun ij : κ × κ =>
      (if p.1 ij.1 then (1 : ℝ) else -1) * (if p.2 ij.2 then 1 else -1))
    (R := (Fintype.card κ : ℝ) ^ 2) fun ⟨σ, τ⟩ => by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      have hterm (i j : κ) :
          ((if σ i then (1 : ℝ) else -1) * (if τ j then 1 else -1)) ^ 2 = 1 := by
        cases σ i <;> cases τ j <;> norm_num
      have hsum : ∑ i : κ, ∑ j : κ,
          ((WithLp.toLp 2 fun ij : κ × κ =>
            (if σ ij.1 then (1 : ℝ) else -1) * (if τ ij.2 then 1 else -1)) (i, j)) ^ 2 =
          (Fintype.card κ : ℝ) ^ 2 := by
        simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq]
      exact hsum.le
  refine hle.trans_eq ?_
  have hcard : (2 * Fintype.card ((κ → Bool) × (κ → Bool)) : ℝ) =
      (2 : ℝ) ^ (2 * Fintype.card κ + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [pow_succ', ← pow_add, ← two_mul]
  rw [hcard, Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show 2 * (Fintype.card κ : ℝ) ^ 2 * ((2 * Fintype.card κ + 1) * Real.log 2) =
      (Fintype.card κ : ℝ) ^ 2 * (2 * (2 * Fintype.card κ + 1) * Real.log 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **Gaussian mean width of the SDP relaxation `sdpRelaxation κ`** (cf. [Vadhan2016, §7.3,
p. 65]): `gaussianMeanWidth (sdpRelaxation κ) ≤ krivineConstant · |κ| · √(2 (2 |κ| + 1) log 2)`. -/
theorem gaussianMeanWidth_sdpRelaxation_le [Fintype κ] :
    gaussianMeanWidth (sdpRelaxation κ) ≤
      Cslib.ForMathlib.Matrix.krivineConstant * Fintype.card κ *
        Real.sqrt (2 * (2 * Fintype.card κ + 1) * Real.log 2) := by
  have hne0 : (signOuterPolytope κ).Nonempty := (Set.range_nonempty _).convexHull
  have hbdd0 : Bornology.IsBounded (signOuterPolytope κ) :=
    (isBounded_sdpRelaxation (κ := κ)).subset signOuterPolytope_subset_sdpRelaxation
  have hint_L := integrable_symmSupport_stdGaussian
    (nonempty_sdpRelaxation (κ := κ)) (isBounded_sdpRelaxation (κ := κ))
  have hint_L0 := (integrable_symmSupport_stdGaussian hne0 hbdd0).const_mul
    Cslib.ForMathlib.Matrix.krivineConstant
  have hmw : gaussianMeanWidth (sdpRelaxation κ) ≤
      Cslib.ForMathlib.Matrix.krivineConstant * gaussianMeanWidth (signOuterPolytope κ) := by
    calc gaussianMeanWidth (sdpRelaxation κ)
        ≤ ∫ g, Cslib.ForMathlib.Matrix.krivineConstant * symmSupport (signOuterPolytope κ) g
            ∂stdGaussian (EuclideanSpace ℝ (κ × κ)) :=
          integral_mono hint_L hint_L0 symmSupport_sdpRelaxation_le
      _ = Cslib.ForMathlib.Matrix.krivineConstant * gaussianMeanWidth (signOuterPolytope κ) :=
          integral_const_mul _ _
  calc gaussianMeanWidth (sdpRelaxation κ)
      ≤ Cslib.ForMathlib.Matrix.krivineConstant * gaussianMeanWidth (signOuterPolytope κ) := hmw
    _ ≤ Cslib.ForMathlib.Matrix.krivineConstant *
          (Fintype.card κ * Real.sqrt (2 * (2 * Fintype.card κ + 1) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (gaussianMeanWidth_signOuterPolytope_le (κ := κ))
          Cslib.ForMathlib.Matrix.krivineConstant_pos.le
    _ = Cslib.ForMathlib.Matrix.krivineConstant * Fintype.card κ *
          Real.sqrt (2 * (2 * Fintype.card κ + 1) * Real.log 2) := by ring

/-- Clean `O(|κ|^{3/2})` form of `gaussianMeanWidth_sdpRelaxation_le` for nonempty `κ`:
`gaussianMeanWidth (sdpRelaxation κ) ≤ krivineConstant · |κ| · √(6 · log 2 · |κ|)`. -/
theorem gaussianMeanWidth_sdpRelaxation_le_of_nonempty [Fintype κ] [Nonempty κ] :
    gaussianMeanWidth (sdpRelaxation κ) ≤
      Cslib.ForMathlib.Matrix.krivineConstant * Fintype.card κ *
        Real.sqrt (6 * Real.log 2 * Fintype.card κ) := by
  refine gaussianMeanWidth_sdpRelaxation_le.trans ?_
  have h1 : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hKpos := Cslib.ForMathlib.Matrix.krivineConstant_pos.le
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith))
    (mul_nonneg hKpos (Nat.cast_nonneg _))

end SDPRelaxation

/-! ### Section 5: SDP projection mechanism for product features, 2-way parities, and even
`(2 k)`-way conjunctions -/

section SDPMechanism

variable {X κ ι : Type*}

/-- Empirical matrix of product-feature queries `(a, b) ↦ |ι|⁻¹ ∑_i φ (x i) a * φ (x i) b`
in `EuclideanSpace ℝ (κ × κ)`. -/
@[expose] noncomputable def productFeatureQueryVec [Fintype ι] (φ : X → κ → ℝ) (x : ι → X) :
    EuclideanSpace ℝ (κ × κ) :=
  WithLp.toLp 2 fun p : κ × κ => queryAvg (fun w => φ w p.1 * φ w p.2) x

/-- Every empirical product-feature query vector of `[-1, 1]`-valued features lies in
`sdpRelaxation κ`. -/
theorem productFeatureQueryVec_mem_sdpRelaxation [Fintype ι] [Nonempty ι]
    {φ : X → κ → ℝ} (hφ : ∀ w a, |φ w a| ≤ 1) (x : ι → X) :
    productFeatureQueryVec φ x ∈ sdpRelaxation κ := by
  have heq : (Fintype.card ι : ℝ)⁻¹ •
      ∑ i : ι, WithLp.toLp 2 (fun p : κ × κ => φ (x i) p.1 * φ (x i) p.2) =
      productFeatureQueryVec φ x := by
    ext p
    simp [productFeatureQueryVec, queryAvg]
  rw [← heq]
  exact uniformAvg_mem_of_convex convex_sdpRelaxation fun i =>
    outerProduct_mem_sdpRelaxation (hφ (x i)) (hφ (x i))

/-- `ℓ₂`-sensitivity of `productFeatureQueryVec φ` under `HammingAdjacent` when pairwise product
values have oscillation at most `B`. -/
theorem norm_productFeatureQueryVec_sub_le [Fintype κ] [Fintype ι] [Nonempty ι]
    {φ : X → κ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ w w' a b, |φ w a * φ w b - φ w' a * φ w' b| ≤ B)
    {x y : ι → X} (hxy : HammingAdjacent x y) :
    ‖productFeatureQueryVec φ x - productFeatureQueryVec φ y‖ ≤
      B * Fintype.card κ / Fintype.card ι := by
  have hcoord (p : κ × κ) :
      |productFeatureQueryVec φ x p - productFeatureQueryVec φ y p| ≤ B / Fintype.card ι :=
    sensitivity_average_of_abs_sub_le (fun w w' => hosc w w' p.1 p.2) hxy
  have hsq : ‖productFeatureQueryVec φ x - productFeatureQueryVec φ y‖ ^ 2 ≤
      (B * Fintype.card κ / Fintype.card ι) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ p : κ × κ, (productFeatureQueryVec φ x p - productFeatureQueryVec φ y p) ^ 2
        ≤ ∑ _p : κ × κ, (B / Fintype.card ι) ^ 2 := Finset.sum_le_sum fun p _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord p) 2
      _ = (B * Fintype.card κ / Fintype.card ι) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
            Nat.cast_mul]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The calibrated **SDP projection mechanism** for product-feature queries on `κ × κ`
(cf. [Vadhan2016, §7.3, p. 65]): adds isotropic Gaussian noise calibrated to `ℓ₂`-sensitivity
`B · |κ| / |ι|` and projects onto `sdpRelaxation κ`. -/
@[expose] noncomputable def sdpProjectionMechanism [Fintype κ] [Fintype ι]
    (φ : X → κ → ℝ) (B ε δ : ℝ) : (ι → X) → Measure (EuclideanSpace ℝ (κ × κ)) :=
  gaussianProjectionMechanism (sdpRelaxation κ) (productFeatureQueryVec φ)
    (gaussianProjectionScale (B * Fintype.card κ / Fintype.card ι) ε δ)

/-- **`(ε, δ)`-DP of `sdpProjectionMechanism`.** -/
theorem measureDifferentiallyPrivate_sdpProjectionMechanism [Fintype κ] [Nonempty κ]
    [Fintype ι] [Nonempty ι] {φ : X → κ → ℝ} {B ε δ : ℝ} (hB : 0 < B)
    (hosc : ∀ w w' a b, |φ w a * φ w b - φ w' a * φ w' b| ≤ B)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasureDifferentiallyPrivate HammingAdjacent
      (sdpProjectionMechanism (ι := ι) φ B ε δ) ε (ENNReal.ofReal δ) :=
  measureDifferentiallyPrivate_gaussianProjectionMechanism nonempty_sdpRelaxation
    isCompact_sdpRelaxation.isComplete convex_sdpRelaxation
    (div_pos (mul_pos hB (Nat.cast_pos.mpr Fintype.card_pos)) (Nat.cast_pos.mpr Fintype.card_pos))
    hε hδ0 hδ1 fun _ _ hxy => norm_productFeatureQueryVec_sub_le hB.le hosc hxy

/-- **Average per-query error of `sdpProjectionMechanism`** (structural bound in terms of
`gaussianProjectionScale`, holding for all `0 ≤ B`). -/
theorem integral_avg_l1_sdpProjectionMechanism_le [Fintype κ] [Nonempty κ]
    [Fintype ι] [Nonempty ι] {φ : X → κ → ℝ} (hφ : ∀ w a, |φ w a| ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (ε δ : ℝ) (x : ι → X) :
    ∫ yh, (Fintype.card (κ × κ) : ℝ)⁻¹ * ∑ p : κ × κ, |yh p - productFeatureQueryVec φ x p|
        ∂sdpProjectionMechanism φ B ε δ x ≤
      Real.sqrt (2 * gaussianProjectionScale (B * Fintype.card κ / Fintype.card ι) ε δ *
        (Cslib.ForMathlib.Matrix.krivineConstant * Fintype.card κ *
          Real.sqrt (6 * Real.log 2 * Fintype.card κ)) / Fintype.card (κ × κ)) := by
  have hσ : 0 ≤ gaussianProjectionScale (B * Fintype.card κ / Fintype.card ι) ε δ :=
    div_nonneg (div_nonneg (mul_nonneg hB (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)
  have hbase := integral_avg_l1_gaussianProjectionMechanism_le isCompact_sdpRelaxation.isComplete
    convex_sdpRelaxation isBounded_sdpRelaxation (productFeatureQueryVec φ) hσ
    (productFeatureQueryVec_mem_sdpRelaxation hφ x)
  refine hbase.trans (Real.sqrt_le_sqrt ?_)
  gcongr
  exact gaussianMeanWidth_sdpRelaxation_le_of_nonempty

/-- **Average per-query error of `sdpProjectionMechanism` in the `ε ≤ log (1 / δ)` regime**
(cf. [Vadhan2016, §7.3, p. 65]):
`𝔼_{yh ~ M x}[|κ|⁻² ∑_{a, b} |yh(a, b) - q_{a, b}(x)|] ≤
  √(4 B · krivineConstant · √(6 log 2) · √|κ| · √(log (1 / δ)) / (ε |ι|))`. -/
theorem integral_avg_l1_sdpProjectionMechanism_le_of_le_log [Fintype κ] [Nonempty κ]
    [Fintype ι] [Nonempty ι] {φ : X → κ → ℝ} (hφ : ∀ w a, |φ w a| ≤ 1)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hδ0 : 0 < δ) (hreg : ε ≤ Real.log (1 / δ))
    (x : ι → X) :
    ∫ yh, (Fintype.card (κ × κ) : ℝ)⁻¹ * ∑ p : κ × κ, |yh p - productFeatureQueryVec φ x p|
        ∂sdpProjectionMechanism φ B ε δ x ≤
      Real.sqrt (4 * B * Cslib.ForMathlib.Matrix.krivineConstant * Real.sqrt (6 * Real.log 2) *
        Real.sqrt (Fintype.card κ) * Real.sqrt (Real.log (1 / δ)) / (ε * Fintype.card ι)) := by
  have hbase := integral_avg_l1_sdpProjectionMechanism_le hφ hB ε δ x
  have hσle := gaussianProjectionScale_le_two_mul_sqrt_log
    (by positivity : 0 ≤ B * Fintype.card κ / Fintype.card ι) hε hδ0 hreg
  refine hbase.trans (Real.sqrt_le_sqrt ?_)
  have hKpos := Cslib.ForMathlib.Matrix.krivineConstant_pos.le
  have hstep : 2 * gaussianProjectionScale (B * Fintype.card κ / Fintype.card ι) ε δ *
      (Cslib.ForMathlib.Matrix.krivineConstant * Fintype.card κ *
        Real.sqrt (6 * Real.log 2 * Fintype.card κ)) / Fintype.card (κ × κ) ≤
      2 * (2 * (B * Fintype.card κ / Fintype.card ι) * Real.sqrt (Real.log (1 / δ)) / ε) *
        (Cslib.ForMathlib.Matrix.krivineConstant * Fintype.card κ *
          Real.sqrt (6 * Real.log 2 * Fintype.card κ)) / Fintype.card (κ × κ) := by
    gcongr
  refine hstep.trans_eq ?_
  have hκ0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog2 : 0 ≤ 6 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)
  rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul hlog2]
  field_simp [hκ0, hn0, hε.ne']
  ring

/-! #### 5a. 2-way `±1` parities (Vadhan §7.3, pp. 64–65) -/

/-- The `±1` coordinate feature map `w ↦ (i ↦ if w i then 1 else -1)` for 2-way parities. -/
@[expose] def twoWayParityFeature (d : ℕ) (w : Fin d → Bool) (i : Fin d) : ℝ :=
  if w i then 1 else -1

/-- The SDP projection mechanism for all `d²` 2-way `±1` parities on `{±1}^d`
(cf. [Vadhan2016, §7.3, pp. 64–65]; measure-theoretic exact projection, without runtime bounds or
boosting to worst-case error). -/
@[expose] noncomputable def twoWayParityMechanism [Fintype ι] (d : ℕ) (ε δ : ℝ) :
    (ι → Fin d → Bool) → Measure (EuclideanSpace ℝ (Fin d × Fin d)) :=
  sdpProjectionMechanism (twoWayParityFeature d) 2 ε δ

/-- **`(ε, δ)`-DP of `twoWayParityMechanism`** (cf. [Vadhan2016, §7.3, p. 65]). -/
theorem measureDifferentiallyPrivate_twoWayParityMechanism [Fintype ι] [Nonempty ι]
    {d : ℕ} (hd : 0 < d) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasureDifferentiallyPrivate HammingAdjacent
      (twoWayParityMechanism (ι := ι) d ε δ) ε (ENNReal.ofReal δ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact measureDifferentiallyPrivate_sdpProjectionMechanism two_pos
    (fun w w' i j => by
      unfold twoWayParityFeature
      cases w i <;> cases w j <;> cases w' i <;> cases w' j <;> norm_num)
    hε hδ0 hδ1

/-- **Expected average error of `twoWayParityMechanism`** (cf. [Vadhan2016, §7.3, p. 65]):
for `0 < d` and `0 < ε ≤ log (1 / δ)`, the expected average `ℓ₁` error across all `d²` 2-way
parities is at most
`√(8 · krivineConstant · √(6 log 2) · √d · √(log (1 / δ)) / (ε |ι|))`. -/
theorem integral_avg_l1_twoWayParityMechanism_le_of_le_log [Fintype ι] [Nonempty ι]
    {d : ℕ} (hd : 0 < d) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hreg : ε ≤ Real.log (1 / δ))
    (x : ι → Fin d → Bool) :
    ∫ yh, ((d * d : ℕ) : ℝ)⁻¹ * ∑ p : Fin d × Fin d,
        |yh p - productFeatureQueryVec (twoWayParityFeature d) x p|
        ∂twoWayParityMechanism d ε δ x ≤
      Real.sqrt (8 * Cslib.ForMathlib.Matrix.krivineConstant * Real.sqrt (6 * Real.log 2) *
        Real.sqrt d * Real.sqrt (Real.log (1 / δ)) / (ε * Fintype.card ι)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := integral_avg_l1_sdpProjectionMechanism_le_of_le_log
    (φ := twoWayParityFeature d)
    (fun w i => by
      unfold twoWayParityFeature
      cases w i <;> norm_num)
    (B := 2) zero_le_two hε hδ0 hreg x
  simpa only [Fintype.card_prod, Fintype.card_fin, twoWayParityMechanism,
    show (4 : ℝ) * 2 = 8 by norm_num] using h

/-! #### 5b. Even `(2 k)`-way monotone conjunctions (Vadhan §7.3, p. 64) -/

/-- Indicator feature of a `k`-element monotone conjunction `S ⊆ Fin d`: `1` iff every bit in `S`
is `true`, else `0`. -/
@[expose] def monotoneHalfConjFeature (d k : ℕ) (w : Fin d → Bool)
    (S : {S : Finset (Fin d) // S.card = k}) : ℝ :=
  if ∀ i ∈ S.val, w i = true then 1 else 0

/-- Every `(2 k)`-element subset `T ⊆ Fin d` splits as the union of two `k`-element subsets
(Vadhan §7.3, p. 64 reduction of even `t`-way conjunctions to 2-way conjunctions). -/
theorem exists_union_eq_of_card_eq_two_mul {d k : ℕ} {T : Finset (Fin d)} (hT : T.card = 2 * k) :
    ∃ (S₁ S₂ : {S : Finset (Fin d) // S.card = k}), S₁.val ∪ S₂.val = T := by
  obtain ⟨A, hAT, hAc⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
  refine ⟨⟨A, hAc⟩, ⟨T \ A, ?_⟩, Finset.union_sdiff_of_subset hAT⟩
  rw [Finset.card_sdiff_of_subset hAT, hT, hAc]
  omega

/-- Product of two half-conjunction indicators equals the union conjunction indicator. -/
theorem monotoneHalfConjFeature_mul (d k : ℕ) (w : Fin d → Bool)
    (S₁ S₂ : {S : Finset (Fin d) // S.card = k}) :
    monotoneHalfConjFeature d k w S₁ * monotoneHalfConjFeature d k w S₂ =
      if ∀ i ∈ S₁.val ∪ S₂.val, w i = true then 1 else 0 := by
  simp only [monotoneHalfConjFeature]
  have hiff : (∀ i ∈ S₁.val ∪ S₂.val, w i = true) ↔
      (∀ i ∈ S₁.val, w i = true) ∧ (∀ i ∈ S₂.val, w i = true) := by
    simp [Finset.mem_union, or_imp, forall_and]
  simp only [hiff]
  split_ifs <;> simp_all

/-- Cardinality of `k`-element subsets of `Fin d`: `d.choose k`. -/
private theorem card_finset_card_eq (d k : ℕ) :
    Fintype.card {S : Finset (Fin d) // S.card = k} = d.choose k := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun S : Finset (Fin d) => S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin d)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The SDP projection mechanism for pair-indexed monotone `(2 k)`-way conjunctions on `{0, 1}^d`
(cf. [Vadhan2016, §7.3, p. 64]; exact measure-theoretic projection without runtime bounds or
boosting to worst-case error; averages over all ordered pairs of `k`-element subsets, so every
exact `(2 k)`-way conjunction occurs via `exists_union_eq_of_card_eq_two_mul` while overlapping
pairs also occur with multiplicity). -/
@[expose] noncomputable def evenMonotoneConjMechanism [Fintype ι] (d k : ℕ) (ε δ : ℝ) :
    (ι → Fin d → Bool) →
      Measure (EuclideanSpace ℝ
        ({S : Finset (Fin d) // S.card = k} × {S : Finset (Fin d) // S.card = k})) :=
  sdpProjectionMechanism (monotoneHalfConjFeature d k) 1 ε δ

/-- **`(ε, δ)`-DP of `evenMonotoneConjMechanism`.** -/
theorem measureDifferentiallyPrivate_evenMonotoneConjMechanism [Fintype ι] [Nonempty ι]
    {d k : ℕ} (hkd : k ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasureDifferentiallyPrivate HammingAdjacent
      (evenMonotoneConjMechanism (ι := ι) d k ε δ) ε (ENNReal.ofReal δ) := by
  obtain ⟨A, -, hAc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (by simpa using hkd)
  have : Nonempty {S : Finset (Fin d) // S.card = k} := ⟨⟨A, hAc⟩⟩
  exact measureDifferentiallyPrivate_sdpProjectionMechanism one_pos
    (fun w w' S₁ S₂ => by
      rw [monotoneHalfConjFeature_mul, monotoneHalfConjFeature_mul]
      split_ifs <;> norm_num)
    hε hδ0 hδ1

/-- **Expected average error of `evenMonotoneConjMechanism`** (cf. [Vadhan2016, §7.3, p. 64]):
for `k ≤ d` and `0 < ε ≤ log (1 / δ)`, the expected average `ℓ₁` error across all
`C(d, k)²` pairs of `k`-way monotone conjunctions is at most
`√(4 · krivineConstant · √(6 log 2) · √(d ^ k) · √(log (1 / δ)) / (ε |ι|))`
(scaling as `(d^{t / 4} · √(log (1 / δ)) / (ε n))^{1/2}` for even `t = 2 k`). -/
theorem integral_avg_l1_evenMonotoneConjMechanism_le_of_le_log [Fintype ι] [Nonempty ι]
    {d k : ℕ} (hkd : k ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hreg : ε ≤ Real.log (1 / δ))
    (x : ι → Fin d → Bool) :
    let κ := {S : Finset (Fin d) // S.card = k}
    ∫ yh, (Fintype.card (κ × κ) : ℝ)⁻¹ * ∑ p : κ × κ,
        |yh p - productFeatureQueryVec (monotoneHalfConjFeature d k) x p|
        ∂evenMonotoneConjMechanism d k ε δ x ≤
      Real.sqrt (4 * Cslib.ForMathlib.Matrix.krivineConstant * Real.sqrt (6 * Real.log 2) *
        Real.sqrt ((d : ℝ) ^ k) * Real.sqrt (Real.log (1 / δ)) / (ε * Fintype.card ι)) := by
  intro κ
  obtain ⟨A, -, hAc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (by simpa using hkd)
  have : Nonempty κ := ⟨⟨A, hAc⟩⟩
  have h := integral_avg_l1_sdpProjectionMechanism_le_of_le_log
    (φ := monotoneHalfConjFeature d k)
    (fun w S => by
      unfold monotoneHalfConjFeature
      split_ifs <;> norm_num)
    (B := 1) zero_le_one hε hδ0 hreg x
  have hcard : Fintype.card κ ≤ d ^ k :=
    (card_finset_card_eq d k).le.trans (Nat.choose_le_pow d k)
  refine h.trans (Real.sqrt_le_sqrt ?_)
  have hcardR : (Fintype.card κ : ℝ) ≤ (d : ℝ) ^ k := by exact_mod_cast hcard
  have hKpos := Cslib.ForMathlib.Matrix.krivineConstant_pos.le
  rw [mul_one]
  gcongr

/-! #### 5c. Even `(2 k)`-way signed conjunctions via `Cslib.BitString.PartialAssignment` -/

/-- Indicator feature of a `k`-literal conjunction `ρ : PartialAssignment (Fin d)`: `1` iff
`ρ.Agrees w`, else `0`. -/
@[expose] def signedHalfConjFeature (d k : ℕ) (w : Fin d → Bool)
    (ρ : {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k}) : ℝ :=
  if ρ.val.Agrees w then 1 else 0

/-- Every `(2 k)`-literal conjunction `ρ : PartialAssignment (Fin d)` splits into two `k`-literal
conjunctions `ρ₁, ρ₂` such that `ρ.Agrees w ↔ ρ₁.Agrees w ∧ ρ₂.Agrees w` for all `w`. -/
theorem exists_split_partialAssignment_of_card_eq_two_mul {d k : ℕ}
    {ρ : Cslib.BitString.PartialAssignment (Fin d)} (hρ : ρ.support.card = 2 * k) :
    ∃ (ρ₁ ρ₂ : {σ : Cslib.BitString.PartialAssignment (Fin d) // σ.support.card = k}),
      ∀ w : Fin d → Bool, ρ.Agrees w ↔ ρ₁.val.Agrees w ∧ ρ₂.val.Agrees w := by
  obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq (show k ≤ ρ.support.card by omega)
  let σ₁ : Cslib.BitString.PartialAssignment (Fin d) := fun i => if i ∈ A then ρ i else none
  let σ₂ : Cslib.BitString.PartialAssignment (Fin d) :=
    fun i => if i ∈ ρ.support \ A then ρ i else none
  have hsup₁ : σ₁.support = A := by
    ext i
    simp only [Cslib.BitString.PartialAssignment.mem_support, σ₁]
    by_cases hi : i ∈ A
    · simp [hi, Cslib.BitString.PartialAssignment.mem_support.mp (hAsub hi)]
    · simp [hi]
  have hsup₂ : σ₂.support = ρ.support \ A := by
    ext i
    simp only [Cslib.BitString.PartialAssignment.mem_support, σ₂]
    by_cases hi : i ∈ ρ.support \ A
    · have hi' : i ∈ ρ.support := (Finset.mem_sdiff.mp hi).1
      simp [hi, Cslib.BitString.PartialAssignment.mem_support.mp hi']
    · simp [hi]
  have hc₂ : σ₂.support.card = k := by
    rw [hsup₂, Finset.card_sdiff_of_subset hAsub, hρ, hAc]
    omega
  refine ⟨⟨σ₁, hsup₁ ▸ hAc⟩, ⟨σ₂, hc₂⟩, fun w => ⟨fun h => ⟨fun i b hb => ?_, fun i b hb => ?_⟩,
    fun ⟨h₁, h₂⟩ i b hb => ?_⟩⟩
  · by_cases hi : i ∈ A
    · dsimp only [σ₁] at hb
      simp only [hi, ↓reduceIte] at hb
      exact h i b hb
    · dsimp only [σ₁] at hb
      simp only [hi, ↓reduceIte] at hb
      cases hb
  · by_cases hi : i ∈ ρ.support \ A
    · dsimp only [σ₂] at hb
      simp only [hi, ↓reduceIte] at hb
      exact h i b hb
    · dsimp only [σ₂] at hb
      simp only [hi, ↓reduceIte] at hb
      cases hb
  · by_cases hi : i ∈ A
    · refine h₁ i b ?_
      dsimp only [σ₁]
      simp only [hi, ↓reduceIte]
      exact hb
    · have hi' : i ∈ ρ.support \ A := Finset.mem_sdiff.mpr
        ⟨Cslib.BitString.PartialAssignment.mem_support.mpr (by simp [hb]), hi⟩
      refine h₂ i b ?_
      dsimp only [σ₂]
      simp only [hi', ↓reduceIte]
      exact hb

/-- Product of two half-assignment conjunction indicators equals the joint agreement indicator. -/
theorem signedHalfConjFeature_mul (d k : ℕ) (w : Fin d → Bool)
    (ρ₁ ρ₂ : {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k}) :
    signedHalfConjFeature d k w ρ₁ * signedHalfConjFeature d k w ρ₂ =
      if ρ₁.val.Agrees w ∧ ρ₂.val.Agrees w then 1 else 0 := by
  simp only [signedHalfConjFeature]
  split_ifs <;> simp_all

/-- Cardinality of `k`-literal partial assignments on `Fin d`: `2 ^ k * d.choose k`. -/
private theorem card_partialAssignment_support_eq (d k : ℕ) :
    Fintype.card {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k} =
      2 ^ k * d.choose k := by
  let fiber (S : Finset (Fin d)) : Finset (Cslib.BitString.PartialAssignment (Fin d)) :=
    Finset.univ.filter fun ρ => ρ.support = S
  have hfiber_card (S : Finset (Fin d)) : (fiber S).card = 2 ^ S.card := by
    let e : {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support = S} ≃ (S → Bool) :=
      { toFun := fun ⟨ρ, hρ⟩ i => (ρ i.val).get
          (Cslib.BitString.PartialAssignment.mem_support.mp (hρ.symm ▸ i.property))
        invFun := fun f => ⟨fun i => if hi : i ∈ S then some (f ⟨i, hi⟩) else none, by
          ext i
          by_cases hi : i ∈ S <;> simp [Cslib.BitString.PartialAssignment.mem_support, hi]⟩
        left_inv := fun ⟨ρ, hρ⟩ => by
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ S
          · simp [hi]
          · have hnone : ρ i = none := by
              cases h : ρ i with
              | none => rfl
              | some b =>
                exact absurd (hρ ▸ Cslib.BitString.PartialAssignment.mem_support.mpr (by simp [h]))
                  hi
            simp [hi, hnone]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          simp [hi] }
    have h1 : (fiber S).card =
        Fintype.card {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support = S} :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [Fintype.card_subtype]
  have hdecomp : (Finset.univ.filter fun ρ : Cslib.BitString.PartialAssignment (Fin d) =>
        ρ.support.card = k).card =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)), (fiber S).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Cslib.BitString.PartialAssignment.support)
      (t := Finset.powersetCard k (Finset.univ : Finset (Fin d)))]
    · refine Finset.sum_congr rfl fun S hS => congrArg Finset.card ?_
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_powersetCard.mp hS).2, h⟩⟩
    · intro ρ hρ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hρ⟩)
  rw [hdecomp]
  calc ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)), (fiber S).card
      = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)), 2 ^ k :=
        Finset.sum_congr rfl fun S hS => by
          rw [hfiber_card S, (Finset.mem_powersetCard.mp hS).2]
    _ = 2 ^ k * d.choose k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]

/-- The SDP projection mechanism for pair-indexed general (signed) `(2 k)`-way conjunctions on
`{0, 1}^d` (cf. [Vadhan2016, §7.3, pp. 62, 64–65]; exact measure-theoretic projection without
runtime bounds or boosting to worst-case error; averages over all ordered pairs of `k`-literal
partial assignments, so every exact `(2 k)`-way conjunction occurs via
`exists_split_partialAssignment_of_card_eq_two_mul` while overlapping or contradictory pairs also
occur with multiplicity). -/
@[expose] noncomputable def evenSignedConjMechanism [Fintype ι] (d k : ℕ) (ε δ : ℝ) :
    (ι → Fin d → Bool) →
      Measure (EuclideanSpace ℝ
        ({ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k} ×
          {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k})) :=
  sdpProjectionMechanism (signedHalfConjFeature d k) 1 ε δ

/-- **`(ε, δ)`-DP of `evenSignedConjMechanism`.** -/
theorem measureDifferentiallyPrivate_evenSignedConjMechanism [Fintype ι] [Nonempty ι]
    {d k : ℕ} (hkd : k ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasureDifferentiallyPrivate HammingAdjacent
      (evenSignedConjMechanism (ι := ι) d k ε δ) ε (ENNReal.ofReal δ) := by
  have hpos : 0 < Fintype.card
      {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k} := by
    rw [card_partialAssignment_support_eq]
    exact mul_pos (by positivity) (Nat.choose_pos hkd)
  have : Nonempty {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k} :=
    Fintype.card_pos_iff.mp hpos
  exact measureDifferentiallyPrivate_sdpProjectionMechanism one_pos
    (fun w w' ρ₁ ρ₂ => by
      unfold signedHalfConjFeature
      split_ifs <;> norm_num)
    hε hδ0 hδ1

/-- **Expected average error of `evenSignedConjMechanism`** (cf. [Vadhan2016, §7.3, pp. 62, 64–65]):
for `k ≤ d` and `0 < ε ≤ log (1 / δ)`, the expected average `ℓ₁` error across all
`(2^k C(d, k))²` pairs of `k`-literal conjunctions is at most
`√(4 · krivineConstant · √(6 log 2) · √((2 d) ^ k) · √(log (1 / δ)) / (ε |ι|))`. -/
theorem integral_avg_l1_evenSignedConjMechanism_le_of_le_log [Fintype ι] [Nonempty ι]
    {d k : ℕ} (hkd : k ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hreg : ε ≤ Real.log (1 / δ))
    (x : ι → Fin d → Bool) :
    let κ := {ρ : Cslib.BitString.PartialAssignment (Fin d) // ρ.support.card = k}
    ∫ yh, (Fintype.card (κ × κ) : ℝ)⁻¹ * ∑ p : κ × κ,
        |yh p - productFeatureQueryVec (signedHalfConjFeature d k) x p|
        ∂evenSignedConjMechanism d k ε δ x ≤
      Real.sqrt (4 * Cslib.ForMathlib.Matrix.krivineConstant * Real.sqrt (6 * Real.log 2) *
        Real.sqrt ((2 * d : ℝ) ^ k) * Real.sqrt (Real.log (1 / δ)) / (ε * Fintype.card ι)) := by
  intro κ
  have hpos : 0 < Fintype.card κ := by
    rw [card_partialAssignment_support_eq]
    exact mul_pos (by positivity) (Nat.choose_pos hkd)
  have : Nonempty κ := Fintype.card_pos_iff.mp hpos
  have h := integral_avg_l1_sdpProjectionMechanism_le_of_le_log
    (φ := signedHalfConjFeature d k)
    (fun w ρ => by
      unfold signedHalfConjFeature
      split_ifs <;> norm_num)
    (B := 1) zero_le_one hε hδ0 hreg x
  have hcard : Fintype.card κ ≤ (2 * d) ^ k := by
    rw [card_partialAssignment_support_eq, mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow d k)
  refine h.trans (Real.sqrt_le_sqrt ?_)
  have hcardR : (Fintype.card κ : ℝ) ≤ (2 * d : ℝ) ^ k := by exact_mod_cast hcard
  have hKpos := Cslib.ForMathlib.Matrix.krivineConstant_pos.le
  rw [mul_one]
  gcongr

end SDPMechanism

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

/-- Non-vacuity witness for `countingQueryProjectionMechanism` at `|X| = 2`, `|Q| = 2`, `n = 100`,
`ε = 1`, `δ = 1 / 10`: satisfies `(1, 1 / 10)`-measure-DP and expected average error `≤ 1 / 2`. -/
private example (q : Fin 2 → Fin 2 → Bool) (x : Fin 100 → Fin 2) :
    MeasureDifferentiallyPrivate HammingAdjacent
      (countingQueryProjectionMechanism (ι := Fin 100) q 1 (1 / 10)) 1 (ENNReal.ofReal (1 / 10)) ∧
      ∫ yh, (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j : Fin 2, |yh j - countingQueryVec q x j|
        ∂countingQueryProjectionMechanism q 1 (1 / 10) x ≤ 1 / 2 := by
  have hlog10 : (1 : ℝ) ≤ Real.log (1 / (1 / 10 : ℝ)) := by
    rw [one_div_one_div]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  refine ⟨measureDifferentiallyPrivate_countingQueryProjectionMechanism q
    one_pos (by norm_num) (by norm_num), ?_⟩
  refine (integral_avg_l1_countingQueryProjectionMechanism_le_of_le_log q
    one_pos (by norm_num) hlog10 x).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  have hlog4 : Real.log (2 * 2 : ℝ) ≤ 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hlog10_hi : Real.log (1 / (1 / 10 : ℝ)) ≤ 4 := by
    rw [one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    rw [h4]
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [sq_nonneg (Real.exp 1), sq_nonneg (Real.exp 1 - 2)]
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq8 : Real.sqrt (Real.log (2 * 2 : ℝ) * Real.log (1 / (1 / 10 : ℝ))) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,
      (mul_le_mul hlog4 hlog10_hi (by linarith) (by norm_num)).trans (by norm_num)⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul]
  nlinarith [Real.sqrt_nonneg 2]

/-- Non-vacuity witness for `twoWayParityMechanism` at `d = 2`, `n = 1000`, `ε = 1`, `δ = 1 / 10`:
satisfies `(1, 1 / 10)`-measure-DP and expected average error `≤ 1 / 2`. -/
private example (x : Fin 1000 → Fin 2 → Bool) :
    MeasureDifferentiallyPrivate HammingAdjacent
      (twoWayParityMechanism (ι := Fin 1000) 2 1 (1 / 10)) 1 (ENNReal.ofReal (1 / 10)) ∧
      ∫ yh, ((2 * 2 : ℕ) : ℝ)⁻¹ * ∑ p : Fin 2 × Fin 2,
        |yh p - productFeatureQueryVec (twoWayParityFeature 2) x p|
        ∂twoWayParityMechanism 2 1 (1 / 10) x ≤ 1 / 2 := by
  have hlog10 : (1 : ℝ) ≤ Real.log (1 / (1 / 10 : ℝ)) := by
    rw [one_div_one_div]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  refine ⟨measureDifferentiallyPrivate_twoWayParityMechanism two_pos
    one_pos (by norm_num) (by norm_num), ?_⟩
  refine (integral_avg_l1_twoWayParityMechanism_le_of_le_log two_pos
    one_pos (by norm_num) hlog10 x).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  have hkriv : Cslib.ForMathlib.Matrix.krivineConstant ≤ 2 := by
    rw [Cslib.ForMathlib.Matrix.krivineConstant_eq]
    have hsqrt2 : (14 / 10 : ℝ) ≤ Real.sqrt 2 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hlog_ge : (4 / 5 : ℝ) ≤ Real.log (1 + Real.sqrt 2) := by
      refine (Real.le_log_iff_exp_le (by positivity)).mpr ?_
      have hexp := Real.exp_bound' (x := (4 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 3)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
      norm_num at hexp
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hsq6 : Real.sqrt (6 * Real.log 2) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.log_two_lt_d9]⟩
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq10 : Real.sqrt (Real.log (1 / (1 / 10 : ℝ))) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
    have h4 : Real.exp (2 ^ 2) = Real.exp 1 ^ 4 := by
      rw [show (2 : ℝ) ^ 2 = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    rw [h4]
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [sq_nonneg (Real.exp 1), sq_nonneg (Real.exp 1 - 2)]
  have hK0 := Cslib.ForMathlib.Matrix.krivineConstant_pos.le
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul]
  have hprod : 8 * Cslib.ForMathlib.Matrix.krivineConstant * Real.sqrt (6 * Real.log 2) *
      Real.sqrt 2 * Real.sqrt (Real.log (1 / (1 / 10 : ℝ))) ≤ 192 := by
    have h1 : 8 * Cslib.ForMathlib.Matrix.krivineConstant * Real.sqrt (6 * Real.log 2) ≤ 48 := by
      nlinarith [Real.sqrt_nonneg (6 * Real.log 2)]
    have h2 : 8 * Cslib.ForMathlib.Matrix.krivineConstant * Real.sqrt (6 * Real.log 2) *
        Real.sqrt 2 ≤ 96 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (6 * Real.log 2)]
    nlinarith [Real.sqrt_nonneg (Real.log (1 / (1 / 10 : ℝ))),
      Real.sqrt_nonneg 2, Real.sqrt_nonneg (6 * Real.log 2)]
  linarith

/-- Non-vacuity witness for `evenSignedConjMechanism` at `d = 4`, `k = 2` (4-way conjunctions),
certifying `(1, 1 / 10)`-DP and that a concrete 4-literal partial assignment splits into two
2-literal half-assignments. -/
private example :
    let ρ₀ : Cslib.BitString.PartialAssignment (Fin 4) := fun _ => some true
    MeasureDifferentiallyPrivate HammingAdjacent
      (evenSignedConjMechanism (ι := Fin 10) 4 2 1 (1 / 10)) 1 (ENNReal.ofReal (1 / 10)) ∧
      ∃ (ρ₁ ρ₂ : {σ : Cslib.BitString.PartialAssignment (Fin 4) // σ.support.card = 2}),
        ∀ w : Fin 4 → Bool, ρ₀.Agrees w ↔ ρ₁.val.Agrees w ∧ ρ₂.val.Agrees w := by
  intro ρ₀
  exact ⟨measureDifferentiallyPrivate_evenSignedConjMechanism (by norm_num)
    one_pos (by norm_num) (by norm_num),
    exists_split_partialAssignment_of_card_eq_two_mul (d := 4) (k := 2) (ρ := ρ₀) (by decide)⟩

/-- Non-degeneracy witness: `sdpRelaxation (Fin 2)` strictly contains `signOuterPolytope (Fin 2)`,
certified by Tsirelson's CHSH Gram matrix `V = !![1 / √2, 1 / √2; 1 / √2, -1 / √2]`, which lies in
`sdpRelaxation (Fin 2)` yet achieves inner product `2 √2 > 2` against the CHSH sign matrix. -/
private example : sdpRelaxation (Fin 2) ≠ signOuterPolytope (Fin 2) := by
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    ![WithLp.toLp 2 (Sum.elim ![1, 0] ![0, 0]), WithLp.toLp 2 (Sum.elim ![0, 1] ![0, 0])]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    ![WithLp.toLp 2 (Sum.elim ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] ![0, 0]),
      WithLp.toLp 2 (Sum.elim ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] ![0, 0])]
  let V : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun ij => ⟪u ij.1, v ij.2⟫
  have hV_mem : V ∈ sdpRelaxation (Fin 2) :=
    (mem_sdpRelaxation_iff_exists_unit_vectors V).mpr ⟨u, v,
      fun i => by
        fin_cases i <;> simp [u, EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fin.sum_univ_two],
      fun j => by
        fin_cases j <;>
          norm_num [v, EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fin.sum_univ_two, inv_pow],
      fun _ _ => rfl⟩
  let g : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun ij => if ij = (1, 1) then (-1 : ℝ) else 1
  have hVg : ⟪V, g⟫ = 2 * Real.sqrt 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fintype.sum_prod_type, Fin.sum_univ_two, V, g, u, v, Fintype.sum_sum_type]
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt zero_le_two]
  have hsup0 : symmSupport (signOuterPolytope (Fin 2)) g ≤ 2 := by
    rw [symmSupport_signOuterPolytope_eq_inftyToOneNorm]
    refine (Cslib.ForMathlib.Matrix.inftyToOneNorm_le_iff _).mpr fun σ τ => ?_
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : τ 0 <;> cases h3 : τ 1 <;>
      norm_num [Fin.sum_univ_two, g, h0, h1, h2, h3]
  intro heq
  have hbdd0 : Bornology.IsBounded (signOuterPolytope (Fin 2)) :=
    isBounded_sdpRelaxation.subset signOuterPolytope_subset_sdpRelaxation
  have hle := (abs_inner_le_symmSupport hbdd0 (heq ▸ hV_mem) g).trans hsup0
  rw [hVg, abs_of_pos (by positivity)] at hle
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

end Witnesses

end Cslib.Privacy
