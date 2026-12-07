/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean ball-cap concentration and volume-packing bounds for sparse subsets

This module develops the geometric and combinatorial core for the Larsen–Nelson optimal nonlinear
Johnson–Lindenstrauss lower bound [LarsenNelson2017]:

1. **Euclidean ball-cap measure concentration (`addHaar_ball_cap_le`,
   `addHaar_translated_ball_cap_le`, `addHaar_translated_ball_cap_neg_lt_le`):**
   In any finite-dimensional real inner product space `E` with an additive Haar measure `μ`, the
   cap `{w ∈ Metric.ball 0 r | t ≤ ⟪u, w⟫}` (`‖u‖ ≤ M`) lies inside the shifted ball
   `Metric.ball ((t / ‖u‖ ^ 2) • u) √(r ^ 2 - (t / ‖u‖) ^ 2)`. Scaling by `Measure.addHaar_ball`
   and `1 - x ≤ exp (-x)` yields the sub-Gaussian tail bound
   `μ {w ∈ ball 0 r | t ≤ ⟪u, w⟫} ≤ exp (-dim E * t ^ 2 / (2 * M ^ 2 * r ^ 2)) * μ (ball 0 r)`
   without spherical coordinates or Gamma functions.
2. **Internal nets and isometric padding on `EuclideanSpace ℝ (Fin k)`:**
   `exists_closedBall_internalNet` specializes
   `Cslib.Metric.internalCoveringNumber_closedBall_toNat_le` to `EuclideanSpace ℝ (Fin k)`, and
   `padEuclidean` embeds `EuclideanSpace ℝ (Fin k)` isometrically into `EuclideanSpace ℝ (Fin k')`
   for `k ≤ k'`.
3. **Sparse-subset recovery and volume-packing core (`card_subsets_near_threshold_le`,
   `IsSeparatedSubset`, `card_isSeparatedSubset_le`):**
   Given `d₀` vectors `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` of norm at most `M`, any family `ℱ`
   of `s`-subsets of `Fin d₀` whose indicator rows are separated (`⟪A i, v⟫ ≥ τ₁` for `i ∈ S`,
   `⟪A i, v⟫ ≤ τ₀` for `i ∉ S`) by witnesses `v` with `‖v‖ ≤ R` satisfies
   `#ℱ ≤ 2 * 2 ^ (s + s / 4) * exp (s / 4) * (4 * d₀ / s) ^ (s / 4) * ((R + r) / r) ^ k`
   whenever `r > 0` makes the ball-cap tail at margin `(τ₁ - τ₀) / 2` at most `s / (16 * d₀)`.

## Main definitions

* `Cslib.Probability.padEuclidean`: isometric zero-padding `EuclideanSpace ℝ (Fin k)` into
  `EuclideanSpace ℝ (Fin k')` for `k ≤ k'`.
* `Cslib.Probability.IsSeparatedSubset`: linear-threshold separability of a subset of rows of
  `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` by a bounded vector `v`.

## Main results

* `Cslib.Probability.addHaar_ball_cap_le`,
  `Cslib.Probability.addHaar_translated_ball_cap_le`,
  `Cslib.Probability.addHaar_translated_ball_cap_neg_lt_le`: sub-Gaussian Haar-measure upper bounds
  for spherical caps in finite-dimensional real inner product spaces.
* `Cslib.Probability.exists_closedBall_internalNet`: internal `δ`-net of size at most
  `(1 + 2 * R / δ) ^ k` in `Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R`.
* `Cslib.Probability.norm_padEuclidean_sub`: `padEuclidean` preserves Euclidean distances.
* `Cslib.Probability.card_subsets_near_threshold_le`: combinatorial bound on `s`-subsets within
  symmetric-difference error `s / 4` of a fixed threshold set `T`.
* `Cslib.Probability.card_isSeparatedSubset_le`: Larsen–Nelson volume-packing upper bound on the
  number of linearly separated `s`-subsets [LarsenNelson2017].

## References

* [K. G. Larsen and J. Nelson, *Optimality of the Johnson–Lindenstrauss
  Lemma*][LarsenNelson2017].
-/

public section

namespace Cslib.Probability

open MeasureTheory Finset
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Section 1: Euclidean ball-cap concentration via `Measure.addHaar_ball` -/

/-- **Sub-Gaussian Euclidean ball-cap bound (unit-vector form):** in any finite-dimensional real
inner product space `E` with additive Haar measure `μ`, for `r > 0`, `t ≥ 0`, and `‖u‖ = 1`,
`μ {w ∈ Metric.ball 0 r | t ≤ ⟪u, w⟫} ≤ exp (-dim E * t ^ 2 / (2 * r ^ 2)) * μ (Metric.ball 0 r)`.
-/
private theorem addHaar_ball_cap_unit_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {u : E} (hu : ‖u‖ = 1) :
    μ {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * r ^ 2))) *
        μ (Metric.ball 0 r) := by
  have : Nontrivial E := ⟨⟨u, 0, fun h => by simp [h] at hu⟩⟩
  by_cases htr : r ≤ t
  · have hempty : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hw
      have hnorm : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      calc ⟪u, w⟫ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
        _ = ‖w‖ := by rw [hu, one_mul]
        _ < r := hnorm
        _ ≤ t := htr
    rw [hempty, measure_empty]
    exact zero_le
  · push Not at htr
    have hrad_sq : 0 < r ^ 2 - t ^ 2 := by nlinarith
    set ρ : ℝ := Real.sqrt (r ^ 2 - t ^ 2) with hρ_def
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hrad_sq
    have hsub : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} ⊆ Metric.ball (t • u) ρ := by
      intro w ⟨hw, hinner⟩
      have hwnorm : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hdist_sq : ‖w - t • u‖ ^ 2 < ρ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u w, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one, hρ_def, Real.sq_sqrt hrad_sq.le]
        have hsq_lt : ‖w‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hwnorm
        nlinarith
      have hdist : ‖w - t • u‖ < ρ := by nlinarith [norm_nonneg (w - t • u)]
      simpa [Metric.mem_ball, dist_eq_norm] using hdist
    have hratio : (ρ / r) ^ Module.finrank ℝ E ≤
        Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * r ^ 2)) := by
      have hbase : ρ / r ≤ Real.exp (-(t ^ 2 / (2 * r ^ 2))) := by
        have hsq : (ρ / r) ^ 2 ≤ (Real.exp (-(t ^ 2 / (2 * r ^ 2)))) ^ 2 := by
          rw [div_pow, hρ_def, Real.sq_sqrt hrad_sq.le, ← Real.exp_natCast_mul]
          have h1 : (r ^ 2 - t ^ 2) / r ^ 2 = 1 + (-(t ^ 2 / r ^ 2)) := by
            field_simp; ring
          have h2 : (2 : ℕ) * (-(t ^ 2 / (2 * r ^ 2))) = -(t ^ 2 / r ^ 2) := by
            push_cast; ring
          rw [h1, h2]
          linarith [Real.add_one_le_exp (-(t ^ 2 / r ^ 2))]
        exact le_of_sq_le_sq hsq (Real.exp_pos _).le
      calc (ρ / r) ^ Module.finrank ℝ E
          ≤ (Real.exp (-(t ^ 2 / (2 * r ^ 2)))) ^ Module.finrank ℝ E :=
            pow_le_pow_left₀ (div_nonneg hρ_pos.le hr.le) hbase _
        _ = Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * r ^ 2)) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
    calc μ {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫}
        ≤ μ (Metric.ball (t • u) ρ) := measure_mono hsub
      _ = ENNReal.ofReal ρ ^ Module.finrank ℝ E * μ (Metric.ball 0 1) := by
          rw [μ.addHaar_ball (t • u) hρ_pos.le, ENNReal.ofReal_pow hρ_pos.le]
      _ = ENNReal.ofReal ((ρ / r) ^ Module.finrank ℝ E) *
            (ENNReal.ofReal r ^ Module.finrank ℝ E * μ (Metric.ball 0 1)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_pow hr.le,
            ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hρ_pos.le hr.le) _),
            ← mul_pow, div_mul_cancel₀ _ hr.ne', ENNReal.ofReal_pow hρ_pos.le]
      _ = ENNReal.ofReal ((ρ / r) ^ Module.finrank ℝ E) * μ (Metric.ball 0 r) := by
          rw [μ.addHaar_ball 0 hr.le, ENNReal.ofReal_pow hr.le]
      _ ≤ ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * r ^ 2))) *
            μ (Metric.ball 0 r) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hratio) zero_le

/-- **Sub-Gaussian Euclidean ball-cap concentration:** for any finite-dimensional real inner
product space `E`, additive Haar measure `μ`, `r > 0`, `t ≥ 0`, and vector `u` with `‖u‖ ≤ M`,
`μ {w ∈ Metric.ball 0 r | t ≤ ⟪u, w⟫} ≤ exp (-dim E * t ^ 2 / (2 * M ^ 2 * r ^ 2)) * μ (ball 0 r)`.
-/
theorem addHaar_ball_cap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r M t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {u : E} (hu : ‖u‖ ≤ M) :
    μ {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2))) *
        μ (Metric.ball 0 r) := by
  by_cases hu0 : u = 0
  · subst hu0
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero,
        ENNReal.ofReal_one, one_mul]
      exact measure_mono fun w hw => hw.1
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hempty : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪(0 : E), w⟫} = ∅ := by
        ext w; simp [inner_zero_left, htpos.not_ge]
      rw [hempty, measure_empty]
      exact zero_le
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u' : E := ‖u‖⁻¹ • u
    have hu'_norm : ‖u'‖ = 1 := by
      simp [u', norm_smul, inv_mul_cancel₀ hunorm.ne']
    have hset : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} =
        {w ∈ Metric.ball (0 : E) r | t / ‖u‖ ≤ ⟪u', w⟫} := by
      ext w
      simp only [Set.mem_ofPred_eq, u', real_inner_smul_left, div_eq_inv_mul,
        mul_le_mul_iff_right₀ (inv_pos.mpr hunorm)]
    rw [hset]
    refine (addHaar_ball_cap_unit_le μ hr (div_nonneg ht hunorm.le) hu'_norm).trans ?_
    refine mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) zero_le
    have hsq_le : ‖u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hunorm.le hu 2
    have hden_le : 2 * ‖u‖ ^ 2 * r ^ 2 ≤ 2 * M ^ 2 * r ^ 2 := by nlinarith [sq_pos_of_pos hr]
    have hnum_nn : 0 ≤ (Module.finrank ℝ E : ℝ) * t ^ 2 := by positivity
    have hrewrite : -(Module.finrank ℝ E : ℝ) * (t / ‖u‖) ^ 2 / (2 * r ^ 2) =
        -((Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * ‖u‖ ^ 2 * r ^ 2)) := by
      field_simp
    have hrewrite2 : -(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2) =
        -((Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2)) := by
      ring
    rw [hrewrite, hrewrite2, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le

/-- Translated upper-tail Euclidean ball-cap bound around an arbitrary center `v : E`. -/
theorem addHaar_translated_ball_cap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (v : E) {r M t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {u : E} (hu : ‖u‖ ≤ M) :
    μ {z ∈ Metric.ball v r | t ≤ ⟪u, z - v⟫} ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2))) *
        μ (Metric.ball 0 r) := by
  have hpre : {z ∈ Metric.ball v r | t ≤ ⟪u, z - v⟫} =
      (fun z => -v + z) ⁻¹' {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero,
      neg_add_eq_sub]
  rw [hpre, measure_preimage_add]
  exact addHaar_ball_cap_le μ hr ht hu

/-- Translated strict lower-tail Euclidean ball-cap bound around an arbitrary center `v : E`. -/
theorem addHaar_translated_ball_cap_neg_lt_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (v : E) {r M t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {u : E} (hu : ‖u‖ ≤ M) :
    μ {z ∈ Metric.ball v r | ⟪u, z - v⟫ < -t} ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2))) *
        μ (Metric.ball 0 r) := by
  have hsub : {z ∈ Metric.ball v r | ⟪u, z - v⟫ < -t} ⊆
      {z ∈ Metric.ball v r | t ≤ ⟪-u, z - v⟫} := fun z ⟨hz, hlt⟩ =>
    ⟨hz, by rw [inner_neg_left]; linarith⟩
  have hnorm : ‖-u‖ ≤ M := by simpa only [norm_neg] using hu
  exact (measure_mono hsub).trans (addHaar_translated_ball_cap_le μ v hr ht hnorm)

/-! ### Section 2: Internal nets and isometric padding on `EuclideanSpace ℝ (Fin k)` -/

/-- Every closed ball of radius `R ≥ 0` in `EuclideanSpace ℝ (Fin k)` admits an internal `δ`-net
of size at most `(1 + 2 * R / δ) ^ k` (`0 < δ`), reusing `Cslib.Metric` volumetric bounds. -/
theorem exists_closedBall_internalNet (k : ℕ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin k)),
      (T.card : ℝ) ≤ (1 + 2 * R / δ) ^ k ∧
      (∀ y ∈ T, ‖y‖ ≤ R) ∧
      ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ R → ∃ y ∈ T, ‖x - y‖ ≤ δ := by
  have hlt : Cslib.Metric.internalCoveringNumber
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) δ < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hδ.le).trans_lt
      (Cslib.Metric.packingNumber_closedBall_lt_top (0 : EuclideanSpace ℝ (Fin k)) hR hδ)
  obtain ⟨T, hTcard, hTs, hTcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  have hbound := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le
    (0 : EuclideanSpace ℝ (Fin k)) hR hδ
  rw [finrank_euclideanSpace_fin] at hbound
  have hcard_eq : (Cslib.Metric.internalCoveringNumber
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) δ).toNat = T.card := by
    rw [← hTcard, ENat.toNat_natCast]
  rw [hcard_eq] at hbound
  refine ⟨T, hbound, fun y hy => ?_, fun x hx => ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hTs y hy
  · obtain ⟨y, hy, hxy⟩ := hTcov x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    exact ⟨y, hy, by simpa [dist_eq_norm] using hxy⟩

/-- Isometric zero-padding embedding `EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k')`
for `k ≤ k'`. -/
def padEuclidean {k : ℕ} (k' : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k') :=
  WithLp.toLp 2 fun j : Fin k' => if hj : j.val < k then x ⟨j.val, hj⟩ else 0

/-- `padEuclidean` preserves Euclidean distances exactly whenever `k ≤ k'`. -/
theorem norm_padEuclidean_sub {k k' : ℕ} (h : k ≤ k') (x y : EuclideanSpace ℝ (Fin k)) :
    ‖padEuclidean k' x - padEuclidean k' y‖ = ‖x - y‖ := by
  have hsq : ‖padEuclidean k' x - padEuclidean k' y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm (j : Fin k') :
        ‖(padEuclidean k' x - padEuclidean k' y) j‖ ^ 2 =
          if hj : j.val < k then ‖(x - y) ⟨j.val, hj⟩‖ ^ 2 else 0 := by
      by_cases hj : j.val < k
      · simp [padEuclidean, hj]
      · simp [padEuclidean, hj]
    simp_rw [hterm]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))]
    · rw [Finset.sum_image (fun _ _ _ _ heq => Fin.castLE_injective h heq)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
    · intro j _ hj
      have hnot : ¬ j.val < k := fun hlt =>
        hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### Section 3: Sparse-subset recovery and volume-packing core -/

/-- For a fixed threshold set `T : Finset (Fin d₀)` and sparsity `s`, the number of `s`-subsets `S`
with `#(S \ T) ≤ s / 4` and `#(T \ S) ≤ s / 4` is at most
`2 ^ (s + s / 4) * ∑ j ∈ range (s / 4 + 1), d₀.choose j`. -/
theorem card_subsets_near_threshold_le {d₀ s : ℕ} (T : Finset (Fin d₀)) :
    #((Finset.powersetCard s (Finset.univ : Finset (Fin d₀))).filter fun S =>
        #(S \ T) ≤ s / 4 ∧ #(T \ S) ≤ s / 4) ≤
      2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j := by
  classical
  set 𝒜 := (Finset.powersetCard s (Finset.univ : Finset (Fin d₀))).filter fun S =>
    #(S \ T) ≤ s / 4 ∧ #(T \ S) ≤ s / 4
  by_cases h𝒜 : 𝒜.Nonempty
  · obtain ⟨S₀, hS₀⟩ := h𝒜
    have hS₀_mem := Finset.mem_filter.mp hS₀
    have hS₀_card : #S₀ = s := (Finset.mem_powersetCard.mp hS₀_mem.1).2
    have hT_card : #T ≤ s + s / 4 := by
      have hsplit : #T = #(T ∩ S₀) + #(T \ S₀) := (Finset.card_inter_add_card_sdiff T S₀).symm
      have hinter : #(T ∩ S₀) ≤ #S₀ := Finset.card_le_card Finset.inter_subset_right
      omega
    set ℬ := (Finset.univ : Finset (Fin d₀)).powerset.filter fun A => #A ≤ s / 4
    have hℬ_card : #ℬ = ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j := by
      have hbi : ℬ = (Finset.range (s / 4 + 1)).biUnion
          fun j => Finset.powersetCard j (Finset.univ : Finset (Fin d₀)) := by
        ext A
        simp only [ℬ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
        exact ⟨fun h => ⟨#A, h, rfl⟩, fun ⟨j, hj, hA⟩ => hA ▸ hj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro A hi hj
        exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
    have hinj : Set.InjOn (fun S : Finset (Fin d₀) => (S ∩ T, S \ T)) (𝒜 : Set (Finset (Fin d₀))) :=
      fun S₁ _ S₂ _ h => by
        have h1 : S₁ ∩ T = S₂ ∩ T := congrArg Prod.fst h
        have h2 : S₁ \ T = S₂ \ T := congrArg Prod.snd h
        ext x
        by_cases hx : x ∈ T
        · simpa [hx] using Finset.ext_iff.mp h1 x
        · simpa [hx] using Finset.ext_iff.mp h2 x
    have hmaps : Set.MapsTo (fun S : Finset (Fin d₀) => (S ∩ T, S \ T))
        (𝒜 : Set (Finset (Fin d₀))) ((T.powerset ×ˢ ℬ : Finset _) : Set _) := by
      intro S hS
      have hSm := Finset.mem_filter.mp hS
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, ℬ, Finset.mem_filter,
        Finset.subset_univ, true_and]
      exact ⟨Finset.inter_subset_right, hSm.2.1⟩
    calc #𝒜 ≤ #(T.powerset ×ˢ ℬ) := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 2 ^ #T * #ℬ := by rw [Finset.card_product, Finset.card_powerset]
      _ ≤ 2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j := by
          rw [hℬ_card]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hT_card)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h𝒜, Finset.card_empty]
    exact Nat.zero_le _

/-- Measurability and Lebesgue-integral sum identity for a finite sum of indicator functions of
measurable sets. -/
private theorem measurable_and_lintegral_sum_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (E : ι → Set Ω) (hm : ∀ i ∈ s, MeasurableSet (E i)) :
    Measurable (fun ω => ∑ i ∈ s, (E i).indicator (1 : Ω → ℝ≥0∞) ω) ∧
      ∫⁻ ω, (∑ i ∈ s, (E i).indicator (1 : Ω → ℝ≥0∞) ω) ∂μ = ∑ i ∈ s, μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    have hma : MeasurableSet (E a) := hm a (Finset.mem_insert_self a s)
    obtain ⟨hm_s, hi_s⟩ := ih fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω => ∑ i ∈ insert a s, (E i).indicator (1 : Ω → ℝ≥0∞) ω) =
        fun ω => (E a).indicator (1 : Ω → ℝ≥0∞) ω +
          ∑ i ∈ s, (E i).indicator (1 : Ω → ℝ≥0∞) ω :=
      funext fun ω => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    refine ⟨(measurable_one.indicator hma).add hm_s, ?_⟩
    rw [lintegral_add_left (measurable_one.indicator hma), lintegral_indicator_one hma, hi_s]

/-- A subset `S : Finset (Fin d₀)` is `(A, R, τ₁, τ₀)`-separated in `EuclideanSpace ℝ (Fin k)`
when some witness `v` of norm at most `R` satisfies `⟪A i, v⟫ ≥ τ₁` for all `i ∈ S` and
`⟪A i, v⟫ ≤ τ₀` for all `i ∉ S`. -/
@[expose] def IsSeparatedSubset {d₀ k : ℕ} (A : Fin d₀ → EuclideanSpace ℝ (Fin k))
    (R τ₁ τ₀ : ℝ) (S : Finset (Fin d₀)) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin k), ‖v‖ ≤ R ∧
    (∀ i ∈ S, τ₁ ≤ ⟪A i, v⟫) ∧ (∀ i ∉ S, ⟪A i, v⟫ ≤ τ₀)

/-- **Larsen–Nelson volume-packing bound for linearly separated `s`-subsets** [LarsenNelson2017]:
given `d₀` vectors `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` (`1 ≤ k`, `1 ≤ s ≤ d₀`) with
`‖A i‖ ≤ M`, if `r > 0` makes the ball-cap tail at margin `η = (τ₁ - τ₀) / 2` at most
`s / (16 * d₀)`, then every family `ℱ` of `s`-subsets that are `(A, R, τ₁, τ₀)`-separated satisfies
`#ℱ ≤ 2 * 2 ^ (s + s / 4) * exp (s / 4) * (4 * d₀ / s) ^ (s / 4) * ((R + r) / r) ^ k`. -/
theorem card_isSeparatedSubset_le {d₀ k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hsd : s ≤ d₀)
    (A : Fin d₀ → EuclideanSpace ℝ (Fin k)) {M R τ₁ τ₀ r : ℝ}
    (hA : ∀ i, ‖A i‖ ≤ M) (hR : 0 ≤ R) (hτ : τ₀ < τ₁) (hr : 0 < r)
    (htail : Real.exp (-(k : ℝ) * ((τ₁ - τ₀) / 2) ^ 2 / (2 * M ^ 2 * r ^ 2)) ≤
      (s : ℝ) / (16 * d₀))
    {ℱ : Finset (Finset (Fin d₀))}
    (hℱ : ∀ S ∈ ℱ, S.card = s ∧ IsSeparatedSubset A R τ₁ τ₀ S) :
    (ℱ.card : ℝ) ≤
      2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
        (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((R + r) / r) ^ k := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have : Nontrivial E :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin k => (1 : ℝ)), 0, fun h => by
      have := congrFun (congrArg WithLp.ofLp h) ⟨0, hk⟩
      simp at this⟩⟩
  let μ : Measure E := Measure.addHaar
  have hfinrank : Module.finrank ℝ E = k := finrank_euclideanSpace_fin
  have hη : 0 < (τ₁ - τ₀) / 2 := by linarith
  set η : ℝ := (τ₁ - τ₀) / 2 with hη_def
  set τ : ℝ := (τ₁ + τ₀) / 2 with hτ_def
  set p : ℝ := (s : ℝ) / (16 * d₀)
  have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hquarter_eq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hd_pos : (0 : ℝ) < d₀ := lt_of_lt_of_le hs_pos (Nat.cast_le.mpr hsd)
  have hp_nn : 0 ≤ p := by positivity
  have hB1_pos : 0 < μ (Metric.ball (0 : E) 1) :=
    IsOpen.measure_pos μ Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hB1_lt_top : μ (Metric.ball (0 : E) 1) < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : E) 1).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  have hBr_eq (v : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
      μ (Metric.ball v ρ) = ENNReal.ofReal ρ ^ k * μ (Metric.ball 0 1) := by
    rw [μ.addHaar_ball v hρ, hfinrank, ENNReal.ofReal_pow hρ]
  have hBr_lt_top : μ (Metric.ball (0 : E) r) < ⊤ := by
    rw [hBr_eq 0 hr.le]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hB1_lt_top
  -- For each `S ∈ ℱ`, pick its witness `v S` and construct the good subset `G S ⊆ ball (v S) r`.
  choose! v hv_norm hv_in hv_out using fun S (hS : S ∈ ℱ) => (hℱ S hS).2
  let bad1Set (S : Finset (Fin d₀)) (i : Fin d₀) : Set E :=
    {z ∈ Metric.ball (v S) r | ⟪A i, z - v S⟫ < -η}
  let bad2Set (S : Finset (Fin d₀)) (i : Fin d₀) : Set E :=
    {z ∈ Metric.ball (v S) r | η ≤ ⟪A i, z - v S⟫}
  have hcont (S : Finset (Fin d₀)) (i : Fin d₀) :
      Continuous fun z : E => ⟪A i, z - v S⟫ :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hbad1_meas (S : Finset (Fin d₀)) (i : Fin d₀) : MeasurableSet (bad1Set S i) :=
    Metric.isOpen_ball.measurableSet.inter (isOpen_lt (hcont S i) continuous_const).measurableSet
  have hbad2_meas (S : Finset (Fin d₀)) (i : Fin d₀) : MeasurableSet (bad2Set S i) :=
    Metric.isOpen_ball.measurableSet.inter (isClosed_le continuous_const (hcont S i)).measurableSet
  let count1 (S : Finset (Fin d₀)) (z : E) : ℝ≥0∞ :=
    ∑ i ∈ S, (bad1Set S i).indicator (1 : E → ℝ≥0∞) z
  let count2 (S : Finset (Fin d₀)) (z : E) : ℝ≥0∞ :=
    ∑ i ∈ Finset.univ \ S, (bad2Set S i).indicator (1 : E → ℝ≥0∞) z
  let bad1 (S : Finset (Fin d₀)) : Set E := {z | (s : ℝ≥0∞) / 4 ≤ count1 S z}
  let bad2 (S : Finset (Fin d₀)) : Set E := {z | (s : ℝ≥0∞) / 4 ≤ count2 S z}
  let G (S : Finset (Fin d₀)) : Set E := Metric.ball (v S) r \ (bad1 S ∪ bad2 S)
  -- Measurability and lower measure bound `μ (G S) ≥ (1 / 2) * μ (ball 0 r)` for every `S ∈ ℱ`.
  have hG_meas (S : Finset (Fin d₀)) : MeasurableSet (G S) := by
    obtain ⟨hm1, _⟩ := measurable_and_lintegral_sum_indicator μ S (bad1Set S)
      fun i _ => hbad1_meas S i
    obtain ⟨hm2, _⟩ := measurable_and_lintegral_sum_indicator μ (Finset.univ \ S) (bad2Set S)
      fun i _ => hbad2_meas S i
    exact Metric.isOpen_ball.measurableSet.diff
      ((hm1 measurableSet_Ici).union (hm2 measurableSet_Ici))
  have hG_meas_ge (S : Finset (Fin d₀)) (_hS : S ∈ ℱ) :
      (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) ≤ μ (G S) := by
    have hcap1 (i : Fin d₀) : μ (bad1Set S i) ≤ ENNReal.ofReal p * μ (Metric.ball (0 : E) r) := by
      refine (addHaar_translated_ball_cap_neg_lt_le μ (v S) hr hη.le (hA i)).trans ?_
      rw [hfinrank]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal htail) zero_le
    have hcap2 (i : Fin d₀) : μ (bad2Set S i) ≤ ENNReal.ofReal p * μ (Metric.ball (0 : E) r) := by
      refine (addHaar_translated_ball_cap_le μ (v S) hr hη.le (hA i)).trans ?_
      rw [hfinrank]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal htail) zero_le
    have hs4_ne0 : (s : ℝ≥0∞) / 4 ≠ 0 := by
      refine ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast (by omega : s ≠ 0), by norm_num⟩
    have hs4_ne_top : (s : ℝ≥0∞) / 4 ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top s) (by norm_num)
    have hmarkov_quarter (I : Finset (Fin d₀)) (B : Fin d₀ → Set E)
        (hB_meas : ∀ i ∈ I, MeasurableSet (B i))
        (hB_le : ∀ i ∈ I, μ (B i) ≤ ENNReal.ofReal p * μ (Metric.ball (0 : E) r)) :
        μ {z | (s : ℝ≥0∞) / 4 ≤ ∑ i ∈ I, (B i).indicator (1 : E → ℝ≥0∞) z} ≤
          (1 / 4 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := by
      obtain ⟨hm, hi⟩ := measurable_and_lintegral_sum_indicator μ I B hB_meas
      have hmarkov := (mul_meas_ge_le_lintegral hm ((s : ℝ≥0∞) / 4)).trans_eq hi
      have hsum_le : ∑ i ∈ I, μ (B i) ≤
          (d₀ : ℝ≥0∞) * (ENNReal.ofReal p * μ (Metric.ball (0 : E) r)) := by
        calc ∑ i ∈ I, μ (B i)
            ≤ ∑ _i ∈ I, ENNReal.ofReal p * μ (Metric.ball (0 : E) r) :=
              Finset.sum_le_sum hB_le
          _ = (I.card : ℝ≥0∞) * (ENNReal.ofReal p * μ (Metric.ball (0 : E) r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d₀ : ℝ≥0∞) * (ENNReal.ofReal p * μ (Metric.ball (0 : E) r)) := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d₀)
      have hdp : (d₀ : ℝ) * p = (s : ℝ) / 4 * (1 / 4) := by
        simp only [p]; field_simp; ring
      have hcoe : (d₀ : ℝ≥0∞) * ENNReal.ofReal p = (s : ℝ≥0∞) / 4 * (1 / 4 : ℝ≥0∞) := by
        have h1 : (d₀ : ℝ≥0∞) * ENNReal.ofReal p = ENNReal.ofReal ((d₀ : ℝ) * p) := by
          rw [ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_natCast]
        have h2 : (s : ℝ≥0∞) / 4 * (1 / 4 : ℝ≥0∞) = ENNReal.ofReal ((s : ℝ) / 4 * (1 / 4)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
            ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast,
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [h1, h2, hdp]
      have hprod_le : (s : ℝ≥0∞) / 4 *
            μ {z | (s : ℝ≥0∞) / 4 ≤ ∑ i ∈ I, (B i).indicator (1 : E → ℝ≥0∞) z} ≤
          (s : ℝ≥0∞) / 4 * ((1 / 4 : ℝ≥0∞) * μ (Metric.ball (0 : E) r)) := by
        refine (hmarkov.trans hsum_le).trans (le_of_eq ?_)
        calc (d₀ : ℝ≥0∞) * (ENNReal.ofReal p * μ (Metric.ball (0 : E) r))
            = ((d₀ : ℝ≥0∞) * ENNReal.ofReal p) * μ (Metric.ball (0 : E) r) := by ring
          _ = (s : ℝ≥0∞) / 4 * ((1 / 4 : ℝ≥0∞) * μ (Metric.ball (0 : E) r)) := by
              rw [hcoe]; ring
      exact (ENNReal.mul_le_mul_iff_right hs4_ne0 hs4_ne_top).mp hprod_le
    have hbad1_le : μ (bad1 S) ≤ (1 / 4 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) :=
      hmarkov_quarter S (bad1Set S) (fun i _ => hbad1_meas S i) (fun i _ => hcap1 i)
    have hbad2_le : μ (bad2 S) ≤ (1 / 4 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) :=
      hmarkov_quarter (Finset.univ \ S) (bad2Set S) (fun i _ => hbad2_meas S i)
        (fun i _ => hcap2 i)
    have hbad_union : μ (bad1 S ∪ bad2 S) ≤ (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := by
      calc μ (bad1 S ∪ bad2 S) ≤ μ (bad1 S) + μ (bad2 S) := measure_union_le _ _
        _ ≤ (1 / 4 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) +
              (1 / 4 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := add_le_add hbad1_le hbad2_le
        _ = (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := by
            rw [← add_mul]
            congr 1
            rw [hquarter_eq, hhalf_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hball_le : μ (Metric.ball (0 : E) r) ≤ μ (G S) + μ (bad1 S ∪ bad2 S) := by
      have hsub : Metric.ball (v S) r ⊆ G S ∪ (bad1 S ∪ bad2 S) := fun z hz => by
        by_cases hb : z ∈ bad1 S ∪ bad2 S
        · exact Or.inr hb
        · exact Or.inl ⟨hz, hb⟩
      calc μ (Metric.ball (0 : E) r) = μ (Metric.ball (v S) r) := by
            rw [hBr_eq 0 hr.le, hBr_eq (v S) hr.le]
        _ ≤ μ (G S ∪ (bad1 S ∪ bad2 S)) := measure_mono hsub
        _ ≤ μ (G S) + μ (bad1 S ∪ bad2 S) := measure_union_le _ _
    have hhalf_add : (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) +
        (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) = μ (Metric.ball (0 : E) r) := by
      rw [← add_mul, show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 by
        rw [hhalf_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num, one_mul]
    have hsum_ineq : (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) +
        (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) ≤
        μ (G S) + (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := by
      rw [hhalf_add]
      exact hball_le.trans (add_le_add le_rfl hbad_union)
    have hfin : (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) ≠ ⊤ :=
      ENNReal.mul_ne_top (by rw [hhalf_eq]; exact ENNReal.ofReal_ne_top) hBr_lt_top.ne
    exact (ENNReal.add_le_add_iff_right hfin).mp hsum_ineq
  -- Pointwise multiplicity bound: every `z ∈ E` lies in at most `D_max` sets `G S` (`S ∈ ℱ`),
  -- and every `G S` lies in `Metric.ball 0 (R + r)`.
  set D_max : ℕ := 2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j
  have hpoint (z : E) :
      ∑ S ∈ ℱ, (G S).indicator (1 : E → ℝ≥0∞) z ≤
        (Metric.ball (0 : E) (R + r)).indicator (fun _ => (D_max : ℝ≥0∞)) z := by
    let hit : Finset (Finset (Fin d₀)) := ℱ.filter fun S => z ∈ G S
    have hsum_hit : ∑ S ∈ ℱ, (G S).indicator (1 : E → ℝ≥0∞) z = (hit.card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hz : z ∈ G S <;> simp [hz]
    rw [hsum_hit]
    by_cases hhit : hit.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hhit
      have hS₀m := Finset.mem_filter.mp hS₀
      have hz_big : z ∈ Metric.ball (0 : E) (R + r) := by
        have hzv : ‖z - v S₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hS₀m.2.1
        have hv0 : ‖v S₀‖ ≤ R := hv_norm S₀ hS₀m.1
        have hzn : ‖z‖ < R + r := by
          calc ‖z‖ = ‖(z - v S₀) + v S₀‖ := by congr 1; abel
            _ ≤ ‖z - v S₀‖ + ‖v S₀‖ := norm_add_le _ _
            _ < r + R := add_lt_add_of_lt_of_le hzv hv0
            _ = R + r := add_comm r R
        simpa [Metric.mem_ball, dist_zero_right] using hzn
      rw [Set.indicator_of_mem hz_big]
      let T : Finset (Fin d₀) := Finset.univ.filter fun i => τ ≤ ⟪A i, z⟫
      have hsub_near : hit ⊆ (Finset.powersetCard s (Finset.univ : Finset (Fin d₀))).filter
          fun S => #(S \ T) ≤ s / 4 ∧ #(T \ S) ≤ s / 4 := by
        intro S hS
        have hSm := Finset.mem_filter.mp hS
        have hSℱ : S ∈ ℱ := hSm.1
        have hzG : z ∈ G S := hSm.2
        have hnot1 : ¬ (s : ℝ≥0∞) / 4 ≤ count1 S z := fun h => hzG.2 (Or.inl h)
        have hnot2 : ¬ (s : ℝ≥0∞) / 4 ≤ count2 S z := fun h => hzG.2 (Or.inr h)
        have hcount1_eq : count1 S z = (#(S.filter fun i => z ∈ bad1Set S i) : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : z ∈ bad1Set S i <;> simp [h]
        have hcount2_eq : count2 S z =
            (#((Finset.univ \ S).filter fun i => z ∈ bad2Set S i) : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : z ∈ bad2Set S i <;> simp [h]
        have hnat_lt_div4 {m : ℕ} (hm : ¬ (s : ℝ≥0∞) / 4 ≤ (m : ℝ≥0∞)) : m ≤ s / 4 := by
          by_contra hgt
          push Not at hgt
          apply hm
          have h4m : s ≤ 4 * m := by omega
          have hcoe : (s : ℝ≥0∞) ≤ (m : ℝ≥0∞) * 4 := by
            rw [mul_comm]; exact_mod_cast h4m
          exact ENNReal.div_le_of_le_mul hcoe
        have hm1 : #(S.filter fun i => z ∈ bad1Set S i) ≤ s / 4 :=
          hnat_lt_div4 (hcount1_eq ▸ hnot1)
        have hm2 : #((Finset.univ \ S).filter fun i => z ∈ bad2Set S i) ≤ s / 4 :=
          hnat_lt_div4 (hcount2_eq ▸ hnot2)
        have hsub1 : S \ T ⊆ S.filter fun i => z ∈ bad1Set S i := by
          intro i hi
          have him := Finset.mem_sdiff.mp hi
          have hnotτ : ¬ τ ≤ ⟪A i, z⟫ := fun h =>
            him.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          refine Finset.mem_filter.mpr ⟨him.1, hzG.1, ?_⟩
          rw [inner_sub_right]
          have := hv_in S hSℱ i him.1
          linarith [hη_def, hτ_def]
        have hsub2 : T \ S ⊆ (Finset.univ \ S).filter fun i => z ∈ bad2Set S i := by
          intro i hi
          have him := Finset.mem_sdiff.mp hi
          have hτi : τ ≤ ⟪A i, z⟫ := (Finset.mem_filter.mp him.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, him.2⟩, hzG.1, ?_⟩
          rw [inner_sub_right]
          have := hv_out S hSℱ i him.2
          linarith [hη_def, hτ_def]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (hℱ S hSℱ).1⟩, (Finset.card_le_card hsub1).trans hm1,
          (Finset.card_le_card hsub2).trans hm2⟩
      exact_mod_cast (Finset.card_le_card hsub_near).trans (card_subsets_near_threshold_le T)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hhit, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  -- Double-count via Lebesgue integral over `E`.
  obtain ⟨_, hi_G⟩ := measurable_and_lintegral_sum_indicator μ ℱ G fun S _ => hG_meas S
  have hint_le : (ℱ.card : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r)) ≤
      (D_max : ℝ≥0∞) * μ (Metric.ball (0 : E) (R + r)) := by
    calc (ℱ.card : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r))
        = ∑ _S ∈ ℱ, (1 / 2 : ℝ≥0∞) * μ (Metric.ball (0 : E) r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ ℱ, μ (G S) := Finset.sum_le_sum fun S hS => hG_meas_ge S hS
      _ = ∫⁻ z, (∑ S ∈ ℱ, (G S).indicator (1 : E → ℝ≥0∞) z) ∂μ := hi_G.symm
      _ ≤ ∫⁻ z, (Metric.ball (0 : E) (R + r)).indicator (fun _ => (D_max : ℝ≥0∞)) z ∂μ :=
          lintegral_mono hpoint
      _ = (D_max : ℝ≥0∞) * μ (Metric.ball (0 : E) (R + r)) := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
  -- Cancel `μ (Metric.ball 0 1)` (`0 < ... < ⊤`) and convert to `ℝ`.
  have hRr_pos : 0 < R + r := by linarith
  rw [hBr_eq 0 hr.le, hBr_eq 0 hRr_pos.le] at hint_le
  have hmul_cancel :
      ((ℱ.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) * ENNReal.ofReal r ^ k) * μ (Metric.ball (0 : E) 1) ≤
      ((D_max : ℝ≥0∞) * ENNReal.ofReal (R + r) ^ k) * μ (Metric.ball (0 : E) 1) := by
    simpa only [mul_assoc] using hint_le
  have henn : (ℱ.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) * ENNReal.ofReal r ^ k ≤
      (D_max : ℝ≥0∞) * ENNReal.ofReal (R + r) ^ k :=
    (ENNReal.mul_le_mul_iff_left hB1_pos.ne' hB1_lt_top.ne).mp hmul_cancel
  have hreal_ineq : (ℱ.card : ℝ) * (1 / 2) * r ^ k ≤ (D_max : ℝ) * (R + r) ^ k := by
    have hL : (ℱ.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) * ENNReal.ofReal r ^ k =
        ENNReal.ofReal ((ℱ.card : ℝ) * (1 / 2) * r ^ k) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr.le, hhalf_eq]
    have hR' : (D_max : ℝ≥0∞) * ENNReal.ofReal (R + r) ^ k =
        ENNReal.ofReal ((D_max : ℝ) * (R + r) ^ k) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow hRr_pos.le]
    rw [hL, hR'] at henn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  -- Apply `Cslib.sum_choose_le_exp_mul_pow` with `T = 4 * d₀ / s ≥ 1` to bound `D_max`.
  have hT_ge : (1 : ℝ) ≤ 4 * (d₀ : ℝ) / s := by
    rw [le_div_iff₀ hs_pos]
    have : (s : ℝ) ≤ d₀ := Nat.cast_le.mpr hsd
    linarith
  have hchoose_sum : (∑ j ∈ Finset.range (s / 4 + 1), (d₀.choose j : ℝ)) ≤
      Real.exp ((s : ℝ) / 4) * (4 * (d₀ : ℝ) / s) ^ (s / 4) := by
    have h := Cslib.sum_choose_le_exp_mul_pow d₀ (s / 4) (4 * (d₀ : ℝ) / s) hT_ge
    have hratio : (d₀ : ℝ) / (4 * (d₀ : ℝ) / s) = (s : ℝ) / 4 := by field_simp
    rwa [hratio] at h
  have hD_bound : (D_max : ℝ) ≤
      (2 : ℝ) ^ (s + s / 4) * (Real.exp ((s : ℝ) / 4) * (4 * (d₀ : ℝ) / s) ^ (s / 4)) := by
    simp only [D_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left hchoose_sum (by positivity)
  have hdiv_r : (ℱ.card : ℝ) ≤ 2 * (D_max : ℝ) * ((R + r) / r) ^ k := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hr k)]
    linarith
  calc (ℱ.card : ℝ) ≤ 2 * (D_max : ℝ) * ((R + r) / r) ^ k := hdiv_r
    _ ≤ 2 * ((2 : ℝ) ^ (s + s / 4) *
          (Real.exp ((s : ℝ) / 4) * (4 * (d₀ : ℝ) / s) ^ (s / 4))) * ((R + r) / r) ^ k := by
        gcongr
    _ = 2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
          (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((R + r) / r) ^ k := by ring

end Cslib.Probability
