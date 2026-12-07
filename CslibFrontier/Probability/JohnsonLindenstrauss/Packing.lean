/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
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
  by_cases htr : r ≤ t
  · have hempty : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw, hinner⟩ => by
        have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have := (real_inner_le_norm u w).trans_eq (by rw [hu, one_mul])
        linarith
    rw [hempty, measure_empty]
    exact zero_le
  · push Not at htr
    have hrad_sq : 0 < r ^ 2 - t ^ 2 := by nlinarith
    set ρ : ℝ := Real.sqrt (r ^ 2 - t ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hrad_sq
    have hsub : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} ⊆ Metric.ball (t • u) ρ := by
      intro w ⟨hw, hinner⟩
      have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖w - t • u‖ ^ 2 < ρ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u w, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one, Real.sq_sqrt hrad_sq.le]
        nlinarith [sq_lt_sq' (by linarith [norm_nonneg w]) hwn]
      nlinarith [norm_nonneg (w - t • u)]
    have hbase : ρ / r ≤ Real.exp (-(t ^ 2 / (2 * r ^ 2))) := by
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [div_pow, Real.sq_sqrt hrad_sq.le, ← Real.exp_natCast_mul]
      have h1 : (r ^ 2 - t ^ 2) / r ^ 2 = -(t ^ 2 / r ^ 2) + 1 := by field_simp; ring
      have h2 : (2 : ℕ) * (-(t ^ 2 / (2 * r ^ 2))) = -(t ^ 2 / r ^ 2) := by push_cast; ring
      rw [h1, h2]
      exact Real.add_one_le_exp _
    have hratio : (ρ / r) ^ Module.finrank ℝ E ≤
        Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * r ^ 2)) := by
      calc (ρ / r) ^ Module.finrank ℝ E
          ≤ (Real.exp (-(t ^ 2 / (2 * r ^ 2)))) ^ Module.finrank ℝ E := by gcongr
        _ = Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * r ^ 2)) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
    calc μ {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫}
        ≤ μ (Metric.ball (t • u) ρ) := measure_mono hsub
      _ = ENNReal.ofReal ((ρ / r) ^ Module.finrank ℝ E) * μ (Metric.ball 0 r) := by
          conv_lhs => rw [show ρ = (ρ / r) * r by field_simp]
          exact μ.addHaar_ball_mul_of_pos (t • u) (by positivity) r
      _ ≤ ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * r ^ 2))) *
            μ (Metric.ball 0 r) := by gcongr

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
      exact measure_mono fun _ hw => hw.1
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hempty : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪(0 : E), w⟫} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hw => htpos.not_ge (by simpa using hw.2)
      rw [hempty, measure_empty]
      exact zero_le
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u' : E := ‖u‖⁻¹ • u
    have hu'_norm : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ hunorm.ne']
    have hset : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} =
        {w ∈ Metric.ball (0 : E) r | t / ‖u‖ ≤ ⟪u', w⟫} := by
      ext w
      simp only [Set.mem_ofPred_eq, u', real_inner_smul_left, div_eq_inv_mul,
        mul_le_mul_iff_right₀ (inv_pos.mpr hunorm)]
    rw [hset]
    refine (addHaar_ball_cap_unit_le μ hr (div_nonneg ht hunorm.le) hu'_norm).trans ?_
    refine mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) zero_le
    rw [show -(Module.finrank ℝ E : ℝ) * (t / ‖u‖) ^ 2 / (2 * r ^ 2) =
        -((Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * ‖u‖ ^ 2 * r ^ 2)) by field_simp,
      show -(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2) =
        -((Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2)) by ring,
      neg_le_neg_iff]
    gcongr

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
  rw [finrank_euclideanSpace_fin, ← hTcard, ENat.toNat_natCast] at hbound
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
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hterm (j : Fin k') :
      ‖(padEuclidean k' x - padEuclidean k' y) j‖ ^ 2 =
        if hj : j.val < k then ‖(x - y) ⟨j.val, hj⟩‖ ^ 2 else 0 := by
    by_cases hj : j.val < k <;> simp [padEuclidean, hj]
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h))), Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  · intro j _ hj
    have hnot : ¬ j.val < k := fun hlt =>
      hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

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
        exact ⟨fun h => ⟨#A, h, rfl⟩, fun ⟨_, hj, hA⟩ => hA ▸ hj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · intro _ _ _ _ hij
        exact Finset.disjoint_left.mpr fun _ hi hj =>
          hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
    have hinj : Set.InjOn (fun S : Finset (Fin d₀) => (S ∩ T, S \ T)) (𝒜 : Set (Finset (Fin d₀))) :=
      fun S₁ _ S₂ _ h => by
        rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T,
          (Prod.mk.inj h).1, (Prod.mk.inj h).2]
    have hmaps : Set.MapsTo (fun S : Finset (Fin d₀) => (S ∩ T, S \ T))
        (𝒜 : Set (Finset (Fin d₀))) ((T.powerset ×ˢ ℬ : Finset _) : Set _) := by
      intro S hS
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, ℬ, Finset.mem_filter,
        Finset.subset_univ, true_and]
      exact ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hS).2.1⟩
    calc #𝒜 ≤ #(T.powerset ×ˢ ℬ) := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 2 ^ #T * #ℬ := by rw [Finset.card_product, Finset.card_powerset]
      _ ≤ 2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j := by
          rw [hℬ_card]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hT_card)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h𝒜]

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
theorem card_isSeparatedSubset_le {d₀ k s : ℕ} (_hk : 1 ≤ k) (hs : 1 ≤ s) (hsd : s ≤ d₀)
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
  let μ : Measure E := Measure.addHaar
  have hfinrank : Module.finrank ℝ E = k := finrank_euclideanSpace_fin
  have hη : 0 < (τ₁ - τ₀) / 2 := by linarith
  set η : ℝ := (τ₁ - τ₀) / 2 with hη_def
  set τ : ℝ := (τ₁ + τ₀) / 2 with hτ_def
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hd_pos : (0 : ℝ) < d₀ := lt_of_lt_of_le hs_pos (Nat.cast_le.mpr hsd)
  have hBr_pos : 0 < μ.real (Metric.ball (0 : E) r) :=
    ENNReal.toReal_pos
      (IsOpen.measure_pos μ Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩).ne'
      measure_ball_lt_top.ne
  have hcard_ind {ι : Type} (I : Finset ι) (B : ι → Set E) (z : E)
      [DecidablePred fun i => z ∈ B i] :
      (#(I.filter fun i => z ∈ B i) : ℝ≥0∞) = ∑ i ∈ I, (B i).indicator 1 z := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : z ∈ B i
    · simp only [h, ↓reduceIte, Set.indicator_of_mem h, Pi.one_apply, Nat.cast_one]
    · simp only [h, ↓reduceIte, Set.indicator_of_notMem h, Nat.cast_zero]
  -- For each `S ∈ ℱ`, pick its witness `v S` and define the single per-coordinate bad event
  -- `badSet S i` (wrong-side deviation by at least `η`), its threshold set `bad S`, and `G S`.
  choose! v hv_norm hv_in hv_out using fun S (hS : S ∈ ℱ) => (hℱ S hS).2
  let badSet (S : Finset (Fin d₀)) (i : Fin d₀) : Set E :=
    if i ∈ S then {z ∈ Metric.ball (v S) r | ⟪A i, z - v S⟫ < -η}
    else {z ∈ Metric.ball (v S) r | η ≤ ⟪A i, z - v S⟫}
  have hbadSet_meas (S : Finset (Fin d₀)) (i : Fin d₀) : MeasurableSet (badSet S i) := by
    have hcont : Continuous fun z : E => ⟪A i, z - v S⟫ :=
      continuous_const.inner (continuous_id.sub continuous_const)
    by_cases hi : i ∈ S <;> simp only [badSet, hi, ↓reduceIte]
    · exact Metric.isOpen_ball.measurableSet.inter (isOpen_lt hcont continuous_const).measurableSet
    · exact Metric.isOpen_ball.measurableSet.inter
        (isClosed_le continuous_const hcont).measurableSet
  let bad (S : Finset (Fin d₀)) : Set E :=
    {z | s / 4 < #(Finset.univ.filter fun i => z ∈ badSet S i)}
  let G (S : Finset (Fin d₀)) : Set E := Metric.ball (v S) r \ bad S
  have hbad_eq (S : Finset (Fin d₀)) :
      bad S = {z | ((s / 4 + 1 : ℕ) : ℝ≥0∞) ≤ ∑ i : Fin d₀, (badSet S i).indicator 1 z} := by
    ext z
    change s / 4 < #(Finset.univ.filter fun i => z ∈ badSet S i) ↔
      ((s / 4 + 1 : ℕ) : ℝ≥0∞) ≤ ∑ i : Fin d₀, (badSet S i).indicator 1 z
    rw [← hcard_ind, Nat.cast_le, Nat.succ_le_iff]
  have hG_meas (S : Finset (Fin d₀)) : MeasurableSet (G S) := by
    refine Metric.isOpen_ball.measurableSet.diff ?_
    rw [hbad_eq]
    exact (Finset.measurable_sum Finset.univ fun i _ =>
      measurable_one.indicator (hbadSet_meas S i))
      (measurableSet_Ici (a := ((s / 4 + 1 : ℕ) : ℝ≥0∞)))
  -- Markov over all `d₀` coordinates gives `μ.real (bad S) ≤ (1 / 4) * μ.real (ball 0 r)`,
  -- hence `(1 / 2) * μ.real (ball 0 r) ≤ μ.real (G S)`.
  have hG_meas_ge (S : Finset (Fin d₀)) :
      (1 / 2 : ℝ) * μ.real (Metric.ball (0 : E) r) ≤ μ.real (G S) := by
    have hcap (i : Fin d₀) :
        μ (badSet S i) ≤ ENNReal.ofReal ((s : ℝ) / (16 * d₀)) * μ (Metric.ball 0 r) := by
      have htail' : ENNReal.ofReal (Real.exp (-(k : ℝ) * η ^ 2 / (2 * M ^ 2 * r ^ 2))) *
          μ (Metric.ball 0 r) ≤ ENNReal.ofReal ((s : ℝ) / (16 * d₀)) * μ (Metric.ball 0 r) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal htail) zero_le
      by_cases hi : i ∈ S <;> simp only [badSet, hi, ↓reduceIte]
      · exact (addHaar_translated_ball_cap_neg_lt_le μ (v S) hr hη.le (hA i)).trans
          (by rwa [hfinrank])
      · exact (addHaar_translated_ball_cap_le μ (v S) hr hη.le (hA i)).trans
          (by rwa [hfinrank])
    have hm : Measurable fun z => ∑ i : Fin d₀, (badSet S i).indicator (1 : E → ℝ≥0∞) z :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_one.indicator (hbadSet_meas S i)
    have hle : ((s / 4 + 1 : ℕ) : ℝ≥0∞) * μ (bad S) ≤
        (d₀ : ℝ≥0∞) * (ENNReal.ofReal ((s : ℝ) / (16 * d₀)) * μ (Metric.ball 0 r)) := by
      calc ((s / 4 + 1 : ℕ) : ℝ≥0∞) * μ (bad S)
          ≤ ∫⁻ z, ∑ i : Fin d₀, (badSet S i).indicator 1 z ∂μ := by
            rw [hbad_eq]; exact mul_meas_ge_le_lintegral hm _
        _ = ∑ i : Fin d₀, μ (badSet S i) := by
            rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hbadSet_meas S i)]
            exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hbadSet_meas S i)
        _ ≤ ∑ _i : Fin d₀, ENNReal.ofReal ((s : ℝ) / (16 * d₀)) * μ (Metric.ball 0 r) :=
            Finset.sum_le_sum fun i _ => hcap i
        _ = (d₀ : ℝ≥0∞) * (ENNReal.ofReal ((s : ℝ) / (16 * d₀)) * μ (Metric.ball 0 r)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfin : (d₀ : ℝ≥0∞) * (ENNReal.ofReal ((s : ℝ) / (16 * d₀)) * μ (Metric.ball 0 r)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    have hreal := ENNReal.toReal_mono hfin hle
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (s : ℝ) / (16 * d₀)),
      ← measureReal_def] at hreal
    have hs4 : (s : ℝ) ≤ 4 * ((s / 4 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : s ≤ 4 * (s / 4 + 1))
    have hbad_le : μ.real (bad S) ≤ (1 / 4) * μ.real (Metric.ball (0 : E) r) := by
      refine le_of_mul_le_mul_left ?_ hs_pos
      calc (s : ℝ) * μ.real (bad S)
          ≤ 4 * (((s / 4 + 1 : ℕ) : ℝ) * μ.real (bad S)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hs4 measureReal_nonneg
        _ ≤ 4 * ((d₀ : ℝ) * ((s : ℝ) / (16 * d₀) * μ.real (Metric.ball (0 : E) r))) :=
            mul_le_mul_of_nonneg_left hreal (by norm_num)
        _ = (s : ℝ) * ((1 / 4) * μ.real (Metric.ball (0 : E) r)) := by
            field_simp [hd_pos.ne']; norm_num
    have hbad_sub : bad S ⊆ Metric.ball (v S) r := fun z hz => by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hz)
      have hzi : z ∈ badSet S i := (Finset.mem_filter.mp hi).2
      by_cases hiS : i ∈ S <;> simp only [badSet, hiS, ↓reduceIte] at hzi <;> exact hzi.1
    have hball_le : μ.real (Metric.ball (0 : E) r) ≤ μ.real (G S) + μ.real (bad S) := by
      rw [← μ.addHaar_real_ball_center (v S) r, ← Set.sdiff_union_of_subset hbad_sub]
      exact measureReal_union_le (G S) (bad S)
    linarith only [hbad_le, hball_le,
      measureReal_nonneg (μ := μ) (s := Metric.ball (0 : E) r)]
  -- Pointwise multiplicity bound: every `z ∈ E` lies in at most `D_max` sets `G S` (`S ∈ ℱ`),
  -- and every `G S` lies in `Metric.ball 0 (R + r)`.
  set D_max : ℕ := 2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j
  have hpoint (z : E) :
      ∑ S ∈ ℱ, (G S).indicator (1 : E → ℝ≥0∞) z ≤
        (Metric.ball (0 : E) (R + r)).indicator (fun _ => (D_max : ℝ≥0∞)) z := by
    let hit : Finset (Finset (Fin d₀)) := ℱ.filter fun S => z ∈ G S
    have hsum_hit : ∑ S ∈ ℱ, (G S).indicator (1 : E → ℝ≥0∞) z = (hit.card : ℝ≥0∞) :=
      (hcard_ind ℱ G z).symm
    rw [hsum_hit]
    by_cases hhit : hit.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hhit
      obtain ⟨hS₀ℱ, hzS₀, _⟩ := Finset.mem_filter.mp hS₀
      have hz_big : z ∈ Metric.ball (0 : E) (R + r) := by
        rw [Metric.mem_ball] at hzS₀ ⊢
        have hv0 : dist (v S₀) 0 ≤ R := by simpa only [dist_zero_right] using hv_norm S₀ hS₀ℱ
        linarith only [hzS₀, hv0, dist_triangle z (v S₀) 0]
      rw [Set.indicator_of_mem hz_big]
      let T : Finset (Fin d₀) := Finset.univ.filter fun i => τ ≤ ⟪A i, z⟫
      have hsub_near : hit ⊆ (Finset.powersetCard s (Finset.univ : Finset (Fin d₀))).filter
          fun S => #(S \ T) ≤ s / 4 ∧ #(T \ S) ≤ s / 4 := by
        intro S hS
        obtain ⟨hSℱ, hzG⟩ := Finset.mem_filter.mp hS
        have hm : #(Finset.univ.filter fun i => z ∈ badSet S i) ≤ s / 4 :=
          Nat.le_of_not_lt hzG.2
        have hsub1 : S \ T ⊆ Finset.univ.filter fun i => z ∈ badSet S i := by
          intro i hi
          obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp hi
          have hnotτ : ¬ τ ≤ ⟪A i, z⟫ := fun h => hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          simp only [badSet, hiS, ↓reduceIte]
          exact ⟨hzG.1, by
            rw [inner_sub_right]
            linarith only [hnotτ, hv_in S hSℱ i hiS, hη_def, hτ_def]⟩
        have hsub2 : T \ S ⊆ Finset.univ.filter fun i => z ∈ badSet S i := by
          intro i hi
          obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          simp only [badSet, hiS, ↓reduceIte]
          exact ⟨hzG.1, by
            rw [inner_sub_right]
            linarith only [(Finset.mem_filter.mp hiT).2, hv_out S hSℱ i hiS, hη_def, hτ_def]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            (hℱ S hSℱ).1⟩,
          (Finset.card_le_card hsub1).trans hm, (Finset.card_le_card hsub2).trans hm⟩
      exact_mod_cast (Finset.card_le_card hsub_near).trans (card_subsets_near_threshold_le T)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hhit, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  -- Double-count via Lebesgue integral over `E`, cancel `μ.real (ball 0 r)`, and bound `D_max`.
  have hint_le : ∑ S ∈ ℱ, μ (G S) ≤ (D_max : ℝ≥0∞) * μ (Metric.ball (0 : E) (R + r)) := by
    calc ∑ S ∈ ℱ, μ (G S)
        = ∫⁻ z, ∑ S ∈ ℱ, (G S).indicator (1 : E → ℝ≥0∞) z ∂μ := by
          rw [lintegral_finsetSum _ fun S _ => measurable_one.indicator (hG_meas S)]
          exact Finset.sum_congr rfl fun S _ => (lintegral_indicator_one (hG_meas S)).symm
      _ ≤ ∫⁻ z, (Metric.ball (0 : E) (R + r)).indicator (fun _ => (D_max : ℝ≥0∞)) z ∂μ :=
          lintegral_mono hpoint
      _ = (D_max : ℝ≥0∞) * μ (Metric.ball (0 : E) (R + r)) := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
  have hreal_sum := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne) hint_le
  rw [ENNReal.toReal_sum fun S _ =>
      (measure_mono (Set.sdiff_subset (t := bad S)) |>.trans_lt measure_ball_lt_top).ne,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal_sum
  have hsum_lb : (ℱ.card : ℝ) * ((1 / 2) * μ.real (Metric.ball (0 : E) r)) ≤
      ∑ S ∈ ℱ, μ.real (G S) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun S (_ : S ∈ ℱ) => hG_meas_ge S
  have hball_scale : μ.real (Metric.ball (0 : E) (R + r)) =
      ((R + r) / r) ^ k * μ.real (Metric.ball (0 : E) r) := by
    rw [measureReal_def]
    conv_lhs => rw [show R + r = ((R + r) / r) * r by field_simp [hr.ne']]
    rw [μ.addHaar_ball_mul_of_pos 0 (div_pos (add_pos_of_nonneg_of_pos hR hr) hr), hfinrank,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  have hdiv_r : (ℱ.card : ℝ) ≤ 2 * (D_max : ℝ) * ((R + r) / r) ^ k := by
    have h := hsum_lb.trans (by simpa only [← measureReal_def] using hreal_sum)
    rw [hball_scale] at h
    have hcancel : (ℱ.card : ℝ) * (1 / 2) ≤ (D_max : ℝ) * ((R + r) / r) ^ k :=
      le_of_mul_le_mul_right (by simpa only [mul_assoc] using h) hBr_pos
    linarith only [hcancel]
  have hchoose_sum : (∑ j ∈ Finset.range (s / 4 + 1), (d₀.choose j : ℝ)) ≤
      Real.exp ((s : ℝ) / 4) * (4 * (d₀ : ℝ) / s) ^ (s / 4) := by
    have hT_ge : (1 : ℝ) ≤ 4 * (d₀ : ℝ) / s :=
      (le_div_iff₀ hs_pos).mpr (by linarith only [hs_pos, Nat.cast_le (α := ℝ).mpr hsd])
    have h := Cslib.sum_choose_le_exp_mul_pow d₀ (s / 4) (4 * (d₀ : ℝ) / s) hT_ge
    rwa [show (d₀ : ℝ) / (4 * (d₀ : ℝ) / s) = (s : ℝ) / 4 by field_simp [hs_pos.ne', hd_pos.ne']]
      at h
  have hD_bound : (D_max : ℝ) ≤
      (2 : ℝ) ^ (s + s / 4) * (Real.exp ((s : ℝ) / 4) * (4 * (d₀ : ℝ) / s) ^ (s / 4)) := by
    simp only [D_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left hchoose_sum (by positivity)
  calc (ℱ.card : ℝ) ≤ 2 * (D_max : ℝ) * ((R + r) / r) ^ k := hdiv_r
    _ ≤ 2 * ((2 : ℝ) ^ (s + s / 4) *
          (Real.exp ((s : ℝ) / 4) * (4 * (d₀ : ℝ) / s) ^ (s / 4))) * ((R + r) / r) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_bound (by norm_num))
          (by positivity)
    _ = 2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
          (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((R + r) / r) ^ k := by ring

end Cslib.Probability
