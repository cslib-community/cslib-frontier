/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Poincare
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `ℓ₂²` Gaussian-width matching-cover lower bound

Building on the smooth-max `L²` Gaussian Poincaré inequality and finite-maximum bound in
`CslibFrontier.Foundations.Probability.Gaussian.Poincare`, this module proves the `ℓ₂²`
Gaussian-width matching-cover lower bound (`gaussian_matching_cover_sq_dist_ge`) and its
exponential cardinality form (`card_ge_exp_of_gaussian_matching_cover`), attributed to
Arora–Rao–Vazirani [AroraRaoVazirani2009] and Lee [Lee2005].

## Main definitions

* `Cslib.GaussianMatchingCover.IsVertexDisjointMatching`: predicate for a vertex-disjoint
  ordered matching `M : Finset (V × V)`.
* `Cslib.GaussianMatchingCover.matchedVertices`: the `2 * M.card` endpoints of `M`.

## Main results

* `Cslib.GaussianMatchingCover.gaussian_matching_cover_sq_dist_ge`
* `Cslib.GaussianMatchingCover.card_ge_exp_of_gaussian_matching_cover`

## References

* [S. Arora, S. Rao, U. Vazirani, *Expander Flows, Geometric Embeddings and Graph Partitioning*]
  [AroraRaoVazirani2009]
* [J. R. Lee, *On Distance Scales, Embeddings, and Efficient Relaxations of the Cut Cone*][Lee2005]
* [G. Pisier, *Probabilistic Methods in the Geometry of Banach Spaces*][Pisier1986]
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Cslib.Probability.Gaussian
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Cslib.GaussianMatchingCover

/-! ### 1. Vertex-disjoint ordered matchings -/

/-- A finite set `M` of ordered pairs `(i, j) : V × V` is a vertex-disjoint matching if every pair
has distinct endpoints and distinct pairs share no endpoint in either coordinate. -/
@[expose] def IsVertexDisjointMatching {V : Type*} (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The finite set of all vertices matched in either coordinate of `M`. -/
@[expose] def matchedVertices {V : Type*} [DecidableEq V] (M : Finset (V × V)) : Finset V :=
  M.biUnion fun p => {p.1, p.2}

theorem mem_matchedVertices_iff {V : Type*} [DecidableEq V] {M : Finset (V × V)} {v : V} :
    v ∈ matchedVertices M ↔ ∃ p ∈ M, v = p.1 ∨ v = p.2 := by
  simp only [matchedVertices, mem_biUnion, mem_insert, mem_singleton]

private theorem pairwiseDisjoint_pair {V : Type*} [DecidableEq V] {M : Finset (V × V)}
    (hM : IsVertexDisjointMatching M) :
    (M : Set (V × V)).PairwiseDisjoint fun p => ({p.1, p.2} : Finset V) := by
  intro p hp q hq hpq
  obtain ⟨h11, h12, h21, h22⟩ := hM.2 p hp q hq hpq
  exact Finset.disjoint_left.2 fun v hvp hvq => by
    simp only [mem_insert, mem_singleton] at hvp hvq
    rcases hvp with rfl | rfl <;> rcases hvq with h | h
    · exact h11 h
    · exact h12 h
    · exact h21 h
    · exact h22 h

theorem sum_matchedVertices {V : Type*} [DecidableEq V] {M : Finset (V × V)}
    (hM : IsVertexDisjointMatching M) (f : V → ℝ) :
    ∑ v ∈ matchedVertices M, f v = ∑ p ∈ M, (f p.1 + f p.2) := by
  rw [matchedVertices, sum_biUnion (pairwiseDisjoint_pair hM)]
  exact sum_congr rfl fun p hp => sum_pair (hM.1 p hp)

theorem card_matchedVertices {V : Type*} [DecidableEq V] {M : Finset (V × V)}
    (hM : IsVertexDisjointMatching M) :
    (matchedVertices M).card = 2 * M.card := by
  rw [matchedVertices, card_biUnion (pairwiseDisjoint_pair hM)]
  calc ∑ p ∈ M, ({p.1, p.2} : Finset V).card
      = ∑ _p ∈ M, 2 := sum_congr rfl fun p hp => card_pair (hM.1 p hp)
    _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]


/-! ### 2. `ℓ₂²` Gaussian-width matching-cover lower bound -/

/-- Cauchy–Schwarz step bounding `∑ v, E[1_{v ∈ V_M(z)} |f_{v,r}(sgn z) - g_r(v)|]`. -/
private theorem sum_ind_abs_sub_le {V ι : Type*} [Fintype V] [Fintype ι]
    {E_set : V → Set (EuclideanSpace ℝ ι)} (hEm : ∀ v, MeasurableSet (E_set v))
    {f : V → EuclideanSpace ℝ ι → ℝ} (hf_c : ∀ v, Continuous (f v))
    {R : ℝ} (hflin : ∀ v z, |f v z| ≤ R * ‖z‖)
    {varB mass : ℝ} (hmass : 0 < mass)
    (hmass_eq : ∑ v : V, ∫ z, Set.indicator (E_set v) (fun _ => (1 : ℝ)) z
      ∂stdGaussian (EuclideanSpace ℝ ι) = mass)
    (hvar : ∀ v : V, ∫ z, (f v z - ∫ y, f v y ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) ≤ varB)
    {sgn : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hsgn : MeasurePreserving sgn (stdGaussian (EuclideanSpace ℝ ι))
      (stdGaussian (EuclideanSpace ℝ ι))) :
    ∑ v : V, ∫ z, Set.indicator (E_set v) (fun _ => (1 : ℝ)) z *
        |f v (sgn z) - ∫ y, f v y ∂stdGaussian (EuclideanSpace ℝ ι)|
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      Real.sqrt (mass * ((Fintype.card V : ℝ) * varB)) := by
  let g : V → ℝ := fun v => ∫ y, f v y ∂stdGaussian (EuclideanSpace ℝ ι)
  let ind : V → EuclideanSpace ℝ ι → ℝ := fun v => Set.indicator (E_set v) fun _ => (1 : ℝ)
  have hind_int : ∀ v, Integrable (ind v) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun v => (integrable_const 1).indicator (hEm v)
  have hf_int : ∀ v, Integrable (f v) (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    integrable_of_linear_growth_stdGaussian (hf_c v) fun z => by rw [zero_add]; exact hflin v z
  have hsq_int : ∀ v, Integrable (fun z => (f v (sgn z) - g v) ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    hsgn.integrable_comp_of_integrable <|
      integrable_sq_of_linear_growth_stdGaussian (A := |g v|) (B := R)
        ((hf_c v).sub continuous_const) fun z => by
        change |f v z - g v| ≤ |g v| + R * ‖z‖
        have h1 := hflin v z
        have h2 := abs_sub (f v z) (g v)
        linarith only [h1, h2]
  have hprod_int : ∀ v, Integrable (fun z => ind v z * |f v (sgn z) - g v|)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    ((hsgn.integrable_comp_of_integrable (hf_int v)).sub (integrable_const (g v))).abs.mono'
      ((measurable_const.indicator (hEm v)).mul
        (continuous_abs.measurable.comp
          (((hf_c v).measurable.comp hsgn.measurable).sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs]
        change |ind v z| * |f v (sgn z) - g v| ≤ |f v (sgn z) - g v|
        by_cases h : z ∈ E_set v
        · simp only [ind, Set.indicator_of_mem h, abs_one, one_mul, le_rfl]
        · simp only [ind, Set.indicator_of_notMem h, abs_zero, zero_mul, abs_nonneg])
  have hvar_sum : ∑ v : V, ∫ z, (f v (sgn z) - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      (Fintype.card V : ℝ) * varB :=
    calc _ ≤ ∑ _v : V, varB := sum_le_sum fun v _ => by
            have hce : ∫ z, (f v (sgn z) - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
                ∫ z, (f v z - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
              have hm : AEStronglyMeasurable (fun z => (f v z - g v) ^ 2)
                  (Measure.map sgn (stdGaussian (EuclideanSpace ℝ ι))) :=
                (((hf_c v).sub continuous_const).pow 2).aestronglyMeasurable
              simpa only [hsgn.map_eq] using
                (integral_map hsgn.measurable.aemeasurable hm).symm
            rw [hce]; exact hvar v
      _ = (Fintype.card V : ℝ) * varB := by rw [sum_const, card_univ, nsmul_eq_mul]
  set S := ∑ v : V, ∫ z, ind v z * |f v (sgn z) - g v| ∂stdGaussian (EuclideanSpace ℝ ι)
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * mass - 2 * t * S + (Fintype.card V : ℝ) * varB := fun t => by
    have hnn : 0 ≤ ∑ v : V, (t ^ 2 * ∫ z, ind v z ∂stdGaussian (EuclideanSpace ℝ ι) -
        2 * t * ∫ z, ind v z * |f v (sgn z) - g v| ∂stdGaussian (EuclideanSpace ℝ ι) +
        ∫ z, (f v (sgn z) - g v) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) :=
      sum_nonneg fun v _ => by
        have h0 : 0 ≤ ∫ z, (t * ind v z - |f v (sgn z) - g v|) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ ι) := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun z => (t * ind v z - |f v (sgn z) - g v|) ^ 2) =
            fun z => t ^ 2 * ind v z - (2 * t) * (ind v z * |f v (sgn z) - g v|) +
              (f v (sgn z) - g v) ^ 2 := funext fun z => by
          have hi2 : ind v z ^ 2 = ind v z := by
            by_cases h : z ∈ E_set v
            · simp only [ind, Set.indicator_of_mem h, one_pow]
            · simp only [ind, Set.indicator_of_notMem h, zero_pow (by decide : 2 ≠ 0)]
          linear_combination t ^ 2 * hi2 + sq_abs (f v (sgn z) - g v)
        have hsubi : Integrable
            (fun z => t ^ 2 * ind v z - (2 * t) * (ind v z * |f v (sgn z) - g v|))
            (stdGaussian (EuclideanSpace ℝ ι)) :=
          ((hind_int v).const_mul (t ^ 2)).sub ((hprod_int v).const_mul (2 * t))
        rw [hexp, integral_add hsubi (hsq_int v),
          integral_sub ((hind_int v).const_mul (t ^ 2)) ((hprod_int v).const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        exact h0
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hnn
    rw [hmass_eq] at hnn
    linarith only [hnn, hvar_sum]
  have hS2 : S ^ 2 ≤ mass * ((Fintype.card V : ℝ) * varB) := by
    have hm := mul_nonneg (hq (S / mass)) hmass.le
    have ha : (S / mass) ^ 2 * mass * mass - 2 * (S / mass) * S * mass = -S ^ 2 := by
      field_simp [hmass.ne']; ring
    nlinarith only [hm, ha]
  have hnn : 0 ≤ mass * ((Fintype.card V : ℝ) * varB) := le_trans (sq_nonneg S) hS2
  exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hnn]) (Real.sqrt_nonneg _)

private theorem matchingCover_meas_and_sum {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z}) :
    Integrable (fun z => ((M z).card : ℝ)) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    (∀ v : V, MeasurableSet {z | v ∈ matchedVertices (M z)}) ∧
    ∑ v : V, ∫ z, Set.indicator {z | v ∈ matchedVertices (M z)} (fun _ => (1 : ℝ)) z
      ∂stdGaussian (EuclideanSpace ℝ ι) =
      2 * ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  have hcard_int : Integrable (fun z => ((M z).card : ℝ)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hcm : Measurable (fun z => ((M z).card : ℝ)) := by
      have : (fun z => ((M z).card : ℝ)) =
          fun z => ∑ p : V × V, Set.indicator {z | p ∈ M z} (fun _ => (1 : ℝ)) z :=
        funext fun z => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, sum_boole]
          exact congrArg (fun s : Finset (V × V) => (s.card : ℝ))
            (Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and])
      rw [this]
      exact Finset.measurable_sum univ fun p _ => measurable_const.indicator (hmeas p)
    exact (integrable_const (Fintype.card (V × V) : ℝ)).mono' hcm.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast card_le_univ (M z))
  have hv_meas : ∀ v : V, MeasurableSet {z | v ∈ matchedVertices (M z)} := fun v => by
    have : {z | v ∈ matchedVertices (M z)} =
        ⋃ p ∈ univ.filter (fun p : V × V => v = p.1 ∨ v = p.2), {z | p ∈ M z} :=
      Set.ext fun z => by
        simp only [Set.mem_ofPred_eq, mem_matchedVertices_iff, Set.mem_iUnion, mem_filter,
          mem_univ, true_and, exists_prop]
        exact ⟨fun ⟨p, hp, h⟩ => ⟨p, h, hp⟩, fun ⟨p, h, hp⟩ => ⟨p, hp, h⟩⟩
    rw [this]
    exact Finset.measurableSet_biUnion _ fun p _ => hmeas p
  refine ⟨hcard_int, hv_meas, ?_⟩
  rw [← integral_finsetSum univ fun v _ => (integrable_const 1).indicator (hv_meas v)]
  have hpt : (fun z => ∑ v : V,
      Set.indicator {z | v ∈ matchedVertices (M z)} (fun _ => (1 : ℝ)) z) =
      fun z => 2 * ((M z).card : ℝ) := funext fun z => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, sum_boole]
    have hf : (univ.filter fun v => v ∈ matchedVertices (M z)) = matchedVertices (M z) :=
      Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and]
    rw [hf, card_matchedVertices (hdisj z), Nat.cast_mul, Nat.cast_ofNat]
  rw [hpt, integral_const_mul]

private theorem matchingCover_ball_step_pointwise {V ι : Type*} [Fintype V] [Fintype ι]
    (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ : ℝ} (hΔ : 0 < Δ)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (r : ℕ) (g : V → ℝ) (z : EuclideanSpace ℝ ι) :
    letI := Classical.decEq V
    let B : V → ℕ → Finset V := fun v s =>
      univ.filter fun w => ‖y v - y w‖ ^ 2 ≤ (s : ℝ) * Δ
    have hB_ne : ∀ v s, (B v s).Nonempty := fun v s => ⟨v, by
      simp only [B, mem_filter, mem_univ, true_and, sub_self, norm_zero, sq, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg s) hΔ.le⟩
    let f : V → ℕ → EuclideanSpace ℝ ι → ℝ :=
      fun v s w => (B v s).sup' (hB_ne v s) fun u => ⟪y v - y u, w⟫
    let ind : V → EuclideanSpace ℝ ι → ℝ :=
      fun v => Set.indicator {w | v ∈ matchedVertices (M w)} fun _ => (1 : ℝ)
    2 * σ * ((M z).card : ℝ) -
      ∑ v : V, (ind v z * |f v r z - g v| + ind v z * |f v r (-z) - g v|) ≤
      ∑ v : V, ((f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z))) := by
  classical
  intro B hB_ne f ind
  have hf_mono : ∀ v s w, 0 ≤ f v (s + 1) w - f v s w := fun v s w =>
    sub_nonneg.2 (sup'_mono _ (fun u hu => by
      simp only [B, mem_filter, mem_univ, true_and, Nat.cast_add, Nat.cast_one] at hu ⊢
      linarith only [hu, hΔ]) (hB_ne v s))
  have hf_step : ∀ w (i j : V), σ ≤ ⟪y i - y j, w⟫ → ‖y i - y j‖ ^ 2 ≤ Δ →
      σ + f j r w ≤ f i (r + 1) w := fun w i j hp hd => by
    obtain ⟨u, hu, hmax⟩ := exists_mem_eq_sup' (hB_ne j r) fun u => ⟪y j - y u, w⟫
    have hu' : u ∈ B i (r + 1) := by
      simp only [B, mem_filter, mem_univ, true_and, Nat.cast_add, Nat.cast_one] at hu ⊢
      linarith only [htri i j u, hd, hu]
    have hdec : ⟪y i - y u, w⟫ = ⟪y i - y j, w⟫ + ⟪y j - y u, w⟫ := by
      have : y i - y u = (y i - y j) + (y j - y u) := by abel
      rw [this, inner_add_left]
    have hle : ⟪y i - y u, w⟫ ≤ f i (r + 1) w := le_sup' (fun u => ⟪y i - y u, w⟫) hu'
    change σ + (B j r).sup' _ _ ≤ _
    rw [hmax]
    linarith only [hle, hdec, hp]
  let hterm : V → ℝ := fun v => (f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z))
  have hsub : ∑ v ∈ matchedVertices (M z), hterm v ≤ ∑ v : V, hterm v :=
    sum_le_univ_sum_of_nonneg fun v => add_nonneg (hf_mono v r z) (hf_mono v r (-z))
  have herr : ∑ v : V, (ind v z * |f v r z - g v| + ind v z * |f v r (-z) - g v|) =
      ∑ v ∈ matchedVertices (M z), (|f v r z - g v| + |f v r (-z) - g v|) := by
    rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ matchedVertices (M z))]
    have h0 : ∑ v ∈ univ.filter (fun v => v ∉ matchedVertices (M z)),
        (ind v z * |f v r z - g v| + ind v z * |f v r (-z) - g v|) = 0 := sum_eq_zero fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv
      have hnm : z ∉ {w | v ∈ matchedVertices (M w)} := hv
      simp only [ind, Set.indicator_of_notMem hnm, zero_mul, add_zero]
    have hf : univ.filter (fun v => v ∈ matchedVertices (M z)) = matchedVertices (M z) :=
      Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and]
    rw [h0, add_zero, hf]
    exact sum_congr rfl fun v hv => by
      have hm : z ∈ {w | v ∈ matchedVertices (M w)} := hv
      simp only [ind, Set.indicator_of_mem hm, one_mul]
  have hms := sum_le_sum fun p (hp : p ∈ M z) => show
      2 * σ - ((|f p.1 r z - g p.1| + |f p.1 r (-z) - g p.1|) +
        (|f p.2 r z - g p.2| + |f p.2 r (-z) - g p.2|)) ≤ hterm p.1 + hterm p.2 from by
    have s1 := hf_step z p.1 p.2 (hproj z p hp) (hdist z p hp)
    have hpn : σ ≤ ⟪y p.2 - y p.1, -z⟫ := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub]
      exact hproj z p hp
    have hdn : ‖y p.2 - y p.1‖ ^ 2 ≤ Δ := by
      rw [norm_sub_rev]
      exact hdist z p hp
    have s2 := hf_step (-z) p.2 p.1 hpn hdn
    dsimp only [hterm]
    linarith only [s1, s2, hf_mono p.1 r (-z), hf_mono p.2 r z,
      neg_abs_le (f p.1 r z - g p.1), le_abs_self (f p.1 r z - g p.1),
      neg_abs_le (f p.1 r (-z) - g p.1), le_abs_self (f p.1 r (-z) - g p.1),
      neg_abs_le (f p.2 r z - g p.2), le_abs_self (f p.2 r z - g p.2),
      neg_abs_le (f p.2 r (-z) - g p.2), le_abs_self (f p.2 r (-z) - g p.2)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_matchedVertices (hdisj z) (fun v => |f v r z - g v| + |f v r (-z) - g v|),
    ← sum_matchedVertices (hdisj z) hterm, ← herr] at hms
  linarith only [hms, hsub]

private theorem matchingCover_G_step_ge {V ι : Type*} [Fintype V] [Fintype ι]
    (hn_pos : 0 < (Fintype.card V : ℝ))
    (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ : ℝ} (hΔ : 0 < Δ)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hη'_pos : 0 < (∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) / Fintype.card V)
    (r : ℕ) :
    letI := Classical.decEq V
    let B : V → ℕ → Finset V := fun v s =>
      univ.filter fun w => ‖y v - y w‖ ^ 2 ≤ (s : ℝ) * Δ
    have hB_ne : ∀ v s, (B v s).Nonempty := fun v s => ⟨v, by
      simp only [B, mem_filter, mem_univ, true_and, sub_self, norm_zero, sq, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg s) hΔ.le⟩
    let G : ℕ → ℝ := fun s =>
      (∑ v : V, ∫ z, (B v s).sup' (hB_ne v s) (fun w => ⟪y v - y w, z⟫)
        ∂stdGaussian (EuclideanSpace ℝ ι)) / Fintype.card V
    let η' : ℝ := (∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) / Fintype.card V
    η' * σ - Real.sqrt (2 * η' * (r : ℝ) * Δ) ≤ G (r + 1) - G r := by
  classical
  intro B hB_ne G η'
  set n : ℝ := (Fintype.card V : ℝ)
  let f : V → ℕ → EuclideanSpace ℝ ι → ℝ :=
    fun v s z => (B v s).sup' (hB_ne v s) fun w => ⟪y v - y w, z⟫
  let g : V → ℕ → ℝ := fun v s => ∫ z, f v s z ∂stdGaussian (EuclideanSpace ℝ ι)
  have hneg_mp := measurePreserving_neg_stdGaussian ι
  have hf_c : ∀ v s, Continuous (f v s) := fun v s => continuous_sup'_inner (hB_ne v s) _
  have hf_bd : ∀ v s, ∀ w ∈ B v s, ‖y v - y w‖ ≤ Real.sqrt ((s : ℝ) * Δ) := fun v s w hw => by
    simp only [B, mem_filter, mem_univ, true_and] at hw
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hw
  have hf_int : ∀ v s, Integrable (f v s) (stdGaussian (EuclideanSpace ℝ ι)) := fun v s =>
    integrable_of_linear_growth_stdGaussian (hf_c v s) fun z => by
      rw [zero_add]
      exact sup'_inner_abs_le (hB_ne v s) _ (hf_bd v s) z
  have hf_nint : ∀ v s, Integrable (fun z => f v s (-z)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun v s => hneg_mp.integrable_comp_of_integrable (hf_int v s)
  obtain ⟨hcard_int, hv_meas, hind_sum0⟩ := matchingCover_meas_and_sum M hdisj hmeas
  have hc_eq : ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι) = η' * n :=
    (div_mul_cancel₀ _ hn_pos.ne').symm
  have hind_sum : ∑ v : V, ∫ z, Set.indicator {z | v ∈ matchedVertices (M z)} (fun _ => (1 : ℝ)) z
      ∂stdGaussian (EuclideanSpace ℝ ι) = 2 * η' * n := by rw [hind_sum0, hc_eq, mul_assoc]
  let ind : V → EuclideanSpace ℝ ι → ℝ :=
    fun v => Set.indicator {z | v ∈ matchedVertices (M z)} fun _ => (1 : ℝ)
  let errP : V → EuclideanSpace ℝ ι → ℝ := fun v z => ind v z * |f v r z - g v r|
  let errN : V → EuclideanSpace ℝ ι → ℝ := fun v z => ind v z * |f v r (-z) - g v r|
  have herr_mk : ∀ (v : V) (h : EuclideanSpace ℝ ι → ℝ),
      Continuous h → Integrable h (stdGaussian (EuclideanSpace ℝ ι)) →
      Integrable (fun z => ind v z * |h z - g v r|) (stdGaussian (EuclideanSpace ℝ ι)) :=
    fun v h hc hi => by
      have hm : Measurable (fun z => ind v z * |h z - g v r|) :=
        (measurable_const.indicator (hv_meas v)).mul (hc.sub continuous_const).abs.measurable
      exact (hi.sub (integrable_const (g v r))).abs.mono' hm.aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_abs]
          by_cases hm : z ∈ {w | v ∈ matchedVertices (M w)}
          · simp only [ind, Set.indicator_of_mem hm, abs_one, one_mul, Pi.sub_apply, le_rfl]
          · simp only [ind, Set.indicator_of_notMem hm, abs_zero, zero_mul, abs_nonneg])
  have herr_int : ∀ v : V,
      Integrable (errP v) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      Integrable (errN v) (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    ⟨herr_mk v (f v r) (hf_c v r) (hf_int v r),
      herr_mk v (fun z => f v r (-z)) ((hf_c v r).comp continuous_neg) (hf_nint v r)⟩
  have herr_sum : ∀ v : V, Integrable (fun z => errP v z + errN v z)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun v => (herr_int v).1.add (herr_int v).2
  have hrhs_v : ∀ v : V, Integrable (fun z => (f v (r + 1) z - f v r z) +
      (f v (r + 1) (-z) - f v r (-z))) (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
    ((hf_int v (r + 1)).sub (hf_int v r)).add ((hf_nint v (r + 1)).sub (hf_nint v r))
  have hLHS2 := integrable_finsetSum univ fun v _ => herr_sum v
  have hint := integral_mono (show Integrable (fun z => 2 * σ * ((M z).card : ℝ) -
      ∑ v : V, (errP v z + errN v z)) (stdGaussian (EuclideanSpace ℝ ι)) from
      (hcard_int.const_mul (2 * σ)).sub hLHS2) (integrable_finsetSum univ fun v _ => hrhs_v v)
    fun z => matchingCover_ball_step_pointwise y htri hΔ M hdisj hproj hdist r (fun v => g v r) z
  rw [integral_sub (hcard_int.const_mul (2 * σ)) hLHS2, integral_const_mul,
    integral_finsetSum univ fun v _ => herr_sum v,
    integral_finsetSum univ fun v _ => hrhs_v v] at hint
  have hvar_bd : ∀ v : V, ∫ z, (f v r z - g v r) ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      (r : ℝ) * Δ := fun v => by
    simpa only [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg r) hΔ.le)] using
      integral_sub_mean_sq_sup'_inner_le (hB_ne v r) (fun w => y v - y w)
        (Real.sqrt_nonneg _) (hf_bd v r)
  have hcs : ∀ {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
      MeasurePreserving T (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ ι)) →
      ∑ v : V, ∫ z, ind v z * |f v r (T z) - g v r| ∂stdGaussian (EuclideanSpace ℝ ι) ≤
        n * Real.sqrt (2 * η' * (r : ℝ) * Δ) := fun hT =>
    (sum_ind_abs_sub_le hv_meas (fun v => hf_c v r)
      (fun v => sup'_inner_abs_le (hB_ne v r) _ (hf_bd v r))
      (mul_pos (mul_pos zero_lt_two hη'_pos) hn_pos) hind_sum hvar_bd hT).trans_eq (by
        rw [show 2 * η' * n * (n * ((r : ℝ) * Δ)) = n ^ 2 * (2 * η' * (r : ℝ) * Δ) by ring,
          Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn_pos.le])
  have hErr : ∑ v : V, ∫ z, (errP v z + errN v z) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * (n * Real.sqrt (2 * η' * (r : ℝ) * Δ)) := by
    rw [sum_congr rfl fun v _ => integral_add (herr_int v).1 (herr_int v).2, sum_add_distrib]
    dsimp only [errP, errN]
    exact (add_le_add (hcs (MeasurePreserving.id _)) (hcs hneg_mp)).trans_eq (two_mul _).symm
  have hRHS_eq : ∑ v : V, ∫ z,
      ((f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z)))
      ∂stdGaussian (EuclideanSpace ℝ ι) = 2 * n * (G (r + 1) - G r) := by
    have hv : ∀ v : V, ∫ z, ((f v (r + 1) z - f v r z) + (f v (r + 1) (-z) - f v r (-z)))
        ∂stdGaussian (EuclideanSpace ℝ ι) = 2 * (g v (r + 1) - g v r) := fun v => by
      rw [integral_add (f := fun z => f v (r + 1) z - f v r z)
          (g := fun z => f v (r + 1) (-z) - f v r (-z))
          ((hf_int v (r + 1)).sub (hf_int v r)) ((hf_nint v (r + 1)).sub (hf_nint v r)),
        integral_sub (hf_int v (r + 1)) (hf_int v r),
        integral_sub (hf_nint v (r + 1)) (hf_nint v r),
        hneg_mp.integral_comp (Homeomorph.neg _).measurableEmbedding (f v (r + 1)),
        hneg_mp.integral_comp (Homeomorph.neg _).measurableEmbedding (f v r)]
      ring
    simp only [hv, ← mul_sum, sum_sub_distrib, G, g, f]
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    change _ = 2 * (Fintype.card V : ℝ) * _
    field_simp [hn_ne]
  rw [hRHS_eq, hc_eq] at hint
  nlinarith only [hint, hErr, hn_pos]


private theorem matchingCover_eta_le_half_and_delta_pos {V ι : Type*} [Fintype V] [Fintype ι]
    (hn : 0 < Fintype.card V) (y : V → EuclideanSpace ℝ ι) {σ Δ η : ℝ} (hσ : 0 < σ) (hη0 : 0 < η)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hcard : η * (Fintype.card V : ℝ) ≤
      ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) :
    η ≤ 1 / 2 ∧ 0 < Δ := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 hn
  have hcard_int := (matchingCover_meas_and_sum M hdisj hmeas).1
  refine ⟨?_, ?_⟩
  · have hpt : ∀ z, ((M z).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := fun z => by
      have h2 : 2 * (M z).card ≤ Fintype.card V := by
        rw [← card_matchedVertices (hdisj z)]
        exact card_le_univ _
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact_mod_cast h2
    have hint_le : ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
        (Fintype.card V : ℝ) / 2 := by
      have hm := integral_mono hcard_int (integrable_const ((Fintype.card V : ℝ) / 2)) hpt
      simpa only [integral_const, probReal_univ, one_smul] using hm
    nlinarith only [hcard, hint_le, hn_pos]
  · by_contra hΔ_le
    push Not at hΔ_le
    have hempty : ∀ z, M z = ∅ := fun z => eq_empty_iff_forall_notMem.2 fun p hp => by
      have hsq : ‖y p.1 - y p.2‖ ^ 2 ≤ 0 := (hdist z p hp).trans hΔ_le
      have hzero : y p.1 - y p.2 = 0 :=
        norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
      have hpr := hproj z p hp
      rw [hzero, inner_zero_left] at hpr
      linarith only [hσ, hpr]
    have hint0 : ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
      simp only [hempty, card_empty, Nat.cast_zero, integral_zero]
    nlinarith only [hcard, hint0, hη0, hn_pos]

/-- **`ℓ₂²` Gaussian-width matching-cover lower bound**, after [AroraRaoVazirani2009] and
[Lee2005], proved via the smooth-max `L²` Gaussian Poincaré inequality, Cauchy–Schwarz, and the
MGF maximum bound.

For any finite set `V` of cardinality `n ≥ 3`, points `y : V → EuclideanSpace ℝ ι` obeying the
`ℓ₂²` triangle inequality `‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2`, parameters
`σ > 0`, `η > 0`, and Borel-measurable vertex-disjoint ordered matchings
`M : EuclideanSpace ℝ ι → Finset (V × V)` with every `(i, j) ∈ M z` satisfying
`σ ≤ ⟪y i - y j, z⟫` and `‖y i - y j‖ ^ 2 ≤ Δ`, and `η * n ≤ E[|M z|]`, we have
`η * √η * σ ^ 2 / (8 * √(2 * log n)) ≤ Δ`. Both `η ≤ 1 / 2` and `0 < Δ` follow automatically from
vertex-disjointness and `σ > 0`. -/
theorem gaussian_matching_cover_sq_dist_ge {V ι : Type*} [Fintype V] [Fintype ι]
    (hn : 3 ≤ Fintype.card V)
    (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ η : ℝ} (hσ : 0 < σ) (hη0 : 0 < η)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hcard : η * (Fintype.card V : ℝ) ≤
      ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) :
    η * Real.sqrt η * σ ^ 2 / (8 * Real.sqrt (2 * Real.log (Fintype.card V))) ≤ Δ := by
  classical
  obtain ⟨hη1, hΔ⟩ := matchingCover_eta_le_half_and_delta_pos (by omega) y hσ hη0 M hdisj hmeas
    hproj hdist hcard
  set n : ℝ := (Fintype.card V : ℝ)
  have hn3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hn_pos : 0 < n := by linarith only [hn3]
  have hlog_gt1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hn3)
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt1
  by_cases htriv : η * σ ^ 2 / 16 < Δ
  · have hsq : Real.sqrt η * Real.sqrt 2 ≤ 1 := by
      rw [← Real.sqrt_mul hη0.le]
      exact (Real.sqrt_le_sqrt (by linarith only [hη1])).trans_eq Real.sqrt_one
    have h1 : η * Real.sqrt η / (8 * Real.sqrt 2) ≤ η / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hsq, Real.mul_self_sqrt zero_le_two, hη0, Real.sqrt_pos.2 zero_lt_two]
    calc η * Real.sqrt η * σ ^ 2 / (8 * Real.sqrt (2 * Real.log n))
        ≤ η * Real.sqrt η * σ ^ 2 / (8 * Real.sqrt 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by
            have hlog2 : (2 : ℝ) ≤ 2 * Real.log n := by linarith only [hlog_gt1]
            linarith only [Real.sqrt_le_sqrt hlog2])
      _ = (η * Real.sqrt η / (8 * Real.sqrt 2)) * σ ^ 2 := by ring
      _ ≤ (η / 16) * σ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
      _ ≤ Δ := by linarith only [htriv]
  · push Not at htriv
    let B : V → ℕ → Finset V := fun v r => univ.filter fun w => ‖y v - y w‖ ^ 2 ≤ (r : ℝ) * Δ
    have hB_ne : ∀ v r, (B v r).Nonempty := fun v r => ⟨v, by
      simp only [B, mem_filter, mem_univ, true_and, sub_self, norm_zero, sq, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg r) hΔ.le⟩
    let G : ℕ → ℝ := fun r =>
      (∑ v : V, ∫ z, (B v r).sup' (hB_ne v r) (fun w => ⟪y v - y w, z⟫)
        ∂stdGaussian (EuclideanSpace ℝ ι)) / n
    set η' : ℝ := (∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) / n
    have hη_le : η ≤ η' := (le_div_iff₀ hn_pos).2 hcard
    have hη'_pos : 0 < η' := hη0.trans_le hη_le
    have hG0 : G 0 = 0 := by
      have hg0 : ∀ v : V, ∫ z, (B v 0).sup' (hB_ne v 0) (fun w => ⟪y v - y w, z⟫)
          ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := fun v => by
        rw [show (fun z => (B v 0).sup' (hB_ne v 0) (fun w => ⟪y v - y w, z⟫)) = fun _ => 0 from
          funext fun z => abs_nonpos_iff.1 (by
            simpa only [zero_mul] using sup'_inner_abs_le (hB_ne v 0) (fun w => y v - y w)
              (L := 0) (fun w hw => by
                simp only [B, mem_filter, mem_univ, true_and, Nat.cast_zero, zero_mul] at hw
                exact (sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg _))).le) z), integral_zero]
      simp only [G, hg0, sum_const_zero, zero_div]
    let T : ℕ := Nat.floor (η * σ ^ 2 / (8 * Δ))
    have h8Δ : 0 < 8 * Δ := mul_pos (by norm_num) hΔ
    have hT_le : (T : ℝ) ≤ η * σ ^ 2 / (8 * Δ) :=
      Nat.floor_le (div_nonneg (mul_nonneg hη0.le (sq_nonneg σ)) h8Δ.le)
    have hT_ge : η * σ ^ 2 / (16 * Δ) ≤ (T : ℝ) := by
      have h2 : (2 : ℝ) ≤ η * σ ^ 2 / (8 * Δ) := (le_div_iff₀ h8Δ).2 (by linarith only [htriv])
      linarith only [Nat.sub_one_lt_floor (η * σ ^ 2 / (8 * Δ)), h2,
        show η * σ ^ 2 / (16 * Δ) = (η * σ ^ 2 / (8 * Δ)) / 2 by ring]
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
    have hGT_lo : (T : ℝ) * (η * σ / 2) ≤ G T := by
      have h8 : (T : ℝ) * (8 * Δ) ≤ η * σ ^ 2 := by
        simpa only [div_mul_cancel₀ _ h8Δ.ne'] using mul_le_mul_of_nonneg_right hT_le h8Δ.le
      have hs := sum_le_sum fun r (hr : r ∈ range T) => show η * σ / 2 ≤ G (r + 1) - G r from by
        have hrT : (r : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (mem_range.1 hr).le
        have hsq_le : Real.sqrt (2 * η' * (r : ℝ) * Δ) ≤ η' * σ / 2 :=
          Real.sqrt_le_iff.2 ⟨by positivity, by
            have h1 : 2 * (r : ℝ) * Δ ≤ η' * σ ^ 2 / 4 :=
              by nlinarith only [hrT, h8, hΔ, hη_le, sq_nonneg σ]
            nlinarith only [h1, hη'_pos]⟩
        have hstep := matchingCover_G_step_ge hn_pos y htri hΔ M hdisj hmeas hproj hdist hη'_pos r
        linarith only [hstep, hsq_le, show η * σ / 2 ≤ η' * σ / 2 by nlinarith only [hη_le, hσ]]
      rwa [sum_range_sub G T, hG0, sub_zero, sum_const, card_range, nsmul_eq_mul] at hs
    have hGT_hi : G T ≤ Real.sqrt (2 * ((T : ℝ) * Δ) * Real.log n) := by
      have hgv : ∀ v : V, ∫ z, (B v T).sup' (hB_ne v T) (fun w => ⟪y v - y w, z⟫)
          ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Real.sqrt (2 * ((T : ℝ) * Δ) * Real.log n) :=
        fun v => (integral_sup'_inner_stdGaussian_le (hB_ne v T) (fun w => y v - y w)
          (by positivity) fun w hw => (mem_filter.mp hw).2).trans <|
          Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.2 (hB_ne v T).card_pos) (Nat.cast_le.2 (card_le_univ _)))
            (by positivity)
      exact (div_le_div_of_nonneg_right (sum_le_sum fun v _ => hgv v) hn_pos.le).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_pos.ne'])
    have hsq : ((T : ℝ) * (η * σ / 2)) ^ 2 ≤ 2 * ((T : ℝ) * Δ) * Real.log n :=
      (Real.le_sqrt (by positivity) (by positivity)).1 (hGT_lo.trans hGT_hi)
    have hTub : (T : ℝ) * (η * σ) ^ 2 ≤ 8 * Δ * Real.log n := by nlinarith only [hsq, hT_pos]
    have hkey : η ^ 3 * σ ^ 4 ≤ 128 * Δ ^ 2 * Real.log n := by
      have h16 : (0 : ℝ) ≤ 16 * Δ := by positivity
      have h1 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hT_ge (sq_nonneg _)).trans hTub) h16
      have h2 : (η * σ ^ 2 / (16 * Δ)) * (η * σ) ^ 2 * (16 * Δ) = η ^ 3 * σ ^ 4 := by
        field_simp [hΔ.ne']
      linarith only [h1, h2]
    rw [div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hη0.le, Real.sq_sqrt (by positivity)]
    linarith [show η ^ 2 * η * (σ ^ 2) ^ 2 = η ^ 3 * σ ^ 4 by ring,
      show Δ ^ 2 * (8 ^ 2 * (2 * Real.log n)) = 128 * Δ ^ 2 * Real.log n by ring, hkey]


/-- Equivalent exponential cardinality lower bound for `gaussian_matching_cover_sq_dist_ge`:
`exp (η ^ 3 * σ ^ 4 / (128 * Δ ^ 2)) ≤ |V|`. -/
theorem card_ge_exp_of_gaussian_matching_cover {V ι : Type*} [Fintype V] [Fintype ι]
    (hn : 3 ≤ Fintype.card V) (y : V → EuclideanSpace ℝ ι)
    (htri : ∀ i j k : V, ‖y i - y k‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 + ‖y j - y k‖ ^ 2)
    {σ Δ η : ℝ} (hσ : 0 < σ) (hη0 : 0 < η)
    (M : EuclideanSpace ℝ ι → Finset (V × V))
    (hdisj : ∀ z, IsVertexDisjointMatching (M z))
    (hmeas : ∀ p : V × V, MeasurableSet {z | p ∈ M z})
    (hproj : ∀ z, ∀ p ∈ M z, σ ≤ ⟪y p.1 - y p.2, z⟫)
    (hdist : ∀ z, ∀ p ∈ M z, ‖y p.1 - y p.2‖ ^ 2 ≤ Δ)
    (hcard : η * (Fintype.card V : ℝ) ≤
      ∫ z, ((M z).card : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι)) :
    Real.exp (η ^ 3 * σ ^ 4 / (128 * Δ ^ 2)) ≤ (Fintype.card V : ℝ) := by
  obtain ⟨_, hΔ⟩ := matchingCover_eta_le_half_and_delta_pos (by omega) y hσ hη0 M hdisj hmeas
    hproj hdist hcard
  have hbase :=
    gaussian_matching_cover_sq_dist_ge hn y htri hσ hη0 M hdisj hmeas hproj hdist hcard
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log (Fintype.card V) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  rw [div_le_iff₀ (by positivity)] at hbase
  have hsq := pow_le_pow_left₀ (by positivity) hbase 2
  rw [show (η * Real.sqrt η * σ ^ 2) ^ 2 = η ^ 3 * σ ^ 4 by
      linear_combination η ^ 2 * σ ^ 4 * Real.sq_sqrt hη0.le,
    show (Δ * (8 * Real.sqrt (2 * Real.log (Fintype.card V)))) ^ 2 =
      128 * Δ ^ 2 * Real.log (Fintype.card V) by
      linear_combination 64 * Δ ^ 2 *
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.log _)] at hsq
  exact (Real.exp_le_exp.2 ((div_le_iff₀' (by positivity)).2 hsq)).trans_eq (Real.exp_log hn_pos)


end Cslib.GaussianMatchingCover
