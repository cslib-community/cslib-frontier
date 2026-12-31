/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp
public import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
public import CslibFrontier.MachineLearning.PACLearning.Permissible
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.UniformConvergenceProperty
public import CslibFrontier.MachineLearning.PACLearning.VCUniformConvergence
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Product.MapMeasure
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality -- shake: keep

/-!
# Measurable VC upper bounds and the Fundamental Theorem on general domains

This module lifts the countable-domain VC upper bounds (`EpsilonNet.lean`, `VCUpperBound.lean`,
`VCUniformConvergence.lean`, `AgnosticVCSharp.lean`, and `FundamentalTheorem.lean`) to arbitrary
measurable spaces `α` and `Z` under the Borel permissibility condition
`HasMeasurableDoubleSample` from `Permissible.lean`:

* **Measurable ε-net theorem** [ShalevShwartzBenDavid2014, Theorem 28.3, p. 398]: for any
  `HasMeasurableDoubleSample G`, `m` i.i.d. samples fail to be an ε-net with probability at most
  `2 Π_G(2m) / 2 ^ ⌈εm/2⌉` once `8 ≤ εm`, and at most `δ` once `m ≥ vcSampleSize d ε δ`.
* **Measurable realizable VC bound** [ShalevShwartzBenDavid2014, Theorem 28.4, p. 401;
  BlumerEhrenfeuchtHausslerWarmuth1989]: under `HasMeasurableDoubleSample (lossClass C)`, every
  consistent learner achieves realizable sample complexity `⌈vcSampleSize (vcDim C) ε δ⌉`.
* **Measurable VC uniform convergence** [ShalevShwartzBenDavid2014, Theorem 6.11, p. 75;
  VapnikChervonenkis1971]: `4 Π_C(2m) exp (-m ε² / 8)` for `0 < m` and explicit sample size
  `uniformConvergenceSampleSize d ε δ`.
* **Measurable sharp chaining agnostic VC bound** [ShalevShwartzBenDavid2014, Theorem 6.8, p. 72;
  Vershynin2018, Section 8.3]: reusing the domain-general combinatorial chaining swap bound
  `card_filter_swapSamples_exists_le_abs_le` from `AgnosticVCSharp.lean`, ERM achieves the sharp
  `O((d + log (1 / δ)) / ε²)` agnostic rate `⌈chainingSampleSize (vcDim C) (ε / 2) δ⌉` without a
  `log (1 / ε)` factor, both for general loss classes `lossClass C` and binary classes.
* **Binary Fundamental Theorem of Statistical Learning on arbitrary measurable domains**
  [ShalevShwartzBenDavid2014, Theorems 6.7 and 6.8, p. 72]: on any `[MeasurableSpace α]` with
  `[MeasurableSingletonClass α]` and `HasMeasurableDoubleSample (lossClass C)`, all six statements
  (uniform convergence, agnostic ERM learnability, agnostic PAC learnability, realizable PAC
  learnability, realizable ERM learnability, and finite VC dimension) are equivalent
  (`tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample`), paired with two-sided quantitative
  realizable and agnostic sample-complexity bounds combining the upper bounds here with the
  domain-general lower bounds of `AgnosticLowerBound.lean`.
* **Uncountable `ℝ^d` instantiations**: combining `Permissible.lean` and `Halfspaces.lean` yields
  unconditional PAC learnability, uniform convergence, and sharp VC sample complexity on the
  uncountable Euclidean space `Fin d → ℝ` for `homogeneousHalfspaces d` (`vcDim = d`),
  `affineHalfspaces d` (`vcDim = d + 1`), and finite-dimensional measurable `positivityClass Φ`.

Countable domains remain a zero-cost special case via
`hasMeasurableDoubleSample_lossClass_of_countable_domain`.

## Main results

* `measure_doubleSampleEvent_mul_two_pow_le_of_measurable`,
  `measure_pi_not_isEpsNet_mul_two_pow_le_of_hasMeasurableDoubleSample`,
  `measure_pi_not_isEpsNet_le_of_growthFunction_le_of_hasMeasurableDoubleSample`,
  `measure_pi_not_isEpsNet_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample`: measurable ε-net
  theorem ([ShalevShwartzBenDavid2014, Theorem 28.3]).
* `IsConsistent.measure_pi_lt_error_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample`,
  `sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample`,
  `isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample`: measurable realizable VC
  upper bound ([ShalevShwartzBenDavid2014, Theorem 28.4]).
* `measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap_of_hasMeasurableDoubleSample`,
  `measure_pi_not_isRepresentative_le_growthFunction_of_hasMeasurableDoubleSample`,
  `measure_pi_not_isRepresentative_le_of_uniformConvergence_of_measurable`:
  measurable VC uniform convergence ([ShalevShwartzBenDavid2014, Theorem 6.11]).
* `measure_pi_not_isRepresentative_le_exp_of_lossClass_of_hasMeasurableDoubleSample`,
  `measure_pi_not_isRepresentative_le_of_chaining_lossClass`,
  `IsERM.measure_pi_lt_error_le_of_chainingSampleSize_le_of_hasMeasurableDoubleSample`,
  `sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample`,
  `hasUniformConvergence_univ_of_hasMeasurableDoubleSample`,
  `isPACLearnable_univ_of_hasMeasurableDoubleSample`: measurable sharp chaining agnostic VC bounds
  ([ShalevShwartzBenDavid2014, Theorem 6.8]).
* `tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample`,
  `sampleComplexity_realizableDistributions_bounds_of_hasMeasurableDoubleSample`,
  `sampleComplexity_univ_bounds_of_hasMeasurableDoubleSample`: 6-way FTSL and two-sided
  quantitative sample complexity on arbitrary measurable domains
  ([ShalevShwartzBenDavid2014, Theorems 6.7 and 6.8]).
* `isPACLearnable_univ_positivityClass`, `sampleComplexity_univ_positivityClass_le`,
  `isPACLearnable_univ_homogeneousHalfspaces`,
  `sampleComplexity_univ_homogeneousHalfspaces_le`,
  `isPACLearnable_univ_affineHalfspaces`,
  `sampleComplexity_univ_affineHalfspaces_le`: uncountable Euclidean halfspace bounds.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorems 6.7, 6.8, 6.11, 9.2, 9.3, 28.3, and 28.4
* [A. Blumer, A. Ehrenfeucht, D. Haussler, M. K. Warmuth, *Learnability and the
  Vapnik-Chervonenkis Dimension*][BlumerEhrenfeuchtHausslerWarmuth1989]
* [V. N. Vapnik, A. Ya. Chervonenkis, *On the uniform convergence of relative frequencies of events
  to their probabilities*][VapnikChervonenkis1971]
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Section 8.3
* Built on `CslibFrontier` interfaces authored by Samuel Schlesinger, Shaopeng Zhu
  (`CslibFrontier/MachineLearning/PACLearning/Realizable.lean`), Karn Seth
  (`CslibFrontier/MachineLearning/PACLearning/AgnosticLowerBound.lean`), and Edward Lockhart
  (`CslibFrontier/Probability/Chernoff.lean`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Finset

namespace Cslib.MachineLearning.PACLearning

/-! ### Shared combinatorial and single-concept helpers -/

section Helpers

open Classical in
/-- Generic restriction-fiber swap count bound: if for every fixed pair of Boolean patterns
`(a, b)` at most `B` swaps `σ : Fin m → Bool` satisfy `P`, then for every double sample `z` at
most `Π_G(2m) * B` swaps satisfy `∃ g ∈ G, P` on the swapped evaluations of `g`. -/
private theorem card_filter_swapSamples_le_growthFunction_mul {Z : Type*}
    (G : ConceptClass Z Bool) {m : ℕ} (P : (Fin m → Bool) → (Fin m → Bool) → Prop)
    {B : ℝ} (hB : 0 ≤ B)
    (hfib : ∀ (a b : Fin m → Bool),
      ((Finset.univ.filter fun σ : Fin m → Bool =>
        P (fun i => if σ i then b i else a i)
          (fun i => if σ i then a i else b i)).card : ℝ) ≤ B)
    (z : (Fin m → Z) × (Fin m → Z)) :
    ((Finset.univ.filter fun σ : Fin m → Bool =>
        ∃ g ∈ G, P (fun i => g ((swapSamples σ z).1 i))
          (fun i => g ((swapSamples σ z).2 i))).card : ℝ) ≤
      growthFunction G (m + m) * B := by
  let x : Fin (m + m) → Z := Fin.append z.1 z.2
  let R : Finset (Fin (m + m) → Bool) := (restriction G x).toFinite.toFinset
  let fiber (v : Fin (m + m) → Bool) : Finset (Fin m → Bool) :=
    Finset.univ.filter fun σ =>
      P (fun i => if σ i then v (Fin.natAdd m i) else v (Fin.castAdd m i))
        (fun i => if σ i then v (Fin.castAdd m i) else v (Fin.natAdd m i))
  have hsub : (Finset.univ.filter fun σ : Fin m → Bool =>
        ∃ g ∈ G, P (fun i => g ((swapSamples σ z).1 i))
          (fun i => g ((swapSamples σ z).2 i))) ⊆ R.biUnion fiber := by
    intro σ hσ
    obtain ⟨g, hg, hP⟩ := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_biUnion.2 ⟨fun j => g (x j),
      (Set.Finite.mem_toFinset _).2 (mem_restriction.2 ⟨g, hg, fun _ => rfl⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have h1 : (fun i => if σ i then g (x (Fin.natAdd m i)) else g (x (Fin.castAdd m i))) =
        fun i => g ((swapSamples σ z).1 i) := funext fun i => by
      simp only [x, Fin.append_left, Fin.append_right, fst_swapSamples_apply]
      cases σ i <;> rfl
    have h2 : (fun i => if σ i then g (x (Fin.castAdd m i)) else g (x (Fin.natAdd m i))) =
        fun i => g ((swapSamples σ z).2 i) := funext fun i => by
      simp only [x, Fin.append_left, Fin.append_right, snd_swapSamples_apply]
      cases σ i <;> rfl
    rwa [h1, h2]
  have hR : (R.card : ℝ) ≤ growthFunction G (m + m) := by
    rw [← Set.ncard_eq_toFinset_card]
    exact_mod_cast ncard_restriction_le_growthFunction G x
  calc ((Finset.univ.filter fun σ : Fin m → Bool =>
          ∃ g ∈ G, P (fun i => g ((swapSamples σ z).1 i))
            (fun i => g ((swapSamples σ z).2 i))).card : ℝ)
      ≤ ((R.biUnion fiber).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ v ∈ R, ((fiber v).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ R, B := Finset.sum_le_sum fun v _ =>
        hfib (fun i => v (Fin.castAdd m i)) (fun i => v (Fin.natAdd m i))
    _ = (R.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ growthFunction G (m + m) * B := mul_le_mul_of_nonneg_right hR hB

/-- Any sample event determined by applying a measurable `g : Z → Bool` coordinatewise is
measurable in `Fin m → Z`. -/
private theorem measurableSet_eval_pi_bool {Z : Type*} [MeasurableSpace Z] {m : ℕ}
    {g : Z → Bool} (hg : Measurable g) (E : Set (Fin m → Bool)) :
    MeasurableSet {T : Fin m → Z | (fun i => g (T i)) ∈ E} :=
  (measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)) E.toFinite.measurableSet

/-- For fixed Boolean vectors `a, b : Fin m → Bool`, at most `2 ^ m / 2 ^ k` swaps send the first
vector to all `false` while giving the second vector at least `k` entries equal to `true`. -/
private theorem card_filter_swap_epsNet_le {m k : ℕ} (a b : Fin m → Bool) :
    ((Finset.univ.filter fun σ : Fin m → Bool =>
        (∀ i, (if σ i then b i else a i) = false) ∧
          k ≤ (Finset.univ.filter fun i => (if σ i then a i else b i) = true).card).card : ℝ) ≤
      (2 : ℝ) ^ m / (2 : ℝ) ^ k := by
  classical
  set Good := Finset.univ.filter fun σ : Fin m → Bool =>
    (∀ i, (if σ i then b i else a i) = false) ∧
      k ≤ (Finset.univ.filter fun i => (if σ i then a i else b i) = true).card
  rw [le_div_iff₀ (by positivity)]
  norm_cast
  rcases Good.eq_empty_or_nonempty with hempty | ⟨σ₀, hσ₀⟩
  · simp [hempty]
  let S : Finset (Fin m) := Finset.univ.filter fun i => a i ≠ b i
  have hforced : ∀ σ ∈ Good, ∀ i ∈ S, σ i = a i := fun σ hσ i hi => by
    have h0 := (Finset.mem_filter.1 hσ).2.1 i
    have hne : a i ≠ b i := (Finset.mem_filter.1 hi).2
    cases ha : a i <;> cases hb : b i <;> cases hσi : σ i <;> simp_all
  have hkS : k ≤ S.card := (Finset.mem_filter.1 hσ₀).2.2.trans <| Finset.card_le_card fun i hi => by
    have htrue := (Finset.mem_filter.1 hi).2
    have hfalse := (Finset.mem_filter.1 hσ₀).2.1 i
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    cases hσi : σ₀ i <;> simp [hσi] at htrue hfalse <;> simp [htrue, hfalse]
  have hinj : Set.InjOn (fun (σ : Fin m → Bool) (i : {j : Fin m // j ∉ S}) => σ i.val)
      (Good : Set (Fin m → Bool)) := fun σ₁ hσ₁ σ₂ hσ₂ h => funext fun i =>
    if hi : i ∈ S then (hforced σ₁ hσ₁ i hi).trans (hforced σ₂ hσ₂ i hi).symm
    else congrFun h ⟨i, hi⟩
  have hcard : Good.card ≤ 2 ^ (m - S.card) := by
    calc Good.card = (Good.image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({j : Fin m // j ∉ S} → Bool) := Finset.card_le_univ _
      _ = 2 ^ (m - S.card) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
            Fintype.card_fin, Fintype.card_coe]
  calc Good.card * 2 ^ k
      ≤ 2 ^ (m - S.card) * 2 ^ S.card := Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by omega) hkS)
    _ = 2 ^ m := by
        rw [← pow_add, Nat.sub_add_cancel ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))]

/-- Chernoff lower tail for a single measurable `g : Z → Bool` on an arbitrary measurable space:
if `μ {g = true} ≥ ε` and `8 ≤ ε m`, then fewer than `ε m / 2` of `m` i.i.d. samples satisfy
`g = true` with probability at most `1 / 2`. -/
private theorem measure_pi_card_lt_le_half_of_measurable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {g : Z → Bool} (hg : Measurable g) {ε : ℝ}
    (hε : ENNReal.ofReal ε ≤ μ {z | g z = true}) {m : ℕ} (hm : 8 ≤ ε * m) :
    Measure.pi (fun _ : Fin m => μ)
        {T | ((Finset.univ.filter fun i => g (T i) = true).card : ℝ) < ε * m / 2} ≤ 1 / 2 := by
  classical
  let q : PMF Bool := (μ.map g).toPMF
  let E : Set (Fin m → Bool) :=
    {b | ((Finset.univ.filter fun i => b i = true).card : ℝ) < ε * m / 2}
  have hmeas_g : Measurable (fun (T : Fin m → Z) i => g (T i)) :=
    measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
  have hpre : Measure.pi (fun _ : Fin m => μ)
        {T | ((Finset.univ.filter fun i => g (T i) = true).card : ℝ) < ε * m / 2} =
      (Cslib.Probability.PMF.pi fun _ : Fin m => q).toOuterMeasure E := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure,
      ← Cslib.Probability.PMF.map_measurePi_eq_toMeasure_pi _ fun _ => hg.aemeasurable,
      Measure.map_apply hmeas_g E.toFinite.measurableSet]
    rfl
  rw [hpre]
  have hεq : ε ≤ (q true).toReal := by
    have hqt : q true = μ {z | g z = true} :=
      (Measure.toPMF_apply _ _).trans (Measure.map_apply hg (measurableSet_singleton true))
    exact hqt ▸ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).1 hε
  have hmean : ε * m ≤ ∑ _i : Fin m, ∑ b : Bool, (q b).toReal * (if b then (1 : ℝ) else 0) := by
    simp only [Fintype.sum_bool, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin m => q)
    (fun _ b => if b then (1 : ℝ) else 0) (fun _ b _ => by cases b <;> simp) hmean
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsub : E ⊆ {b | ∑ i : Fin m, (if b i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * (ε * m)} :=
    fun b hb => by
      change (∑ i : Fin m, if b i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * (ε * m)
      have hcard : (∑ i : Fin m, if b i then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i => b i = true).card : ℝ) := by
        simp [Finset.sum_boole]
      linarith [show ((Finset.univ.filter fun i => b i = true).card : ℝ) < ε * m / 2 from hb]
  have hexp : Real.exp (-((1 / 2) ^ 2 * (ε * m) / 2)) ≤ 1 / 2 := by
    have hle1 : Real.exp (-((1 / 2) ^ 2 * (ε * m) / 2)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    refine hle1.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ zero_lt_two h2.le
  refine (measure_mono (μ := (Cslib.Probability.PMF.pi fun _ : Fin m => q).toOuterMeasure)
    hsub).trans ?_
  have hne : (Cslib.Probability.PMF.pi fun _ : Fin m => q).toOuterMeasure
      {b | ∑ i : Fin m, (if b i then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * (ε * m)} ≠ ⊤ := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
    exact measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
  exact ENNReal.ofReal_le_ofReal (hch.trans hexp)

end Helpers

/-! ### Measurable ε-net theorem (SSBD Theorem 28.3) -/

section MeasurableEpsNet

variable {Z : Type*} [MeasurableSpace Z]

/-- Symmetrization bound for `doubleSampleEvent`: on an arbitrary measurable space, if
`doubleSampleEvent G m k` is measurable then `μ^m × μ^m` assigns it mass at most
`Π_G(2m) / 2 ^ k`. -/
theorem measure_doubleSampleEvent_mul_two_pow_le_of_measurable (μ : Measure Z)
    [IsProbabilityMeasure μ] {G : ConceptClass Z Bool} {m k : ℕ}
    (hmeas : MeasurableSet (doubleSampleEvent G m k)) :
    (Measure.pi (fun _ : Fin m => μ)).prod (Measure.pi fun _ : Fin m => μ)
        (doubleSampleEvent G m k) * 2 ^ k ≤ growthFunction G (m + m) := by
  classical
  have h0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.le_div_iff_mul_le (.inl h0) (.inl ht)]
  refine measure_prod_le_of_card_filter_swapSamples_mem_le μ hmeas _ fun z => ?_
  rw [← ENNReal.mul_le_mul_iff_left h0 ht, mul_assoc, ENNReal.div_mul_cancel h0 ht]
  have hreal := card_filter_swapSamples_le_growthFunction_mul G
    (fun w₁ w₂ => (∀ i, w₁ i = false) ∧ k ≤ (Finset.univ.filter fun i => w₂ i = true).card)
    (B := (2 : ℝ) ^ m / (2 : ℝ) ^ k) (by positivity)
    (fun a b => by convert card_filter_swap_epsNet_le a b) z
  have hfilt : (Finset.univ.filter fun σ : Fin m → Bool =>
        swapSamples σ z ∈ doubleSampleEvent G m k) =
      Finset.univ.filter fun σ : Fin m → Bool =>
        ∃ g ∈ G, (∀ i, g ((swapSamples σ z).1 i) = false) ∧
          k ≤ (Finset.univ.filter fun i => g ((swapSamples σ z).2 i) = true).card := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_doubleSampleEvent_iff]
  have hnat : (Finset.univ.filter fun σ : Fin m → Bool =>
        swapSamples σ z ∈ doubleSampleEvent G m k).card * 2 ^ k ≤
      growthFunction G (m + m) * 2 ^ m := by
    have hmul := mul_le_mul_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity), ← hfilt] at hmul
    exact_mod_cast hmul
  rw [mul_comm ((2 : ℝ≥0∞) ^ m)]
  exact_mod_cast hnat

/-- **Measurable ε-net theorem**, growth-function form
[ShalevShwartzBenDavid2014, Theorem 28.3, p. 398]: on an arbitrary measurable space, if `G` has
measurable double-sample events and `8 ≤ εm`, then `m` i.i.d. samples fail to be an ε-net for `G`
with probability at most `2 Π_G(2m) / 2 ^ ⌈εm/2⌉`. -/
theorem measure_pi_not_isEpsNet_mul_two_pow_le_of_hasMeasurableDoubleSample
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
    (hG : HasMeasurableDoubleSample G) {ε : ℝ} {m : ℕ} (hm : 8 ≤ ε * m) :
    Measure.pi (fun _ : Fin m => μ) {S | ¬ IsEpsNet μ G ε S} * 2 ^ ⌈ε * m / 2⌉₊ ≤
      2 * growthFunction G (m + m) := by
  classical
  set ν := Measure.pi (fun _ : Fin m => μ)
  set k := ⌈ε * m / 2⌉₊
  have hfib : ∀ S ∈ {S : Fin m → Z | ¬ IsEpsNet μ G ε S},
      1 / 2 ≤ ν (Prod.mk S ⁻¹' doubleSampleEvent G m k) := by
    intro S hS
    obtain ⟨g, hg, hgε, hgS⟩ := not_isEpsNet_iff.1 hS
    let GoodT : Set (Fin m → Z) :=
      {T | k ≤ (Finset.univ.filter fun i => g (T i) = true).card}
    have hGoodT : MeasurableSet GoodT :=
      measurableSet_eval_pi_bool (hG.measurable g hg)
        {b | k ≤ (Finset.univ.filter fun i => b i = true).card}
    have hcompl : GoodTᶜ =
        {T | ((Finset.univ.filter fun i => g (T i) = true).card : ℝ) < ε * m / 2} := by
      ext T
      simp only [GoodT, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, k, Nat.lt_ceil]
    have hlow : 1 - ν GoodT ≤ 1 / 2 := by
      rw [← prob_compl_eq_one_sub hGoodT, hcompl]
      exact measure_pi_card_lt_le_half_of_measurable μ (hG.measurable g hg) hgε hm
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ ν GoodT :=
      ENNReal.le_of_add_le_add_left (a := 1 / 2) (by simp)
        ((ENNReal.add_halves 1).trans_le (tsub_le_iff_right.1 hlow))
    exact hhalf.trans (measure_mono fun T hT => mem_doubleSampleEvent_iff.2 ⟨g, hg, hgS, hT⟩)
  calc ν {S | ¬ IsEpsNet μ G ε S} * 2 ^ k
      ≤ 2 * ν.prod ν (doubleSampleEvent G m k) * 2 ^ k := by
        gcongr
        exact measure_le_two_mul_measure_prod ν ν _ (hG.measurableSet_doubleSampleEvent m k) hfib
    _ ≤ 2 * growthFunction G (m + m) := by
        rw [mul_assoc]
        gcongr
        exact measure_doubleSampleEvent_mul_two_pow_le_of_measurable μ
          (hG.measurableSet_doubleSampleEvent m k)

/-- **Measurable ε-net theorem** in `δ` form: if `G` has measurable double-sample events,
`8 ≤ εm`, and `2 Π_G(2m) ≤ δ 2 ^ ⌈εm/2⌉`, then `m` i.i.d. samples fail to be an ε-net for `G`
with probability at most `δ`. -/
theorem measure_pi_not_isEpsNet_le_of_growthFunction_le_of_hasMeasurableDoubleSample
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
    (hG : HasMeasurableDoubleSample G) {ε δ : ℝ} {m : ℕ} (hm : 8 ≤ ε * m)
    (hgrowth : 2 * (growthFunction G (m + m) : ℝ) ≤ δ * 2 ^ ⌈ε * m / 2⌉₊) :
    Measure.pi (fun _ : Fin m => μ) {S | ¬ IsEpsNet μ G ε S} ≤ ENNReal.ofReal δ := by
  have h2 : (2 : ℝ≥0∞) * growthFunction G (m + m) ≤ ENNReal.ofReal δ * 2 ^ ⌈ε * m / 2⌉₊ := by
    simpa only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul' (pow_nonneg zero_le_two _), ENNReal.ofReal_pow zero_le_two] using
      ENNReal.ofReal_le_ofReal hgrowth
  exact (ENNReal.mul_le_mul_iff_left (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1
    ((measure_pi_not_isEpsNet_mul_two_pow_le_of_hasMeasurableDoubleSample μ hG hm).trans h2)

/-- **Measurable ε-net theorem with explicit VC sample size**
[ShalevShwartzBenDavid2014, Theorem 28.3, p. 398]: if `G` has measurable double-sample events,
shatters no finite set of more than `d` points, and `m ≥ vcSampleSize d ε δ`, then `m` i.i.d.
samples fail to be an ε-net for `G` with probability at most `δ`. -/
theorem measure_pi_not_isEpsNet_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
    (hGmeas : HasMeasurableDoubleSample G) {d : ℕ}
    (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {m : ℕ} (hm : vcSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => μ) {S | ¬ IsEpsNet μ G ε S} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)
  rcases le_or_gt ε 1 with hε1 | hε1
  · obtain ⟨h8, hgrowth⟩ := growthFunction_le_of_vcSampleSize_le hG hε hε1 hδ hδ1.le hm
    exact measure_pi_not_isEpsNet_le_of_growthFunction_le_of_hasMeasurableDoubleSample μ hGmeas h8
      hgrowth
  · have hemp : {S : Fin m → Z | ¬ IsEpsNet μ G ε S} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro g _ hge
      have hle : μ {z | g z = true} ≤ ENNReal.ofReal 1 := by
        simpa only [ENNReal.ofReal_one] using prob_le_one (μ := μ)
      exact absurd (hge.trans hle) (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hε1))
    rw [hemp, measure_empty]
    exact bot_le

end MeasurableEpsNet

/-! ### Measurable realizable VC upper bound (SSBD Theorem 28.4) -/

section MeasurableRealizable

variable {α : Type*} [MeasurableSpace α]

/-- **Measurable VC tail bound for consistent learners**: on an arbitrary measurable domain, if
`lossClass C` has measurable double-sample events, `D` is realizable by `C`, `A` is consistent with
`C`, and `8 ≤ εm`, then `D^m {error D (A S) > ε} * 2 ^ ⌈εm/2⌉ ≤ 2 Π_C(2m)`. -/
theorem IsConsistent.measure_pi_lt_error_mul_two_pow_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) {m : ℕ}
    {A : Learner α Bool m} (hA : IsConsistent A C) {D : Measure (α × Bool)}
    [IsProbabilityMeasure D] (hD : IsRealizableBy D C) {ε : ℝ} (hm : 8 ≤ ε * m) :
    Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} * 2 ^ ⌈ε * m / 2⌉₊ ≤
      2 * growthFunction C (m + m) := by
  have hnet : Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} ≤
      Measure.pi (fun _ : Fin m => D) {S | ¬ IsEpsNet D (lossClass C) ε S} :=
    measure_mono_ae (hA.ae_not_isEpsNet_of_lt_error hD ε)
  refine (mul_le_mul_left hnet _).trans ?_
  exact (measure_pi_not_isEpsNet_mul_two_pow_le_of_hasMeasurableDoubleSample D hCmeas hm).trans
    (mul_le_mul_right (Nat.cast_le.2 (growthFunction_lossClass_le C _)) 2)

/-- **Measurable realizable VC upper bound for consistent learners**
[ShalevShwartzBenDavid2014, Theorem 28.4, p. 401; BlumerEhrenfeuchtHausslerWarmuth1989]: on an
arbitrary measurable domain, if `lossClass C` has measurable double-sample events, every finite
set shattered by `C` has at most `d` points, `D` is realizable by `C`, `A` is consistent with `C`,
and `m ≥ vcSampleSize d ε δ`, then `A` errs by more than `ε` with probability at most `δ`. -/
theorem IsConsistent.measure_pi_lt_error_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {A : Learner α Bool m}
    (hA : IsConsistent A C) {D : Measure (α × Bool)} [IsProbabilityMeasure D]
    (hD : IsRealizableBy D C) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : vcSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)} ≤
      ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)
  rcases le_or_gt ε 1 with hε1 | hε1
  · obtain ⟨h8, hgrowth⟩ := growthFunction_le_of_vcSampleSize_le hC hε hε1 hδ hδ1.le hm
    have hloss : (growthFunction (lossClass C) (m + m) : ℝ) ≤ growthFunction C (m + m) := by
      exact_mod_cast growthFunction_lossClass_le C _
    calc Measure.pi (fun _ : Fin m => D) {S | ENNReal.ofReal ε < error D (A S)}
        ≤ Measure.pi (fun _ : Fin m => D) {S | ¬ IsEpsNet D (lossClass C) ε S} :=
          measure_mono_ae (hA.ae_not_isEpsNet_of_lt_error hD ε)
      _ ≤ ENNReal.ofReal δ :=
          measure_pi_not_isEpsNet_le_of_growthFunction_le_of_hasMeasurableDoubleSample D hCmeas h8
            (by linarith)
  · have hemp : {S : LabeledSample α Bool m | ENNReal.ofReal ε < error D (A S)} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (prob_le_one (μ := D)).trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hε1.le)
    rw [hemp, measure_empty]
    exact bot_le

/-- **Measurable realizable PAC learner upper bound**
[ShalevShwartzBenDavid2014, Theorem 28.4, p. 401]: on an arbitrary measurable domain, under
`HasMeasurableDoubleSample (lossClass C)`, `m ≥ vcSampleSize d ε δ` suffices for `(ε, δ)`-PAC
learning over `realizableDistributions C`. -/
theorem isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : vcSampleSize d ε.val δ.val ≤ m) :
    IsPACLearnerFor m ε δ C (realizableDistributions C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact isPACLearnerFor_realizableDistributions_empty (fun _ _ => false) ε δ
  obtain ⟨A, hA⟩ := exists_isConsistent (m := m) hne
  refine ⟨A, fun D _ hD => ?_⟩
  simpa only [ENNReal.ofReal_coe_nnreal, IsRealizableBy.optimalError_eq_zero hD, zero_add] using
    hA.measure_pi_lt_error_le_of_vcSampleSize_le_of_hasMeasurableDoubleSample hCmeas hC hD
      (by exact_mod_cast ε.property.1) (by exact_mod_cast δ.property.1) hm

/-- Realizable sample complexity on an arbitrary measurable domain under
`HasMeasurableDoubleSample (lossClass C)` is at most `⌈vcSampleSize (vcDim C) ε δ⌉`. -/
theorem sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
      ⌈vcSampleSize (vcDim C) ε.val δ.val⌉₊ :=
  Nat.sInf_le <|
    isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample
      hCmeas (fun _ hW => hW.card_le_vcDim hC) (Nat.le_ceil _)

/-- Every binary class of finite VC dimension whose loss class has measurable double-sample events
is realizably PAC learnable on an arbitrary measurable domain. -/
theorem isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) : IsPACLearnable C (realizableDistributions C) := by
  intro ε δ
  obtain ⟨d, hd⟩ := hasFiniteVCDim_iff.1 hC
  exact ⟨_, isPACLearnerFor_realizableDistributions_of_vcSampleSize_le_of_hasMeasurableDoubleSample
    hCmeas hd (Nat.le_ceil _)⟩

end MeasurableRealizable

/-! ### Measurable VC uniform convergence (SSBD Theorem 6.11) -/

section MeasurableUniformConvergence

variable {Z : Type*} [MeasurableSpace Z]

open Classical in
/-- **Measurable ghost-sample step**: on an arbitrary measurable space, if `G` has measurable
double-sample events, `4 exp (-m ε² / 2) ≤ 1`, and for every double sample `z` at most a `β`
fraction of swaps land in `gapEvent G m ε`, then the uniform deviation probability exceeds `ε`
with probability at most `2 β`. -/
theorem measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap_of_hasMeasurableDoubleSample
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
    (hG : HasMeasurableDoubleSample G) (m : ℕ) {ε : ℝ}
    (hexp : 4 * Real.exp (-(m * ε ^ 2 / 2)) ≤ 1) {β : ℝ}
    (hβ : ∀ z : (Fin m → Z) × (Fin m → Z),
      ((Finset.univ.filter fun σ : Fin m → Bool =>
          swapSamples σ z ∈ gapEvent G m ε).card : ℝ) ≤ 2 ^ m * β) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} ≤
      ENNReal.ofReal (2 * β) := by
  set ν := Measure.pi (fun _ : Fin m => μ)
  rcases lt_or_ge ε 0 with hε | hε
  · rcases isEmpty_or_nonempty (Fin m → Z) with _ | ⟨⟨S₀⟩⟩
    · simp [Set.eq_empty_of_isEmpty]
    rcases G.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · simp
    have h1β := hβ (S₀, S₀)
    rw [Finset.filter_eq_self.2 fun _ _ => mem_gapEvent_iff.2 ⟨g₀, hg₀,
      le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (abs_nonneg _)⟩] at h1β
    have hβ1 : 1 ≤ β := le_of_mul_le_mul_left (a := (2 : ℝ) ^ m)
      (by simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1β) (by positivity)
    exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith))
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 <| Nat.pos_of_ne_zero fun h => by
    subst h
    norm_num at hexp
  have hprod : ν.prod ν (gapEvent G m ε) ≤ ENNReal.ofReal β :=
    measure_prod_le_of_card_filter_swapSamples_mem_le μ (hG.measurableSet_gapEvent m ε) _
      fun z => by
        rw [show (2 : ℝ≥0∞) ^ m * ENNReal.ofReal β = ENNReal.ofReal ((2 : ℝ) ^ m * β) by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat], ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hβ z)
  refine (measure_le_two_mul_measure_prod ν ν _ (hG.measurableSet_gapEvent m ε) ?_).trans
      ((mul_le_mul_right hprod 2).trans_eq
        (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]))
  rintro S ⟨g, hg, hgS⟩
  let BadT : Set (Fin m → Z) :=
    {T | ε / 2 ≤ |((Finset.univ.filter fun i => g (T i) = true).card : ℝ) / m -
      (μ {z | g z = true}).toReal|}
  have hBadT_meas : MeasurableSet BadT :=
    measurableSet_eval_pi_bool (hG.measurable g hg)
      {b | ε / 2 ≤ |((Finset.univ.filter fun i => b i = true).card : ℝ) / m -
        (μ {z | g z = true}).toReal|}
  have hBadT : ν BadT ≤ 1 / 2 :=
    (measure_pi_le_abs_card_filter_div_sub_measure μ (hG.measurable g hg) m (by positivity)).trans
      ((ENNReal.ofReal_le_ofReal (q := 1 / 2) <| by
        rw [show -2 * (m : ℝ) * (ε / 2) ^ 2 = -(m * ε ^ 2 / 2) by ring]
        linarith).trans_eq (by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]))
  have hcompl_sub : BadTᶜ ⊆ Prod.mk S ⁻¹' gapEvent G m ε := fun T hT => by
    refine mem_gapEvent_iff.2 ⟨g, hg, ?_⟩
    set a := ((Finset.univ.filter fun i => g (S i) = true).card : ℝ)
    set b := ((Finset.univ.filter fun i => g (T i) = true).card : ℝ)
    have htri : ε / 2 ≤ |a - b| / m := by
      rw [← abs_of_pos hmR, ← abs_div, sub_div]
      linarith [abs_sub_le (a / m) (b / m) (μ {z | g z = true}).toReal,
        show |b / m - (μ {z | g z = true}).toReal| < ε / 2 from not_le.1 hT]
    linarith [(le_div_iff₀ hmR).1 htri]
  exact ((by simpa only [one_div, ENNReal.one_sub_inv_two] using tsub_le_tsub_left hBadT 1 :
    (1 / 2 : ℝ≥0∞) ≤ 1 - ν BadT).trans_eq (prob_compl_eq_one_sub hBadT_meas).symm).trans
    (measure_mono hcompl_sub)

/-- For fixed Boolean vectors `a, b : Fin m → Bool`, at most `2 · 2^m exp (-m ε² / 8)` swaps make
their swapped true-counts differ by at least `m ε / 2`. -/
private theorem card_filter_swap_gap_le {m : ℕ} (a b : Fin m → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Finset.univ.filter fun σ : Fin m → Bool =>
        m * ε / 2 ≤
          |((Finset.univ.filter fun i => (if σ i then b i else a i) = true).card : ℝ) -
            (Finset.univ.filter fun i => (if σ i then a i else b i) = true).card|).card : ℝ) ≤
      2 * 2 ^ m * Real.exp (-(m * ε ^ 2 / 8)) := by
  let w : Fin m → ℝ := fun i => 2 * (((b i).toNat : ℝ) - (a i).toNat)
  have hdiff (σ : Fin m → Bool) :
      ((Finset.univ.filter fun i => (if σ i then b i else a i) = true).card : ℝ) -
          (Finset.univ.filter fun i => (if σ i then a i else b i) = true).card =
        ∑ i, w i * (((σ i).toNat : ℝ) - 1 / 2) := by
    simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    cases σ i <;> cases a i <;> cases b i <;> norm_num
  simp_rw [hdiff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul, pow_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    exact_mod_cast ((Finset.card_le_univ _).trans_eq (by simp)).trans (by norm_num : 1 ≤ 2)
  have hbound := Cslib.BitString.card_filter_le_abs_sum_mul_sub_half_le_of_abs_le w (fun _ => 2)
    (fun i => by
      dsimp only [w]
      cases a i <;> cases b i <;> norm_num)
    (by simp [hm]) (t := m * ε / 2) (by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  refine hbound.trans_eq ?_
  congr 2
  field_simp [Nat.cast_ne_zero.mpr hm.ne']
  ring

/-- **Measurable uniform convergence of relative frequencies** [VapnikChervonenkis1971;
ShalevShwartzBenDavid2014, Theorem 6.11, p. 75]: on an arbitrary measurable space, under
`HasMeasurableDoubleSample G`, the probability that some `g ∈ G` deviates by at least `ε` is at
most `4 Π_G(2m) exp (-m ε² / 8)`. -/
theorem measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_hasMeasurableDoubleSample
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool}
    (hG : HasMeasurableDoubleSample G) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} ≤
      ENNReal.ofReal (4 * growthFunction G (m + m) * Real.exp (-(m * ε ^ 2 / 8))) := by
  classical
  rcases isEmpty_or_nonempty (Fin m → Z) with hZ | ⟨⟨S₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty]
  rcases G.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · simp
  have h1 : (1 : ℝ) ≤ growthFunction G (m + m) := by
    let x : Fin (m + m) → Z := Fin.append S₀ S₀
    have hne : (restriction G x).Nonempty :=
      ⟨fun i => g₀ (x i), mem_restriction.2 ⟨g₀, hg₀, fun _ => rfl⟩⟩
    exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).2 hne).trans_le
      (ncard_restriction_le_growthFunction G x)
  by_cases hsmall : 4 * (growthFunction G (m + m) : ℝ) * Real.exp (-(m * ε ^ 2 / 8)) < 1
  · have hexp : 4 * Real.exp (-(m * ε ^ 2 / 2)) ≤ 1 := by
      have hmono : Real.exp (-(m * ε ^ 2 / 2)) ≤ Real.exp (-(m * ε ^ 2 / 8)) :=
        Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg ε])
      nlinarith [Real.exp_pos (-(m * ε ^ 2 / 8))]
    have hswap (z : (Fin m → Z) × (Fin m → Z)) :
        ((Finset.univ.filter fun σ : Fin m → Bool =>
            swapSamples σ z ∈ gapEvent G m ε).card : ℝ) ≤
          2 ^ m * (2 * growthFunction G (m + m) * Real.exp (-(m * ε ^ 2 / 8))) := by
      simp_rw [mem_gapEvent_iff]
      have hraw := card_filter_swapSamples_le_growthFunction_mul G
        (fun w₁ w₂ => m * ε / 2 ≤
          |((Finset.univ.filter fun i => w₁ i = true).card : ℝ) -
            (Finset.univ.filter fun i => w₂ i = true).card|)
        (B := 2 * 2 ^ m * Real.exp (-(m * ε ^ 2 / 8))) (by positivity)
        (fun a b => card_filter_swap_gap_le a b hε) z
      exact hraw.trans_eq (by ring)
    simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
      measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap_of_hasMeasurableDoubleSample
        μ hG m hexp hswap
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (not_lt.1 hsmall))

end MeasurableUniformConvergence

section MeasurableVCUniformConvergence

variable {α : Type*} [MeasurableSpace α]

/-- **Measurable VC uniform convergence from the growth function**
[ShalevShwartzBenDavid2014, Theorem 6.11, p. 75]: for `0 < m` and
`HasMeasurableDoubleSample (lossClass C)` on an arbitrary measurable domain, `m` i.i.d. examples
fail to be `ε`-representative for `C` with probability at most `4 Π_C(2m) exp (-m ε² / 8)`. -/
theorem measure_pi_not_isRepresentative_le_growthFunction_of_hasMeasurableDoubleSample
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) (m : ℕ) (hm : 0 < m) {ε : ℝ}
    (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤
      ENNReal.ofReal (4 * growthFunction C (m + m) * Real.exp (-(m * ε ^ 2 / 8))) := by
  have hsub : {S : LabeledSample α Bool m | ¬ IsRepresentative D C ε S} ⊆
      {S | ∃ g ∈ lossClass C, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
        (D {z | g z = true}).toReal|} := by
    intro S hS
    simp only [IsRepresentative, hm, ‹IsProbabilityMeasure D›, true_and, not_forall, not_le,
      Set.mem_ofPred_eq] at hS
    obtain ⟨h, hh, hlt⟩ := hS
    refine ⟨fun p => decide (h p.1 ≠ p.2), mem_lossClass.2 ⟨h, hh, rfl⟩, ?_⟩
    simpa only [empiricalMiscount, error, decide_eq_true_eq] using hlt.le
  refine (measure_mono hsub).trans <|
    (measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_hasMeasurableDoubleSample
      D hCmeas m hε).trans <| ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact_mod_cast growthFunction_lossClass_le C _

/-- **Measurable VC uniform convergence with explicit sample size** on an arbitrary measurable
domain: if `lossClass C` has measurable double-sample events, every finite set shattered by `C` has
at most `d` points, and `m ≥ uniformConvergenceSampleSize d ε δ`, then `m` i.i.d. examples fail to
be `ε`-representative with probability at most `δ`. -/
theorem measure_pi_not_isRepresentative_le_of_uniformConvergence_of_measurable
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hε10 : ε ≤ 10) (hδ : 0 < δ) (hm : uniformConvergenceSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)
  have hm_pos : 0 < m :=
    Nat.cast_pos.1 ((uniformConvergenceSampleSize_pos d hε hε10 hδ hδ1).trans_le hm)
  exact (measure_pi_not_isRepresentative_le_growthFunction_of_hasMeasurableDoubleSample
      D hCmeas m hm_pos hε.le).trans
    (ENNReal.ofReal_le_ofReal
      (four_mul_growthFunction_mul_exp_le_of_uniformConvergenceSampleSize_le hC hε hε10 hδ hm))

end MeasurableVCUniformConvergence

/-! ### Measurable sharp chaining agnostic VC bounds (SSBD Theorem 6.8) -/

section MeasurableChaining

/-- **Measurable uniform convergence without a growth-function factor**
[Vershynin2018, Section 8.3]: on an arbitrary measurable space, if `G` has measurable double-sample
events, shatters no finite set of more than `d` points, and `16384 d ≤ m ε²`, then the uniform
deviation exceeds `ε` with probability at most `4 exp (-m ε² / 32)`. -/
theorem measure_pi_exists_le_abs_card_filter_div_sub_measure_le_exp_of_hasMeasurableDoubleSample
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {G : ConceptClass Z Bool} (hGmeas : HasMeasurableDoubleSample G) {d : ℕ}
    (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ d) {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hm : 16384 * d ≤ m * ε ^ 2) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ g ∈ G, ε ≤ |((Finset.univ.filter fun i => g (S i) = true).card : ℝ) / m -
          (μ {z | g z = true}).toReal|} ≤
      ENNReal.ofReal (4 * Real.exp (-(m * ε ^ 2 / 32))) := by
  by_cases hbig : 1 ≤ 4 * Real.exp (-(m * ε ^ 2 / 32))
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hbig)
  have hexp : 4 * Real.exp (-(m * ε ^ 2 / 2)) ≤ 1 := by
    have hle : Real.exp (-(m * ε ^ 2 / 2)) ≤ Real.exp (-(m * ε ^ 2 / 32)) :=
      Real.exp_le_exp.2 (by cast_nlinarith [sq_nonneg ε])
    linarith
  simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
    measure_pi_exists_le_abs_card_filter_div_sub_measure_le_of_swap_of_hasMeasurableDoubleSample
      μ hGmeas m hexp (β := 2 * Real.exp (-(m * ε ^ 2 / 32)))
      fun z => by
        classical
        have hfilt : (Finset.univ.filter fun σ : Fin m → Bool =>
            swapSamples σ z ∈ gapEvent G m ε) =
          Finset.univ.filter fun σ : Fin m → Bool => ∃ g ∈ G, m * ε / 2 ≤
            |((Finset.univ.filter fun i => g ((swapSamples σ z).1 i) = true).card : ℝ) -
              (Finset.univ.filter fun i => g ((swapSamples σ z).2 i) = true).card| := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_gapEvent_iff]
        rw [hfilt]
        exact card_filter_swapSamples_exists_le_abs_le hG hε hm z

/-- **Measurable sharp chaining uniform convergence for any loss class** on arbitrary measurable
domain `α` and label space `β`: if `lossClass C` has measurable double-sample events and shatters
no finite set of more than `d` labeled points, then once `16384 d ≤ m ε²`, `m` i.i.d. examples fail
to be `ε`-representative for `C` with probability at most `4 exp (-m ε² / 32)`. -/
theorem measure_pi_not_isRepresentative_le_exp_of_lossClass_of_hasMeasurableDoubleSample
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D] {C : ConceptClass α β}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hloss : ∀ W : Finset (α × β), SetShatters (lossClass C) ↑W → W.card ≤ d)
    {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hm : 16384 * d ≤ m * ε ^ 2) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤
      ENNReal.ofReal (4 * Real.exp (-(m * ε ^ 2 / 32))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact prob_le_one.trans (by norm_num)
  refine (measure_mono fun S hS => ?_).trans
    (measure_pi_exists_le_abs_card_filter_div_sub_measure_le_exp_of_hasMeasurableDoubleSample
      D hCmeas hloss hε hm)
  simp only [IsRepresentative, hm0, ‹IsProbabilityMeasure D›, true_and, not_forall, not_le,
    Set.mem_ofPred_eq] at hS
  obtain ⟨h, hh, hlt⟩ := hS
  refine ⟨fun p => decide (h p.1 ≠ p.2), mem_lossClass.2 ⟨h, hh, rfl⟩, ?_⟩
  simpa only [empiricalMiscount, error, decide_eq_true_eq] using hlt.le

/-- **Measurable sharp chaining uniform convergence at `chainingSampleSize`** for any loss class
on arbitrary measurable domain `α` and label space `β`. -/
theorem measure_pi_not_isRepresentative_le_of_chaining_lossClass
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D] {C : ConceptClass α β}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hloss : ∀ W : Finset (α × β), SetShatters (lossClass C) ↑W → W.card ≤ d)
    {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : chainingSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤ ENNReal.ofReal δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hδ1)
  have hlog : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
  rw [chainingSampleSize, div_le_iff₀ (by positivity)] at hm
  refine (measure_pi_not_isRepresentative_le_exp_of_lossClass_of_hasMeasurableDoubleSample
      D hCmeas hloss hε.le (by cast_linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show -(m * ε ^ 2 / 32) = -(1 * (m * ε ^ 2 / 32)) by ring]
  exact Real.mul_exp_neg_le_of_log le_rfl four_pos one_pos hδ (by
    rw [div_one]
    cast_linarith)

variable {α : Type*} [MeasurableSpace α]

/-- Binary specialization of sharp chaining uniform convergence on arbitrary measurable domains. -/
theorem measure_pi_not_isRepresentative_le_exp_of_hasMeasurableDoubleSample
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hm : 16384 * d ≤ m * ε ^ 2) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤
      ENNReal.ofReal (4 * Real.exp (-(m * ε ^ 2 / 32))) :=
  measure_pi_not_isRepresentative_le_exp_of_lossClass_of_hasMeasurableDoubleSample D hCmeas
    (card_le_of_setShatters_lossClass hC) hε hm

/-- Binary specialization of sharp chaining uniform convergence at `chainingSampleSize` on
arbitrary measurable domains. -/
theorem measure_pi_not_isRepresentative_le_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hm : chainingSampleSize d ε δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D C ε S} ≤ ENNReal.ofReal δ :=
  measure_pi_not_isRepresentative_le_of_chaining_lossClass
    D hCmeas (card_le_of_setShatters_lossClass hC) hε hδ hm

/-- **Measurable agnostic ERM tail bound without a growth-function factor**: if `lossClass C` has
measurable double-sample events, every shattered set has at most `d` points, and
`65536 d ≤ m ε²`, then ERM misses `optimalError D C + ε` with probability at most
`4 exp (-m ε² / 128)`. -/
theorem IsERM.measure_pi_lt_error_le_exp_of_hasMeasurableDoubleSample
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {A : Learner α Bool m}
    (hA : IsERM A C) {ε : ℝ} (hε : 0 ≤ ε) (hm : 65536 * d ≤ m * ε ^ 2) :
    Measure.pi (fun _ : Fin m => D) {S | optimalError D C + ENNReal.ofReal ε < error D (A S)} ≤
      ENNReal.ofReal (4 * Real.exp (-(m * ε ^ 2 / 128))) := by
  have h1 := measure_pi_not_isRepresentative_le_exp_of_hasMeasurableDoubleSample D hCmeas hC
    (m := m) (ε := ε / 2) (by positivity)
    (by linarith [show (m : ℝ) * (ε / 2) ^ 2 = m * ε ^ 2 / 4 by ring])
  rw [show (m : ℝ) * (ε / 2) ^ 2 / 32 = m * ε ^ 2 / 128 by ring] at h1
  refine (measure_mono fun S hS => ?_).trans h1
  exact fun hrep => (not_le.2 hS) (hrep.error_le_optimalError_add hA)

/-- **Measurable sharp agnostic ERM bound** [ShalevShwartzBenDavid2014, Theorem 6.8, p. 72]: if
`lossClass C` has measurable double-sample events, every shattered set has at most `d` points, and
`m ≥ chainingSampleSize d (ε / 2) δ = (65536 d + 128 log (4 / δ)) / ε²`, then every ERM misses
`optimalError D C + ε` with probability at most `δ`. -/
theorem IsERM.measure_pi_lt_error_le_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {A : Learner α Bool m}
    (hA : IsERM A C) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : chainingSampleSize d (ε / 2) δ ≤ m) :
    Measure.pi (fun _ : Fin m => D) {S | optimalError D C + ENNReal.ofReal ε < error D (A S)} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono fun S hS => ?_).trans
    (measure_pi_not_isRepresentative_le_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
      D hCmeas hC (by positivity) hδ hm)
  exact fun hrep => (not_le.2 hS) (hrep.error_le_optimalError_add hA)

/-- **Measurable sharp agnostic PAC learner** [ShalevShwartzBenDavid2014, Theorem 6.8, p. 72] on
an arbitrary measurable domain: `m ≥ chainingSampleSize d (ε / 2) δ = O((d + log (1 / δ)) / ε²)`
examples suffice for agnostic `(ε, δ)`-PAC learning. -/
theorem isPACLearnerFor_univ_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : chainingSampleSize d ((ε.val : ℝ) / 2) δ.val ≤ m) :
    IsPACLearnerFor m ε δ C Set.univ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ _ => false, fun D _ _ => by simp [optimalError]⟩
  obtain ⟨A, hA⟩ := exists_isERM (m := m) hne
  refine ⟨A, fun D _ _ => ?_⟩
  have h := hA.measure_pi_lt_error_le_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
    D hCmeas hC (by exact_mod_cast ε.property.1) (by exact_mod_cast δ.property.1) hm
  rwa [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h

/-- **Sharp agnostic sample complexity upper bound** on an arbitrary measurable domain
[ShalevShwartzBenDavid2014, Theorem 6.8, p. 72]. -/
theorem sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor C ε δ Set.univ ≤
      ⌈chainingSampleSize (vcDim C) ((ε.val : ℝ) / 2) δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_univ_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
    hCmeas (fun _ hW => hW.card_le_vcDim hC) (Nat.le_ceil _))

/-- **Finite VC dimension implies the uniform convergence property** on an arbitrary measurable
domain under `HasMeasurableDoubleSample (lossClass C)` [ShalevShwartzBenDavid2014, Theorem 6.7,
6 ⇒ 1, p. 72]. -/
theorem hasUniformConvergence_univ_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) : HasUniformConvergence C Set.univ :=
  fun ε δ hε _ hδ _ => ⟨⌈chainingSampleSize (vcDim C) ε δ⌉₊, fun _ hm D _ _ =>
    measure_pi_not_isRepresentative_le_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
      D hCmeas (fun _ hW => hW.card_le_vcDim hC) hε hδ
      ((Nat.le_ceil _).trans (by exact_mod_cast hm))⟩

/-- **Finite VC dimension implies agnostic PAC learnability** on an arbitrary measurable domain
under `HasMeasurableDoubleSample (lossClass C)`. -/
theorem isPACLearnable_univ_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) : IsPACLearnable C Set.univ :=
  (hasUniformConvergence_univ_of_hasMeasurableDoubleSample hCmeas hC).isERMLearnable.isPACLearnable

end MeasurableChaining

/-! ### The Fundamental Theorem of Statistical Learning on arbitrary measurable domains -/

section MeasurableFundamentalTheorem

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **The 6-way Binary Fundamental Theorem of Statistical Learning on arbitrary measurable domains**
[ShalevShwartzBenDavid2014, Theorem 6.7, p. 72]: on any measurable space with measurable singletons
and `HasMeasurableDoubleSample (lossClass C)`, the following six statements are equivalent:
1. `C` has the uniform convergence property over all distributions;
2. every ERM learns `C` agnostically;
3. `C` is agnostically PAC learnable;
4. `C` is PAC learnable in the realizable setting;
5. every ERM learns `C` in the realizable setting;
6. `C` has finite VC dimension. -/
theorem tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    List.TFAE
      [HasUniformConvergence C Set.univ,
       IsERMLearnable C Set.univ,
       IsPACLearnable C Set.univ,
       IsPACLearnable C (realizableDistributions C),
       IsERMLearnable C (realizableDistributions C),
       HasFiniteVCDim C] := by
  have h61 : HasFiniteVCDim C → HasUniformConvergence C Set.univ :=
    hasUniformConvergence_univ_of_hasMeasurableDoubleSample hCmeas
  have h12 : HasUniformConvergence C Set.univ → IsERMLearnable C Set.univ :=
    HasUniformConvergence.isERMLearnable
  have h23 : IsERMLearnable C Set.univ → IsPACLearnable C Set.univ :=
    IsERMLearnable.isPACLearnable
  have h34 : IsPACLearnable C Set.univ → IsPACLearnable C (realizableDistributions C) :=
    IsPACLearnable.antitone_family (Set.subset_univ _)
  have h25 : IsERMLearnable C Set.univ → IsERMLearnable C (realizableDistributions C) :=
    IsERMLearnable.antitone_family (Set.subset_univ _)
  have h54 : IsERMLearnable C (realizableDistributions C) →
      IsPACLearnable C (realizableDistributions C) := IsERMLearnable.isPACLearnable
  have h46 : IsPACLearnable C (realizableDistributions C) → HasFiniteVCDim C :=
    fun h => h.hasFiniteVCDim subset_rfl
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_true]
  tauto

/-- Agnostic PAC learnability equivalence on arbitrary measurable domains with measurable
singletons under `HasMeasurableDoubleSample (lossClass C)`. -/
theorem isPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsPACLearnable C Set.univ ↔ HasFiniteVCDim C :=
  (tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample hCmeas).out 3 6

/-- Agnostic randomized PAC learnability equivalence on arbitrary measurable domains with measurable
singletons under `HasMeasurableDoubleSample (lossClass C)`. -/
theorem isRPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsRPACLearnable C Set.univ ↔ HasFiniteVCDim C :=
  ⟨fun h => h.hasFiniteVCDim (Set.subset_univ _),
    fun h => (isPACLearnable_univ_of_hasMeasurableDoubleSample hCmeas h).toIsRPACLearnable⟩

/-- Realizable PAC learnability equivalence on arbitrary measurable domains with measurable
singletons under `HasMeasurableDoubleSample (lossClass C)`. -/
theorem isPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsPACLearnable C (realizableDistributions C) ↔ HasFiniteVCDim C :=
  (tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample hCmeas).out 4 6

/-- Realizable randomized PAC learnability equivalence on arbitrary measurable domains with
measurable singletons under `HasMeasurableDoubleSample (lossClass C)`. -/
theorem isRPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsRPACLearnable C (realizableDistributions C) ↔ HasFiniteVCDim C :=
  ⟨fun h => h.hasFiniteVCDim subset_rfl,
    fun h => (isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample
      hCmeas h).toIsRPACLearnable⟩

/-- **Two-sided quantitative realizable sample complexity**
[ShalevShwartzBenDavid2014, Theorem 6.8, p. 72] on an arbitrary measurable domain with measurable
singletons: under `HasMeasurableDoubleSample (lossClass C)` and `2 ≤ vcDim C`, the realizable
sample complexity is sandwiched between `Ω((vcDim C + log (1 / δ)) / ε)` and
`⌈vcSampleSize (vcDim C) ε δ⌉ = O((vcDim C log (1 / ε) + log (1 / δ)) / ε)`. -/
theorem sampleComplexity_realizableDistributions_bounds_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14) :
    (((vcDim C : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
        sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ∧
      sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
        ⌈vcSampleSize (vcDim C) ε.val δ.val⌉₊ := by
  have hlearn := isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample hCmeas hC ε δ
  exact ⟨sampleComplexity_realizable_ge_of_vcDim hC hvc hε hδ subset_rfl hlearn,
    sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample hCmeas hC ε δ⟩

/-- **Two-sided quantitative agnostic sample complexity**
[ShalevShwartzBenDavid2014, Theorem 6.8, p. 72] on an arbitrary measurable domain with measurable
singletons: under `HasMeasurableDoubleSample (lossClass C)` and `1 ≤ vcDim C`, the agnostic
sample complexity is sandwiched between `Ω((vcDim C + log (1 / δ)) / ε²)` and
`⌈chainingSampleSize (vcDim C) (ε / 2) δ⌉ = O((vcDim C + log (1 / δ)) / ε²)`. -/
theorem sampleComplexity_univ_bounds_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8) :
    ((vcDim C : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
        sampleComplexity IsPACLearnerFor C ε δ Set.univ ∧
      sampleComplexity IsPACLearnerFor C ε δ Set.univ ≤
        ⌈chainingSampleSize (vcDim C) ((ε.val : ℝ) / 2) δ.val⌉₊ := by
  have hlearn := isPACLearnable_univ_of_hasMeasurableDoubleSample hCmeas hC ε δ
  exact ⟨sampleComplexity_univ_ge_of_vcDim hC hvc hε hδ hlearn,
    sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample hCmeas hC ε δ⟩

end MeasurableFundamentalTheorem

/-! ### Uncountable `ℝ^d` halfspaces and finite-dimensional linear families -/

section HalfspaceApplications

/-- Every finite-dimensional linear positivity class with measurable functionals is agnostically
PAC learnable on an arbitrary measurable domain. -/
theorem isPACLearnable_univ_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    IsPACLearnable (positivityClass Φ) Set.univ :=
  isPACLearnable_univ_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_positivityClass Φ hΦ)
    (hasFiniteVCDim_positivityClass Φ)

/-- Sharp agnostic sample complexity upper bound `⌈chainingSampleSize (finrank ℝ V) (ε / 2) δ⌉`
for a finite-dimensional measurable linear positivity class on any measurable domain. -/
theorem sampleComplexity_univ_positivityClass_le {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (positivityClass Φ) ε δ Set.univ ≤
      ⌈chainingSampleSize (Module.finrank ℝ V) ((ε.val : ℝ) / 2) δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_univ_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_positivityClass Φ hΦ)
    (fun _ hW => card_le_finrank_of_setShatters_positivityClass Φ hW) (Nat.le_ceil _))

/-- Homogeneous halfspaces on `Fin d → ℝ` have the uniform convergence property over all Borel
probability distributions. -/
theorem hasUniformConvergence_univ_homogeneousHalfspaces (d : ℕ) :
    HasUniformConvergence (homogeneousHalfspaces d) Set.univ :=
  hasUniformConvergence_univ_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces d)
    (homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm d))

/-- Homogeneous halfspaces on `Fin d → ℝ` are agnostically PAC learnable over all Borel
probability distributions. -/
theorem isPACLearnable_univ_homogeneousHalfspaces (d : ℕ) :
    IsPACLearnable (homogeneousHalfspaces d) Set.univ :=
  (hasUniformConvergence_univ_homogeneousHalfspaces d).isERMLearnable.isPACLearnable

/-- Realizable sample complexity of `homogeneousHalfspaces d` on `Fin d → ℝ` (`vcDim = d`,
[ShalevShwartzBenDavid2014, Theorems 9.2 and 28.4]). -/
theorem sampleComplexity_realizableDistributions_homogeneousHalfspaces_le (d : ℕ)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (homogeneousHalfspaces d) ε δ
        (realizableDistributions (homogeneousHalfspaces d)) ≤
      ⌈vcSampleSize d ε.val δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (homogeneousHalfspaces d) :=
    homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm d)
  simpa only [vcDim_homogeneousHalfspaces] using
    sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces d) hfin ε δ

/-- Sharp agnostic sample complexity `O((d + log (1 / δ)) / ε²)` of `homogeneousHalfspaces d` on
`Fin d → ℝ` (`vcDim = d`, [ShalevShwartzBenDavid2014, Theorems 6.8 and 9.2]). -/
theorem sampleComplexity_univ_homogeneousHalfspaces_le (d : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (homogeneousHalfspaces d) ε δ Set.univ ≤
      ⌈chainingSampleSize d ((ε.val : ℝ) / 2) δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (homogeneousHalfspaces d) :=
    homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm d)
  simpa only [vcDim_homogeneousHalfspaces] using
    sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces d) hfin ε δ

/-- Affine halfspaces on `Fin d → ℝ` have the uniform convergence property over all Borel
probability distributions. -/
theorem hasUniformConvergence_univ_affineHalfspaces (d : ℕ) :
    HasUniformConvergence (affineHalfspaces d) Set.univ :=
  hasUniformConvergence_univ_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_affineHalfspaces d)
    (affineHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (affineForm d))

/-- Affine halfspaces on `Fin d → ℝ` are agnostically PAC learnable over all Borel probability
distributions. -/
theorem isPACLearnable_univ_affineHalfspaces (d : ℕ) :
    IsPACLearnable (affineHalfspaces d) Set.univ :=
  (hasUniformConvergence_univ_affineHalfspaces d).isERMLearnable.isPACLearnable

/-- Realizable sample complexity of `affineHalfspaces d` on `Fin d → ℝ` (`vcDim = d + 1`,
[ShalevShwartzBenDavid2014, Theorems 9.3 and 28.4]). -/
theorem sampleComplexity_realizableDistributions_affineHalfspaces_le (d : ℕ)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (affineHalfspaces d) ε δ
        (realizableDistributions (affineHalfspaces d)) ≤
      ⌈vcSampleSize (d + 1) ε.val δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (affineHalfspaces d) :=
    affineHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (affineForm d)
  simpa only [vcDim_affineHalfspaces] using
    sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_affineHalfspaces d) hfin ε δ

/-- Sharp agnostic sample complexity `O((d + 1 + log (1 / δ)) / ε²)` of `affineHalfspaces d` on
`Fin d → ℝ` (`vcDim = d + 1`, [ShalevShwartzBenDavid2014, Theorems 6.8 and 9.3]). -/
theorem sampleComplexity_univ_affineHalfspaces_le (d : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (affineHalfspaces d) ε δ Set.univ ≤
      ⌈chainingSampleSize (d + 1) ((ε.val : ℝ) / 2) δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (affineHalfspaces d) :=
    affineHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (affineForm d)
  simpa only [vcDim_affineHalfspaces] using
    sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_affineHalfspaces d) hfin ε δ

/-! ### Inline non-vacuity witnesses on uncountable `ℝ²` -/

/-- Non-vacuity witness on uncountable `ℝ²`: `Fin 2 → ℝ` is uncountable, and
`homogeneousHalfspaces 2` satisfies the two-sided quantitative realizable and agnostic bounds at
concrete parameters `ε = 1 / 8`, `δ = 1 / 16`. -/
private example :
    ¬ Countable (Fin 2 → ℝ) ∧
    (let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
     let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
     ((((2 : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
          sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ
            (realizableDistributions (homogeneousHalfspaces 2)) ∧
        sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ
            (realizableDistributions (homogeneousHalfspaces 2)) ≤
          ⌈vcSampleSize 2 ε.val δ.val⌉₊) ∧
      (((2 : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
          sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ Set.univ ∧
        sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ Set.univ ≤
          ⌈chainingSampleSize 2 ((ε.val : ℝ) / 2) δ.val⌉₊)) := by
  refine ⟨fun hc => not_countable (Function.Injective.countable
    (f := fun r : ℝ => (![r, 0] : Fin 2 → ℝ))
    fun r₁ r₂ h => by simpa using congrFun h 0), ?_⟩
  let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
  let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
  have hfin : HasFiniteVCDim (homogeneousHalfspaces 2) :=
    homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm 2)
  have hreal := sampleComplexity_realizableDistributions_bounds_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces 2) hfin
    (by simp [vcDim_homogeneousHalfspaces]) (ε := ε) (δ := δ)
    (by norm_num [ε]) (by norm_num [δ])
  have hagn := sampleComplexity_univ_bounds_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces 2) hfin
    (by simp [vcDim_homogeneousHalfspaces]) (ε := ε) (δ := δ)
    (by norm_num [ε]) (by norm_num [δ])
  refine ⟨?_, ?_⟩
  · simpa only [vcDim_homogeneousHalfspaces, Nat.cast_ofNat] using hreal
  · simpa only [vcDim_homogeneousHalfspaces, Nat.cast_ofNat] using hagn

end HalfspaceApplications

end Cslib.MachineLearning.PACLearning
