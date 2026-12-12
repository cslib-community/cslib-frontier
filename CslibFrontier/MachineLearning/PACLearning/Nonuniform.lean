/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Nonuniform.Learnability
public import CslibFrontier.MachineLearning.PACLearning.SRM
import CslibFrontier.MachineLearning.PACLearning.AgnosticVC
import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-! # Nonuniform learnability

A class `C` is *nonuniformly learnable* if the sample size needed to compete with a hypothesis
`h ∈ C` may depend on `h` [ShalevShwartzBenDavid2014, Definition 7.1]: for every accuracy `ε` and
confidence `δ` there is a learner, one for each sample size, such that for every `h ∈ C` and every
distribution `D` of the family, from some sample size `m₀(ε, δ, h)` on the learner's error exceeds
`L_D(h) + ε` with probability at most `δ`. PAC learnability asks for one sample size that works for
every `h` simultaneously, measured against `optimalError D C`.

A countable union `⋃ i, H i` of classes with uniform convergence rates `ε i m δ → 0` is
nonuniformly learnable by structural risk minimization [ShalevShwartzBenDavid2014, Theorems 7.3
and 7.5]. In particular every countable class whose hypotheses have measurable misclassification
sets is nonuniformly learnable, as the union of its singletons with Hoeffding rates
[ShalevShwartzBenDavid2014, Section 7.3], even when it has infinite VC dimension and is not PAC
learnable. Conversely, on any domain with measurable singletons, nonuniform learnability over a
family containing the realizable distributions forces the class to be a countable union of
finite-VC classes (`IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion`), yielding the full
characterization [ShalevShwartzBenDavid2014, Theorem 7.2] on countable domains
(`isNonuniformLearnable_univ_iff`, `isNonuniformLearnable_univ_iff_iUnion_isPACLearnable`).
Any class shattering an infinite set fails to be a countable union of finite-VC classes and is
therefore not nonuniformly learnable [ShalevShwartzBenDavid2014, Exercise 7.5.3]
(`not_isNonuniformLearnable_of_setShatters_infinite`, `not_isNonuniformLearnable_univ`).

Section 7.4 of [ShalevShwartzBenDavid2014] further relaxes nonuniform learnability to *consistency*
of a learning rule `A : (m : ℕ) → Learner α β m` (`IsConsistentRule`, Definition 7.8), where the
sample threshold `m₀` may also depend on the distribution `D`. Every rule-level nonuniform learner
(`IsNonuniformLearnerFor`) is consistent (`IsNonuniformLearnerFor.isConsistentRule`), and on
countable domains with finite labels the `memorize` rule is universally consistent over all
functions and all distributions [ShalevShwartzBenDavid2014, Example 7.4, Exercise 7.6]
(`isConsistentRule_memorize`).

The core definitions (`IsNonuniformLearnable`, `IsNonuniformLearnerFor`, `IsConsistentRule`,
`memorize`) and supporting lemmas live in
`CslibFrontier/MachineLearning/PACLearning/Nonuniform/Learnability.lean` and are re-exported here.

## Main results

- `isNonuniformLearnable_iUnion`, `isNonuniformLearnable_iUnion_of_hasUniformConvergence`: a
  countable union of uniformly convergent classes is nonuniformly learnable by SRM.
- `isNonuniformLearnable_of_countable`: every countable class with measurable misclassification
  sets is nonuniformly learnable over all distributions.
- `IsPACLearnable.isNonuniformLearnable`: every PAC learnable class is nonuniformly learnable.
- `IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion`: nonuniform learnability over a family
  containing the realizable distributions forces a countable union of finite-VC classes.
- `isNonuniformLearnable_univ_iff`, `isNonuniformLearnable_univ_iff_iUnion_isPACLearnable`:
  **characterization of nonuniform learnability** on countable domains
  [ShalevShwartzBenDavid2014, Theorem 7.2].
- `not_isNonuniformLearnable_of_setShatters_infinite`, `not_isNonuniformLearnable_univ`:
  **nonuniform no-free-lunch** for classes shattering an infinite set
  [ShalevShwartzBenDavid2014, Exercise 7.5.3].
- `measure_pi_memorize_error_le`, `isConsistentRule_memorize`: finite-sample excess-risk bound and
  **universal consistency of Memorize** on countable domains with finite labels
  [ShalevShwartzBenDavid2014, Example 7.4, Exercise 7.6].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Countable unions of uniformly convergent classes are nonuniformly learnable**
[ShalevShwartzBenDavid2014, Theorems 7.3 and 7.5]: if each class `H i` of a countable family has
uniform convergence rate `ε i` over `𝒟` with `ε i m δ → 0` as `m → ∞` for every `δ > 0`, then
`⋃ i, H i` is nonuniformly learnable over `𝒟`, by structural risk minimization. The rate plays the
role of the source's `ε_n(m, δ)` (Equation (7.1)), defined there from the uniform convergence
sample complexity. The learner charges class `i` the penalty `max (ε i m (w i · δ)) 0 + e i / m`
for an injection `e : ι → ℕ`; the second term makes the penalties tend to infinity along the
indices, so that an SRM minimizer exists on every sample, and vanishes as `m → ∞`. The instance
`Nonempty (α → β)` supplies a learner when every class is empty. Theorem 7.5 fixes the weighting
`w(n) = 6 / (π n)²` and states the explicit sample complexity
`m^UC_{H n(h)}(ε / 2, 6 δ / (π n(h))²)` (more generally `m^UC_{H n(h)}(ε / 2, w(n(h)) δ)` for any
weighting `w`); that explicit sample complexity is not stated here: the proof only produces some
sample size, through the excess-risk guarantee `IsSRM.measure_pi_exists_lt_error_le`. -/
theorem isNonuniformLearnable_iUnion [DecidableEq β] [Nonempty (α → β)] {ι : Type*}
    [Countable ι] {H : ι → ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    {ε : ι → ℕ → ℝ → ℝ}
    (hH : ∀ i, HasUniformConvergenceRate (H i) 𝒟 (ε i))
    (hε : ∀ i, ∀ δ : ℝ, 0 < δ → Tendsto (fun m => ε i m δ) atTop (𝓝 0)) :
    IsNonuniformLearnable (⋃ i, H i) 𝒟 := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨w⟩ := Weighting.nonempty (ι := ι)
  intro ε₀ δ₀
  set δ : ℝ := (δ₀.val : ℝ)
  have hδ : 0 < δ := by exact_mod_cast δ₀.property.1
  -- The penalty of class `i` at sample size `m`.
  set pen : ℕ → ι → ℝ := fun m i => max (ε i m (w i * δ)) 0 + (e i : ℝ) / m
  have hpen_top : ∀ m, 0 < m → Tendsto (pen m) cofinite atTop := fun m hm => by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    refine Tendsto.nonneg_add_atTop (fun i => le_max_right _ _) (Tendsto.atTop_div_const hm' ?_)
    exact tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ he.tendsto_cofinite)
  have hSRM : ∀ m, 0 < m → (∃ i, (H i).Nonempty) → ∃ A : Learner α β m, IsSRM A H (pen m) :=
    fun m hm hne => exists_isSRM hne (hpen_top m hm)
  let A : (m : ℕ) → Learner α β m := fun m =>
    if h : 0 < m ∧ ∃ i, (H i).Nonempty then Classical.choose (hSRM m h.1 h.2)
    else fun _ => Classical.arbitrary _
  refine ⟨A, fun h hh => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hh
  have hne : ∃ i, (H i).Nonempty := ⟨i, h, hi⟩
  -- Eventually `2 · pen m i < ε₀`.
  have hlim : Tendsto (fun m => 2 * pen m i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => max (ε i m (w i * δ)) 0) atTop (𝓝 0) := by
      simpa using (hε i _ (mul_pos (w.pos i) hδ)).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using ((h1.add (tendsto_const_div_atTop_nhds_zero_nat (e i : ℝ))).const_mul 2)
  have hε₀ : (0 : ℝ) < ε₀.val := by exact_mod_cast ε₀.property.1
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε₀)
  refine ⟨max m₀ 1, fun m hmm D _ hD => ?_⟩
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_of_max_le_right hmm)
  have hAm : IsSRM (A m) H (pen m) := by
    simp only [A, dite_eq_left (And.intro hm hne)]
    exact Classical.choose_spec (hSRM m hm hne)
  have hbound := hAm.measure_pi_exists_lt_error_le hH w hm hδ (fun j => le_max_left _ _ |>.trans
    (le_add_of_nonneg_right (by positivity))) D hD
  refine (measure_mono fun S hS => ?_).trans (hbound.trans_eq ENNReal.ofReal_coe_nnreal)
  replace hS : error D h + ↑ε₀.val < error D (A m S) := hS
  refine ⟨i, h, hi, ?_⟩
  have hfin : ∀ g : α → β, error D g ≠ ⊤ := fun g => measure_ne_top _ _
  ennreal_to_real at hS
  linarith [hm₀ m (le_of_max_le_left hmm)]

/-- **Countable classes are nonuniformly learnable** [ShalevShwartzBenDavid2014, Section 7.3]:
every countable class whose hypotheses have measurable misclassification sets is nonuniformly
learnable over all distributions, by SRM over its singletons with Hoeffding rates. -/
theorem isNonuniformLearnable_of_countable [Nonempty (α → β)] {C : ConceptClass α β}
    (hC : C.Countable) (hmeas : ∀ h ∈ C, MeasurableSet {p : α × β | h p.1 ≠ p.2}) :
    IsNonuniformLearnable C Set.univ := by
  classical
  have : Countable C := hC.to_subtype
  have hU : C = ⋃ h : C, ({(h : α → β)} : ConceptClass α β) := by
    ext g
    simp
  rw [hU]
  exact isNonuniformLearnable_iUnion
    (fun h => hasUniformConvergenceRate_singleton (hmeas h h.property))
    fun _ δ _ => tendsto_sqrt_log_div_two_mul_atTop (2 / δ)

/-- **Uniform convergence property gives a vanishing rate**: every class with
`HasUniformConvergence H 𝒟` [ShalevShwartzBenDavid2014, Definition 4.3] admits a rate
`ε : ℕ → ℝ → ℝ` satisfying `HasUniformConvergenceRate H 𝒟 ε` with `ε m δ → 0` as `m → ∞` for every
`δ > 0`. -/
theorem HasUniformConvergence.exists_hasUniformConvergenceRate [DecidableEq β]
    {H : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (hH : HasUniformConvergence H 𝒟) :
    ∃ ε : ℕ → ℝ → ℝ, HasUniformConvergenceRate H 𝒟 ε ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun m => ε m δ) atTop (𝓝 0) := by
  let good (m : ℕ) (δ : ℝ) (k : ℕ) : Prop :=
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | ¬ IsRepresentative D H (1 / (k + 1 : ℝ)) S} ≤
        ENNReal.ofReal δ
  have hSbdd (m : ℕ) (δ : ℝ) : BddAbove {k : ℕ | k ≤ m ∧ good m δ k} := ⟨m, fun _ hk => hk.1⟩
  let K (m : ℕ) (δ : ℝ) : ℕ := sSup {k : ℕ | k ≤ m ∧ good m δ k}
  let ε (m : ℕ) (δ : ℝ) : ℝ := 1 / (K m δ + 1 : ℝ)
  have hgood0 : ∀ m, 0 < m → ∀ δ : ℝ, 0 < δ → good m δ 0 := fun m hm _ _ D _ _ => by
    have hemp : {S : LabeledSample α β m | ¬ IsRepresentative D H 1 S} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun s hs => hs (isRepresentative_one H hm s)
    simp only [Nat.cast_zero, zero_add, div_one, hemp, measure_empty, zero_le]
  refine ⟨ε, fun D _ hD m hm δ hδ => (Nat.sSup_mem (s := {k : ℕ | k ≤ m ∧ good m δ k})
    ⟨0, Nat.zero_le m, hgood0 m hm δ hδ⟩ (hSbdd m δ)).2 D hD, fun δ hδ => ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  by_cases hδ1 : 1 ≤ δ
  · obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hη
    refine ⟨m₀ + 1, fun m hm => ?_⟩
    have hm_le : m ≤ K m δ := le_csSup (hSbdd m δ) ⟨le_rfl, fun D _ _ =>
      prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1)⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε m δ)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_trans (by omega : m₀ ≤ m) hm_le) 1)).trans_lt hm₀
  · push Not at hδ1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    let k₀ : ℕ := max n 1
    have hk₀_lt : 1 / (k₀ + 1 : ℝ) < η := (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_left n 1) 1)).trans_lt hn
    have hk₀_lt1 : 1 / (k₀ + 1 : ℝ) < 1 :=
      (div_lt_one (by positivity)).2 (by cast_linarith [show 1 ≤ k₀ from le_max_right n 1])
    obtain ⟨m₀, hm₀⟩ := hH (1 / (k₀ + 1 : ℝ)) δ (by positivity) hk₀_lt1 hδ hδ1
    refine ⟨max m₀ k₀, fun m hm => ?_⟩
    have hk₀_le : k₀ ≤ K m δ := le_csSup (hSbdd m δ)
      ⟨le_of_max_le_right hm, fun D _ hD => hm₀ m (le_of_max_le_left hm) D hD⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε m δ)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk₀_le 1)).trans_lt hk₀_lt

/-- A countable union of classes with the uniform convergence property over `𝒟` is nonuniformly
learnable over `𝒟`. -/
theorem isNonuniformLearnable_iUnion_of_hasUniformConvergence [DecidableEq β] [Nonempty (α → β)]
    {ι : Type*} [Countable ι] {H : ι → ConceptClass α β} {𝒟 : Set (Measure (α × β))}
    (hH : ∀ i, HasUniformConvergence (H i) 𝒟) :
    IsNonuniformLearnable (⋃ i, H i) 𝒟 := by
  choose ε hrate hlim using fun i => (hH i).exists_hasUniformConvergenceRate
  exact isNonuniformLearnable_iUnion hrate hlim

/-! ### PAC learnability implies nonuniform learnability -/

/-- **PAC learnability implies nonuniform learnability** [ShalevShwartzBenDavid2014, Section 7.1]:
a PAC learner for sample size `m₀` yields a nonuniform learner by ignoring coordinates beyond `m₀`
on samples of size `m ≥ m₀`. -/
theorem IsPACLearnable.isNonuniformLearnable [Nonempty (α → β)] {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (h : IsPACLearnable C 𝒟) :
    IsNonuniformLearnable C 𝒟 := by
  intro ε δ
  obtain ⟨m₀, A₀, hA₀⟩ := h ε δ
  let A : (m : ℕ) → Learner α β m := fun m S =>
    if hm : m₀ ≤ m then A₀ (fun i => S (Fin.castLE hm i)) else Classical.arbitrary _
  refine ⟨A, fun c hc => ⟨m₀, fun m hm D _ hD => ?_⟩⟩
  have hmp := measurePreserving_samplePrefix D hm
  let B : Set (LabeledSample α β m₀) := {S₀ | optimalError D C + ↑ε.val < error D (A₀ S₀)}
  have hsub : {S : LabeledSample α β m | error D c + ↑ε.val < error D (A m S)} ⊆
      (fun (S : LabeledSample α β m) (i : Fin m₀) => S (Fin.castLE hm i)) ⁻¹' B := by
    intro S hS
    simp only [Set.mem_ofPred_eq, A, dite_eq_left hm] at hS
    have hopt : optimalError D C ≤ error D c := iInf₂_le c hc
    exact lt_of_le_of_lt (add_le_add hopt le_rfl) hS
  calc Measure.pi (fun _ : Fin m => D) {S | error D c + ↑ε.val < error D (A m S)}
      ≤ Measure.pi (fun _ : Fin m => D)
          ((fun (S : LabeledSample α β m) (i : Fin m₀) => S (Fin.castLE hm i)) ⁻¹' B) :=
        measure_mono hsub
    _ ≤ ((Measure.pi fun _ : Fin m => D).map
          (fun (S : LabeledSample α β m) (i : Fin m₀) => S (Fin.castLE hm i))) B :=
        Measure.le_map_apply hmp.measurable.aemeasurable B
    _ = Measure.pi (fun _ : Fin m₀ => D) B := by rw [hmp.map_eq]
    _ ≤ ↑δ.val := hA₀ D hD

/-! ### Characterization of nonuniform learnability (Theorem 7.2) -/

private noncomputable def nonuniformEighth : Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨1 / 8, by norm_num, by norm_num⟩

private noncomputable def nonuniformFifteenth : Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨1 / 15, by norm_num, by norm_num⟩

/-- **Converse of Theorem 7.2** [ShalevShwartzBenDavid2014, Theorem 7.2, pp. 84–85]: on any domain
with measurable singletons, if a binary concept class `C` is nonuniformly learnable over a family
containing its realizable distributions, then `C` is a countable union of classes of finite VC
dimension. Following SSBD p. 85 (with `δ = 1 / 15 < 1 / 14` to match `card_le_of_isPACLearnerFor`),
`H n` collects the hypotheses `h ∈ C` for which sample size `n` suffices at `(1/8, 1/15)`. -/
theorem IsNonuniformLearnable.exists_hasFiniteVCDim_iUnion [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {𝒟 : Set (Measure (α × Bool))}
    (hC : IsNonuniformLearnable C 𝒟) (h𝒟 : realizableDistributions C ⊆ 𝒟) :
    ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) := by
  obtain ⟨A, hA⟩ := hC nonuniformEighth nonuniformFifteenth
  let H : ℕ → ConceptClass α Bool := fun n =>
    {h ∈ C | ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin n => D)
        {S | error D h + ↑nonuniformEighth.val < error D (A n S)} ≤ ↑nonuniformFifteenth.val}
  refine ⟨H, ?_, fun n => ?_⟩
  · ext h
    simp only [Set.mem_iUnion, H, Set.mem_ofPred_eq]
    refine ⟨fun hh => ?_, fun ⟨_, hh, _⟩ => hh⟩
    obtain ⟨m₀, hm₀⟩ := hA h hh
    exact ⟨m₀, hh, fun D _ hD => hm₀ m₀ le_rfl D hD⟩
  · have hHsub : H n ⊆ C := fun _ hh => hh.1
    have hPAC : IsPACLearnerFor n nonuniformEighth nonuniformFifteenth (H n)
        (realizableDistributions (H n)) := by
      refine ⟨A n, fun D _ hD => ?_⟩
      obtain ⟨h, hh, herr0⟩ := hD
      have hopt : optimalError D (H n) = error D h := by
        rw [herr0]
        exact IsRealizableBy.optimalError_eq_zero ⟨h, hh, herr0⟩
      rw [hopt]
      exact hh.2 D (h𝒟 (IsRealizableBy.mono hHsub ⟨h, hh, herr0⟩))
    refine hasFiniteVCDim_iff.mpr ⟨4 * n + 1, fun W hW => ?_⟩
    have hle := card_le_of_isPACLearnerFor hW (by norm_num [nonuniformEighth])
      (by norm_num [nonuniformFifteenth]) subset_rfl hPAC
    have hnum : (32 : ℝ) * (nonuniformEighth : ℝ) * n + 1 = ((4 * n + 1 : ℕ) : ℝ) := by
      simp only [nonuniformEighth, Set.Ioo, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      push_cast
      ring
    rw [hnum] at hle
    exact_mod_cast hle

/-- **Characterization of nonuniform learnability** [ShalevShwartzBenDavid2014, Theorem 7.2,
pp. 84–85]: on a countable domain with measurable singletons, a binary concept class is
nonuniformly learnable over all distributions iff it is a countable union of classes of finite VC
dimension. -/
theorem isNonuniformLearnable_univ_iff [Countable α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} :
    IsNonuniformLearnable C Set.univ ↔
      ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) := by
  refine ⟨fun h => h.exists_hasFiniteVCDim_iUnion (Set.subset_univ _), ?_⟩
  rintro ⟨H, rfl, hH⟩
  exact isNonuniformLearnable_iUnion_of_hasUniformConvergence fun n =>
    hasUniformConvergence_univ_of_hasFiniteVCDim (hH n)

/-- **Characterization of nonuniform learnability via PAC learnability**
[ShalevShwartzBenDavid2014, Theorem 7.2, pp. 84–85]: on a countable domain with measurable
singletons, a binary concept class is nonuniformly learnable over all distributions iff it is a
countable union of agnostically PAC learnable classes. -/
theorem isNonuniformLearnable_univ_iff_iUnion_isPACLearnable [Countable α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} :
    IsNonuniformLearnable C Set.univ ↔
      ∃ H : ℕ → ConceptClass α Bool, C = ⋃ n, H n ∧ ∀ n, IsPACLearnable (H n) Set.univ := by
  rw [isNonuniformLearnable_univ_iff]
  simp only [isPACLearnable_univ_iff_hasFiniteVCDim]

/-! ### Nonuniform no-free-lunch (Exercise 7.5.3) -/

/-- **Nonuniform no-free-lunch** [ShalevShwartzBenDavid2014, Exercise 7.5.3, p. 98]: on any domain
with measurable singletons, a binary concept class shattering an infinite set is not nonuniformly
learnable over any family containing its realizable distributions. -/
theorem not_isNonuniformLearnable_of_setShatters_infinite [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {𝒟 : Set (Measure (α × Bool))} {S : Set α}
    (hinf : S.Infinite) (hS : SetShatters C S) (h𝒟 : realizableDistributions C ⊆ 𝒟) :
    ¬ IsNonuniformLearnable C 𝒟 := fun h =>
  not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite hinf hS
    (h.exists_hasFiniteVCDim_iUnion h𝒟)

/-- On any infinite domain with measurable singletons, the class of all Boolean functions is not
nonuniformly learnable over any family containing its realizable distributions. -/
theorem not_isNonuniformLearnable_univ [Infinite α] [MeasurableSingletonClass α]
    {𝒟 : Set (Measure (α × Bool))}
    (h𝒟 : realizableDistributions (Set.univ : ConceptClass α Bool) ⊆ 𝒟) :
    ¬ IsNonuniformLearnable (Set.univ : ConceptClass α Bool) 𝒟 := by
  classical
  refine not_isNonuniformLearnable_of_setShatters_infinite Set.infinite_univ (fun W _ => ?_) h𝒟
  refine ⟨fun x => decide (x ∈ W), Set.mem_univ _, ?_⟩
  ext x
  simp

/-! ### Memorize excess-risk bound and universal consistency (Exercise 7.6) -/

/-- **Finite-sample excess-risk bound for Memorize** [ShalevShwartzBenDavid2014, Exercise 7.6,
pp. 98–99]: for any finite subset `F : Finset α`, accuracy margin `η ≥ 0`, and `m > 0` i.i.d.
examples from `D`, the probability that `memorize m S` has error exceeding
`error D h + 2 * F.card * η + tailMass(F)` is at most
`2 * |F| * |β| * exp (-2 m η²)`. -/
theorem measure_pi_memorize_error_le [Countable α] [MeasurableSingletonClass α] [DecidableEq α]
    [Fintype β] [Nonempty β] [MeasurableSingletonClass β] [DecidableEq β]
    (D : Measure (α × β)) [IsProbabilityMeasure D] (F : Finset α) (h : α → β) {m : ℕ}
    (hm : 0 < m) {η : ℝ} (hη : 0 ≤ η) :
    Measure.pi (fun _ : Fin m => D)
        {S | (error D h).toReal + (F.card : ℝ) * (2 * η) +
            ∑' q : ↥(((F ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β))ᶜ),
              (D {q.val}).toReal < (error D (memorize m S)).toReal} ≤
      ENNReal.ofReal ((F.card * Fintype.card β : ℕ) * (2 * Real.exp (-2 * m * η ^ 2))) := by
  let p : α × β → ℝ := fun q => (D {q}).toReal
  let K : Finset (α × β) := F ×ˢ Finset.univ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : {S : LabeledSample α β m | (error D h).toReal + (F.card : ℝ) * (2 * η) +
        ∑' q : ↥((K : Set (α × β))ᶜ), p q.val < (error D (memorize m S)).toReal} ⊆
      ⋃ q ∈ K, {S : LabeledSample α β m |
        η ≤ |((Finset.univ.filter fun i : Fin m => S i = q).card : ℝ) / m - p q|} := by
    intro S hS
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra! hall
    have hsum_F : (∑ x ∈ F, (p (x, h x) - p (x, memorize m S x))) ≤ (F.card : ℝ) * (2 * η) := by
      calc (∑ x ∈ F, (p (x, h x) - p (x, memorize m S x)))
          ≤ ∑ _x ∈ F, (2 * η) := Finset.sum_le_sum fun x hx => by
            have h1 := (abs_le.1 (hall (x, h x)
              (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)).le).1
            have h2 := (abs_le.1 (hall (x, memorize m S x)
              (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)).le).2
            have hmem := div_le_div_of_nonneg_right
              (Nat.cast_le.mpr (card_filter_le_memorize S x (h x))) hmR.le
            linarith
        _ = (F.card : ℝ) * (2 * η) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith [error_toReal_sub_le_finset_sum_add_tail D F (memorize m S) h, hS.out]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ q ∈ K, Measure.pi (fun _ : Fin m => D)
        {S | η ≤ |((Finset.univ.filter fun i : Fin m => S i = q).card : ℝ) / m - p q|}
      ≤ ∑ _q ∈ K, ENNReal.ofReal (2 * Real.exp (-2 * m * η ^ 2)) :=
        Finset.sum_le_sum fun q _ => by
          simpa only [decide_eq_true_eq, Set.ofPred_eq_eq_singleton, p] using
            measure_pi_le_abs_card_filter_div_sub_measure D
              (measurable_of_countable fun r : α × β => decide (r = q)) m hη
    _ = ENNReal.ofReal ((F.card * Fintype.card β : ℕ) * (2 * Real.exp (-2 * m * η ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Finset.card_product, Finset.card_univ]

/-- **Memorize is universally consistent** [ShalevShwartzBenDavid2014, Example 7.4, p. 92; Exercise
7.6, pp. 98–99]: on any countable domain with measurable singletons and any finite nonempty label
space with measurable singletons, `memorize` is statistically consistent with respect to the class
of all functions and the family of all probability distributions. -/
theorem isConsistentRule_memorize [Countable α] [MeasurableSingletonClass α] [DecidableEq α]
    [Fintype β] [Nonempty β] [MeasurableSingletonClass β] [DecidableEq β] :
    IsConsistentRule (memorize (α := α) (β := β)) Set.univ Set.univ := by
  intro ε δ h _ D _ _
  let p : α × β → ℝ := fun q => (D {q}).toReal
  have hhasSum : HasSum p 1 := hasSum_measure_singleton_toReal D
  have hε_pos : (0 : ℝ) < ε.val := NNReal.coe_pos.mpr ε.property.1
  have hδ_pos : (0 : ℝ) < δ.val := NNReal.coe_pos.mpr δ.property.1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hhasSum.eventually (Ioi_mem_nhds (by linarith : 1 - (ε.val : ℝ) / 2 < 1)))
  let F : Finset α := K₀.image Prod.fst
  let K : Finset (α × β) := F ×ˢ Finset.univ
  have htail : ∑' q : ↥((K : Set (α × β))ᶜ), p q.val ≤ (ε.val : ℝ) / 2 := by
    have hK₀_sub : K₀ ⊆ K := fun q hq =>
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, Finset.mem_univ _⟩
    have hsum_le : ∑ q ∈ K₀, p q ≤ ∑ q ∈ K, p q :=
      Finset.sum_le_sum_of_subset_of_nonneg hK₀_sub fun _ _ _ => ENNReal.toReal_nonneg
    have hsplit := hhasSum.summable.sum_add_tsum_compl (s := K)
    rw [hhasSum.tsum_eq] at hsplit
    linarith [hK₀ K₀ subset_rfl]
  let η : ℝ := (ε.val : ℝ) / (4 * (F.card + 1 : ℕ))
  have hη_pos : 0 < η := by positivity
  have hlim : Tendsto (fun m : ℕ =>
      ((F.card * Fintype.card β : ℕ) : ℝ) * (2 * Real.exp (-2 * m * η ^ 2))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m : ℕ => -(2 * η ^ 2) * (m : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun m : ℕ => Real.exp (-2 * (m : ℝ) * η ^ 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hmul).congr fun m => by
        dsimp only [Function.comp_apply]
        ring_nf
    simpa only [mul_zero] using (hexp.const_mul 2).const_mul ((F.card * Fintype.card β : ℕ) : ℝ)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const hδ_pos)
  refine ⟨max m₀ 1, fun m hm => ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le one_pos (le_of_max_le_right hm)
  have hFη : (F.card : ℝ) * (2 * η) ≤ (ε.val : ℝ) / 2 := by
    dsimp only [η]
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith
  refine (measure_mono fun S hS => ?_).trans
    ((measure_pi_memorize_error_le D F h hm_pos hη_pos.le).trans ?_)
  · have hfin : ∀ g : α → β, error D g ≠ ⊤ := fun g => measure_ne_top _ _
    simp only [Set.mem_ofPred_eq] at hS ⊢
    ennreal_to_real at hS
    linarith
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hm₀ m (le_of_max_le_left hm)).le

end Cslib.MachineLearning.PACLearning
