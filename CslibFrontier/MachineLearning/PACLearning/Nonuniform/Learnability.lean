/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.UniformConvergenceProperty
public import Cslib.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-! # Core nonuniform learnability definitions, consistency, and helpers

This module houses the foundational definitions and supporting lemmas for `Nonuniform.lean`:

* **Nonuniform learnability** (`IsNonuniformLearnable`, `IsNonuniformLearnerFor`) and monotonicity.
* **Statistical consistency** (`IsConsistentRule`) [ShalevShwartzBenDavid2014, Definition 7.8] and
  its relation to nonuniform learnability and ERM.
* **Sample prefix projection** (`measurePreserving_samplePrefix`) and **diagonalization against
  finite-VC unions** (`not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite`).
* **The Memorize rule** (`memorize`, `card_filter_le_memorize`) and its tail-sum excess-risk bound.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The class `C` is *nonuniformly learnable* over the family `𝒟` [ShalevShwartzBenDavid2014,
Definition 7.1]: for every accuracy `ε` and confidence `δ` there are learners `A m`, one for each
sample size, such that for every `h ∈ C` there is a sample size `m₀` from which on, for every
probability measure `D ∈ 𝒟`, the error of `A m` exceeds `error D h + ε` with probability at most
`δ`. -/
@[expose] def IsNonuniformLearnable (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∃ A : (m : ℕ) → Learner α β m, ∀ h ∈ C, ∃ m₀, ∀ m ≥ m₀,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- Nonuniform learnability is antitone in the distribution family. -/
theorem IsNonuniformLearnable.antitone_family {C : ConceptClass α β}
    {𝒟 𝒟' : Set (Measure (α × β))} (h𝒟 : 𝒟 ⊆ 𝒟') (hC : IsNonuniformLearnable C 𝒟') :
    IsNonuniformLearnable C 𝒟 := fun ε δ => by
  obtain ⟨A, hA⟩ := hC ε δ
  exact ⟨A, fun h hh => by
    obtain ⟨m₀, hm₀⟩ := hA h hh
    exact ⟨m₀, fun m hm D _ hD => hm₀ m hm D (h𝒟 hD)⟩⟩

/-- Nonuniform learnability is antitone in the class. -/
theorem IsNonuniformLearnable.antitone_C {C C' : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hCC' : C ⊆ C') (hC : IsNonuniformLearnable C' 𝒟) :
    IsNonuniformLearnable C 𝒟 := fun ε δ => by
  obtain ⟨A, hA⟩ := hC ε δ
  exact ⟨A, fun h hh => hA h (hCC' hh)⟩

/-- Projecting a product probability measure onto its first `m₀` coordinates is measure
preserving. -/
theorem measurePreserving_samplePrefix {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m₀ m : ℕ} (hm : m₀ ≤ m) :
    MeasurePreserving (fun (S : Fin m → Z) (i : Fin m₀) => S (Fin.castLE hm i))
      (Measure.pi fun _ : Fin m => D) (Measure.pi fun _ : Fin m₀ => D) := by
  have hmeas : Measurable (fun (S : Fin m → Z) (i : Fin m₀) => S (Fin.castLE hm i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (S : Fin m → Z) (i : Fin m₀) => S (Fin.castLE hm i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j : Fin m => if hj : j.val < m₀ then s ⟨j.val, hj⟩ else Set.univ) := by
    ext S
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun h j => ?_, fun h i => by simpa [i.isLt] using h (Fin.castLE hm i)⟩
    split_ifs with hj
    · exact h ⟨j.val, hj⟩
    · trivial
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ j : Fin m, D (if hj : j.val < m₀ then s ⟨j.val, hj⟩ else Set.univ)) =
      ∏ j ∈ Finset.univ.image (Fin.castLE hm),
        D (if hj : j.val < m₀ then s ⟨j.val, hj⟩ else Set.univ) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have hnot : ¬ j.val < m₀ := fun hlt =>
      hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [dite_eq_right hnot, measure_univ]
  rw [hprod, Finset.prod_image (fun _ _ _ _ h => Fin.castLE_injective hm h)]
  exact Finset.prod_congr rfl fun i _ => by simp only [Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]

/-- **Diagonalization against finite-VC unions** [ShalevShwartzBenDavid2014, Exercise 7.5.3, p. 98]:
a binary concept class that shatters an infinite set cannot be written as a countable union of
classes of finite VC dimension. -/
theorem not_exists_hasFiniteVCDim_iUnion_of_setShatters_infinite {γ : Type*}
    {C : ConceptClass γ Bool} {S : Set γ} (hinf : S.Infinite) (hS : SetShatters C S) :
    ¬ ∃ H : ℕ → ConceptClass γ Bool, C = ⋃ n, H n ∧ ∀ n, HasFiniteVCDim (H n) := by
  rintro ⟨H, hC, hH⟩
  have : Infinite S := hinf.to_subtype
  let e : ℕ ↪ γ := (Infinite.natEmbedding S).trans ⟨Subtype.val, Subtype.val_injective⟩
  let offset : ℕ → ℕ := Nat.rec 0 fun n acc => acc + (vcDim (H n) + 1)
  have hoffset_mono : StrictMono offset := strictMono_nat_of_lt_succ fun n => by
    change offset n < offset n + (vcDim (H n) + 1); omega
  let W : ℕ → Finset γ := fun n => (Finset.Ico (offset n) (offset (n + 1))).map e
  have hW_sub (n : ℕ) : (W n : Set γ) ⊆ S := fun x hx => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hx
    exact (Infinite.natEmbedding S k).property
  have hW_card (n : ℕ) : (W n).card = vcDim (H n) + 1 := by
    simp only [W, Finset.card_map, Nat.card_Ico]
    change offset n + (vcDim (H n) + 1) - offset n = vcDim (H n) + 1; omega
  have hW_disj {n m : ℕ} (hnm : n ≠ m) : Disjoint (W n : Set γ) (W m : Set γ) :=
    Set.disjoint_left.2 fun _ hxn hxm => by
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_map.1 hxn
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_map.1 hxm
      obtain rfl := e.injective heq
      simp only [Finset.mem_Ico] at hk₁ hk₂
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have : offset (n + 1) ≤ offset m := hoffset_mono.monotone (Nat.succ_le_of_lt hlt)
        omega
      · have : offset (m + 1) ≤ offset n := hoffset_mono.monotone (Nat.succ_le_of_lt hgt)
        omega
  have hbad (n : ℕ) : ∃ T ⊆ (W n : Set γ), ∀ h ∈ H n, h ⁻¹' {true} ∩ (W n : Set γ) ≠ T := by
    have hnot : ¬ SetShatters (H n) (W n : Set γ) := fun hsh => by
      have hle := hsh.card_le_vcDim (hH n)
      rw [hW_card n] at hle; omega
    unfold SetShatters at hnot; push Not at hnot; exact hnot
  choose T hTsub hTbad using hbad
  obtain ⟨h, hh, hhS⟩ := hS (⋃ n, T n) (Set.iUnion_subset fun n => (hTsub n).trans (hW_sub n))
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hC ▸ hh)
  apply hTbad n h hn
  have h1 : (h ⁻¹' {true} ∩ S) ∩ (W n : Set γ) = h ⁻¹' {true} ∩ (W n : Set γ) := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr (hW_sub n)]
  rw [← h1, hhS, Set.iUnion_inter]
  ext x
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  refine ⟨fun ⟨m, hxmT, hxmW⟩ => ?_, fun hx => ⟨n, hx, hTsub n hx⟩⟩
  by_cases hmn : m = n
  · exact hmn ▸ hxmT
  · exact absurd (hTsub m hxmT) (Set.disjoint_left.mp (hW_disj (Ne.symm hmn)) hxmW)

/-! ### Consistency rules and Memorize helpers (§7.4) -/

/-- The learning rule `A` *nonuniformly learns* `C` over `𝒟` [ShalevShwartzBenDavid2014,
Definition 7.1]: a single rule `(m : ℕ) → Learner α β m`, independent of `(ε, δ)`, achieves the
nonuniform sample-size guarantee for every `ε, δ ∈ (0, 1)` and `h ∈ C`. -/
@[expose] def IsNonuniformLearnerFor (A : (m : ℕ) → Learner α β m)
    (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∀ h ∈ C, ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- The learning rule `A` is *statistically consistent* with respect to `C` and `𝒟`
[ShalevShwartzBenDavid2014, Definition 7.8, p. 92]: for every `ε, δ ∈ (0, 1)`, every `h ∈ C`, and
every probability measure `D ∈ 𝒟`, from some sample size `m₀(ε, δ, h, D)` on, the learner's error
exceeds `error D h + ε` with probability at most `δ`. Unlike `IsNonuniformLearnerFor`, the sample
threshold may depend on the distribution `D`. Named `IsConsistentRule` to distinguish it from
`IsConsistent` in `VersionSpace` (empirical zero-error consistency on realizable samples). -/
@[expose] def IsConsistentRule (A : (m : ℕ) → Learner α β m)
    (C : ConceptClass α β) (𝒟 : Set (Measure (α × β))) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, ∀ h ∈ C,
    ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      ∃ m₀ : ℕ, ∀ m ≥ m₀,
        Measure.pi (fun _ : Fin m => D) {S | error D h + ↑ε.val < error D (A m S)} ≤ ↑δ.val

/-- A class with a rule-level nonuniform learner is nonuniformly learnable. -/
theorem IsNonuniformLearnerFor.isNonuniformLearnable {A : (m : ℕ) → Learner α β m}
    {C : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (h : IsNonuniformLearnerFor A C 𝒟) :
    IsNonuniformLearnable C 𝒟 :=
  fun ε δ => ⟨A, h ε δ⟩

/-- **Nonuniform learnability implies consistency** [ShalevShwartzBenDavid2014, Section 7.4,
p. 92]: every rule-level nonuniform learner for `C` over `𝒟` is statistically consistent for `C`
over `𝒟`. -/
theorem IsNonuniformLearnerFor.isConsistentRule {A : (m : ℕ) → Learner α β m}
    {C : ConceptClass α β} {𝒟 : Set (Measure (α × β))} (h : IsNonuniformLearnerFor A C 𝒟) :
    IsConsistentRule A C 𝒟 := by
  intro ε δ c hc D _ hD
  obtain ⟨m₀, hm₀⟩ := h ε δ c hc
  exact ⟨m₀, fun m hm => hm₀ m hm D hD⟩

/-- Every ERM rule for an ERM-learnable class is a rule-level nonuniform learner (and hence
statistically consistent). -/
theorem IsERMLearnable.isNonuniformLearnerFor [DecidableEq β] {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hC : IsERMLearnable C 𝒟) {A : (m : ℕ) → Learner α β m}
    (hA : ∀ m, IsERM (A m) C) : IsNonuniformLearnerFor A C 𝒟 := by
  intro ε δ c hc
  obtain ⟨m₀, hm₀⟩ := hC ε δ
  refine ⟨m₀, fun m hm D _ hD => (measure_mono fun S hS => ?_).trans (hm₀ m hm (A m) (hA m) D hD)⟩
  have hopt : optimalError D C ≤ error D c := iInf₂_le c hc
  exact lt_of_le_of_lt (add_le_add hopt le_rfl) hS

/-- Statistical consistency is antitone in the distribution family. -/
theorem IsConsistentRule.antitone_family {A : (m : ℕ) → Learner α β m} {C : ConceptClass α β}
    {𝒟 𝒟' : Set (Measure (α × β))} (h𝒟 : 𝒟 ⊆ 𝒟') (h : IsConsistentRule A C 𝒟') :
    IsConsistentRule A C 𝒟 :=
  fun ε δ c hc D _ hD => h ε δ c hc D (h𝒟 hD)

/-- Statistical consistency is antitone in the concept class. -/
theorem IsConsistentRule.antitone_C {A : (m : ℕ) → Learner α β m} {C C' : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (hCC' : C ⊆ C') (h : IsConsistentRule A C' 𝒟) :
    IsConsistentRule A C 𝒟 :=
  fun ε δ c hc D _ hD => h ε δ c (hCC' hc) D hD

/-- **The Memorize learning rule** [ShalevShwartzBenDavid2014, Example 7.4, p. 92]: given a sample
`S` and an input point `x`, outputs a label `y ∈ β` maximizing the empirical count of `(x, y)` in
`S`. -/
noncomputable def memorize [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β] (m : ℕ) :
    Learner α β m := fun S x =>
  Classical.choose
    (Finset.univ.exists_max_image
      (fun y : β => (Finset.univ.filter fun i : Fin m => S i = (x, y)).card)
      Finset.univ_nonempty)

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- On every sample `S` and point `x`, `memorize m S x` achieves the maximum empirical count among
all labels `y : β`. -/
theorem card_filter_le_memorize [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β]
    {m : ℕ} (S : LabeledSample α β m) (x : α) (y : β) :
    (Finset.univ.filter fun i : Fin m => S i = (x, y)).card ≤
      (Finset.univ.filter fun i : Fin m => S i = (x, memorize m S x)).card :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image
      (fun b : β => (Finset.univ.filter fun i : Fin m => S i = (x, b)).card)
      Finset.univ_nonempty)).2 y (Finset.mem_univ y)

/-- On a countable probability space with measurable singletons, the real atom masses sum to `1`. -/
theorem hasSum_measure_singleton_toReal {γ : Type*} [Countable γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsProbabilityMeasure μ] :
    HasSum (fun q : γ => (μ {q}).toReal) 1 := by
  have hμ_univ : (∑' q : γ, μ {q}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hsum : Summable (fun q : γ => (μ {q}).toReal) :=
    ENNReal.summable_toReal (hμ_univ ▸ ENNReal.one_ne_top)
  have hfin : (∑' q : γ, μ {q}) ≠ ⊤ := hμ_univ ▸ ENNReal.one_ne_top
  ennreal_to_real at hμ_univ
  exact hμ_univ ▸ hsum.hasSum

/-- On a countable domain with finite labels, for any finite `F : Finset α`, the excess risk of `g`
over `h` is at most the `F`-sum `∑ x ∈ F, (D {(x, h x)} - D {(x, g x)})` plus the tail mass outside
`F ×ˢ univ`. -/
theorem error_toReal_sub_le_finset_sum_add_tail [Countable α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSingletonClass β] (D : Measure (α × β)) [IsProbabilityMeasure D]
    (F : Finset α) (g h : α → β) :
    (error D g).toReal - (error D h).toReal ≤
      (∑ x ∈ F, ((D {(x, h x)}).toReal - (D {(x, g x)}).toReal)) +
        ∑' q : ↥(((F ×ˢ (Finset.univ : Finset β) : Finset (α × β)) : Set (α × β))ᶜ),
          (D {q.val}).toReal := by
  classical
  let p : α × β → ℝ := fun q => (D {q}).toReal
  have hp_summable : Summable p := (hasSum_measure_singleton_toReal D).summable
  have herr_tsum (f : α → β) :
      (error D f).toReal = ∑' q : α × β, if f q.1 ≠ q.2 then p q else 0 := by
    have hD_eq : error D f = ∑' q : α × β, if f q.1 ≠ q.2 then D {q} else 0 := by
      simpa only [error, Set.indicator, Set.mem_ofPred_eq] using
        (D.tsum_indicator_apply_singleton {q | f q.1 ≠ q.2} (Set.to_countable _).measurableSet).symm
    rw [hD_eq, ENNReal.tsum_toReal_eq fun _ => by split_ifs <;> simp [measure_ne_top]]
    exact tsum_congr fun _ => by split_ifs <;> simp [p]
  have hsum_f (f : α → β) : Summable (fun q : α × β => if f q.1 ≠ q.2 then p q else 0) :=
    hp_summable.of_nonneg_of_le (fun _ => by split_ifs <;> simp [p, ENNReal.toReal_nonneg])
      (fun _ => by split_ifs <;> simp [p, ENNReal.toReal_nonneg])
  let K : Finset (α × β) := F ×ˢ Finset.univ
  rw [herr_tsum g, herr_tsum h, ← (hsum_f g).tsum_sub (hsum_f h),
    ← ((hsum_f g).sub (hsum_f h)).sum_add_tsum_compl (s := K)]
  have hsum_eq :
      (∑ q ∈ K, ((if g q.1 ≠ q.2 then p q else 0) - (if h q.1 ≠ q.2 then p q else 0))) =
        ∑ x ∈ F, (p (x, h x) - p (x, g x)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcalc (f : α → β) :
        (∑ y : β, if f x ≠ y then p (x, y) else 0) = (∑ y : β, p (x, y)) - p (x, f x) := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ (f x)), ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
      simp [ne_comm]
    rw [Finset.sum_sub_distrib, hcalc g, hcalc h]
    ring
  rw [hsum_eq]
  exact add_le_add le_rfl ((((hsum_f g).sub (hsum_f h)).subtype _).tsum_le_tsum
    (fun q => by split_ifs <;> linarith [ENNReal.toReal_nonneg (a := D {q.val})])
    (hp_summable.subtype _))

end Cslib.MachineLearning.PACLearning
