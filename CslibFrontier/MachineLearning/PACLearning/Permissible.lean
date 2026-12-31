/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
public import CslibFrontier.MachineLearning.PACLearning.Halfspaces
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Real.Cardinality -- shake: keep

/-!
# Borel permissibility and measurable double-sample events

The double-sample symmetrization proofs of the ε-net theorem (`EpsilonNet.lean`), VC uniform
convergence (`VCUniformConvergence.lean`), and sharp chaining (`AgnosticVCSharp.lean`) need
measurability of the individual concepts `g ∈ G` and of the two double-sample events
`doubleSampleEvent G m k` and `gapEvent G m ε` in `(Fin m → Z) × (Fin m → Z)`. On countable
domains every subset is measurable (`.of_discrete`), whereas on uncountable spaces such as `ℝ^d`
unrestricted classes can fail to have measurable double-sample events.

This module formalizes an elementary, purely Borel permissibility hierarchy on an arbitrary
`MeasurableSpace Z` (requiring no topology on `Z` and no Suslin or Choquet analytic-set
machinery), inspired by the well-behaved and permissible classes of
[BlumerEhrenfeuchtHausslerWarmuth1989] and [Pollard1984]:

* `HasMeasurableDoubleSample G`: every `g ∈ G` is measurable, and both `doubleSampleEvent G m k`
  and `gapEvent G m ε` are `MeasurableSet` for all `m`, `k`, and `ε`.
* `HasCountableWitness G`: every `g ∈ G` is measurable, and a countable subclass `G₀ ⊆ G`
  realizes every finite restriction of `G`. This covers countable classes and arbitrary classes on
  countable domains (`hasCountableWitness_of_countable`,
  `hasCountableWitness_of_countable_domain`), and is closed under `lossClass`.
* `IsSigmaCompactThresholdClass G`: Carathéodory parameterization of `G` by a countable union of
  compact subsets `K n` of a pseudometric space `Θ`, via finitely many real-valued functionals
  `Φ t j z` that are continuous on `K n` in `t` and measurable in `z`, combined by a
  data-measurable Boolean rule `eval z`. Using countable dense subsets `D n ⊆ K n` and sequential
  compactness (`IsCompact.tendsto_subseq`), every finite sign pattern is a countable Borel
  combination of strict and non-strict inequalities over `D n`.

`IsSigmaCompactThresholdClass` strictly extends `HasCountableWitness` (witnessed inline on
`homogeneousHalfspaces 2`, where rational weight approximations cannot capture all boundary sign
patterns on collinear triples), transfers through `lossClass`, and instantiates directly to
finite-dimensional `positivityClass Φ`, `homogeneousHalfspaces d`, and `affineHalfspaces d` on
`Fin d → ℝ`.

## Main definitions

* `doubleSampleEvent G m k`: some `g ∈ G` is `false` on the first sample and `true` on at least
  `k` points of the second.
* `gapEvent G m ε`: some `g ∈ G` has sample-count difference at least `m ε / 2`.
* `HasMeasurableDoubleSample G`: measurability of concepts and double-sample events for `G`.
* `HasCountableWitness G`: countable witness subclass agreeing with `G` on every finite tuple.
* `IsSigmaCompactThresholdClass G`: σ-compact Carathéodory threshold parameterization of `G`.

## Main results

* `hasMeasurableDoubleSample_of_measurableSet_restriction`: measurability of all finite
  restriction fibers implies `HasMeasurableDoubleSample`.
* `HasMeasurableDoubleSample.union`, `hasMeasurableDoubleSample_iUnion`: closure under finite and
  countable unions.
* `HasCountableWitness.hasMeasurableDoubleSample`, `HasCountableWitness.lossClass`: countable
  witnesses yield measurable double-sample events and transfer to `lossClass`.
* `IsSigmaCompactThresholdClass.hasMeasurableDoubleSample`,
  `IsSigmaCompactThresholdClass.lossClass`, `measurableSet_compact_signPattern`: σ-compact
  Carathéodory threshold classes yield measurable double-sample events on any `MeasurableSpace Z`
  and transfer to `lossClass`.
* `hasMeasurableDoubleSample_of_countable`, `hasMeasurableDoubleSample_of_countable_domain`,
  `hasMeasurableDoubleSample_lossClass_of_countable`,
  `hasMeasurableDoubleSample_lossClass_of_countable_domain`: countable compatibility bridges.
* `isSigmaCompactThresholdClass_positivityClass`, `hasMeasurableDoubleSample_positivityClass`,
  `hasMeasurableDoubleSample_lossClass_positivityClass`,
  `isSigmaCompactThresholdClass_homogeneousHalfspaces`,
  `isSigmaCompactThresholdClass_affineHalfspaces`,
  `hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces`,
  `hasMeasurableDoubleSample_lossClass_affineHalfspaces`: concrete uncountable instantiations on
  finite-dimensional linear families and halfspaces in `Fin d → ℝ`.

## References

* [A. Blumer, A. Ehrenfeucht, D. Haussler, M. K. Warmuth, *Learnability and the
  Vapnik-Chervonenkis Dimension*][BlumerEhrenfeuchtHausslerWarmuth1989]
* [D. Pollard, *Convergence of Stochastic Processes*][Pollard1984]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Finset

namespace Cslib.MachineLearning.PACLearning

/-! ### Double-sample events -/

section Events

variable {Z : Type*}

/-- The ε-net double-sample event: some `g ∈ G` evaluates to `false` on every point of the first
sample and to `true` on at least `k` points of the second sample. -/
def doubleSampleEvent (G : ConceptClass Z Bool) (m k : ℕ) :
    Set ((Fin m → Z) × (Fin m → Z)) :=
  {z | ∃ g ∈ G, (∀ i, g (z.1 i) = false) ∧
    k ≤ (Finset.univ.filter fun i => g (z.2 i) = true).card}

/-- Membership characterization for `doubleSampleEvent`. -/
@[simp, scoped grind =]
theorem mem_doubleSampleEvent_iff {G : ConceptClass Z Bool} {m k : ℕ}
    {z : (Fin m → Z) × (Fin m → Z)} :
    z ∈ doubleSampleEvent G m k ↔
      ∃ g ∈ G, (∀ i, g (z.1 i) = false) ∧
        k ≤ (Finset.univ.filter fun i => g (z.2 i) = true).card :=
  Iff.rfl

/-- The double-sample event of the empty class is empty. -/
@[simp, scoped grind =]
theorem doubleSampleEvent_empty (m k : ℕ) :
    doubleSampleEvent (∅ : ConceptClass Z Bool) m k = ∅ := by
  ext z
  simp

/-- `doubleSampleEvent` is monotone in the concept class and antitone in the threshold `k`. -/
theorem doubleSampleEvent_mono {G G' : ConceptClass Z Bool} (hG : G ⊆ G') {m k k' : ℕ}
    (hk : k' ≤ k) : doubleSampleEvent G m k ⊆ doubleSampleEvent G' m k' := by
  rintro z ⟨g, hg, h1, h2⟩
  exact ⟨g, hG hg, h1, hk.trans h2⟩

/-- The double-sample event distributes over arbitrary unions of concept classes. -/
theorem doubleSampleEvent_iUnion {ι : Sort*} (G : ι → ConceptClass Z Bool) (m k : ℕ) :
    doubleSampleEvent (⋃ i, G i) m k = ⋃ i, doubleSampleEvent (G i) m k := by
  ext z
  simp only [mem_doubleSampleEvent_iff, Set.mem_iUnion]
  exact ⟨fun ⟨g, ⟨i, hg⟩, h1, h2⟩ => ⟨i, g, hg, h1, h2⟩,
    fun ⟨i, g, hg, h1, h2⟩ => ⟨g, ⟨i, hg⟩, h1, h2⟩⟩

/-- The uniform-convergence double-sample gap event: some `g ∈ G` has sample-count difference at
least `m ε / 2` between the two halves of the double sample. -/
def gapEvent (G : ConceptClass Z Bool) (m : ℕ) (ε : ℝ) :
    Set ((Fin m → Z) × (Fin m → Z)) :=
  {z | ∃ g ∈ G, m * ε / 2 ≤
    |((Finset.univ.filter fun i => g (z.1 i) = true).card : ℝ) -
      (Finset.univ.filter fun i => g (z.2 i) = true).card|}

/-- Membership characterization for `gapEvent`. -/
@[simp, scoped grind =]
theorem mem_gapEvent_iff {G : ConceptClass Z Bool} {m : ℕ} {ε : ℝ}
    {z : (Fin m → Z) × (Fin m → Z)} :
    z ∈ gapEvent G m ε ↔
      ∃ g ∈ G, m * ε / 2 ≤
        |((Finset.univ.filter fun i => g (z.1 i) = true).card : ℝ) -
          (Finset.univ.filter fun i => g (z.2 i) = true).card| :=
  Iff.rfl

/-- The gap event of the empty class is empty. -/
@[simp, scoped grind =]
theorem gapEvent_empty (m : ℕ) (ε : ℝ) :
    gapEvent (∅ : ConceptClass Z Bool) m ε = ∅ := by
  ext z
  simp

/-- `gapEvent` is monotone in the concept class and antitone in the gap threshold `ε`. -/
theorem gapEvent_mono {G G' : ConceptClass Z Bool} (hG : G ⊆ G') {m : ℕ} {ε ε' : ℝ}
    (hε : ε' ≤ ε) : gapEvent G m ε ⊆ gapEvent G' m ε' := by
  rintro z ⟨g, hg, hgap⟩
  exact ⟨g, hG hg, le_trans (by gcongr) hgap⟩

/-- The gap event distributes over arbitrary unions of concept classes. -/
theorem gapEvent_iUnion {ι : Sort*} (G : ι → ConceptClass Z Bool) (m : ℕ) (ε : ℝ) :
    gapEvent (⋃ i, G i) m ε = ⋃ i, gapEvent (G i) m ε := by
  ext z
  simp only [mem_gapEvent_iff, Set.mem_iUnion]
  exact ⟨fun ⟨g, ⟨i, hg⟩, hgap⟩ => ⟨i, g, hg, hgap⟩,
    fun ⟨i, g, hg, hgap⟩ => ⟨g, ⟨i, hg⟩, hgap⟩⟩

end Events

/-! ### Measurable double-sample classes -/

section MeasurableDoubleSample

variable {Z : Type*} [MeasurableSpace Z]

/-- A Boolean concept class `G` on a measurable space `Z` has *measurable double-sample events*
if every concept `g ∈ G` is measurable and both `doubleSampleEvent G m k` and `gapEvent G m ε`
are measurable sets in `(Fin m → Z) × (Fin m → Z)` (compare the well-behaved and permissible
classes of [BlumerEhrenfeuchtHausslerWarmuth1989] and [Pollard1984]). -/
structure HasMeasurableDoubleSample (G : ConceptClass Z Bool) : Prop where
  /-- Every concept in `G` is measurable. -/
  measurable : ∀ g ∈ G, Measurable g
  /-- Every ε-net double-sample event is measurable. -/
  measurableSet_doubleSampleEvent : ∀ m k, MeasurableSet (doubleSampleEvent G m k)
  /-- Every uniform-convergence double-sample gap event is measurable. -/
  measurableSet_gapEvent : ∀ m ε, MeasurableSet (gapEvent G m ε)

/-- Fieldwise characterization of `HasMeasurableDoubleSample`. -/
theorem hasMeasurableDoubleSample_iff {G : ConceptClass Z Bool} :
    HasMeasurableDoubleSample G ↔
      (∀ g ∈ G, Measurable g) ∧
      (∀ m k, MeasurableSet (doubleSampleEvent G m k)) ∧
      (∀ m ε, MeasurableSet (gapEvent G m ε)) :=
  ⟨fun h => ⟨h.measurable, h.measurableSet_doubleSampleEvent, h.measurableSet_gapEvent⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The empty concept class has measurable double-sample events. -/
@[simp]
theorem hasMeasurableDoubleSample_empty :
    HasMeasurableDoubleSample (∅ : ConceptClass Z Bool) where
  measurable _ h := (Set.notMem_empty _ h).elim
  measurableSet_doubleSampleEvent m k := by
    rw [doubleSampleEvent_empty]
    exact MeasurableSet.empty
  measurableSet_gapEvent m ε := by
    rw [gapEvent_empty]
    exact MeasurableSet.empty

/-- Measurability of double-sample events is preserved by countable unions of concept classes. -/
theorem hasMeasurableDoubleSample_iUnion {ι : Sort*} [Countable ι] {G : ι → ConceptClass Z Bool}
    (hG : ∀ i, HasMeasurableDoubleSample (G i)) :
    HasMeasurableDoubleSample (⋃ i, G i) where
  measurable g hg := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hg
    exact (hG i).measurable g hi
  measurableSet_doubleSampleEvent m k := by
    rw [doubleSampleEvent_iUnion]
    exact MeasurableSet.iUnion fun i => (hG i).measurableSet_doubleSampleEvent m k
  measurableSet_gapEvent m ε := by
    rw [gapEvent_iUnion]
    exact MeasurableSet.iUnion fun i => (hG i).measurableSet_gapEvent m ε

/-- Measurability of double-sample events is preserved by binary unions. -/
theorem HasMeasurableDoubleSample.union {G₁ G₂ : ConceptClass Z Bool}
    (h₁ : HasMeasurableDoubleSample G₁) (h₂ : HasMeasurableDoubleSample G₂) :
    HasMeasurableDoubleSample (G₁ ∪ G₂) := by
  have hU : G₁ ∪ G₂ = ⋃ b : Bool, bif b then G₁ else G₂ := by
    ext g
    simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true]
    exact or_comm
  rw [hU]
  exact hasMeasurableDoubleSample_iUnion fun b => by cases b <;> assumption

private theorem measurable_append_samples (m : ℕ) :
    Measurable fun z : (Fin m → Z) × (Fin m → Z) => Fin.append z.1 z.2 :=
  measurable_pi_iff.2 <| Fin.addCases
    (fun i => by simpa only [Fin.append_left] using measurable_fst.eval (a := i))
    (fun i => by simpa only [Fin.append_right] using measurable_snd.eval (a := i))

/-- Any double-sample event determined by the realized Boolean labeling on the concatenated `2m`
points is measurable once every restriction fiber of length `2m`
(`{x : Fin (m + m) → Z | w ∈ restriction G x}`) is measurable. -/
theorem measurableSet_doubleSample_of_measurableSet_restriction {G : ConceptClass Z Bool}
    (m : ℕ)
    (hres : ∀ w : Fin (m + m) → Bool, MeasurableSet {x : Fin (m + m) → Z | w ∈ restriction G x})
    (P : (Fin m → Bool) → (Fin m → Bool) → Prop) :
    MeasurableSet {z : (Fin m → Z) × (Fin m → Z) |
      ∃ g ∈ G, P (fun i => g (z.1 i)) (fun i => g (z.2 i))} := by
  have heq : {z : (Fin m → Z) × (Fin m → Z) |
        ∃ g ∈ G, P (fun i => g (z.1 i)) (fun i => g (z.2 i))} =
      ⋃ (w₁ : Fin m → Bool) (w₂ : Fin m → Bool) (_ : P w₁ w₂),
        (fun z : (Fin m → Z) × (Fin m → Z) => Fin.append z.1 z.2) ⁻¹'
          {x : Fin (m + m) → Z | Fin.append w₁ w₂ ∈ restriction G x} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, mem_restriction]
    constructor
    · rintro ⟨g, hg, hP⟩
      refine ⟨fun i => g (z.1 i), fun i => g (z.2 i), hP, g, hg, fun j => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
    · rintro ⟨w₁, w₂, hP, g, hg, hgw⟩
      have h1 : (fun i => g (z.1 i)) = w₁ := funext fun i => by
        simpa only [Fin.append_left] using hgw (Fin.castAdd m i)
      have h2 : (fun i => g (z.2 i)) = w₂ := funext fun i => by
        simpa only [Fin.append_right] using hgw (Fin.natAdd m i)
      exact ⟨g, hg, h1 ▸ h2 ▸ hP⟩
  rw [heq]
  exact MeasurableSet.iUnion fun w₁ => MeasurableSet.iUnion fun w₂ =>
    MeasurableSet.iUnion fun _ =>
      measurable_append_samples m (hres (Fin.append w₁ w₂))

/-- If every `g ∈ G` is measurable and every finite restriction fiber `{x | w ∈ restriction G x}`
is measurable, then `G` has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_of_measurableSet_restriction {G : ConceptClass Z Bool}
    (hm : ∀ g ∈ G, Measurable g)
    (hres : ∀ (N : ℕ) (w : Fin N → Bool), MeasurableSet {x : Fin N → Z | w ∈ restriction G x}) :
    HasMeasurableDoubleSample G where
  measurable := hm
  measurableSet_doubleSampleEvent m k :=
    measurableSet_doubleSample_of_measurableSet_restriction m (hres (m + m))
      (fun w₁ w₂ => (∀ i, w₁ i = false) ∧ k ≤ (Finset.univ.filter fun i => w₂ i = true).card)
  measurableSet_gapEvent m ε :=
    measurableSet_doubleSample_of_measurableSet_restriction m (hres (m + m))
      (fun w₁ w₂ => m * ε / 2 ≤
        |((Finset.univ.filter fun i => w₁ i = true).card : ℝ) -
          (Finset.univ.filter fun i => w₂ i = true).card|)

end MeasurableDoubleSample

/-! ### Countable witness classes -/

section CountableWitness

variable {Z : Type*} [MeasurableSpace Z]

/-- A Boolean concept class `G` has a *countable witness* if every `g ∈ G` is measurable and there
is a countable subclass `G₀ ⊆ G` realizing every finite restriction of `G`. -/
structure HasCountableWitness (G : ConceptClass Z Bool) : Prop where
  /-- Every concept in `G` is measurable. -/
  measurable : ∀ g ∈ G, Measurable g
  /-- A countable subclass realizes every finite tuple's restriction. -/
  exists_countable_restriction :
    ∃ G₀ ⊆ G, G₀.Countable ∧ ∀ (m : ℕ) (x : Fin m → Z), restriction G x ⊆ restriction G₀ x

/-- Fieldwise characterization of `HasCountableWitness`. -/
theorem hasCountableWitness_iff {G : ConceptClass Z Bool} :
    HasCountableWitness G ↔
      (∀ g ∈ G, Measurable g) ∧
      ∃ G₀ ⊆ G, G₀.Countable ∧ ∀ (m : ℕ) (x : Fin m → Z), restriction G x ⊆ restriction G₀ x :=
  ⟨fun h => ⟨h.measurable, h.exists_countable_restriction⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Every finite restriction fiber of a class with a countable witness is measurable. -/
theorem HasCountableWitness.measurableSet_restriction {G : ConceptClass Z Bool}
    (hG : HasCountableWitness G) (N : ℕ) (w : Fin N → Bool) :
    MeasurableSet {x : Fin N → Z | w ∈ restriction G x} := by
  obtain ⟨G₀, hG₀sub, hG₀count, hG₀res⟩ := hG.exists_countable_restriction
  have heq : {x : Fin N → Z | w ∈ restriction G x} =
      ⋃ g ∈ G₀, ⋂ i : Fin N, (fun x : Fin N → Z => g (x i)) ⁻¹' {w i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro hw
      obtain ⟨g, hg, hgw⟩ := mem_restriction.1 (hG₀res N x hw)
      exact ⟨g, hg, hgw⟩
    · rintro ⟨g, hg, hgw⟩
      exact mem_restriction.2 ⟨g, hG₀sub hg, hgw⟩
  rw [heq]
  exact MeasurableSet.biUnion hG₀count fun g hg =>
    MeasurableSet.iInter fun i =>
      ((hG.measurable g (hG₀sub hg)).comp (measurable_pi_apply i)) (measurableSet_singleton (w i))

/-- A class with a countable witness has measurable double-sample events. -/
theorem HasCountableWitness.hasMeasurableDoubleSample {G : ConceptClass Z Bool}
    (hG : HasCountableWitness G) : HasMeasurableDoubleSample G :=
  hasMeasurableDoubleSample_of_measurableSet_restriction hG.measurable hG.measurableSet_restriction

/-- Every countable class of measurable Boolean concepts has a countable witness. -/
theorem hasCountableWitness_of_countable {G : ConceptClass Z Bool} (hGcount : G.Countable)
    (hGmeas : ∀ g ∈ G, Measurable g) : HasCountableWitness G :=
  ⟨hGmeas, ⟨G, subset_rfl, hGcount, fun _ _ => subset_rfl⟩⟩

/-- Every countable class of measurable Boolean concepts has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_of_countable {G : ConceptClass Z Bool} (hGcount : G.Countable)
    (hGmeas : ∀ g ∈ G, Measurable g) : HasMeasurableDoubleSample G :=
  (hasCountableWitness_of_countable hGcount hGmeas).hasMeasurableDoubleSample

/-- On a countable domain with measurable singletons, every Boolean concept class has a countable
witness (even if the class itself is uncountable). -/
theorem hasCountableWitness_of_countable_domain [MeasurableSingletonClass Z] [Countable Z]
    (G : ConceptClass Z Bool) : HasCountableWitness G := by
  classical
  refine ⟨fun g _ => measurable_of_countable g, ?_⟩
  let I := Σ (m : ℕ) (x : Fin m → Z), {v : Fin m → Bool // v ∈ restriction G x}
  let witness : I → Z → Bool := fun idx => (mem_restriction.1 idx.2.2.property).choose
  refine ⟨Set.range witness, ?_, Set.countable_range witness, fun m x v hv => ?_⟩
  · rintro _ ⟨idx, rfl⟩
    exact (mem_restriction.1 idx.2.2.property).choose_spec.1
  · exact mem_restriction.2 ⟨witness ⟨m, x, ⟨v, hv⟩⟩, ⟨⟨m, x, ⟨v, hv⟩⟩, rfl⟩,
      (mem_restriction.1 hv).choose_spec.2⟩

/-- On a countable domain with measurable singletons, every Boolean concept class has measurable
double-sample events. -/
theorem hasMeasurableDoubleSample_of_countable_domain [MeasurableSingletonClass Z] [Countable Z]
    (G : ConceptClass Z Bool) : HasMeasurableDoubleSample G :=
  (hasCountableWitness_of_countable_domain G).hasMeasurableDoubleSample

/-- Countable witnesses transfer from a binary class `C` to its loss class `lossClass C`. -/
theorem HasCountableWitness.lossClass {α : Type*} [MeasurableSpace α] {C : ConceptClass α Bool}
    (hC : HasCountableWitness C) : HasCountableWitness (PACLearning.lossClass C) := by
  obtain ⟨C₀, hC₀sub, hC₀count, hC₀res⟩ := hC.exists_countable_restriction
  have hloss_eq : PACLearning.lossClass C₀ = (fun h p => decide (h p.1 ≠ p.2)) '' C₀ :=
    Set.ext fun _ => mem_lossClass
  refine ⟨?_, PACLearning.lossClass C₀, ?_, hloss_eq ▸ hC₀count.image _, fun m p w hw => ?_⟩
  · intro f hf
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    exact (measurable_of_countable (fun b : Bool × Bool => decide (b.1 ≠ b.2))).comp
      (((hC.measurable h hh).comp measurable_fst).prodMk measurable_snd)
  · intro f hf
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    exact mem_lossClass.2 ⟨h, hC₀sub hh, rfl⟩
  · obtain ⟨f, hf, hpw⟩ := mem_restriction.1 hw
    obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
    obtain ⟨h₀, hh₀, hh₀eq⟩ := mem_restriction.1
      (hC₀res m (fun i => (p i).1) (mem_restriction.2 ⟨h, hh, fun _ => rfl⟩))
    exact mem_restriction.2 ⟨_, mem_lossClass.2 ⟨h₀, hh₀, rfl⟩,
      fun i => by simpa [hh₀eq i] using hpw i⟩

/-- For any label type with measurable equality, the loss class of a countable class of measurable
concepts has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_of_countable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableEq β] [DecidableEq β] {C : ConceptClass α β}
    (hCcount : C.Countable) (hCmeas : ∀ h ∈ C, Measurable h) :
    HasMeasurableDoubleSample (lossClass C) := by
  have hloss_eq : lossClass C = (fun h p => decide (h p.1 ≠ p.2)) '' C :=
    Set.ext fun _ => mem_lossClass
  refine hasMeasurableDoubleSample_of_countable (hloss_eq ▸ hCcount.image _) ?_
  intro f hf
  obtain ⟨h, hh, rfl⟩ := mem_lossClass.1 hf
  refine measurable_to_countable' fun b => ?_
  cases b
  · convert (measurableSet_misclassified (hCmeas h hh)).compl using 1
    ext p
    simp
  · convert measurableSet_misclassified (hCmeas h hh) using 1
    ext p
    simp

/-- Zero-cost compatibility bridge: on a countable domain and label space with measurable
singletons, the loss class of any concept class has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_of_countable_domain {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] [DecidableEq β] (C : ConceptClass α β) :
    HasMeasurableDoubleSample (lossClass C) :=
  hasMeasurableDoubleSample_of_countable_domain (lossClass C)

end CountableWitness

/-! ### σ-compact Carathéodory threshold classes -/

section SigmaCompact

variable {Z : Type*} [MeasurableSpace Z]

/-- A Boolean concept class `G` on an arbitrary measurable space `Z` is a
*σ-compact Carathéodory threshold class* if it is parameterized by a countable union of compact
subsets `K n` of a pseudometric space `Θ`, via finitely many (`p`) real-valued functionals
`Φ t j z` that are continuous on `K n` in `t` and measurable in `z`, combined by a
data-measurable Boolean rule `eval z`.

No topology on `Z` is needed: compactness and separability of each `K n` reduce every finite
strict/non-strict sign pattern to a Borel expression over a countable dense subset `D n ⊆ K n`. -/
def IsSigmaCompactThresholdClass (G : ConceptClass Z Bool) : Prop :=
  ∃ (Θ : Type) (_ : PseudoMetricSpace Θ) (K : ℕ → Set Θ) (p : ℕ)
    (Φ : Θ → Fin p → Z → ℝ) (eval : Z → (Fin p → Bool) → Bool),
    (∀ n, IsCompact (K n)) ∧
    (∀ n j z, ContinuousOn (fun t => Φ t j z) (K n)) ∧
    (∀ t j, Measurable (fun z => Φ t j z)) ∧
    (∀ v, Measurable (fun z => eval z v)) ∧
    G = {g | ∃ n, ∃ t ∈ K n, (fun z => eval z (fun j => decide (0 < Φ t j z))) = g}

/-- Unfolded characterization of `IsSigmaCompactThresholdClass`. -/
theorem isSigmaCompactThresholdClass_iff {G : ConceptClass Z Bool} :
    IsSigmaCompactThresholdClass G ↔
      ∃ (Θ : Type) (_ : PseudoMetricSpace Θ) (K : ℕ → Set Θ) (p : ℕ)
        (Φ : Θ → Fin p → Z → ℝ) (eval : Z → (Fin p → Bool) → Bool),
        (∀ n, IsCompact (K n)) ∧
        (∀ n j z, ContinuousOn (fun t => Φ t j z) (K n)) ∧
        (∀ t j, Measurable (fun z => Φ t j z)) ∧
        (∀ v, Measurable (fun z => eval z v)) ∧
        G = {g | ∃ n, ∃ t ∈ K n, (fun z => eval z (fun j => decide (0 < Φ t j z))) = g} :=
  Iff.rfl

/-- General introduction lemma for `IsSigmaCompactThresholdClass` indexed by any `[Finite ι]`,
allowing multi-threshold classes such as multiclass linear argmax predictors to supply `ι`
directly without reindexing to `Fin p`. -/
theorem isSigmaCompactThresholdClass_of_fintype_thresholds {Θ : Type} {ι : Type*}
    [PseudoMetricSpace Θ] [Finite ι] {G : ConceptClass Z Bool} (K : ℕ → Set Θ) (Φ : Θ → ι → Z → ℝ)
    (eval : Z → (ι → Bool) → Bool) (hK : ∀ n, IsCompact (K n))
    (hcont : ∀ n j z, ContinuousOn (fun t => Φ t j z) (K n))
    (hmeas : ∀ n, ∀ t ∈ K n, ∀ j, Measurable (fun z => Φ t j z))
    (heval : ∀ v, Measurable (fun z => eval z v))
    (hG : G = {g | ∃ n, ∃ t ∈ K n, (fun z => eval z (fun j => decide (0 < Φ t j z))) = g}) :
    IsSigmaCompactThresholdClass G := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ' : Θ → Fin (Fintype.card ι) → Z → ℝ :=
    fun t j z => if ∃ n, t ∈ K n then Φ t (e.symm j) z else 0
  refine ⟨Θ, inferInstance, K, Fintype.card ι, Φ', fun z v => eval z (fun i => v (e i)), hK,
    fun n j z => (hcont n (e.symm j) z).congr fun t ht => ?_,
    fun t j => ?_, fun v => heval (fun i => v (e i)), ?_⟩
  · have hmem : ∃ m, t ∈ K m := ⟨n, ht⟩
    simp only [Φ', hmem, ↓reduceIte]
  · by_cases h : ∃ n, t ∈ K n
    · obtain ⟨n, hn⟩ := h
      have hmem : ∃ m, t ∈ K m := ⟨n, hn⟩
      simpa only [Φ', hmem, ↓reduceIte] using hmeas n t hn (e.symm j)
    · simpa only [Φ', h, ↓reduceIte] using (measurable_const : Measurable fun _ : Z => (0 : ℝ))
  · rw [hG]
    ext g
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun n => exists_congr fun t => and_congr_right fun ht => ?_
    have hmem : ∃ m, t ∈ K m := ⟨n, ht⟩
    simp only [Φ', hmem, ↓reduceIte, Equiv.symm_apply_apply]

/-- Single-threshold introduction lemma for `IsSigmaCompactThresholdClass`: covers classes
`{z ↦ decide (0 < Φ t z) | t ∈ ⋃ n, K n}` directly. -/
theorem isSigmaCompactThresholdClass_of_compact_cover {Θ : Type} [PseudoMetricSpace Θ]
    {G : ConceptClass Z Bool} (K : ℕ → Set Θ) (Φ : Θ → Z → ℝ) (hK : ∀ n, IsCompact (K n))
    (hcont : ∀ n z, ContinuousOn (fun t => Φ t z) (K n))
    (hmeas : ∀ n, ∀ t ∈ K n, Measurable (fun z => Φ t z))
    (hG : G = {g | ∃ n, ∃ t ∈ K n, (fun z => decide (0 < Φ t z)) = g}) :
    IsSigmaCompactThresholdClass G :=
  isSigmaCompactThresholdClass_of_fintype_thresholds (ι := Unit) K (fun t _ z => Φ t z)
    (fun _ v => v ()) hK (fun n _ z => hcont n z) (fun n t ht _ => hmeas n t ht)
    (fun _ => measurable_const) hG

/-- On a compact subset `K` of a pseudometric space with dense subset `D ⊆ K`, a finite family of
continuous functions realizes a strict/non-strict sign pattern `v` at some `t ∈ K` iff there is a
uniform strict margin `1 / (r + 1)` approached within every `1 / (l + 1)` by points of `D`. -/
private theorem exists_mem_compact_signPattern_iff {Θ ι : Type*} [PseudoMetricSpace Θ]
    [Finite ι] {K D : Set Θ} (hK : IsCompact K) (hDK : D ⊆ K) (hKcl : K ⊆ closure D)
    {f : ι → Θ → ℝ} (hf : ∀ i, ContinuousOn (f i) K) (v : ι → Bool) :
    (∃ t ∈ K, ∀ i, decide (0 < f i t) = v i) ↔
      ∃ r : ℕ, ∀ l : ℕ, ∃ t ∈ D, ∀ i,
        if v i then (1 : ℝ) / (r + 1) < f i t else f i t < (1 : ℝ) / (l + 1) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨t, htK, htv⟩
    have hpos : ∀ i : ι, ∃ r : ℕ, v i = true → (1 : ℝ) / (r + 1) < f i t := fun i => by
      cases hvi : v i
      · exact ⟨0, by simp⟩
      · obtain ⟨r, hr⟩ := exists_nat_one_div_lt (of_decide_eq_true (hvi ▸ htv i))
        exact ⟨r, fun _ => hr⟩
    choose r_fn hr_fn using hpos
    refine ⟨Finset.univ.sup r_fn, fun l => ?_⟩
    have hev : ∀ᶠ u in 𝓝[K] t, ∀ i : ι,
        if v i then (1 : ℝ) / ((Finset.univ.sup r_fn : ℕ) + 1) < f i u
        else f i u < (1 : ℝ) / (l + 1) := Filter.eventually_all.2 fun i => by
      cases hvi : v i
      · have hlt : f i t < (1 : ℝ) / (l + 1) :=
          lt_of_le_of_lt (not_lt.1 (decide_eq_false_iff_not.1 (hvi ▸ htv i))) (by positivity)
        simpa only [hvi, Bool.false_eq_true, ↓reduceIte] using
          (hf i t htK).eventually (Iio_mem_nhds hlt)
      · have hle : (r_fn i : ℝ) + 1 ≤ (Finset.univ.sup r_fn : ℕ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 1
        have hlt : (1 : ℝ) / ((Finset.univ.sup r_fn : ℕ) + 1) < f i t :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) (hr_fn i hvi)
        simpa only [hvi, ↓reduceIte] using (hf i t htK).eventually (Ioi_mem_nhds hlt)
    have : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hKcl htK)
    exact (Filter.Eventually.and (p := (· ∈ D)) self_mem_nhdsWithin
      (nhdsWithin_mono t hDK hev)).exists
  · rintro ⟨r, hl⟩
    choose u huD hu using hl
    obtain ⟨t, htK, φ, hφmono, hφtend⟩ := hK.tendsto_subseq fun l => hDK (huD l)
    have hwithin : Tendsto (u ∘ φ) atTop (𝓝[K] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφtend
        (Eventually.of_forall fun k => hDK (huD (φ k)))
    refine ⟨t, htK, fun i => ?_⟩
    have hlim := (hf i t htK).tendsto.comp hwithin
    cases hvi : v i
    · refine decide_eq_false (not_lt.2 (le_of_tendsto_of_tendsto hlim
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun k => ?_)))
      have h2 : (k : ℝ) + 1 ≤ (φ k : ℕ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hφmono.id_le k) 1
      exact le_trans (by simpa [hvi] using hu (φ k) i : f i (u (φ k)) < _).le
        (one_div_le_one_div_of_le (by positivity) h2)
    · exact decide_eq_true (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (r + 1))
        (ge_of_tendsto hlim (Eventually.of_forall fun k =>
          le_of_lt (by simpa [hvi] using hu (φ k) i))))

/-- On a compact subset `K` of a pseudometric space `Θ`, the set of `N`-tuples in `Z` on which
some `t ∈ K` realizes a prescribed finite sign pattern `V` of Carathéodory functionals `Φ` is
Borel measurable on any `MeasurableSpace Z`. -/
theorem measurableSet_compact_signPattern {Θ : Type*} [PseudoMetricSpace Θ] {K : Set Θ}
    (hK : IsCompact K) {p N : ℕ} {Φ : Θ → Fin p → Z → ℝ}
    (hcont : ∀ j z, ContinuousOn (fun t => Φ t j z) K)
    (hmeas : ∀ t ∈ K, ∀ j, Measurable (Φ t j)) (V : Fin N → Fin p → Bool) :
    MeasurableSet {x : Fin N → Z |
      ∃ t ∈ K, ∀ (i : Fin N) (j : Fin p), decide (0 < Φ t j (x i)) = V i j} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : TopologicalSpace.SeparableSpace K :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨D, hDcount, hDK, hKcl⟩ := TopologicalSpace.exists_countable_dense_subset K
  have heq : {x : Fin N → Z |
        ∃ t ∈ K, ∀ (i : Fin N) (j : Fin p), decide (0 < Φ t j (x i)) = V i j} =
      ⋃ r : ℕ, ⋂ l : ℕ, ⋃ t ∈ D, ⋂ ij : Fin N × Fin p,
        {x : Fin N → Z |
          if V ij.1 ij.2 then (1 : ℝ) / (r + 1) < Φ t ij.2 (x ij.1)
          else Φ t ij.2 (x ij.1) < (1 : ℝ) / (l + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Prod.forall, exists_prop]
    simpa only [Prod.forall] using exists_mem_compact_signPattern_iff (ι := Fin N × Fin p)
      hK hDK hKcl (f := fun ij t => Φ t ij.2 (x ij.1))
      (fun ij => hcont ij.2 (x ij.1)) (fun ij => V ij.1 ij.2)
  rw [heq]
  refine MeasurableSet.iUnion fun r => MeasurableSet.iInter fun l =>
    MeasurableSet.biUnion hDcount fun t ht => MeasurableSet.iInter fun ij => ?_
  have hcoord : Measurable fun x : Fin N → Z => Φ t ij.2 (x ij.1) :=
    (hmeas t (hDK ht) ij.2).comp (measurable_pi_apply ij.1)
  cases V ij.1 ij.2
  · exact hcoord measurableSet_Iio
  · exact hcoord measurableSet_Ioi

/-- Every concept in a σ-compact Carathéodory threshold class is measurable. -/
theorem IsSigmaCompactThresholdClass.measurable {G : ConceptClass Z Bool}
    (hG : IsSigmaCompactThresholdClass G) : ∀ g ∈ G, Measurable g := by
  obtain ⟨Θ, _, K, p, Φ, eval, _, _, hmeas, heval, rfl⟩ := hG
  rintro _ ⟨n, t, -, rfl⟩
  refine measurable_to_countable' fun b => ?_
  have heq : (fun z => eval z (fun j => decide (0 < Φ t j z))) ⁻¹' {b} =
      ⋃ v : Fin p → Bool,
        ((fun z => eval z v) ⁻¹' {b}) ∩
        ⋂ j : Fin p, {z | decide (0 < Φ t j z) = v j} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun j => decide (0 < Φ t j z), h, fun _ => rfl⟩,
      fun ⟨v, hv, hzv⟩ => by simpa [funext hzv] using hv⟩
  rw [heq]
  refine MeasurableSet.iUnion fun v => (heval v (measurableSet_singleton b)).inter ?_
  refine MeasurableSet.iInter fun j => ?_
  cases h : v j
  · convert (hmeas t j) (measurableSet_Iic (a := (0 : ℝ))) using 1
    ext z
    simp [not_lt]
  · convert (hmeas t j) (measurableSet_Ioi (a := (0 : ℝ))) using 1
    ext z
    simp

/-- Every finite restriction fiber `{x | w ∈ restriction G x}` of a σ-compact Carathéodory
threshold class is Borel measurable on any `MeasurableSpace Z`. -/
theorem IsSigmaCompactThresholdClass.measurableSet_restriction {G : ConceptClass Z Bool}
    (hG : IsSigmaCompactThresholdClass G) (N : ℕ) (w : Fin N → Bool) :
    MeasurableSet {x : Fin N → Z | w ∈ restriction G x} := by
  obtain ⟨Θ, _, K, p, Φ, eval, hK, hcont, hmeas, heval, rfl⟩ := hG
  have hdecomp : {x : Fin N → Z |
        w ∈ restriction {g | ∃ n, ∃ t ∈ K n,
          (fun z => eval z (fun j => decide (0 < Φ t j z))) = g} x} =
      ⋃ (n : ℕ) (V : Fin N → Fin p → Bool),
        (⋂ i : Fin N, (fun x : Fin N → Z => eval (x i) (V i)) ⁻¹' {w i}) ∩
        {x : Fin N → Z | ∃ t ∈ K n, ∀ i j, decide (0 < Φ t j (x i)) = V i j} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_restriction, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨n, t, ht, rfl⟩, hxw⟩
      exact ⟨n, fun i j => decide (0 < Φ t j (x i)), hxw, t, ht, fun _ _ => rfl⟩
    · rintro ⟨n, V, hVw, t, ht, htV⟩
      refine ⟨_, ⟨n, t, ht, rfl⟩, fun i => ?_⟩
      simpa [funext (htV i)] using hVw i
  rw [hdecomp]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun V =>
    (MeasurableSet.iInter fun i =>
      ((heval (V i)).comp (measurable_pi_apply i)) (measurableSet_singleton (w i))).inter
      (measurableSet_compact_signPattern (hK n) (hcont n) (fun t _ j => hmeas t j) V)

/-- Every σ-compact Carathéodory threshold class has measurable double-sample events on an
arbitrary `MeasurableSpace Z`. -/
theorem IsSigmaCompactThresholdClass.hasMeasurableDoubleSample {G : ConceptClass Z Bool}
    (hG : IsSigmaCompactThresholdClass G) : HasMeasurableDoubleSample G :=
  hasMeasurableDoubleSample_of_measurableSet_restriction hG.measurable hG.measurableSet_restriction

/-- Being a σ-compact Carathéodory threshold class transfers from a binary concept class `C` to
its loss class `lossClass C`. -/
theorem IsSigmaCompactThresholdClass.lossClass {α : Type*} [MeasurableSpace α]
    {C : ConceptClass α Bool} (hC : IsSigmaCompactThresholdClass C) :
    IsSigmaCompactThresholdClass (PACLearning.lossClass C) := by
  obtain ⟨Θ, _, K, p, Φ, eval, hK, hcont, hmeas, heval, rfl⟩ := hC
  refine ⟨Θ, inferInstance, K, p, fun t j q => Φ t j q.1, fun q v => decide (eval q.1 v ≠ q.2),
    hK, fun n j q => hcont n j q.1, fun t j => (hmeas t j).comp measurable_fst, fun v => ?_, ?_⟩
  · exact (measurable_of_countable (fun b : Bool × Bool => decide (b.1 ≠ b.2))).comp
      (((heval v).comp measurable_fst).prodMk measurable_snd)
  · ext f
    simp only [mem_lossClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨n, t, ht, rfl⟩, rfl⟩
      exact ⟨n, t, ht, rfl⟩
    · rintro ⟨n, t, ht, rfl⟩
      exact ⟨_, ⟨n, t, ht, rfl⟩, rfl⟩

end SigmaCompact

/-! ### Finite-dimensional linear families and halfspaces -/

section Halfspaces

/-- Every finite-dimensional linear positivity class `positivityClass Φ` whose functionals are
measurable is a σ-compact Carathéodory threshold class on any `MeasurableSpace α`. -/
theorem isSigmaCompactThresholdClass_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    IsSigmaCompactThresholdClass (positivityClass Φ) := by
  let b := Module.finBasis ℝ V
  let d := Module.finrank ℝ V
  refine isSigmaCompactThresholdClass_of_compact_cover (Θ := Fin d → ℝ)
    (fun n => Metric.closedBall (0 : Fin d → ℝ) (n : ℝ))
    (fun t x => Φ (b.equivFun.symm t) x)
    (fun n => isCompact_closedBall _ _)
    (fun _ x => ?_)
    (fun _ _ _ => hΦ _)
    ?_
  · have hlin : (fun t : Fin d → ℝ => Φ (b.equivFun.symm t) x) =
        fun t => ∑ k : Fin d, t k * Φ (b k) x := by
      ext t
      have hrepr : b.equivFun.symm t = ∑ k : Fin d, t k • b k := b.equivFun_symm_apply t
      rw [hrepr, map_sum]
      simp
    rw [hlin]
    exact (by fun_prop : Continuous fun t : Fin d → ℝ => ∑ k : Fin d, t k * Φ (b k) x).continuousOn
  · ext c
    simp only [mem_positivityClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (dist (b.equivFun v) 0)
      refine ⟨n, b.equivFun v, Metric.mem_closedBall.2 hn, ?_⟩
      simp
    · rintro ⟨_, t, -, rfl⟩
      exact ⟨b.equivFun.symm t, rfl⟩

/-- Every finite-dimensional linear positivity class with measurable functionals has measurable
double-sample events. -/
theorem hasMeasurableDoubleSample_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    HasMeasurableDoubleSample (positivityClass Φ) :=
  (isSigmaCompactThresholdClass_positivityClass Φ hΦ).hasMeasurableDoubleSample

/-- The loss class of a finite-dimensional linear positivity class with measurable functionals has
measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    HasMeasurableDoubleSample (lossClass (positivityClass Φ)) :=
  (isSigmaCompactThresholdClass_positivityClass Φ hΦ).lossClass.hasMeasurableDoubleSample

/-- Homogeneous halfspaces in `Fin d → ℝ` form a σ-compact Carathéodory threshold class. -/
theorem isSigmaCompactThresholdClass_homogeneousHalfspaces (d : ℕ) :
    IsSigmaCompactThresholdClass (homogeneousHalfspaces d) := by
  rw [homogeneousHalfspaces_eq_positivityClass]
  refine isSigmaCompactThresholdClass_positivityClass (homogeneousForm d) fun w => ?_
  have hcont : Continuous (fun x : Fin d → ℝ => w ⬝ᵥ x) := by
    change Continuous fun x : Fin d → ℝ => ∑ k : Fin d, w k * x k
    fun_prop
  have heq : homogeneousForm d w = fun x : Fin d → ℝ => w ⬝ᵥ x :=
    funext (homogeneousForm_apply w)
  exact heq ▸ hcont.measurable

/-- Affine halfspaces in `Fin d → ℝ` form a σ-compact Carathéodory threshold class. -/
theorem isSigmaCompactThresholdClass_affineHalfspaces (d : ℕ) :
    IsSigmaCompactThresholdClass (affineHalfspaces d) := by
  rw [affineHalfspaces_eq_positivityClass]
  refine isSigmaCompactThresholdClass_positivityClass (affineForm d) fun p => ?_
  have hcont : Continuous (fun x : Fin d → ℝ => p.1 ⬝ᵥ x + p.2) := by
    change Continuous fun x : Fin d → ℝ => (∑ k : Fin d, p.1 k * x k) + p.2
    fun_prop
  have heq : affineForm d p = fun x : Fin d → ℝ => p.1 ⬝ᵥ x + p.2 :=
    funext (affineForm_apply p)
  exact heq ▸ hcont.measurable

/-- Homogeneous halfspaces in `Fin d → ℝ` have measurable double-sample events. -/
theorem hasMeasurableDoubleSample_homogeneousHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (homogeneousHalfspaces d) :=
  (isSigmaCompactThresholdClass_homogeneousHalfspaces d).hasMeasurableDoubleSample

/-- The loss class of homogeneous halfspaces in `Fin d → ℝ` has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (lossClass (homogeneousHalfspaces d)) :=
  (isSigmaCompactThresholdClass_homogeneousHalfspaces d).lossClass.hasMeasurableDoubleSample

/-- Affine halfspaces in `Fin d → ℝ` have measurable double-sample events. -/
theorem hasMeasurableDoubleSample_affineHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (affineHalfspaces d) :=
  (isSigmaCompactThresholdClass_affineHalfspaces d).hasMeasurableDoubleSample

/-- The loss class of affine halfspaces in `Fin d → ℝ` has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_affineHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (lossClass (affineHalfspaces d)) :=
  (isSigmaCompactThresholdClass_affineHalfspaces d).lossClass.hasMeasurableDoubleSample

/-! ### Inline non-vacuity and separation witnesses -/

/-- Separation witness: `homogeneousHalfspaces 2` on `ℝ²` is a σ-compact Carathéodory threshold
class (hence has measurable double-sample events) yet fails `HasCountableWitness`, because every
real slope `r : ℝ` forces a distinct weight ray `(r, -1)` on the triple
`((1, r), (-1, -r), (r, -1))`. -/
private example :
    IsSigmaCompactThresholdClass (homogeneousHalfspaces 2) ∧
    ¬ HasCountableWitness (homogeneousHalfspaces 2) := by
  refine ⟨isSigmaCompactThresholdClass_homogeneousHalfspaces 2, fun hcw => ?_⟩
  obtain ⟨G₀, hG₀sub, hG₀count, hG₀res⟩ := hcw.exists_countable_restriction
  let x : ℝ → Fin 3 → Fin 2 → ℝ := fun r i =>
    match i with
    | 0 => ![1, r]
    | 1 => ![-1, -r]
    | 2 => ![r, -1]
  let pat : Fin 3 → Bool := ![false, false, true]
  have hreal (r : ℝ) : ∃ g ∈ G₀, ∀ i, g (x r i) = pat i := by
    refine mem_restriction.1 (hG₀res 3 (x r) (mem_restriction.2 ?_))
    refine ⟨_, mem_homogeneousHalfspaces.2 ⟨![r, -1], rfl⟩, fun i => ?_⟩
    fin_cases i
    · simp [x, pat, dotProduct, Fin.sum_univ_two]
    · simp [x, pat, dotProduct, Fin.sum_univ_two]
    · have hpos : (0 : ℝ) < r * r + 1 := by nlinarith
      simp [x, pat, dotProduct, Fin.sum_univ_two, hpos]
  choose f hfG₀ hfpat using hreal
  have hinj : Function.Injective f := fun r₁ r₂ heq => by
    obtain ⟨w, hw⟩ := mem_homogeneousHalfspaces.1 (hG₀sub (hfG₀ r₁))
    have h1 := hfpat r₁
    have h2 := heq ▸ hfpat r₂
    have hzero (r : ℝ) (hr : ∀ i, f r₁ (x r i) = pat i) :
        w 0 + w 1 * r = 0 ∧ w 1 < 0 := by
      have p0 : w 0 + w 1 * r ≤ 0 := by
        have h0 := hr 0
        rw [← hw] at h0
        simpa [x, pat, dotProduct, Fin.sum_univ_two, not_lt] using h0
      have p1 : -(w 0 + w 1 * r) ≤ 0 := by
        have h1 := hr 1
        rw [← hw] at h1
        have h' : w 0 * (-1) + w 1 * (-r) ≤ 0 := by
          simpa [x, pat, dotProduct, Fin.sum_univ_two, not_lt] using h1
        linarith
      have hsum : w 0 + w 1 * r = 0 := by linarith
      have p2 : 0 < w 0 * r - w 1 := by
        have h2 := hr 2
        rw [← hw] at h2
        have h' : 0 < w 0 * r + w 1 * (-1) := by
          simpa [x, pat, dotProduct, Fin.sum_univ_two] using h2
        linarith
      have hw0 : w 0 = -(w 1 * r) := by linarith
      rw [hw0] at p2
      exact ⟨hsum, by nlinarith [sq_nonneg r]⟩
    obtain ⟨hz1, hw1⟩ := hzero r₁ h1
    obtain ⟨hz2, _⟩ := hzero r₂ h2
    have hmul : w 1 * (r₁ - r₂) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hw1.ne)
  have : Countable G₀ := hG₀count.to_subtype
  exact not_countable (Function.Injective.countable (f := fun r => (⟨f r, hfG₀ r⟩ : G₀))
    fun r₁ r₂ h => hinj (congrArg Subtype.val h))

end Halfspaces

end Cslib.MachineLearning.PACLearning
