/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.NatarajanAgnostic
public import CslibFrontier.MachineLearning.PACLearning.NatarajanDimension
public import CslibFrontier.MachineLearning.PACLearning.NatarajanUpperBound
public import CslibFrontier.MachineLearning.PACLearning.Permissible
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import CslibFrontier.MachineLearning.PACLearning.Halfspaces
import CslibFrontier.MachineLearning.PACLearning.NatarajanLowerBound
import Mathlib.Analysis.Real.Cardinality -- shake: keep
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Multiclass linear argmax predictors, Natarajan dimension, and uncountable PAC learning

This module formalizes multiclass linear argmax predictor classes `H_Ψ`, proves their Natarajan
dimension bounds [ShalevShwartzBenDavid2014, Theorem 29.7 and Corollary 29.8], establishes Borel
Carathéodory σ-compact permissibility (`Permissible.lean`) for their loss classes on arbitrary
measurable spaces, and combines these with the measurable multiclass upper bounds and fundamental
theorem (`NatarajanUpperBound.lean`, `NatarajanAgnostic.lean`, `NatarajanLowerBound.lean`) to
derive unconditional multiclass PAC learnability and sample-complexity bounds on uncountable
Euclidean domains `Fin n → ℝ`.

Given a finite nonempty linearly ordered label space `β`, `argmaxScore s` picks the smallest label
maximizing `s : β → ℝ` (deterministic least-index tie-breaking). A label `y` equals `argmaxScore s`
iff `s z < s y` for all `z < y` and `s z ≤ s y` for all `y < z` (`argmaxScore_eq_iff_sub`). This
single characterization drives both main results:

1. **Natarajan dimension of linear argmax classes** ([ShalevShwartzBenDavid2014, Theorem 29.7,
   p. 406]): orienting any Natarajan shattering witness `(f₀, f₁)` on `W` so `g₀ x < g₁ x` gives
   `h_v x = g₁ x → 0 < Φ v x (g₁ x) - Φ v x (g₀ x)` and `h_v x = g₀ x → ¬ (0 < ...)`, reducing
   directly to `Halfspaces.card_le_finrank_of_setShatters_positivityClass` to prove
   `natarajanDim (linearArgmaxClass Φ) ≤ finrank ℝ V` and
   `natarajanDim (multiclassLinearClass Ψ) ≤ d`.
2. **Multi-vector linear predictors on `ℝ^n`** ([ShalevShwartzBenDavid2014, Corollary 29.8,
   p. 406]): for `multiVectorLinearClass n β` (`x ↦ argmax_y (w y ⬝ᵥ x)`), translation invariance
   of `argmaxScore` sharpens the upper bound from `n * card β` to `n * (card β - 1)`, and an
   explicit axis-wise piecewise-linear envelope shatters `(card β - 1) * (n - 1)` points.
3. **Borel Carathéodory permissibility on any `MeasurableSpace α`:** `argmaxScore_eq_iff_sub`
   expresses `lossClass (linearArgmaxClass Φ)` as a finite Boolean combination of strict and
   non-strict pairwise linear score comparisons, yielding `IsSigmaCompactThresholdClass` and
   `HasMeasurableDoubleSample` via `Permissible.isSigmaCompactThresholdClass_of_fintype_thresholds`
   with zero topology on `α` and zero Suslin/Choquet machinery.

## Main definitions

* `argmaxScore s`: deterministic least-index maximizer of `s : β → ℝ`.
* `linearArgmaxClass Φ`: multiclass linear argmax predictors for a linear scoring map
  `Φ : V →ₗ[ℝ] α → β → ℝ`.
* `featureScoreMap Ψ`, `multiclassLinearClass Ψ`: the class `H_Ψ` for a class-sensitive feature
  map `Ψ : α → β → (Fin d → ℝ)`.
* `multiVectorScoreMap n β`, `multiVectorLinearClass n β`: multi-vector linear predictors on
  `Fin n → ℝ`.

## Main results

* `le_argmaxScore`, `lt_argmaxScore_of_lt`, `argmaxScore_eq_iff`, `argmaxScore_eq_of_lt`,
  `argmaxScore_eq_iff_sub`, `argmaxScore_sub_const`: client API for `argmaxScore`.
* `card_le_finrank_of_natarajanShatters_linearArgmaxClass`, `natarajanDim_linearArgmaxClass_le`,
  `hasFiniteNatarajanDim_linearArgmaxClass`, `natarajanDim_multiclassLinearClass_le`,
  `hasFiniteNatarajanDim_multiclassLinearClass`: [ShalevShwartzBenDavid2014, Theorem 29.7].
* `natarajanDim_multiVectorLinearClass_le`, `le_natarajanDim_multiVectorLinearClass`,
  `natarajanDim_multiVectorLinearClass_bounds`: [ShalevShwartzBenDavid2014, Corollary 29.8] (with
  sharpened `n * (k - 1)` upper bound).
* `isSigmaCompactThresholdClass_lossClass_linearArgmaxClass`,
  `hasMeasurableDoubleSample_lossClass_linearArgmaxClass`,
  `hasMeasurableDoubleSample_lossClass_multiclassLinearClass`,
  `hasMeasurableDoubleSample_lossClass_multiVectorLinearClass`: Borel permissibility for multiclass
  linear argmax loss classes on arbitrary measurable spaces.
* `hasUniformConvergence_univ_linearArgmaxClass`, `isPACLearnable_univ_linearArgmaxClass`,
  `sampleComplexity_realizable_linearArgmaxClass_le`, `sampleComplexity_univ_linearArgmaxClass_le`,
  `hasUniformConvergence_univ_multiclassLinearClass`, `isPACLearnable_univ_multiclassLinearClass`,
  `sampleComplexity_realizable_multiclassLinearClass_le`,
  `sampleComplexity_univ_multiclassLinearClass_le`,
  `hasUniformConvergence_univ_multiVectorLinearClass`, `isPACLearnable_univ_multiVectorLinearClass`,
  `sampleComplexity_realizable_multiVectorLinearClass_le`,
  `sampleComplexity_univ_multiVectorLinearClass_le`: uncountable multiclass uniform convergence,
  PAC learnability, and sample-complexity bounds.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Section 29.3, Theorems 29.3 and 29.7, Corollary 29.8
* [A. Blumer, A. Ehrenfeucht, D. Haussler, M. K. Warmuth, *Learnability and the
  Vapnik-Chervonenkis Dimension*][BlumerEhrenfeuchtHausslerWarmuth1989]
* Directly imports `CslibFrontier/MachineLearning/PACLearning/NatarajanLowerBound.lean`
  (co-authored by Karn Seth).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

/-! ### Deterministic least-index `argmaxScore` -/

section ArgmaxScore

variable {β : Type*} [Fintype β] [Nonempty β] [LinearOrder β]

/-- Deterministic least-index maximizer of a score vector `s : β → ℝ`: the smallest label in `β`
attaining the maximum score. -/
noncomputable def argmaxScore (s : β → ℝ) : β :=
  open Classical in
  (Finset.univ.filter fun y => ∀ z : β, s z ≤ s y).min'
    (let ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
     ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, fun z => hy z (Finset.mem_univ z)⟩⟩)

/-- Every label has score at most that of `argmaxScore s`. -/
theorem le_argmaxScore (s : β → ℝ) (z : β) : s z ≤ s (argmaxScore s) := by
  classical
  have hmem : argmaxScore s ∈ Finset.univ.filter fun y : β => ∀ w : β, s w ≤ s y :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.1 hmem).2 z

/-- Any label strictly smaller than `argmaxScore s` has strictly smaller score. -/
theorem lt_argmaxScore_of_lt {s : β → ℝ} {z : β} (hz : z < argmaxScore s) :
    s z < s (argmaxScore s) := by
  classical
  refine lt_of_not_ge fun hge => not_le_of_gt hz ?_
  unfold argmaxScore
  exact Finset.min'_le _ z (Finset.mem_filter.2 ⟨Finset.mem_univ z,
    fun w => (le_argmaxScore s w).trans hge⟩)

/-- Exact characterization of `argmaxScore s`: `y` maximizes `s` and strictly beats every smaller
label. -/
theorem argmaxScore_eq_iff {s : β → ℝ} {y : β} :
    argmaxScore s = y ↔ (∀ z : β, s z ≤ s y) ∧ ∀ z : β, z < y → s z < s y := by
  classical
  constructor
  · rintro rfl
    exact ⟨le_argmaxScore s, fun _ hz => lt_argmaxScore_of_lt hz⟩
  · rintro ⟨hmax, hlt⟩
    unfold argmaxScore
    refine le_antisymm
      (Finset.min'_le _ y (Finset.mem_filter.2 ⟨Finset.mem_univ y, hmax⟩))
      (Finset.le_min' _ _ _ fun u hu => le_of_not_gt fun huy => ?_)
    exact not_le_of_gt (hlt u huy) ((Finset.mem_filter.1 hu).2 y)

/-- A strict unique maximizer equals `argmaxScore s`. -/
theorem argmaxScore_eq_of_lt {s : β → ℝ} {y : β} (hy : ∀ z : β, z ≠ y → s z < s y) :
    argmaxScore s = y :=
  argmaxScore_eq_iff.2 ⟨fun z => by
    rcases eq_or_ne z y with rfl | hne
    · exact le_rfl
    · exact (hy z hne).le,
    fun z hz => hy z hz.ne⟩

/-- Strict/non-strict difference-sign characterization of `argmaxScore s`: `argmaxScore s = y` iff
`0 < s y - s z` for every `z < y` and `¬ (0 < s z - s y)` for every `y < z`. -/
theorem argmaxScore_eq_iff_sub {s : β → ℝ} {y : β} :
    argmaxScore s = y ↔
      ∀ z : β, (z < y → 0 < s y - s z) ∧ (y < z → ¬ (0 < s z - s y)) := by
  rw [argmaxScore_eq_iff]
  constructor
  · rintro ⟨hmax, hlt⟩ z
    exact ⟨fun hz => sub_pos.2 (hlt z hz), fun _ => not_lt.2 (sub_nonpos.2 (hmax z))⟩
  · intro h
    refine ⟨fun z => ?_, fun z hz => sub_pos.1 ((h z).1 hz)⟩
    rcases lt_trichotomy z y with hlt | rfl | hgt
    · exact (sub_pos.1 ((h z).1 hlt)).le
    · exact le_rfl
    · exact sub_nonpos.1 (not_lt.1 ((h z).2 hgt))

/-- Subtracting a constant from every label's score preserves `argmaxScore`. -/
@[simp]
theorem argmaxScore_sub_const (s : β → ℝ) (c : ℝ) :
    argmaxScore (fun y => s y - c) = argmaxScore s :=
  argmaxScore_eq_iff.2 ⟨fun z => sub_le_sub_right (le_argmaxScore s z) c,
    fun _ hz => sub_lt_sub_right (lt_argmaxScore_of_lt hz) c⟩

end ArgmaxScore

/-! ### Multiclass linear argmax classes and Theorem 29.7 -/

section LinearArgmax

variable {α β V : Type*} [Fintype β] [Nonempty β] [LinearOrder β] [AddCommGroup V] [Module ℝ V]

/-- The **linear argmax multiclass concept class** of a real-linear scoring family
`Φ : V →ₗ[ℝ] α → β → ℝ`: the predictors `x ↦ argmaxScore (Φ v x)` for `v : V`. -/
noncomputable def linearArgmaxClass (Φ : V →ₗ[ℝ] α → β → ℝ) : ConceptClass α β :=
  Set.range fun v x => argmaxScore (Φ v x)

/-- Membership characterization for `linearArgmaxClass`. -/
@[simp, scoped grind =]
theorem mem_linearArgmaxClass {Φ : V →ₗ[ℝ] α → β → ℝ} {c : α → β} :
    c ∈ linearArgmaxClass Φ ↔ ∃ v : V, (fun x => argmaxScore (Φ v x)) = c :=
  Iff.rfl

/-- **Theorem 29.7 (general linear form)** [ShalevShwartzBenDavid2014, Section 29.3, p. 406]:
no finite set of more than `finrank ℝ V` points is N-shattered by `linearArgmaxClass Φ`. -/
theorem card_le_finrank_of_natarajanShatters_linearArgmaxClass [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → β → ℝ) {W : Finset α} (hW : NatarajanShatters (linearArgmaxClass Φ) ↑W) :
    W.card ≤ Module.finrank ℝ V := by
  classical
  obtain ⟨f₀, f₁, hne, hshat⟩ := hW
  let g₀ : α → β := fun x => min (f₀ x) (f₁ x)
  let g₁ : α → β := fun x => max (f₀ x) (f₁ x)
  have hlt : ∀ x ∈ W, g₀ x < g₁ x := fun x hx => by
    rcases lt_or_gt_of_ne (hne x hx) with h | h
    · simpa [g₀, g₁, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [g₀, g₁, min_eq_right h.le, max_eq_left h.le] using h
  let Δ : V →ₗ[ℝ] α → ℝ :=
    { toFun := fun v x => Φ v x (g₁ x) - Φ v x (g₀ x)
      map_add' := fun u v => funext fun x => by
        simp only [map_add, Pi.add_apply]
        ring
      map_smul' := fun r v => funext fun x => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine card_le_finrank_of_setShatters_positivityClass Δ fun B hBW => ?_
  let B' : Set α := {x ∈ (↑W : Set α) | (x ∈ B ∧ f₁ x < f₀ x) ∨ (x ∉ B ∧ f₀ x < f₁ x)}
  obtain ⟨_, ⟨v, rfl⟩, h₀, h₁⟩ := hshat B' (fun _ hx => hx.1)
  refine ⟨_, mem_positivityClass.2 ⟨v, rfl⟩, Set.ext fun x => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
    Finset.mem_coe]
  constructor
  · rintro ⟨hpos, hxW⟩
    by_contra hxB
    have hval : argmaxScore (Φ v x) = g₀ x := by
      rcases lt_or_gt_of_ne (hne x hxW) with h | h
      · simpa [g₀, min_eq_left h.le] using h₀ x ⟨hxW, Or.inr ⟨hxB, h⟩⟩
      · simpa [g₀, min_eq_right h.le] using h₁ x ⟨hxW, fun h' => by
          rcases h'.2 with ⟨hB, _⟩ | ⟨_, hlt'⟩
          · exact hxB hB
          · exact not_lt_of_gt h hlt'⟩
    have hle : Φ v x (g₁ x) ≤ Φ v x (g₀ x) := (argmaxScore_eq_iff.1 hval).1 (g₁ x)
    exact not_le_of_gt (sub_pos.1 hpos) hle
  · intro hxB
    have hxW : x ∈ W := hBW hxB
    have hval : argmaxScore (Φ v x) = g₁ x := by
      rcases lt_or_gt_of_ne (hne x hxW) with h | h
      · simpa [g₁, max_eq_right h.le] using h₁ x ⟨hxW, fun h' => by
          rcases h'.2 with ⟨_, hlt'⟩ | ⟨hnB, _⟩
          · exact not_lt_of_gt h hlt'
          · exact hnB hxB⟩
      · simpa [g₁, max_eq_left h.le] using h₀ x ⟨hxW, Or.inl ⟨hxB, h⟩⟩
    exact ⟨sub_pos.2 ((argmaxScore_eq_iff.1 hval).2 (g₀ x) (hlt x hxW)), hxW⟩

/-- The Natarajan dimension of a finite-dimensional linear argmax class is at most
`finrank ℝ V` [ShalevShwartzBenDavid2014, Theorem 29.7]. -/
theorem natarajanDim_linearArgmaxClass_le [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → β → ℝ) :
    natarajanDim (linearArgmaxClass Φ) ≤ Module.finrank ℝ V :=
  natarajanDim_le_iff.2 fun _ hW =>
    Nat.cast_le.2 (card_le_finrank_of_natarajanShatters_linearArgmaxClass Φ hW)

scoped grind_pattern natarajanDim_linearArgmaxClass_le => natarajanDim (linearArgmaxClass Φ)

/-- Every finite-dimensional linear argmax class has finite Natarajan dimension. -/
theorem hasFiniteNatarajanDim_linearArgmaxClass [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → β → ℝ) :
    HasFiniteNatarajanDim (linearArgmaxClass Φ) :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (natarajanDim_linearArgmaxClass_le Φ)

end LinearArgmax

section FeatureScore

variable {α β : Type*}

/-- The linear scoring family `w ↦ (x, y) ↦ w ⬝ᵥ Ψ x y` induced by a class-sensitive feature map
`Ψ : α → β → (Fin d → ℝ)` [ShalevShwartzBenDavid2014, Section 29.3]. -/
noncomputable def featureScoreMap {d : ℕ} (Ψ : α → β → (Fin d → ℝ)) :
    (Fin d → ℝ) →ₗ[ℝ] α → β → ℝ where
  toFun w x y := w ⬝ᵥ Ψ x y
  map_add' _ _ := funext fun _ => funext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => smul_dotProduct _ _ _

/-- Evaluation lemma for `featureScoreMap`. -/
@[simp, scoped grind =]
theorem featureScoreMap_apply {d : ℕ} (Ψ : α → β → (Fin d → ℝ)) (w : Fin d → ℝ) (x : α) (y : β) :
    featureScoreMap Ψ w x y = w ⬝ᵥ Ψ x y := by
  simp [featureScoreMap]

/-- The **multiclass linear argmax predictor class** `H_Ψ` associated to a class-sensitive feature
map `Ψ : α → β → (Fin d → ℝ)` [ShalevShwartzBenDavid2014, Section 29.3, Theorem 29.7]. -/
noncomputable def multiclassLinearClass [Fintype β] [Nonempty β] [LinearOrder β] {d : ℕ}
    (Ψ : α → β → (Fin d → ℝ)) : ConceptClass α β :=
  linearArgmaxClass (featureScoreMap Ψ)

/-- Membership characterization for `multiclassLinearClass`. -/
@[simp, scoped grind =]
theorem mem_multiclassLinearClass [Fintype β] [Nonempty β] [LinearOrder β] {d : ℕ}
    {Ψ : α → β → (Fin d → ℝ)} {c : α → β} :
    c ∈ multiclassLinearClass Ψ ↔
      ∃ w : Fin d → ℝ, (fun x => argmaxScore (fun y => w ⬝ᵥ Ψ x y)) = c := by
  simp only [multiclassLinearClass, mem_linearArgmaxClass]
  refine exists_congr fun w => ?_
  have heq : ∀ x, featureScoreMap Ψ w x = fun y => w ⬝ᵥ Ψ x y :=
    fun x => funext (featureScoreMap_apply Ψ w x)
  simp only [heq]

/-- **Theorem 29.7** [ShalevShwartzBenDavid2014, p. 406]: the Natarajan dimension of the multiclass
linear predictor class `H_Ψ` for a `d`-dimensional class-sensitive feature map `Ψ` is at most
`d`. -/
theorem natarajanDim_multiclassLinearClass_le [Fintype β] [Nonempty β] [LinearOrder β] {d : ℕ}
    (Ψ : α → β → (Fin d → ℝ)) :
    natarajanDim (multiclassLinearClass Ψ) ≤ d := by
  simpa only [multiclassLinearClass, Module.finrank_fin_fun] using
    natarajanDim_linearArgmaxClass_le (featureScoreMap Ψ)

scoped grind_pattern natarajanDim_multiclassLinearClass_le =>
  natarajanDim (multiclassLinearClass Ψ)

/-- Every `d`-dimensional multiclass linear predictor class `H_Ψ` has finite Natarajan
dimension. -/
theorem hasFiniteNatarajanDim_multiclassLinearClass [Fintype β] [Nonempty β] [LinearOrder β]
    {d : ℕ} (Ψ : α → β → (Fin d → ℝ)) :
    HasFiniteNatarajanDim (multiclassLinearClass Ψ) :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (natarajanDim_multiclassLinearClass_le Ψ)

end FeatureScore

/-! ### Multi-vector linear predictors and Corollary 29.8 -/

section MultiVector

/-- The multi-vector linear scoring family `w ↦ (x, y) ↦ w y ⬝ᵥ x` on `Fin n → ℝ`
[ShalevShwartzBenDavid2014, Corollary 29.8]. -/
noncomputable def multiVectorScoreMap (n : ℕ) (β : Type*) :
    (β → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) → β → ℝ where
  toFun w x y := w y ⬝ᵥ x
  map_add' _ _ := funext fun _ => funext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => by simp [smul_dotProduct]

/-- Evaluation lemma for `multiVectorScoreMap`. -/
@[simp, scoped grind =]
theorem multiVectorScoreMap_apply {β : Type*} (n : ℕ) (w : β → Fin n → ℝ) (x : Fin n → ℝ) (y : β) :
    multiVectorScoreMap n β w x y = w y ⬝ᵥ x := by
  simp [multiVectorScoreMap]

variable {β : Type*} [Fintype β] [Nonempty β] [LinearOrder β]

/-- **Multi-vector linear multiclass predictors** on `Fin n → ℝ`: the predictors
`x ↦ argmaxScore (fun y => w y ⬝ᵥ x)` for `w : β → Fin n → ℝ`
[ShalevShwartzBenDavid2014, Corollary 29.8]. -/
noncomputable def multiVectorLinearClass (n : ℕ) (β : Type*) [Fintype β] [Nonempty β]
    [LinearOrder β] : ConceptClass (Fin n → ℝ) β :=
  linearArgmaxClass (multiVectorScoreMap n β)

/-- Membership characterization for `multiVectorLinearClass`. -/
@[simp, scoped grind =]
theorem mem_multiVectorLinearClass {n : ℕ} {c : (Fin n → ℝ) → β} :
    c ∈ multiVectorLinearClass n β ↔
      ∃ w : β → Fin n → ℝ, (fun x => argmaxScore (fun y => w y ⬝ᵥ x)) = c := by
  simp only [multiVectorLinearClass, mem_linearArgmaxClass]
  refine exists_congr fun w => ?_
  have heq : ∀ x, multiVectorScoreMap n β w x = fun y => w y ⬝ᵥ x :=
    fun x => funext (multiVectorScoreMap_apply n w x)
  simp only [heq]

/-- **Corollary 29.8 (sharp upper bound)** [ShalevShwartzBenDavid2014, p. 406]: shifting all
weight vectors by a fixed reference class `y₀` preserves `argmaxScore`, strictly sharpening the
textbook's `n * k` upper bound on `natarajanDim (multiVectorLinearClass n β)` to `n * (k - 1)`. -/
theorem natarajanDim_multiVectorLinearClass_le (n : ℕ) (β : Type*) [Fintype β]
    [Nonempty β] [LinearOrder β] :
    natarajanDim (multiVectorLinearClass n β) ≤ ((n * (Fintype.card β - 1) : ℕ) : ℕ∞) := by
  let y₀ : β := Classical.arbitrary β
  let Φ₀ : ({y : β // y ≠ y₀} → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) → β → ℝ :=
    { toFun := fun u x y => if h : y = y₀ then 0 else u ⟨y, h⟩ ⬝ᵥ x
      map_add' := fun u v => funext fun x => funext fun y => by
        by_cases h : y = y₀ <;> simp [h, add_dotProduct]
      map_smul' := fun r u => funext fun x => funext fun y => by
        by_cases h : y = y₀ <;> simp [h, smul_dotProduct] }
  have hsub : multiVectorLinearClass n β ⊆ linearArgmaxClass Φ₀ := by
    rintro _ ⟨w, rfl⟩
    refine ⟨fun y => w y.val - w y₀, funext fun x => ?_⟩
    have hscore : Φ₀ (fun y => w y.val - w y₀) x = fun y => w y ⬝ᵥ x - w y₀ ⬝ᵥ x := by
      ext y
      by_cases h : y = y₀
      · simp [Φ₀, h]
      · simp [Φ₀, h, sub_dotProduct]
    have hm : multiVectorScoreMap n β w x = fun y => w y ⬝ᵥ x :=
      funext (multiVectorScoreMap_apply n w x)
    dsimp only
    rw [hscore, hm, argmaxScore_sub_const]
  refine natarajanDim_le_iff.2 fun W hW => ?_
  have hle := card_le_finrank_of_natarajanShatters_linearArgmaxClass Φ₀ (hW.superset hsub)
  have hrank : Module.finrank ℝ ({y : β // y ≠ y₀} → Fin n → ℝ) = n * (Fintype.card β - 1) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_fin_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq, mul_comm]
  exact Nat.cast_le.2 (hrank ▸ hle)

scoped grind_pattern natarajanDim_multiVectorLinearClass_le =>
  natarajanDim (multiVectorLinearClass n β)

/-- Every multi-vector linear multiclass predictor class on `Fin n → ℝ` has finite Natarajan
dimension. -/
theorem hasFiniteNatarajanDim_multiVectorLinearClass (n : ℕ) (β : Type*) [Fintype β] [Nonempty β]
    [LinearOrder β] :
    HasFiniteNatarajanDim (multiVectorLinearClass n β) :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (natarajanDim_multiVectorLinearClass_le n β)

/-- A prefix-sum score `y ↦ ∑ j ∈ Finset.range (e.symm y).val, step j` whose increments are
strictly positive before `target` and strictly negative from `target` onward attains its unique
maximum at `e target`. -/
private theorem argmaxScore_sum_range {k' : ℕ} (e : Fin (k' + 1) ≃o β) (step : ℕ → ℝ)
    (target : Fin (k' + 1)) (hpos : ∀ j < target.val, 0 < step j)
    (hneg : ∀ j, target.val ≤ j → j < k' → step j < 0) :
    argmaxScore (fun y => ∑ j ∈ Finset.range (e.symm y).val, step j) = e target := by
  refine argmaxScore_eq_of_lt fun z hz => ?_
  rw [e.symm_apply_apply]
  have hne : (e.symm z).val ≠ target.val := fun h => hz (e.symm_apply_eq.1 (Fin.ext h))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← sub_pos, ← Finset.sum_Ico_eq_sub _ hlt.le]
    exact Finset.sum_pos (fun j hj => hpos j (Finset.mem_Ico.1 hj).2) (Finset.nonempty_Ico.2 hlt)
  · rw [← sub_pos, ← neg_sub, ← Finset.sum_Ico_eq_sub _ hgt.le, ← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun j hj => neg_pos.2 (hneg j (Finset.mem_Ico.1 hj).1
      ((Finset.mem_Ico.1 hj).2.trans_le (Nat.le_of_lt_succ (e.symm z).isLt))))
      (Finset.nonempty_Ico.2 hgt)

/-- For shifted breakpoints `s(j) = (j + 1) ± 1/3`, the increments `(i + 1) / s(j) - 1` are
strictly positive below `target` (`i` if `P i`, else `i + 1`) and strictly negative at or above
`target`. -/
private theorem multiVector_step_signs {k' : ℕ} (P : Fin k' → Prop) [DecidablePred P]
    (i : Fin k') :
    let s : ℕ → ℝ := fun j =>
      if h : j < k' then if P ⟨j, h⟩ then (j + 1 : ℝ) + 1 / 3 else (j + 1 : ℝ) - 1 / 3 else 1
    let target : Fin (k' + 1) := if P i then i.castSucc else i.succ
    (∀ j < target.val, 0 < (i.val + 1 : ℝ) / s j - 1) ∧
    (∀ j, target.val ≤ j → j < k' → (i.val + 1 : ℝ) / s j - 1 < 0) := by
  intro s target
  have hs_pos (j : ℕ) : 0 < s j := by
    simp only [s]
    split_ifs <;> linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have htval : target.val = if P i then i.val else i.val + 1 := by
    dsimp only [target]
    split_ifs <;> rfl
  refine ⟨fun j hjlt => ?_, fun j hjge hjk => ?_⟩
  · have hjk : j < k' := by split_ifs at htval <;> omega
    rw [sub_pos, one_lt_div (hs_pos j)]
    simp only [s, hjk, ↓reduceDIte]
    rcases lt_or_eq_of_le (show j ≤ i.val by split_ifs at htval <;> omega) with hji | hjeq
    · split_ifs <;> linarith [show (j + 1 : ℝ) ≤ i.val by exact_mod_cast hji]
    · have hnot : ¬ P ⟨j, hjk⟩ := fun hP => by
        have hPi : P i := (Fin.ext hjeq : (⟨j, hjk⟩ : Fin k') = i) ▸ hP
        simp only [hPi, ↓reduceIte] at htval
        omega
      rw [ite_eq_right hnot, hjeq]
      linarith
  · rw [sub_neg, div_lt_one (hs_pos j)]
    simp only [s, hjk, ↓reduceDIte]
    rcases lt_or_eq_of_le (show i.val ≤ j by split_ifs at htval <;> omega) with hji | hjeq
    · split_ifs <;> linarith [show (i.val + 1 : ℝ) ≤ j by exact_mod_cast hji]
    · have hP : P ⟨j, hjk⟩ := by
        have hPi : P i := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at htval
          omega
        exact (Fin.ext hjeq : i = ⟨j, hjk⟩) ▸ hPi
      rw [ite_eq_left hP, ← hjeq]
      linarith

/-- **Corollary 29.8 (lower bound)** [ShalevShwartzBenDavid2014, p. 406]: the Natarajan dimension
of `multiVectorLinearClass n β` on `Fin n → ℝ` is at least `(Fintype.card β - 1) * (n - 1)`. -/
theorem le_natarajanDim_multiVectorLinearClass (n : ℕ) (β : Type*) [Fintype β] [Nonempty β]
    [LinearOrder β] :
    (((Fintype.card β - 1) * (n - 1) : ℕ) : ℕ∞) ≤ natarajanDim (multiVectorLinearClass n β) := by
  classical
  by_cases hk : Fintype.card β ≤ 1
  · simp [Nat.sub_eq_zero_of_le hk]
  by_cases hn : n ≤ 1
  · simp [Nat.sub_eq_zero_of_le hn]
  obtain ⟨k', hk'⟩ : ∃ k', Fintype.card β = k' + 1 := ⟨Fintype.card β - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let e : Fin (k' + 1) ≃o β := Fintype.orderIsoFinOfCardEq β hk'
  let pts : Fin k' × Fin n' → Fin (n' + 1) → ℝ := fun p =>
    ((p.1.val + 1 : ℝ) • Pi.single (Fin.castSucc p.2) (1 : ℝ)) + Pi.single (Fin.last n') (1 : ℝ)
  have hshR : NatarajanShatters ((· ∘ pts) '' multiVectorLinearClass (n' + 1) β) Set.univ := by
    refine ⟨fun p => e p.1.castSucc, fun p => e p.1.succ,
      fun p _ => e.injective.ne (Fin.castSucc_lt_succ (i := p.1)).ne, fun B _ => ?_⟩
    let s : ℕ → Fin n' → ℝ := fun j r =>
      if h : j < k' then
        if (⟨j, h⟩, r) ∈ B then (j + 1 : ℝ) + 1 / 3 else (j + 1 : ℝ) - 1 / 3
      else 1
    let w : β → Fin (n' + 1) → ℝ := fun y =>
      Fin.lastCases (-((e.symm y).val : ℝ)) fun r =>
        ∑ j ∈ Finset.range (e.symm y).val, (s j r)⁻¹
    have hscore (p : Fin k' × Fin n') (y : β) :
        w y ⬝ᵥ pts p = ∑ j ∈ Finset.range (e.symm y).val, ((p.1.val + 1 : ℝ) / s j p.2 - 1) := by
      simp only [pts, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one, w,
        Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Finset.mul_sum, div_eq_mul_inv]
      ring
    have hpred (p : Fin k' × Fin n') :
        argmaxScore (fun y => w y ⬝ᵥ pts p) = e (if p ∈ B then p.1.castSucc else p.1.succ) := by
      obtain ⟨hpos, hneg⟩ := multiVector_step_signs (fun j : Fin k' => (j, p.2) ∈ B) p.1
      simpa only [hscore] using
        argmaxScore_sum_range e (fun j => (p.1.val + 1 : ℝ) / s j p.2 - 1)
          (if p ∈ B then p.1.castSucc else p.1.succ) hpos hneg
    refine ⟨_, ⟨_, mem_multiVectorLinearClass.2 ⟨w, rfl⟩, rfl⟩,
      fun p hp => by simpa [hp] using hpred p, fun p hp => by simpa [hp.2] using hpred p⟩
  obtain ⟨hinj, hsh⟩ := hshR.of_restrict
  have hcard : (Finset.univ.image pts).card = (Fintype.card β - 1) * n' := by
    rw [Finset.card_image_of_injOn (by simpa using hinj), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hk', Nat.add_sub_cancel]
  simpa only [Nat.add_sub_cancel, ← hcard] using
    (show NatarajanShatters (multiVectorLinearClass (n' + 1) β) ↑(Finset.univ.image pts) by
      simpa only [Finset.coe_image, Finset.coe_univ] using hsh).card_le_natarajanDim

/-- **Corollary 29.8** [ShalevShwartzBenDavid2014, p. 406]: the Natarajan dimension of the
multi-vector linear multiclass predictor class on `Fin n → ℝ` with `k = Fintype.card β` labels
satisfies `(k - 1) * (n - 1) ≤ natarajanDim ≤ n * (k - 1)` (strictly sharpening the textbook's
`n * k` upper bound via translation invariance of `argmaxScore`). -/
theorem natarajanDim_multiVectorLinearClass_bounds (n : ℕ) (β : Type*) [Fintype β] [Nonempty β]
    [LinearOrder β] :
    (((Fintype.card β - 1) * (n - 1) : ℕ) : ℕ∞) ≤ natarajanDim (multiVectorLinearClass n β) ∧
      natarajanDim (multiVectorLinearClass n β) ≤ ((n * (Fintype.card β - 1) : ℕ) : ℕ∞) :=
  ⟨le_natarajanDim_multiVectorLinearClass n β, natarajanDim_multiVectorLinearClass_le n β⟩

end MultiVector

/-! ### Borel Carathéodory σ-compact permissibility for multiclass linear argmax classes -/

section LinearArgmaxPermissibility

variable {α β V : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype β] [Nonempty β] [LinearOrder β] [AddCommGroup V] [Module ℝ V]

/-- The Boolean loss class of any finite-dimensional measurable linear argmax class is a σ-compact
Carathéodory threshold class on `α × β` (requiring no topology on `α`). -/
theorem isSigmaCompactThresholdClass_lossClass_linearArgmaxClass [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → β → ℝ) (hΦ : ∀ v : V, ∀ y : β, Measurable fun x => Φ v x y) :
    IsSigmaCompactThresholdClass (lossClass (linearArgmaxClass Φ)) := by
  let b := Module.finBasis ℝ V
  let d := Module.finrank ℝ V
  refine isSigmaCompactThresholdClass_of_fintype_thresholds (Θ := Fin d → ℝ) (ι := β × β)
    (fun n => Metric.closedBall (0 : Fin d → ℝ) (n : ℝ))
    (fun t j q => Φ (b.equivFun.symm t) q.1 j.1 - Φ (b.equivFun.symm t) q.1 j.2)
    (fun q v =>
      decide (¬ ∀ z : β, (z < q.2 → v (q.2, z) = true) ∧ (q.2 < z → v (z, q.2) = false)))
    (fun n => isCompact_closedBall _ _)
    (fun _ j q => ?_)
    (fun _ _ _ j => ((hΦ _ j.1).sub (hΦ _ j.2)).comp measurable_fst)
    (fun v => (measurable_of_countable fun y : β =>
      decide (¬ ∀ z : β, (z < y → v (y, z) = true) ∧ (y < z → v (z, y) = false))).comp
        measurable_snd)
    ?_
  · have hlin (y : β) : (fun t : Fin d → ℝ => Φ (b.equivFun.symm t) q.1 y) =
        fun t => ∑ k : Fin d, t k * Φ (b k) q.1 y := by
      ext t
      have hrepr : b.equivFun.symm t = ∑ k : Fin d, t k • b k := b.equivFun_symm_apply t
      rw [hrepr, map_sum]
      simp
    rw [show (fun t : Fin d → ℝ =>
          Φ (b.equivFun.symm t) q.1 j.1 - Φ (b.equivFun.symm t) q.1 j.2) =
        fun t => (∑ k : Fin d, t k * Φ (b k) q.1 j.1) - ∑ k : Fin d, t k * Φ (b k) q.1 j.2 from
      funext fun t => by rw [congrFun (hlin j.1) t, congrFun (hlin j.2) t]]
    exact (by fun_prop : Continuous fun t : Fin d → ℝ =>
      (∑ k : Fin d, t k * Φ (b k) q.1 j.1) - ∑ k : Fin d, t k * Φ (b k) q.1 j.2).continuousOn
  · ext f
    simp only [mem_lossClass, mem_linearArgmaxClass, Set.mem_ofPred_eq]
    have heval (v : V) :
        (fun q : α × β => decide (¬ ∀ z : β,
          (z < q.2 → decide (0 < Φ v q.1 q.2 - Φ v q.1 z) = true) ∧
          (q.2 < z → decide (0 < Φ v q.1 z - Φ v q.1 q.2) = false))) =
        fun q : α × β => decide (argmaxScore (Φ v q.1) ≠ q.2) := by
      ext ⟨x, y⟩
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, argmaxScore_eq_iff_sub]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (dist (b.equivFun v) 0)
      refine ⟨n, b.equivFun v, Metric.mem_closedBall.2 hn, ?_⟩
      simpa only [LinearEquiv.symm_apply_apply] using heval v
    · rintro ⟨_, t, -, rfl⟩
      exact ⟨_, ⟨b.equivFun.symm t, rfl⟩, (heval (b.equivFun.symm t)).symm⟩

/-- The loss class of any finite-dimensional measurable linear argmax class has measurable
double-sample events on any `MeasurableSpace α`. -/
theorem hasMeasurableDoubleSample_lossClass_linearArgmaxClass [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → β → ℝ) (hΦ : ∀ v : V, ∀ y : β, Measurable fun x => Φ v x y) :
    HasMeasurableDoubleSample (lossClass (linearArgmaxClass Φ)) :=
  (isSigmaCompactThresholdClass_lossClass_linearArgmaxClass Φ hΦ).hasMeasurableDoubleSample

/-- The loss class of a measurable `d`-dimensional multiclass linear predictor class `H_Ψ` has
measurable double-sample events on any `MeasurableSpace α`. -/
theorem hasMeasurableDoubleSample_lossClass_multiclassLinearClass {d : ℕ}
    (Ψ : α → β → (Fin d → ℝ)) (hΨ : ∀ y : β, Measurable fun x => Ψ x y) :
    HasMeasurableDoubleSample (lossClass (multiclassLinearClass Ψ)) := by
  refine hasMeasurableDoubleSample_lossClass_linearArgmaxClass (featureScoreMap Ψ) fun w y => ?_
  have hcont : Continuous fun u : Fin d → ℝ => w ⬝ᵥ u := by
    change Continuous fun u : Fin d → ℝ => ∑ k : Fin d, w k * u k
    fun_prop
  exact hcont.measurable.comp (hΨ y)

/-- The loss class of `multiVectorLinearClass n β` on `Fin n → ℝ` has measurable double-sample
events. -/
theorem hasMeasurableDoubleSample_lossClass_multiVectorLinearClass (n : ℕ) (β : Type*)
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] [Nonempty β] [LinearOrder β] :
    HasMeasurableDoubleSample (lossClass (multiVectorLinearClass n β)) := by
  refine hasMeasurableDoubleSample_lossClass_linearArgmaxClass (multiVectorScoreMap n β)
    fun w y => ?_
  have hcont : Continuous fun x : Fin n → ℝ => w y ⬝ᵥ x := by
    change Continuous fun x : Fin n → ℝ => ∑ k : Fin n, w y k * x k
    fun_prop
  simpa only [multiVectorScoreMap_apply] using hcont.measurable

end LinearArgmaxPermissibility

/-! ### Uncountable multiclass PAC learnability and sample complexity bounds -/

section MulticlassLinearPACBounds

variable {α β V : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype β] [Nonempty β] [LinearOrder β] [AddCommGroup V] [Module ℝ V]

/-- Every finite-dimensional measurable linear argmax class has the uniform convergence property
over all probability distributions on `α × β`. -/
theorem hasUniformConvergence_univ_linearArgmaxClass [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → β → ℝ) (hΦ : ∀ v : V, ∀ y : β, Measurable fun x => Φ v x y) :
    HasUniformConvergence (linearArgmaxClass Φ) Set.univ :=
  hasUniformConvergence_univ_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_linearArgmaxClass Φ hΦ)
    (hasFiniteNatarajanDim_linearArgmaxClass Φ)

/-- Every finite-dimensional measurable linear argmax class is agnostically PAC learnable over all
probability distributions on `α × β`. -/
theorem isPACLearnable_univ_linearArgmaxClass [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → β → ℝ) (hΦ : ∀ v : V, ∀ y : β, Measurable fun x => Φ v x y) :
    IsPACLearnable (linearArgmaxClass Φ) Set.univ :=
  (hasUniformConvergence_univ_linearArgmaxClass Φ hΦ).isERMLearnable.isPACLearnable

/-- Realizable sample-complexity upper bound for a finite-dimensional measurable linear argmax
class on any measurable domain. -/
theorem sampleComplexity_realizable_linearArgmaxClass_le [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → β → ℝ) (hΦ : ∀ v : V, ∀ y : β, Measurable fun x => Φ v x y)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (linearArgmaxClass Φ) ε δ
        (realizableDistributions (linearArgmaxClass Φ)) ≤
      ⌈natarajanSampleSize (Module.finrank ℝ V) (Fintype.card β) ε.val δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_realizable_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_linearArgmaxClass Φ hΦ)
    (fun _ hW => card_le_finrank_of_natarajanShatters_linearArgmaxClass Φ hW) (Nat.le_ceil _))

/-- Agnostic sample-complexity upper bound for a finite-dimensional measurable linear argmax class
on any measurable domain. -/
theorem sampleComplexity_univ_linearArgmaxClass_le [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → β → ℝ) (hΦ : ∀ v : V, ∀ y : β, Measurable fun x => Φ v x y)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (linearArgmaxClass Φ) ε δ Set.univ ≤
      ⌈natarajanAgnosticSampleSize (Module.finrank ℝ V) (Fintype.card β)
        ((ε.val : ℝ) / 2) δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_univ_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_linearArgmaxClass Φ hΦ)
    (fun _ hW => card_le_finrank_of_natarajanShatters_linearArgmaxClass Φ hW) (Nat.le_ceil _))

/-- Every measurable `d`-dimensional multiclass linear class `H_Ψ` has the uniform convergence
property over all probability distributions. -/
theorem hasUniformConvergence_univ_multiclassLinearClass {d : ℕ} (Ψ : α → β → (Fin d → ℝ))
    (hΨ : ∀ y : β, Measurable fun x => Ψ x y) :
    HasUniformConvergence (multiclassLinearClass Ψ) Set.univ :=
  hasUniformConvergence_univ_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_multiclassLinearClass Ψ hΨ)
    (hasFiniteNatarajanDim_multiclassLinearClass Ψ)

/-- Every measurable `d`-dimensional multiclass linear class `H_Ψ` is agnostically PAC learnable
over all probability distributions. -/
theorem isPACLearnable_univ_multiclassLinearClass {d : ℕ} (Ψ : α → β → (Fin d → ℝ))
    (hΨ : ∀ y : β, Measurable fun x => Ψ x y) :
    IsPACLearnable (multiclassLinearClass Ψ) Set.univ :=
  (hasUniformConvergence_univ_multiclassLinearClass Ψ hΨ).isERMLearnable.isPACLearnable

/-- Realizable sample-complexity upper bound `⌈natarajanSampleSize d k ε δ⌉` for a measurable
`d`-dimensional multiclass linear class `H_Ψ` [ShalevShwartzBenDavid2014, Theorems 29.3 & 29.7]. -/
theorem sampleComplexity_realizable_multiclassLinearClass_le {d : ℕ} (Ψ : α → β → (Fin d → ℝ))
    (hΨ : ∀ y : β, Measurable fun x => Ψ x y) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (multiclassLinearClass Ψ) ε δ
        (realizableDistributions (multiclassLinearClass Ψ)) ≤
      ⌈natarajanSampleSize d (Fintype.card β) ε.val δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_realizable_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_multiclassLinearClass Ψ hΨ)
    (fun _ hW => by
      simpa only [Module.finrank_fin_fun] using
        card_le_finrank_of_natarajanShatters_linearArgmaxClass (featureScoreMap Ψ) hW)
    (Nat.le_ceil _))

/-- Agnostic sample-complexity upper bound `⌈natarajanAgnosticSampleSize d k (ε / 2) δ⌉` for a
measurable `d`-dimensional multiclass linear class `H_Ψ`
[ShalevShwartzBenDavid2014, Theorems 29.3 & 29.7]. -/
theorem sampleComplexity_univ_multiclassLinearClass_le {d : ℕ} (Ψ : α → β → (Fin d → ℝ))
    (hΨ : ∀ y : β, Measurable fun x => Ψ x y) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (multiclassLinearClass Ψ) ε δ Set.univ ≤
      ⌈natarajanAgnosticSampleSize d (Fintype.card β) ((ε.val : ℝ) / 2) δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_univ_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_multiclassLinearClass Ψ hΨ)
    (fun _ hW => by
      simpa only [Module.finrank_fin_fun] using
        card_le_finrank_of_natarajanShatters_linearArgmaxClass (featureScoreMap Ψ) hW)
    (Nat.le_ceil _))

/-- Multi-vector linear predictors on `Fin n → ℝ` have the uniform convergence property over all
Borel probability distributions on `(Fin n → ℝ) × β`. -/
theorem hasUniformConvergence_univ_multiVectorLinearClass (n : ℕ) (β : Type*)
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] [Nonempty β] [LinearOrder β] :
    HasUniformConvergence (multiVectorLinearClass n β) Set.univ :=
  hasUniformConvergence_univ_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_multiVectorLinearClass n β)
    (hasFiniteNatarajanDim_multiVectorLinearClass n β)

/-- Multi-vector linear predictors on `Fin n → ℝ` are agnostically PAC learnable over all Borel
probability distributions on `(Fin n → ℝ) × β`. -/
theorem isPACLearnable_univ_multiVectorLinearClass (n : ℕ) (β : Type*)
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] [Nonempty β] [LinearOrder β] :
    IsPACLearnable (multiVectorLinearClass n β) Set.univ :=
  (hasUniformConvergence_univ_multiVectorLinearClass n β).isERMLearnable.isPACLearnable

/-- Realizable sample-complexity upper bound `⌈natarajanSampleSize (n * (k - 1)) k ε δ⌉` for
multi-vector linear predictors on `Fin n → ℝ`
[ShalevShwartzBenDavid2014, Theorem 29.3 and Corollary 29.8]. -/
theorem sampleComplexity_realizable_multiVectorLinearClass_le (n : ℕ) (β : Type*)
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] [Nonempty β] [LinearOrder β]
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (multiVectorLinearClass n β) ε δ
        (realizableDistributions (multiVectorLinearClass n β)) ≤
      ⌈natarajanSampleSize (n * (Fintype.card β - 1)) (Fintype.card β) ε.val δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_realizable_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_multiVectorLinearClass n β)
    (fun _ hW => Nat.cast_le.1 (hW.card_le_natarajanDim.trans
      (natarajanDim_multiVectorLinearClass_le n β)))
    (Nat.le_ceil _))

/-- Agnostic sample-complexity upper bound `⌈natarajanAgnosticSampleSize (n * (k - 1)) k (ε / 2) δ⌉`
for multi-vector linear predictors on `Fin n → ℝ`
[ShalevShwartzBenDavid2014, Theorem 29.3 and Corollary 29.8]. -/
theorem sampleComplexity_univ_multiVectorLinearClass_le (n : ℕ) (β : Type*)
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β] [Nonempty β] [LinearOrder β]
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (multiVectorLinearClass n β) ε δ Set.univ ≤
      ⌈natarajanAgnosticSampleSize (n * (Fintype.card β - 1)) (Fintype.card β)
        ((ε.val : ℝ) / 2) δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_univ_of_natarajan_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_multiVectorLinearClass n β)
    (fun _ hW => Nat.cast_le.1 (hW.card_le_natarajanDim.trans
      (natarajanDim_multiVectorLinearClass_le n β)))
    (Nat.le_ceil _))

end MulticlassLinearPACBounds

/-! ### Inline non-vacuity witness on uncountable `ℝ²` with `Fin 3` labels -/

section Witness

/-- Non-vacuity witness on uncountable `ℝ²` with `3` labels (`Fin 3`): `Fin 2 → ℝ` is uncountable,
`multiVectorLinearClass 2 (Fin 3)` has Natarajan dimension in `[2, 4]`, and both two-sided
quantitative multiclass realizable and agnostic sample-complexity bounds hold at concrete
parameters `ε = 1 / 8`, `δ = 1 / 16`. -/
private example :
    ¬ Countable (Fin 2 → ℝ) ∧
    (let C := multiVectorLinearClass 2 (Fin 3)
     let hfin := hasFiniteNatarajanDim_multiVectorLinearClass 2 (Fin 3)
     let d := (natarajanDim C).untop hfin
     let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
     let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
     (2 ≤ d ∧ d ≤ 4) ∧
     ((((d : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
          sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ∧
        sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
          ⌈natarajanSampleSize d 3 ε.val δ.val⌉₊) ∧
     (((d : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
          sampleComplexity IsPACLearnerFor C ε δ Set.univ ∧
        sampleComplexity IsPACLearnerFor C ε δ Set.univ ≤
          ⌈natarajanAgnosticSampleSize d 3 ((ε.val : ℝ) / 2) δ.val⌉₊)) := by
  refine ⟨fun hc => not_countable (Function.Injective.countable
    (f := fun r : ℝ => (![r, 0] : Fin 2 → ℝ))
    fun r₁ r₂ h => by simpa using congrFun h 0), ?_⟩
  let C := multiVectorLinearClass 2 (Fin 3)
  let hfin := hasFiniteNatarajanDim_multiVectorLinearClass 2 (Fin 3)
  let d := (natarajanDim C).untop hfin
  have hd2 : 2 ≤ d := by
    have hlow := le_natarajanDim_multiVectorLinearClass 2 (Fin 3)
    rw [← WithTop.coe_untop (natarajanDim C) hfin, Fintype.card_fin] at hlow
    exact Nat.cast_le.1 hlow
  have hd4 : d ≤ 4 := by
    have hup := natarajanDim_multiVectorLinearClass_le 2 (Fin 3)
    rw [← WithTop.coe_untop (natarajanDim C) hfin, Fintype.card_fin] at hup
    exact Nat.cast_le.1 hup
  let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
  let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
  have hmeas := hasMeasurableDoubleSample_lossClass_multiVectorLinearClass 2 (Fin 3)
  have hreal := sampleComplexity_realizable_bounds_of_hasFiniteNatarajanDim hmeas hfin hd2
    (ε := ε) (δ := δ) (by norm_num [ε]) (by norm_num [δ])
  have hagn := sampleComplexity_univ_bounds_of_hasFiniteNatarajanDim hmeas hfin
    (le_trans (by decide) hd2) (ε := ε) (δ := δ) (by norm_num [ε]) (by norm_num [δ])
  exact ⟨⟨hd2, hd4⟩, by simpa only [Fintype.card_fin] using hreal,
    by simpa only [Fintype.card_fin] using hagn⟩

end Witness

end Cslib.MachineLearning.PACLearning
