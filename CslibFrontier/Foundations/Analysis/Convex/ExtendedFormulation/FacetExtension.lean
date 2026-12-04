/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import CslibFrontier.Foundations.Geometry.Polyhedra.InequalitySystem
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Geometry.Polyhedra.RegularSystem
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Facet-count polytope extensions and Yannakakis's theorem

This module proves the geometric facet-count equivalence in **Yannakakis's factorization theorem**
[Yannakakis1991]; [FioriniMassarPokuttaTiwaryDeWolf2015, Section 1 and Section 3.1, Theorem 3]:
for a compact convex polytope `P ⊆ ι → ℝ` (`[Fintype ι]`), its slack matrix having nonnegative
rank at most `r` `(i)` is equivalent (when `r > 0` or `P.Nontrivial`, i.e., `1 ≤ affineDim P`) to
being the linear projection of a polytope `Q` with at most `r` geometric facets
(`HasPolytopeExtension P r`, `(ii)`), and for all `P` and `r` `(ii)` is equivalent to admitting an
extended formulation with `r` inequalities (`HasExtendedFormulation P r`, `(iii)`).

* **H-representation from geometric facets**
  (`Cslib.Polyhedra.IsPolytope.exists_irredundant_facets_le`): removing redundant inequalities from
  a bounded H-representation inside `affineSpan ℝ Q` leaves at most `(facets Q).ncard`
  inequalities, each cutting out a distinct geometric facet around `vertexCentroid Q`. Converting
  `affineSpan ℝ Q` to equations and projecting gives `(ii) ⇒ (iii)`
  (`HasPolytopeExtension.hasExtendedFormulation`).
* **Bounded polytope lift from a slack factorization**
  (`hasPolytopeExtension_of_mul_eq_slackMatrix`,
  `hasPolytopeExtension_of_nonnegRank_slackMatrix_le`): given `T * U = A.slackMatrix b V` with
  `T, U ≥ 0`, pruning zero columns of `T` yields a bounded slack-form polytope `Q` whose facets
  are cut out by `y k = 0`, giving `(i) ⇒ (ii)` with ≤ `r` facets.
* **Three-way Theorem 3 equivalence**
  (`hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope`,
  `hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le`,
  `hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial`): packages
  `(iii) ⇔ (ii)` for all polytopes and `(i) ⇔ (ii) ⇔ (iii)` both for `0 < r` (without dimension
  restriction) and for `P.Nontrivial` (`1 ≤ affineDim P`, for all `r : ℕ`).

## Main definitions

* `HasPolytopeExtension`: `P ⊆ ι → ℝ` is the coordinate projection of a compact convex polytope
  `Q ⊆ (ι → ℝ) × (Fin d → ℝ)` with at most `r` geometric facets.

## Main results

* `extensionComplexity_le_iff_hasExtendedFormulation`: `extensionComplexity P ≤ r ↔
  HasExtendedFormulation P r`.
* `hasPolytopeExtension_of_affineImage`, `hasPolytopeExtension_iff_exists_linearImage`:
  invariance under arbitrary finite-dimensional affine and linear projections.
* `Cslib.Polyhedra.IsPolytope.ncard_facets_le_of_ineq_eq`: any polytope defined by finitely many
  inequalities and equations has at most as many geometric facets as inequalities.
* `Cslib.Polyhedra.IsPolytope.exists_irredundant_facets_le`: minimal inequality description of a
  nontrivial polytope inside its affine hull uses at most `(facets Q).ncard` inequalities.
* `HasPolytopeExtension.hasExtendedFormulation`,
  `HasExtendedFormulation.hasPolytopeExtension_of_isPolytope`,
  `hasPolytopeExtension_of_nonnegRank_slackMatrix_le`: the `(ii) ⇒ (iii)`, `(iii) ⇒ (ii)`, and
  `(i) ⇒ (ii)` implications.
* `hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope`,
  `hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le`,
  `hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial`:
  [FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3].

## References

* [FioriniMassarPokuttaTiwaryDeWolf2015], Sections 1 and 3.1 (Lemma 2, Theorem 3)
* [Yannakakis1991]
-/

public section

open Matrix Set
open scoped BigOperators

section Definitions

/-- `P ⊆ ι → ℝ` has a **polytope extension** with at most `r` facets if there exist `d : ℕ` and
a compact convex polytope `Q ⊆ (ι → ℝ) × (Fin d → ℝ)` whose first-coordinate projection equals `P`
and which has at most `r` geometric facets
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3 (ii)]. -/
@[expose] def HasPolytopeExtension {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (Q : Set ((ι → ℝ) × (Fin d → ℝ))),
    Cslib.Polyhedra.IsPolytope Q ∧ Prod.fst '' Q = P ∧ (Cslib.Polyhedra.facets Q).ncard ≤ r

end Definitions

section ComplexityOrder

variable {K : Type*} [Semiring K] [PartialOrder K] {ι : Type*} [Fintype ι] {P : Set (ι → K)}

/-- Padding an extended formulation with trivial `0 ≤ 0` inequalities preserves feasibility and
increases the inequality count from `s` to any `r ≥ s`. -/
theorem HasExtendedFormulation.of_le {s r : ℕ} (hsr : s ≤ r)
    (h : HasExtendedFormulation P s) : HasExtendedFormulation P r := by
  rcases h with ⟨d, e, E, F, g, E', F', g', hEF⟩
  let E₁ : Matrix (Fin r) ι K := Matrix.of fun i j => if h : i.val < s then E ⟨i.val, h⟩ j else 0
  let F₁ : Matrix (Fin r) (Fin d) K :=
    Matrix.of fun i k => if h : i.val < s then F ⟨i.val, h⟩ k else 0
  let g₁ : Fin r → K := fun i => if h : i.val < s then g ⟨i.val, h⟩ else 0
  refine ⟨d, e, E₁, F₁, g₁, E', F', g', fun x => ?_⟩
  rw [hEF x]
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  constructor
  · intro hy i
    dsimp only [E₁, F₁, g₁]
    simp only [Matrix.of_apply, Pi.add_apply, mulVec, dotProduct]
    split_ifs with hi
    · exact hy ⟨i.val, hi⟩
    · simp only [zero_mul, Finset.sum_const_zero, add_zero, le_rfl]
  · intro hy i
    have hi := hy ⟨i.val, i.isLt.trans_le hsr⟩
    dsimp only [E₁, F₁, g₁] at hi
    simp only [Matrix.of_apply, Pi.add_apply, mulVec, dotProduct] at hi
    split_ifs at hi with hlt
    · exact hi
    · exact absurd i.isLt hlt

/-- `extensionComplexity P ≤ r` holds if and only if `P` admits an extended formulation with `r`
inequalities. -/
theorem extensionComplexity_le_iff_hasExtendedFormulation {r : ℕ} :
    extensionComplexity P ≤ r ↔ HasExtendedFormulation P r := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, _, _, _, _, hEF⟩ =>
    by simpa only [Fintype.card_fin] using hEF.extensionComplexity_le⟩
  by_contra hnot
  have hge : ((r + 1 : ℕ) : ℕ∞) ≤ extensionComplexity P := by
    rw [le_extensionComplexity_iff]
    intro s hs
    have hns : ¬ s ≤ r := fun hsr => hnot (hs.of_le hsr)
    exact Nat.cast_le.2 (by omega)
  have hlt : r + 1 ≤ r := Nat.cast_le.1 (hge.trans h)
  omega

end ComplexityOrder

namespace Cslib.Polyhedra

section GeometryHelpers

open Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set in a finite-dimensional real normed space has positive affine dimension if and only if
it is nontrivial (has at least two distinct points). -/
theorem affineDim_pos_iff_nontrivial [FiniteDimensional ℝ E] {P : Set E} :
    1 ≤ affineDim P ↔ P.Nontrivial := by
  constructor
  · intro hdim
    rcases P.subsingleton_or_nontrivial with hsub | hPn
    · have hbot : vectorSpan ℝ P = ⊥ := (vectorSpan_eq_bot_iff_subsingleton ℝ).2 hsub
      have h0 : affineDim P = 0 := by rw [affineDim, hbot, finrank_bot]
      omega
    · exact hPn
  · rintro ⟨x, hx, y, hy, hne⟩
    have : Nontrivial (vectorSpan ℝ P) := ⟨⟨⟨x -ᵥ y, vsub_mem_vectorSpan ℝ hx hy⟩, 0, by
      simp only [ne_eq, Submodule.mk_eq_zero, vsub_eq_zero_iff_eq]
      exact hne⟩⟩
    exact Module.finrank_pos

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma affineMap_image_openSegment {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (Φ : V →ᵃ[ℝ] W) (x y : V) :
    Φ '' openSegment ℝ x y = openSegment ℝ (Φ x) (Φ y) := by
  rw [openSegment_eq_image_lineMap, openSegment_eq_image_lineMap, Set.image_image]
  exact Set.image_congr fun t _ => Φ.apply_lineMap x y t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem isExtreme_image_of_leftInverse {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {Φ : V →ᵃ[ℝ] W} {ψ : W →ᵃ[ℝ] V}
    (hψ : ∀ z, ψ (Φ z) = z) {Q K : Set V} :
    IsExtreme ℝ (Φ '' Q) (Φ '' K) ↔ IsExtreme ℝ Q K := by
  have hInj : Function.Injective Φ := fun x y h => by simpa only [hψ] using congrArg ψ h
  constructor
  · intro hExt
    refine ⟨(Set.image_subset_image_iff hInj).1 hExt.subset, fun x hx y hy z hz hseg => ?_⟩
    have hseg' : Φ z ∈ openSegment ℝ (Φ x) (Φ y) :=
      affineMap_image_openSegment Φ x y ▸ mem_image_of_mem Φ hseg
    obtain ⟨u, hu, huq⟩ := hExt.left_mem_of_mem_openSegment (mem_image_of_mem Φ hx)
      (mem_image_of_mem Φ hy) (mem_image_of_mem Φ hz) hseg'
    exact hInj huq ▸ hu
  · intro hExt
    refine ⟨Set.image_mono hExt.subset, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
    have hseg' : z ∈ openSegment ℝ x y := by
      have hm := affineMap_image_openSegment ψ (Φ x) (Φ y) ▸ mem_image_of_mem ψ hseg
      simpa only [hψ] using hm
    exact ⟨x, hExt.left_mem_of_mem_openSegment hx hy hz hseg', rfl⟩

private theorem affineDim_image_of_leftInverse
    {Φ : E →ᵃ[ℝ] F} {ψ : F →ᵃ[ℝ] E} (hψ : ∀ z, ψ (Φ z) = z) (K : Set E) :
    affineDim (Φ '' K) = affineDim K := by
  have hker : Φ.linear.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 := ψ.linear_apply_vsub (Φ v) (Φ 0)
    rw [← Φ.linear_apply_vsub, hψ v, hψ 0, vsub_eq_sub, sub_zero, hv, map_zero] at h1
    exact h1.symm
  have hspan : vectorSpan ℝ (Φ '' K) = (vectorSpan ℝ K).map Φ.linear := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_vsub, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a -ᵥ b, ⟨a, ha, b, hb, rfl⟩, Φ.linear_apply_vsub a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, (Φ.linear_apply_vsub a b).symm⟩
  rw [affineDim, affineDim, hspan]
  exact ((vectorSpan ℝ K).equivMapOfInjective Φ.linear
    (LinearMap.ker_eq_bot.1 hker)).finrank_eq.symm

/-- An affine map with an affine left inverse preserves the set and count of geometric facets. -/
theorem ncard_facets_image_of_leftInverse
    {Φ : E →ᵃ[ℝ] F} {ψ : F →ᵃ[ℝ] E} (hψ : ∀ z, ψ (Φ z) = z) (Q : Set E) :
    (facets (Φ '' Q)).ncard = (facets Q).ncard := by
  have hInj : Function.Injective Φ := fun x y h => by simpa only [hψ] using congrArg ψ h
  have hEq : facets (Φ '' Q) = Set.image Φ '' facets Q := by
    ext G
    constructor
    · rintro ⟨hPF, hGne, hdim⟩
      let K : Set E := Φ ⁻¹' G ∩ Q
      have hGeq : G = Φ '' K := by
        ext w
        refine ⟨fun hw => ?_, fun ⟨z, ⟨hzG, _⟩, hzw⟩ => hzw ▸ hzG⟩
        obtain ⟨z, hzQ, hzw⟩ := hPF.subset hw
        exact ⟨z, ⟨by rw [Set.mem_preimage, hzw]; exact hw, hzQ⟩, hzw⟩
      have hKfac : K ∈ facets Q := by
        refine ⟨⟨(isExtreme_image_of_leftInverse hψ).1 (hGeq ▸ hPF.1), ?_⟩, ?_, ?_⟩
        · have hKeq : K = ψ '' G := by
            rw [hGeq]
            ext z
            exact ⟨fun hz => ⟨Φ z, ⟨z, hz, rfl⟩, hψ z⟩,
              fun ⟨_, ⟨u, hu, rfl⟩, hzu⟩ => (hψ u ▸ hzu) ▸ hu⟩
          exact hKeq ▸ hPF.2.affine_image ψ
        · obtain ⟨w, hw⟩ := hGne
          obtain ⟨z, hzQ, hzw⟩ := hPF.subset hw
          exact ⟨z, by rw [Set.mem_preimage, hzw]; exact hw, hzQ⟩
        · have hdim' : affineDim (Φ '' K) + 1 = affineDim (Φ '' Q) := hGeq ▸ hdim
          simpa only [affineDim_image_of_leftInverse hψ] using hdim'
      exact ⟨K, hKfac, hGeq.symm⟩
    · rintro ⟨K, ⟨hPF, ⟨z, hz⟩, hdim⟩, rfl⟩
      refine ⟨⟨(isExtreme_image_of_leftInverse hψ).2 hPF.1, hPF.2.affine_image Φ⟩,
        ⟨Φ z, z, hz, rfl⟩, ?_⟩
      simpa only [affineDim_image_of_leftInverse hψ] using hdim
  rw [hEq]
  exact Set.InjOn.ncard_image fun _ _ _ _ h => Set.image_injective.2 hInj h

/-- Every compact convex polytope has finitely many geometric facets. -/
theorem IsPolytope.finite_facets [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsPolytope Q) :
    (facets Q).Finite := by
  classical
  obtain ⟨_, L, hL, hQL⟩ := isPolytope_iff_isHPolytope.1 hQ
  have := hL.to_subtype
  let sys : InequalitySystem E L := ⟨fun ℓ => -ℓ.val.linear, fun ℓ => ℓ.val 0⟩
  have hbody : sys.body = Q := by
    ext x
    rw [hQL]
    simp only [InequalitySystem.body, mem_ofPred_eq, Subtype.forall, sys, LinearMap.neg_apply]
    refine forall₂_congr fun ℓ _ => ?_
    have hval : ℓ x = ℓ.linear x + ℓ 0 := by
      simpa only [vadd_eq_add, add_zero] using ℓ.map_vadd 0 x
    rw [hval]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [← hbody]
  exact InequalitySystem.finite_facets sys

private lemma affineSpan_eq_of_subset_of_vectorSpan_eq {W Q : Set E} (hp : ∃ p₀, p₀ ∈ W)
    (hWQ : W ⊆ Q) (hspan : vectorSpan ℝ W = vectorSpan ℝ Q) :
    affineSpan ℝ W = affineSpan ℝ Q := by
  obtain ⟨p₀, hp₀⟩ := hp
  ext z
  rw [← AffineSubspace.vsub_left_mem_direction_iff_mem (subset_affineSpan ℝ W hp₀),
    ← AffineSubspace.vsub_left_mem_direction_iff_mem (subset_affineSpan ℝ Q (hWQ hp₀)),
    direction_affineSpan, direction_affineSpan, hspan]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma setOf_ineq_and_eq_eq (L_ineq : Finset (E →ᵃ[ℝ] ℝ))
    (L_eq : Set (E →ᵃ[ℝ] ℝ)) :
    {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧ (∀ ℓ ∈ L_eq, ℓ z = 0)} =
      {z | ∀ ℓ ∈ (L_ineq : Set _) ∪ L_eq ∪ (- ·) '' L_eq, ℓ z ≤ 0} := by
  ext z
  simp only [mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨hi, he⟩ ℓ h => ?_, fun h => ⟨fun ℓ hℓ => h ℓ (.inl (.inl hℓ)), fun ℓ hℓ =>
    le_antisymm (h ℓ (.inl (.inr hℓ))) (neg_nonpos.1 (h (-ℓ) (.inr ⟨ℓ, hℓ, rfl⟩)))⟩⟩
  rcases h with (hℓ | hℓ) | ⟨m, hm, rfl⟩
  · exact hi ℓ hℓ
  · exact (he ℓ hℓ).le
  · simp only [FunLike.coe_neg, Pi.neg_apply, neg_nonpos]; exact (he m hm).ge

/-- Any compact convex polytope cut out by a finite set `L_ineq` of affine inequalities `ℓ ≤ 0`
together with finitely many affine equations `L_eq` has at most `L_ineq.card` geometric facets. -/
theorem IsPolytope.ncard_facets_le_of_ineq_eq [FiniteDimensional ℝ E] {Q : Set E}
    (hQ : IsPolytope Q) (L_ineq : Finset (E →ᵃ[ℝ] ℝ)) {L_eq : Set (E →ᵃ[ℝ] ℝ)}
    (hLeq : L_eq.Finite)
    (hQeq : Q = {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧ (∀ ℓ ∈ L_eq, ℓ z = 0)}) :
    (facets Q).ncard ≤ L_ineq.card := by
  classical
  let L_all : Set (E →ᵃ[ℝ] ℝ) := (L_ineq : Set _) ∪ L_eq ∪ (- ·) '' L_eq
  have hLall : L_all.Finite := (L_ineq.finite_toSet.union hLeq).union (hLeq.image _)
  have hQL : Q = {z | ∀ ℓ ∈ L_all, ℓ z ≤ 0} := by
    rw [hQeq, setOf_ineq_and_eq_eq]
  have hsub : facets Q ⊆ (fun ℓ : E →ᵃ[ℝ] ℝ => {z ∈ Q | ℓ z = 0}) '' (L_ineq : Set _) := by
    intro G ⟨hPF, hGne, hdim⟩
    obtain ⟨L₀, hL₀, hGeq⟩ := hPF.exists_eq_zero_of_isHPolytope hLall hQL hQ hGne
    have hneq : G ≠ Q := fun hGQ => by rw [hGQ] at hdim; omega
    obtain ⟨zQ, hzQ, hzGn⟩ : ∃ z ∈ Q, z ∉ G := by
      by_contra! hsubQ; exact hneq (Subset.antisymm hPF.subset hsubQ)
    obtain ⟨ℓ, hℓ₀, hℓnz⟩ : ∃ ℓ ∈ L₀, ℓ zQ ≠ 0 := by
      by_contra! hzero; exact hzGn (hGeq ▸ ⟨hzQ, hzero⟩)
    have hℓ_ineq : ℓ ∈ L_ineq := by
      rcases hL₀ hℓ₀ with (h | h) | ⟨m, hm, rfl⟩
      · exact h
      · exact absurd ((hQeq ▸ hzQ).2 ℓ h) hℓnz
      · change -(m zQ) ≠ 0 at hℓnz
        exact absurd ((hQeq ▸ hzQ).2 m hm) (neg_ne_zero.1 hℓnz)
    let W : Set E := {z ∈ Q | ℓ z = 0}
    have hWeq : W = {x ∈ Q | ∀ m ∈ ({ℓ} : Set (E →ᵃ[ℝ] ℝ)), m x = 0} := by
      ext z; simp only [W, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    have hWF : IsPolytopeFace Q W :=
      hWeq ▸ isPolytopeFace_of_eq_zero hLall hQL (IsPolytope.convex hQ)
        (singleton_subset_iff.2 (hL₀ hℓ₀))
    have hGW : G ⊆ W := fun z hz => ⟨hPF.subset hz, (hGeq ▸ hz).2 ℓ hℓ₀⟩
    have hWQ : W ⊂ Q := ⟨hWF.subset, fun hsub => hℓnz (hsub hzQ).2⟩
    have hWdim_lt : affineDim W < affineDim Q := by
      refine Submodule.finrank_strictMono
        (lt_of_le_of_ne (vectorSpan_mono ℝ hWF.subset) fun heq => ?_)
      apply hWQ.ne
      have haff := affineSpan_eq_of_subset_of_vectorSpan_eq (hGne.mono hGW) hWF.subset heq
      have hWspan := hWF.inter_affineSpan_eq hQ (hGne.mono hGW)
      rw [haff] at hWspan
      exact hWspan.symm.trans (inter_eq_left.2 (subset_affineSpan ℝ Q))
    have hWG : W = G := by
      have hWdim_eq : affineDim G = affineDim W := by
        have := Submodule.finrank_mono (vectorSpan_mono ℝ hGW)
        change affineDim G ≤ affineDim W at this
        omega
      have hspan := Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hGW) hWdim_eq
      have haff := affineSpan_eq_of_subset_of_vectorSpan_eq hGne hGW hspan
      calc W = Q ∩ (affineSpan ℝ W : Set E) := (hWF.inter_affineSpan_eq hQ (hGne.mono hGW)).symm
        _ = Q ∩ (affineSpan ℝ G : Set E) := by rw [haff]
        _ = G := hPF.inter_affineSpan_eq hQ hGne
    exact ⟨ℓ, hℓ_ineq, hWG⟩
  refine (Set.ncard_le_ncard hsub ((L_ineq.finite_toSet).image _)).trans ?_
  exact (Set.ncard_image_le L_ineq.finite_toSet).trans_eq (Set.ncard_coe_finset L_ineq)

end GeometryHelpers

section IrredundantFacets

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma affineMap_zero_on_affineSpan {Q : Set E} (ℓ : E →ᵃ[ℝ] ℝ)
    (hzero : ∀ y ∈ Q, ℓ y = 0) {w : E} (hw : w ∈ affineSpan ℝ Q) : ℓ w = 0 := by
  rw [← Subtype.range_coe (s := Q), mem_affineSpan_iff_eq_affineCombination] at hw
  obtain ⟨s, c, hc, rfl⟩ := hw
  rw [Finset.map_affineCombination s _ c hc ℓ,
    Finset.affineCombination_eq_linear_combination _ _ _ hc]
  exact Finset.sum_eq_zero fun v _ => by
    simp only [Function.comp_apply, hzero v.val v.property, smul_zero]

omit [FiniteDimensional ℝ E] in
open Classical in
private lemma vectorSpan_facet_eq_inf_ker {Q : Set E} {Lmin : Finset (E →ᵃ[ℝ] ℝ)}
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ℓ ∈ Lmin) {p : E} (hpQ : p ∈ Q) (hp0 : ℓ p = 0)
    (hp_strict : ∀ m ∈ Lmin.erase ℓ, m p < 0) :
    vectorSpan ℝ {z ∈ Q | ℓ z = 0} = vectorSpan ℝ Q ⊓ ℓ.linear.ker := by
  let F : Set E := {z ∈ Q | ℓ z = 0}
  refine le_antisymm (le_inf (vectorSpan_mono ℝ fun _ h => h.1) ?_) fun v ⟨hvQ, hvker⟩ => ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ℓ.linear_apply_vsub, vsub_eq_sub, ha.2, hb.2, sub_zero]
  · let Eℓ := Lmin.erase ℓ
    let s : ℝ := if hE : Eℓ.Nonempty then
      min 1 (Eℓ.inf' hE fun m => (-m p) / (|m.linear v| + 1)) else 1
    have hs_pos : 0 < s := by
      dsimp only [s]
      split_ifs with hE
      · exact lt_min_iff.2 ⟨one_pos, (Finset.lt_inf'_iff hE).2 fun m hm =>
          div_pos (neg_pos.2 (hp_strict m hm)) (by positivity)⟩
      · exact one_pos
    have hval (m : E →ᵃ[ℝ] ℝ) : m (p + s • v) = m p + s * m.linear v := by
      rw [add_comm p (s • v), ← vadd_eq_add, m.map_vadd p (s • v), vadd_eq_add, map_smul,
        smul_eq_mul, add_comm]
    have hstep_aff : p + s • v ∈ affineSpan ℝ Q := by
      rw [add_comm, ← vadd_eq_add]
      exact vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan
        (subset_affineSpan ℝ Q hpQ) ((vectorSpan ℝ Q).smul_mem s hvQ)
    have hstep_mem : p + s • v ∈ F := by
      refine ⟨?_, ?_⟩
      · rw [hQmin]
        refine ⟨hstep_aff, fun m hm => ?_⟩
        by_cases hmℓ : m = ℓ
        · subst hmℓ
          rw [hval, LinearMap.mem_ker.1 hvker, mul_zero, add_zero, hp0]
        · have hmE : m ∈ Eℓ := Finset.mem_erase.2 ⟨hmℓ, hm⟩
          have hs_le : s ≤ (-m p) / (|m.linear v| + 1) := by
            dsimp only [s]
            split_ifs with hE
            · exact (min_le_right 1 _).trans (Finset.inf'_le _ hmE)
            · exact absurd ⟨m, hmE⟩ hE
          have hmul : s * |m.linear v| ≤ -m p := by
            have := mul_le_mul_of_nonneg_right hs_le (by positivity : 0 ≤ |m.linear v| + 1)
            rw [div_mul_cancel₀ _ (by positivity)] at this
            nlinarith [abs_nonneg (m.linear v)]
          rw [hval]
          linarith [(le_abs_self (s * m.linear v)).trans_eq (by rw [abs_mul, abs_of_pos hs_pos])]
      · rw [hval, LinearMap.mem_ker.1 hvker, mul_zero, add_zero, hp0]
    have hvsub : s • v ∈ vectorSpan ℝ F := by
      simpa only [vsub_eq_sub, add_sub_cancel_left] using
        vsub_mem_vectorSpan ℝ hstep_mem ⟨hpQ, hp0⟩
    simpa only [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul] using
      (vectorSpan ℝ F).smul_mem s⁻¹ hvsub

omit [FiniteDimensional ℝ E] in
open Classical in
private lemma minimal_ineq_witness {Q : Set E} (Lmin : Finset (E →ᵃ[ℝ] ℝ))
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    (hmin : ∀ ℓ ∈ Lmin, Q ≠ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0}) :
    ∀ ℓ ∈ Lmin, ∃ w ∈ affineSpan ℝ Q, (∀ m ∈ Lmin.erase ℓ, m w ≤ 0) ∧ 0 < ℓ w := by
  intro ℓ hℓ
  have hsub : Q ⊆ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0} := fun z hz =>
    ⟨subset_affineSpan ℝ Q hz, fun m hm => (hQmin ▸ hz).2 m (Finset.erase_subset ℓ Lmin hm)⟩
  obtain ⟨w, ⟨hw_aff, hw_er⟩, hwQ⟩ :
      ∃ w ∈ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0}, w ∉ Q := by
    by_contra! h
    exact hmin ℓ hℓ (Subset.antisymm hsub h)
  refine ⟨w, hw_aff, hw_er, ?_⟩
  by_contra! hle
  exact hwQ (hQmin ▸ ⟨hw_aff, fun m hm =>
    if heq : m = ℓ then heq ▸ hle else hw_er m (Finset.mem_erase.2 ⟨heq, hm⟩)⟩)

open Classical in
private lemma minimal_ineq_strict_point {Q : Set E} (hQ : IsPolytope Q) (hQn : Q.Nontrivial)
    (Lmin : Finset (E →ᵃ[ℝ] ℝ))
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    (hmin : ∀ ℓ ∈ Lmin, Q ≠ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0}) :
    (∀ ℓ ∈ Lmin, ℓ (vertexCentroid Q) < 0) ∧
      ∀ ℓ ∈ Lmin, ∃ p ∈ Q, ℓ p = 0 ∧ ∀ m ∈ Lmin.erase ℓ, m p < 0 := by
  have hQne : Q.Nonempty := hQn.nonempty
  let b := vertexCentroid Q
  have hbQ : b ∈ Q := vertexCentroid_mem hQ hQne
  have hwit := minimal_ineq_witness Lmin hQmin hmin
  have hb_lt : ∀ ℓ ∈ Lmin, ℓ b < 0 := by
    intro ℓ hℓ
    obtain ⟨w, hw_aff, _, hlw⟩ := hwit ℓ hℓ
    obtain ⟨y, hyQ, hynz⟩ : ∃ y ∈ Q, ℓ y ≠ 0 := by
      by_contra! hzero
      linarith [affineMap_zero_on_affineSpan ℓ hzero hw_aff]
    exact IsPolytope.apply_vertexCentroid_lt hQ hQne (fun z hz => (hQmin ▸ hz).2 ℓ hℓ) hyQ
      (((hQmin ▸ hyQ).2 ℓ hℓ).lt_of_ne hynz)
  refine ⟨hb_lt, fun ℓ hℓ => ?_⟩
  obtain ⟨w, hw_aff, hw_er, hlw⟩ := hwit ℓ hℓ
  have hlb := hb_lt ℓ hℓ
  have hdiff : 0 < ℓ w - ℓ b := sub_pos.2 (hlb.trans hlw)
  let t : ℝ := (-ℓ b) / (ℓ w - ℓ b)
  have ht0 : 0 < t := div_pos (neg_pos.2 hlb) hdiff
  have ht1 : t < 1 := (div_lt_one hdiff).2 (by linarith)
  let p := AffineMap.lineMap b w t
  have hp_aff : p ∈ affineSpan ℝ Q := AffineMap.lineMap_mem t (subset_affineSpan ℝ Q hbQ) hw_aff
  have hp_eval : ∀ φ : E →ᵃ[ℝ] ℝ, φ p = (1 - t) * φ b + t * φ w := fun φ => by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]; ring
  have hp_strict : ∀ m ∈ Lmin.erase ℓ, m p < 0 := fun m hm => by
    have hmb := hb_lt m (Finset.erase_subset ℓ Lmin hm)
    have hmw := hw_er m hm
    rw [hp_eval m]; nlinarith
  have hp0 : ℓ p = 0 := by
    rw [hp_eval ℓ]
    have hdiv : t * (ℓ w - ℓ b) = -ℓ b := div_mul_cancel₀ _ hdiff.ne'
    linarith
  refine ⟨p, hQmin ▸ ⟨hp_aff, fun m hm => ?_⟩, hp0, hp_strict⟩
  exact if heq : m = ℓ then heq ▸ hp0.le else (hp_strict m (Finset.mem_erase.2 ⟨heq, hm⟩)).le

open Classical in
private lemma wall_mem_facets_of_strict_witness {Q : Set E} {L₀ : Set (E →ᵃ[ℝ] ℝ)}
    (hL₀ : L₀.Finite) (hQL₀ : Q = {z | ∀ ℓ ∈ L₀, ℓ z ≤ 0}) (hQ : IsPolytope Q)
    {Lmin : Finset (E →ᵃ[ℝ] ℝ)}
    (hQmin : Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0})
    {b : E} (hbQ : b ∈ Q) {ℓ : E →ᵃ[ℝ] ℝ} (hℓL₀ : ℓ ∈ L₀) (hℓ : ℓ ∈ Lmin) (hℓb : ℓ b < 0)
    {p : E} (hpQ : p ∈ Q) (hp0 : ℓ p = 0) (hp_strict : ∀ m ∈ Lmin.erase ℓ, m p < 0) :
    {z ∈ Q | ℓ z = 0} ∈ facets Q := by
  have hWeq : {z ∈ Q | ℓ z = 0} = {z ∈ Q | ∀ m ∈ ({ℓ} : Set (E →ᵃ[ℝ] ℝ)), m z = 0} := by
    ext z; simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  refine ⟨hWeq ▸ isPolytopeFace_of_eq_zero hL₀ hQL₀ (IsPolytope.convex hQ)
    (singleton_subset_iff.2 hℓL₀), ⟨p, hpQ, hp0⟩, ?_⟩
  let φ : vectorSpan ℝ Q →ₗ[ℝ] ℝ := ℓ.linear.domRestrict (vectorSpan ℝ Q)
  have hker_eq : Submodule.map (vectorSpan ℝ Q).subtype φ.ker = vectorSpan ℝ Q ⊓ ℓ.linear.ker := by
    ext v
    simp only [Submodule.mem_map, Submodule.coe_subtype, LinearMap.mem_ker,
      LinearMap.domRestrict_apply, Submodule.mem_inf, φ]
    exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ ⟨u.property, hu⟩, fun ⟨hvQ, hvk⟩ => ⟨⟨v, hvQ⟩, hvk, rfl⟩⟩
  have hdim_ker : affineDim {z ∈ Q | ℓ z = 0} = finrank ℝ φ.ker := by
    rw [affineDim, vectorSpan_facet_eq_inf_ker hQmin hℓ hpQ hp0 hp_strict, ← hker_eq]
    exact Submodule.finrank_map_subtype_eq _ _
  let u : vectorSpan ℝ Q := ⟨p -ᵥ b, vsub_mem_vectorSpan ℝ hpQ hbQ⟩
  have hu : φ u = ℓ p - ℓ b := by
    change ℓ.linear (p -ᵥ b) = ℓ p - ℓ b
    rw [ℓ.linear_apply_vsub p b, vsub_eq_sub]
  have hφu : φ u ≠ 0 := by linarith [hp0, hℓb]
  have hrange : φ.range = ⊤ :=
    eq_top_iff.2 fun y _ => ⟨(y / φ u) • u, by
      simp only [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφu]⟩
  have hrn := φ.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, finrank_self] at hrn
  rw [hdim_ker, affineDim]
  omega

/-- **Irredundant facet H-representation of a polytope**: any nontrivial compact convex polytope
`Q ⊆ E` is cut out inside `affineSpan ℝ Q` by a finite set `Lmin` of affine inequalities `ℓ ≤ 0`,
each defining a distinct geometric facet `{z ∈ Q | ℓ z = 0} ∈ facets Q`, so
`Lmin.card ≤ (facets Q).ncard`. -/
theorem IsPolytope.exists_irredundant_facets_le {Q : Set E} (hQ : IsPolytope Q)
    (hQn : Q.Nontrivial) :
    ∃ Lmin : Finset (E →ᵃ[ℝ] ℝ),
      Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0} ∧
      Lmin.card ≤ (facets Q).ncard := by
  classical
  obtain ⟨_, L₀, hL₀, hQL₀⟩ := isPolytope_iff_isHPolytope.1 hQ
  let L0f : Finset (E →ᵃ[ℝ] ℝ) := hL₀.toFinset
  let Good : Finset (E →ᵃ[ℝ] ℝ) → Prop :=
    fun L => Q = {z ∈ (affineSpan ℝ Q : Set E) | ∀ ℓ ∈ L, ℓ z ≤ 0}
  have hL0_good : Good L0f := by
    ext z
    simp only [L0f, hL₀.mem_toFinset, mem_ofPred_eq]
    refine ⟨fun hz => ⟨subset_affineSpan ℝ Q hz, ?_⟩, fun ⟨_, hz⟩ => by rw [hQL₀]; exact hz⟩
    rw [hQL₀] at hz
    exact hz
  have hcands : (L0f.powerset.filter Good).Nonempty :=
    ⟨L0f, Finset.mem_filter.2 ⟨Finset.mem_powerset_self L0f, hL0_good⟩⟩
  obtain ⟨Lmin, hLmin_mem, hLmin_card⟩ :=
    (L0f.powerset.filter Good).exists_min_image Finset.card hcands
  obtain ⟨hLmin_sub, hQmin⟩ := Finset.mem_filter.1 hLmin_mem
  have hLmin_sub' : Lmin ⊆ L0f := Finset.mem_powerset.1 hLmin_sub
  have hmin : ∀ ℓ ∈ Lmin, Q ≠ {z ∈ (affineSpan ℝ Q : Set E) | ∀ m ∈ Lmin.erase ℓ, m z ≤ 0} := by
    intro ℓ hℓ hbad
    have hcard := hLmin_card (Lmin.erase ℓ) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset ℓ Lmin).trans hLmin_sub'), hbad⟩)
    have := Finset.card_erase_lt_of_mem hℓ
    omega
  obtain ⟨hb_lt, hpoint⟩ := minimal_ineq_strict_point hQ hQn Lmin hQmin hmin
  choose p_of hpQ hp0 hp_strict using hpoint
  have hbQ : vertexCentroid Q ∈ Q := vertexCentroid_mem hQ hQn.nonempty
  let wall : (E →ᵃ[ℝ] ℝ) → Set E := fun ℓ => {z ∈ Q | ℓ z = 0}
  have hmaps : MapsTo wall (Lmin : Set (E →ᵃ[ℝ] ℝ)) (facets Q) := fun ℓ hℓ =>
    wall_mem_facets_of_strict_witness hL₀ hQL₀ hQ hQmin hbQ (hL₀.mem_toFinset.1 (hLmin_sub' hℓ))
      hℓ (hb_lt ℓ hℓ) (hpQ ℓ hℓ) (hp0 ℓ hℓ) (hp_strict ℓ hℓ)
  have hinj : InjOn wall (Lmin : Set (E →ᵃ[ℝ] ℝ)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    by_contra hne
    have hmem2 : p_of ℓ₁ hℓ₁ ∈ wall ℓ₂ := heq ▸ ⟨hpQ ℓ₁ hℓ₁, hp0 ℓ₁ hℓ₁⟩
    linarith [hp_strict ℓ₁ hℓ₁ ℓ₂ (Finset.mem_erase.2 ⟨Ne.symm hne, hℓ₂⟩), hmem2.2]
  refine ⟨Lmin, hQmin, ?_⟩
  rw [← Set.ncard_coe_finset Lmin, ← hinj.ncard_image]
  exact Set.ncard_le_ncard hmaps.image_subset (IsPolytope.finite_facets hQ)

end IrredundantFacets

end Cslib.Polyhedra

section AffineAndLinearProjections

open Cslib.Polyhedra Module

/-- Any affine image of a finite-dimensional compact convex polytope with at most `r` facets
yields a polytope extension with at most `r` facets. -/
theorem hasPolytopeExtension_of_affineImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {Q : Set E}
    (hQ : IsPolytope Q) (π : E →ᵃ[ℝ] (ι → ℝ)) (hπ : π '' Q = P) {r : ℕ}
    (hr : (facets Q).ncard ≤ r) :
    HasPolytopeExtension P r := by
  let d := Module.finrank ℝ E
  let eE : E ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun
  let Φ : E →ᵃ[ℝ] ((ι → ℝ) × (Fin d → ℝ)) :=
    { toFun := fun z => (π z, eE z)
      linear := π.linear.prod eE.toLinearMap
      map_vadd' := fun p v => by
        refine Prod.ext ?_ ?_
        · have h := π.map_vadd p v
          rwa [vadd_eq_add, vadd_eq_add] at h
        · change eE (v + p) = eE.toLinearMap v + eE p
          rw [map_add]
          rfl }
  let ψ : ((ι → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] E := eE.symm.toLinearMap.toAffineMap.comp AffineMap.snd
  have hψ : ∀ z, ψ (Φ z) = z := fun z => by
    simp only [ψ, Φ, AffineMap.comp_apply, AffineMap.coe_mk, AffineMap.coe_snd,
      LinearMap.coe_toAffineMap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine ⟨d, Φ '' Q, IsPolytope.image hQ Φ, ?_,
    (ncard_facets_image_of_leftInverse hψ Q).trans_le hr⟩
  rw [← hπ, Set.image_image]
  rfl

/-- Any linear image of a finite-dimensional compact convex polytope with at most `r` facets yields
a polytope extension with at most `r` facets. -/
theorem hasPolytopeExtension_of_linearImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {Q : Set E}
    (hQ : IsPolytope Q) (π : E →ₗ[ℝ] (ι → ℝ)) (hπ : π '' Q = P) {r : ℕ}
    (hr : (facets Q).ncard ≤ r) :
    HasPolytopeExtension P r :=
  hasPolytopeExtension_of_affineImage hQ π.toAffineMap hπ hr

/-- `HasPolytopeExtension P r` holds if and only if `P` is the image of some polytope
`Q ⊆ Fin d → ℝ` with at most `r` facets under a linear map. -/
theorem hasPolytopeExtension_iff_exists_linearImage {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {r : ℕ} :
    HasPolytopeExtension P r ↔
      ∃ (d : ℕ) (Q : Set (Fin d → ℝ)) (π : (Fin d → ℝ) →ₗ[ℝ] (ι → ℝ)),
        IsPolytope Q ∧ π '' Q = P ∧ (facets Q).ncard ≤ r := by
  constructor
  · rintro ⟨d, Q, hQ, hπ, hr⟩
    let E := (ι → ℝ) × (Fin d → ℝ)
    let m := Module.finrank ℝ E
    let eE : E ≃ₗ[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ E).equivFun
    let π : (Fin m → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      (LinearMap.fst ℝ (ι → ℝ) (Fin d → ℝ)).comp eE.symm.toLinearMap
    refine ⟨m, eE.toLinearMap.toAffineMap '' Q, π,
      IsPolytope.image hQ eE.toLinearMap.toAffineMap, ?_, ?_⟩
    · rw [← hπ, Set.image_image]
      refine Set.image_congr fun z _ => ?_
      simp only [π, eE, LinearMap.coe_toAffineMap, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.fst_apply]
    · rw [ncard_facets_image_of_leftInverse (ψ := eE.symm.toLinearMap.toAffineMap)
        (fun z => by simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]) Q]
      exact hr
  · rintro ⟨d, Q, π, hQ, hπ, hr⟩
    exact hasPolytopeExtension_of_linearImage hQ π hπ hr

end AffineAndLinearProjections

section PolytopeExtensionToEF

open Cslib.Polyhedra Module

open Classical in
private lemma pi_eq_sum_smul_single {κ : Type*} [Fintype κ] (z : κ → ℝ) :
    z = ∑ j : κ, z j • Pi.single j (1 : ℝ) := by
  ext k
  rw [Finset.sum_apply, Fintype.sum_eq_single k (fun j hj => by
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero])]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one]

open Classical in
private lemma affineMap_apply_pi {κ : Type*} [Fintype κ] (ℓ : (κ → ℝ) →ᵃ[ℝ] ℝ) (z : κ → ℝ) :
    ℓ z = (∑ j : κ, ℓ.linear (Pi.single j 1) * z j) + ℓ 0 := by
  have hval : ℓ z = ℓ.linear z + ℓ 0 := by
    simpa only [vadd_eq_add, add_zero] using ℓ.map_vadd 0 z
  rw [hval]
  conv_lhs => rw [pi_eq_sum_smul_single z, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma hasExtendedFormulation_empty {ι : Type*} [Fintype ι] (r : ℕ) :
    HasExtendedFormulation (∅ : Set (ι → ℝ)) r := by
  refine HasExtendedFormulation.of_le (Nat.zero_le r) ?_
  refine ⟨0, 1, 0, 0, 0, 0, 0, fun _ => (1 : ℝ), fun x => ?_⟩
  simp only [Set.mem_empty_iff_false, Matrix.zero_mulVec, add_zero, le_rfl, true_and, false_iff,
    not_exists]
  intro _ h
  have h0 : (0 : ℝ) = 1 := by
    simpa only [Pi.zero_apply] using congrFun h 0
  norm_num at h0

private lemma hasExtendedFormulation_singleton {ι : Type*} [Fintype ι] (x₀ : ι → ℝ) (r : ℕ) :
    HasExtendedFormulation ({x₀} : Set (ι → ℝ)) r := by
  classical
  refine HasExtendedFormulation.of_le (Nat.zero_le r) ?_
  let e := Fintype.card ι
  let eι := Fintype.equivFin ι
  refine ⟨0, e, 0, 0, 0, Matrix.of (fun i j => if eι j = i then (1 : ℝ) else 0), 0,
    x₀ ∘ eι.symm, fun x => ?_⟩
  simp only [Set.mem_singleton_iff, zero_mulVec, add_zero, le_rfl, true_and]
  constructor
  · intro h
    refine ⟨0, funext fun i => ?_⟩
    subst h
    simp only [mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
    rw [Fintype.sum_eq_single (eι.symm i) (fun j hj => by
      simp only [ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      intro heq
      exact absurd (eι.eq_symm_apply.2 heq) hj)]
    simp only [eι.apply_symm_apply, ↓reduceIte, one_mul]
  · rintro ⟨_, hx⟩
    ext j
    have h := congrFun hx (eι j)
    simp only [mulVec, dotProduct, Matrix.of_apply, Function.comp_apply] at h
    rw [Fintype.sum_eq_single j (fun i hi => by
      simp only [ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      intro heq
      exact absurd (eι.injective heq) hi)] at h
    simpa only [↓reduceIte, one_mul, eι.symm_apply_apply] using h

private lemma extensionComplexity_le_of_irredundant_hrep {κ : Type*} [Fintype κ]
    {Q' : Set (κ → ℝ)} (hz₀ : ∃ z₀, z₀ ∈ Q') (Lmin : Finset ((κ → ℝ) →ᵃ[ℝ] ℝ))
    (hQ'min : Q' = {z ∈ (affineSpan ℝ Q' : Set (κ → ℝ)) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0}) :
    extensionComplexity Q' ≤ Lmin.card := by
  classical
  obtain ⟨z₀, hz₀⟩ := hz₀
  let W := vectorSpan ℝ Q'
  let qDim := Module.finrank ℝ ((κ → ℝ) ⧸ W)
  let eW : ((κ → ℝ) ⧸ W) ≃ₗ[ℝ] (Fin qDim → ℝ) := (Module.finBasis ℝ _).equivFun
  let πW : (κ → ℝ) →ₗ[ℝ] (Fin qDim → ℝ) := eW.toLinearMap.comp W.mkQ
  have hAff_eq : ∀ z : κ → ℝ, z ∈ affineSpan ℝ Q' ↔ πW z = πW z₀ := fun z => by
    have hz₀_aff : z₀ ∈ affineSpan ℝ Q' := subset_affineSpan ℝ Q' hz₀
    rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hz₀_aff, direction_affineSpan,
      vsub_eq_sub, ← Submodule.Quotient.mk_eq_zero W, ← Submodule.mkQ_apply W, ← eW.map_eq_zero_iff,
      map_sub, map_sub, sub_eq_zero]
    simp only [πW, LinearMap.comp_apply, LinearEquiv.coe_coe, eq_comm]
  let s := Fintype.card Lmin
  let eL : Fin s ≃ Lmin := (Fintype.equivFin Lmin).symm
  let E : Matrix (Fin s) κ ℝ := Matrix.of fun i j => (eL i).val.linear (Pi.single j 1)
  let g : Fin s → ℝ := fun i => -(eL i).val 0
  let E' : Matrix (Fin qDim) κ ℝ := Matrix.of fun k j => πW (Pi.single j 1) k
  let g' : Fin qDim → ℝ := πW z₀
  have hQ'eq : Q' = {z | E *ᵥ z ≤ g} ∩ {z | E' *ᵥ z = g'} := by
    rw [hQ'min]
    ext z
    simp only [mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq, hAff_eq]
    rw [and_comm]
    refine and_congr ?_ ?_
    · rw [Pi.le_def]
      constructor
      · intro hz i
        have hle := hz (eL i).val (eL i).property
        rw [affineMap_apply_pi] at hle
        simp only [E, g, mulVec, dotProduct, Matrix.of_apply]
        linarith
      · intro hz ℓ hℓ
        have hle := hz (eL.symm ⟨ℓ, hℓ⟩)
        simp only [E, g, mulVec, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply] at hle
        rw [affineMap_apply_pi]
        linarith
    · have hπW : E' *ᵥ z = πW z := by
        ext k
        conv_rhs => rw [pi_eq_sum_smul_single z, map_sum, Finset.sum_apply]
        simp only [E', mulVec, dotProduct, Matrix.of_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hπW]
  rw [hQ'eq, ← Fintype.card_coe Lmin]
  simpa only [s, Fintype.card_fin] using
    ((isExtendedFormulation_setOf_mulVec_le E g).inter_mulVec_eq E' g').extensionComplexity_le

/-- **Theorem 3, `(ii) ⇒ (iii)`**: if `P ⊆ ι → ℝ` is the projection of a compact convex polytope `Q`
with at most `r` geometric facets, then `P` has an extended formulation with at most `r`
inequalities [FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3]. -/
theorem HasPolytopeExtension.hasExtendedFormulation {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {r : ℕ} (h : HasPolytopeExtension P r) : HasExtendedFormulation P r := by
  classical
  rcases h with ⟨d, Q, hQ, hπ, hr⟩
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · rw [Set.image_empty] at hπ
    subst hπ
    exact hasExtendedFormulation_empty r
  rcases Q.subsingleton_or_nontrivial with hQsub | hQn
  · obtain ⟨z₀, hz₀⟩ := hQne
    have hQsing : Q = {z₀} := hQsub.eq_singleton_of_mem hz₀
    rw [hQsing, Set.image_singleton] at hπ
    subst hπ
    exact hasExtendedFormulation_singleton z₀.1 r
  let κ := ι ⊕ Fin d
  let Φ : ((ι → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun (x, y) => Sum.elim x y
      invFun := fun z => (z ∘ Sum.inl, z ∘ Sum.inr)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => Sum.elim_comp_inl_inr _
      map_add' := fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)
      map_smul' := fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl) }
  let Q' : Set (κ → ℝ) := Φ.toLinearMap.toAffineMap '' Q
  have hQ' : IsPolytope Q' := IsPolytope.image hQ Φ.toLinearMap.toAffineMap
  have hQ'n : Q'.Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := hQn
    exact ⟨Φ a, ⟨a, ha, rfl⟩, Φ b, ⟨b, hb, rfl⟩, Φ.injective.ne hab⟩
  have hQ'facets : (facets Q').ncard = (facets Q).ncard :=
    ncard_facets_image_of_leftInverse (ψ := Φ.symm.toLinearMap.toAffineMap)
      (fun z => Φ.left_inv z) Q
  obtain ⟨Lmin, hQ'min, hLmin_card⟩ := IsPolytope.exists_irredundant_facets_le hQ' hQ'n
  have hxcQ' : extensionComplexity Q' ≤ Lmin.card :=
    extensionComplexity_le_of_irredundant_hrep hQ'n.nonempty Lmin hQ'min
  let linProj : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun z i => z (.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj : P = linProj '' Q' := by
    rw [← hπ, Set.image_image]
    rfl
  have hxcP : extensionComplexity P ≤ r :=
    calc extensionComplexity P = extensionComplexity (linProj '' Q') := by rw [hproj]
      _ ≤ extensionComplexity Q' := extensionComplexity_image_linearMap_le Q' linProj
      _ ≤ Lmin.card := hxcQ'
      _ ≤ (facets Q').ncard := Nat.cast_le.2 hLmin_card
      _ = (facets Q).ncard := by rw [hQ'facets]
      _ ≤ r := Nat.cast_le.2 hr
  exact extensionComplexity_le_iff_hasExtendedFormulation.1 hxcP

end PolytopeExtensionToEF

section SlackMatrixToPolytopeExtension

open Cslib.Polyhedra

open Classical in
private lemma mul_submatrix_active_cols {μ ν : Type*} {r : ℕ}
    (T : Matrix μ (Fin r) ℝ) (U : Matrix (Fin r) ν ℝ)
    (eρ : {k : Fin r // ∃ i : μ, T i k ≠ 0} ≃
      Fin (Fintype.card {k : Fin r // ∃ i : μ, T i k ≠ 0})) :
    Matrix.of (fun i k => T i (eρ.symm k).val) * Matrix.of (fun k j => U (eρ.symm k).val j) =
      T * U := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_equiv eρ.symm _ (fun k => T i k.val * U k.val j) (fun _ => rfl)]
  have hsub :
      (∑ k : {k : Fin r // ∃ i : μ, T i k ≠ 0}, T i k.val * U k.val j) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r => ∃ i : μ, T i k ≠ 0), T i k * U k j :=
    (Finset.sum_subtype (Finset.univ.filter (fun k : Fin r => ∃ i : μ, T i k ≠ 0))
      (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun k => T i k * U k j)).symm
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
  have h0 : T i k = 0 := by
    by_contra hne
    exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, i, hne⟩)
  simp only [h0, zero_mul]

private lemma slackLift_isBounded {ι μ : Type*} [Fintype ι] {d : ℕ}
    {P : Set (ι → ℝ)} (hPbd : Bornology.IsBounded P)
    {A : Matrix μ ι ℝ} {b : μ → ℝ} {T' : Matrix μ (Fin d) ℝ}
    (hT' : ∀ i k, 0 ≤ T' i k) (hactive : ∀ k : Fin d, ∃ i : μ, T' i k ≠ 0)
    {Q : Set ((ι → ℝ) × (Fin d → ℝ))} (hQsubP : Prod.fst '' Q ⊆ P)
    (hQdef : ∀ z ∈ Q, (∀ k, 0 ≤ z.2 k) ∧ A *ᵥ z.1 + T' *ᵥ z.2 = b) :
    Bornology.IsBounded Q := by
  obtain ⟨Cx0, hCx0⟩ := isBounded_iff_forall_norm_le.1 hPbd
  let Cx := max Cx0 0
  have hCx_nn : 0 ≤ Cx := le_max_right _ _
  choose iOf hiOf using hactive
  let bound : Fin d → ℝ := fun k =>
    (|b (iOf k)| + (∑ j : ι, |A (iOf k) j|) * Cx) / T' (iOf k) k
  let Cy : ℝ := ∑ k : Fin d, bound k
  have hbound_nn : ∀ k, 0 ≤ bound k := fun k => by
    refine div_nonneg ?_ (hT' (iOf k) k)
    exact add_nonneg (abs_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hCx_nn)
  have hCy_nn : 0 ≤ Cy := Finset.sum_nonneg fun k _ => hbound_nn k
  refine isBounded_iff_forall_norm_le.2 ⟨max Cx Cy, fun z hz => ?_⟩
  rcases hQdef z hz with ⟨hy_nn, hEq⟩
  have hx_norm : ‖z.1‖ ≤ Cx := (hCx0 z.1 (hQsubP ⟨z, hz, rfl⟩)).trans (le_max_left _ _)
  have hy_norm : ‖z.2‖ ≤ Cy := by
    rw [pi_norm_le_iff_of_nonneg hCy_nn]
    intro k
    have hpos : 0 < T' (iOf k) k := (hT' (iOf k) k).lt_of_ne' (hiOf k)
    have hrow := congrFun hEq (iOf k)
    simp only [Pi.add_apply, mulVec, dotProduct] at hrow
    have hle_sum : T' (iOf k) k * z.2 k ≤ ∑ k' : Fin d, T' (iOf k) k' * z.2 k' :=
      Finset.single_le_sum (fun k' _ => mul_nonneg (hT' (iOf k) k') (hy_nn k')) (Finset.mem_univ k)
    have hAx_bound : -(∑ j : ι, |A (iOf k) j|) * Cx ≤ ∑ j : ι, A (iOf k) j * z.1 j := by
      have habs : |∑ j : ι, A (iOf k) j * z.1 j| ≤ (∑ j : ι, |A (iOf k) j|) * Cx := by
        calc |∑ j : ι, A (iOf k) j * z.1 j|
            ≤ ∑ j : ι, |A (iOf k) j * z.1 j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : ι, |A (iOf k) j| * ‖z.1 j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, Real.norm_eq_abs]
          _ ≤ ∑ j : ι, |A (iOf k) j| * Cx := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ((norm_le_pi_norm z.1 j).trans hx_norm) (abs_nonneg _)
          _ = (∑ j : ι, |A (iOf k) j|) * Cx := (Finset.sum_mul _ _ _).symm
      linarith [(abs_le.1 habs).1]
    have hmul_le : T' (iOf k) k * z.2 k ≤ |b (iOf k)| + (∑ j : ι, |A (iOf k) j|) * Cx := by
      linarith [le_abs_self (b (iOf k))]
    have hyk_le : z.2 k ≤ bound k := (le_div_iff₀ hpos).2 (by simpa only [mul_comm] using hmul_le)
    rw [Real.norm_eq_abs, abs_of_nonneg (hy_nn k)]
    exact hyk_le.trans (Finset.single_le_sum (fun k' _ => hbound_nn k') (Finset.mem_univ k))
  simpa only [Prod.norm_def] using max_le_max hx_norm hy_norm

/-- **Theorem 3, `(i) ⇒ (ii)` (explicit factorization form)**: if `P ⊆ ι → ℝ` has H- and
V-representations `(A, b)` and `V` on finite index sets, and `T * U = A.slackMatrix b V` with
`T ≥ 0`, `U ≥ 0` and inner dimension `r`, then `P` has a polytope extension with at most `r`
geometric facets [FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3]. -/
theorem hasPolytopeExtension_of_mul_eq_slackMatrix {ι μ ν : Type*} [Fintype ι]
    [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    {r : ℕ} {T : Matrix μ (Fin r) ℝ} {U : Matrix (Fin r) ν ℝ}
    (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V))
    (hT : ∀ i k, 0 ≤ T i k) (hU : ∀ k j, 0 ≤ U k j) (hTU : T * U = A.slackMatrix b V) :
    HasPolytopeExtension P r := by
  classical
  let colActive := {k : Fin r // ∃ i : μ, T i k ≠ 0}
  let d := Fintype.card colActive
  let eρ : colActive ≃ Fin d := Fintype.equivFin colActive
  let T' : Matrix μ (Fin d) ℝ := Matrix.of fun i k => T i (eρ.symm k).val
  let U' : Matrix (Fin d) ν ℝ := Matrix.of fun k j => U (eρ.symm k).val j
  have hT' : ∀ i k, 0 ≤ T' i k := fun i k => hT i (eρ.symm k).val
  have hU' : ∀ k j, 0 ≤ U' k j := fun k j => hU (eρ.symm k).val j
  have hT'U' : T' * U' = A.slackMatrix b V := (mul_submatrix_active_cols T U eρ).trans hTU
  have hEF := isExtendedFormulation_of_mul_eq_slackMatrix hA hV hT' hU' hT'U'
  let Q : Set ((ι → ℝ) × (Fin d → ℝ)) :=
    {z | (∀ k : Fin d, 0 ≤ z.2 k) ∧ A *ᵥ z.1 + T' *ᵥ z.2 = b}
  have hπ : Prod.fst '' Q = P := by
    ext x
    rw [hEF x]
    simp only [Q, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, zero_mulVec,
      zero_add, neg_mulVec, one_mulVec, Pi.le_def, Pi.zero_apply, neg_nonpos]
    rfl
  let ineq : Fin d → ((ι → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] ℝ := fun k =>
    { toFun := fun z => -z.2 k
      linear :=
        { toFun := fun z => -z.2 k
          map_add' := fun _ _ => neg_add _ _
          map_smul' := fun _ _ => (mul_neg _ _).symm }
      map_vadd' := fun _ _ => by
        simp only [vadd_eq_add, Prod.snd_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          neg_add_rev, add_comm] }
  let eqMap : μ → ((ι → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] ℝ := fun i =>
    { toFun := fun z => (A *ᵥ z.1 + T' *ᵥ z.2) i - b i
      linear :=
        { toFun := fun z => (A *ᵥ z.1 + T' *ᵥ z.2) i
          map_add' := fun u v => by
            simp only [Prod.fst_add, Prod.snd_add, mulVec_add, Pi.add_apply]; ring
          map_smul' := fun c z => by
            simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply]; ring }
      map_vadd' := fun z v => by
        simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, mulVec_add, Pi.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        ring }
  let L_ineq : Finset (((ι → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] ℝ) := Finset.univ.image ineq
  let L_eq : Set (((ι → ℝ) × (Fin d → ℝ)) →ᵃ[ℝ] ℝ) := Set.range eqMap
  have hLeq : L_eq.Finite := Set.finite_range eqMap
  have hQeq : Q = {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧ (∀ ℓ ∈ L_eq, ℓ z = 0)} := by
    ext z
    simp only [Q, L_ineq, L_eq, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, neg_nonpos, sub_eq_zero, ineq, eqMap,
      AffineMap.coe_mk, funext_iff, Set.mem_ofPred_eq]
  have hPbd : Bornology.IsBounded P := IsVPolytope.isBounded ⟨Set.range V, Set.finite_range V, hV⟩
  have hQbd : Bornology.IsBounded Q := slackLift_isBounded hPbd hT'
    (fun k => (eρ.symm k).property) (fun _ hx => hπ ▸ hx) (fun _ hz => hz)
  have hQ : IsPolytope Q := by
    refine isPolytope_iff_isHPolytope.2 ⟨hQbd, (L_ineq : Set _) ∪ L_eq ∪ (- ·) '' L_eq,
      (L_ineq.finite_toSet.union hLeq).union (hLeq.image _), ?_⟩
    rw [hQeq, setOf_ineq_and_eq_eq]
  refine ⟨d, Q, hQ, hπ, ?_⟩
  calc (facets Q).ncard ≤ L_ineq.card := IsPolytope.ncard_facets_le_of_ineq_eq hQ L_ineq hLeq hQeq
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
    _ = d := Finset.card_fin d
    _ ≤ r := by
      simpa only [d, Fintype.card_fin] using
        Fintype.card_subtype_le (fun k : Fin r => ∃ i : μ, T i k ≠ 0)

/-- **Theorem 3, `(i) ⇒ (ii)`**: if `(A.slackMatrix b V).nonnegRank ≤ r`, then `P` has a
polytope extension with at most `r` geometric facets
[FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3]. -/
theorem hasPolytopeExtension_of_nonnegRank_slackMatrix_le {ι μ ν : Type*} [Fintype ι]
    [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V)) {r : ℕ}
    (h : (A.slackMatrix b V).nonnegRank ≤ r) :
    HasPolytopeExtension P r := by
  obtain ⟨T, U, hT, hU, hTU⟩ := (Matrix.nonnegRank_le_iff).1 h
  exact hasPolytopeExtension_of_mul_eq_slackMatrix hA hV hT hU hTU

end SlackMatrixToPolytopeExtension

section YannakakisTheorem3

open Cslib.Polyhedra

private lemma hasPolytopeExtension_of_subsingleton {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hPsub : P.Subsingleton) (r : ℕ) : HasPolytopeExtension P r := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, ∅, ⟨∅, Set.finite_empty, convexHull_empty.symm⟩, Set.image_empty _, ?_⟩
    have hfac : facets (∅ : Set ((ι → ℝ) × (Fin 0 → ℝ))) = ∅ := by
      ext G
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ⟨hPF, hGne, _⟩
      exact hGne.ne_empty (Set.subset_empty_iff.1 hPF.subset)
    rw [hfac, Set.ncard_empty]
    exact Nat.zero_le r
  · have hPsing : P = {x₀} := hPsub.eq_singleton_of_mem hx₀
    subst hPsing
    let q₀ : (ι → ℝ) × (Fin 0 → ℝ) := (x₀, 0)
    let Q : Set ((ι → ℝ) × (Fin 0 → ℝ)) := {q₀}
    have hQ : IsPolytope Q := ⟨{q₀}, Set.finite_singleton q₀, (convexHull_singleton q₀).symm⟩
    have hQdim : affineDim Q = 0 := by
      rw [affineDim, vectorSpan_singleton, finrank_bot]
    have hfac : facets Q = ∅ := by
      ext G
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ⟨_, _, hdim⟩
      omega
    exact ⟨0, Q, hQ, Set.image_singleton, by rw [hfac, Set.ncard_empty]; exact Nat.zero_le r⟩

/-- **Theorem 3, `(iii) ⇒ (ii)`**: every compact convex polytope `P ⊆ ι → ℝ` admitting an extended
formulation with `r` inequalities is the coordinate projection of a polytope `Q` with at most `r`
geometric facets [FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3]. -/
theorem HasExtendedFormulation.hasPolytopeExtension_of_isPolytope {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsPolytope P) {r : ℕ} (h : HasExtendedFormulation P r) :
    HasPolytopeExtension P r := by
  classical
  rcases P.subsingleton_or_nontrivial with hPsub | hPn
  · exact hasPolytopeExtension_of_subsingleton hPsub r
  obtain ⟨S, hSfin, hPS⟩ := hP
  obtain ⟨_, L, hLfin, hPL⟩ := isPolytope_iff_isHPolytope.1 ⟨S, hSfin, hPS⟩
  have : Finite L := hLfin.to_subtype
  have : Finite S := hSfin.to_subtype
  let A : Matrix L ι ℝ := Matrix.of fun ℓ j => ℓ.val.linear (Pi.single j 1)
  let b : L → ℝ := fun ℓ => -ℓ.val 0
  let V : S → ι → ℝ := Subtype.val
  have hA : P = {x | A *ᵥ x ≤ b} := by
    rw [hPL]
    ext x
    simp only [Set.mem_ofPred_eq, Pi.le_def, mulVec, dotProduct, A, b, Matrix.of_apply,
      Subtype.forall]
    refine forall₂_congr fun ℓ _ => ?_
    rw [affineMap_apply_pi ℓ x]
    exact ⟨fun hle => by linarith, fun hle => by linarith⟩
  have hV : P = convexHull ℝ (Set.range V) := by
    simpa only [V, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hPS
  have hxc : extensionComplexity P ≤ r := extensionComplexity_le_iff_hasExtendedFormulation.2 h
  rw [extensionComplexity_eq_nonnegRank_slackMatrix hA hV hPn] at hxc
  exact hasPolytopeExtension_of_nonnegRank_slackMatrix_le hA hV hxc

/-- **Yannakakis's theorem, `(iii) ⇔ (ii)`**: a compact convex polytope `P ⊆ ι → ℝ` has an extended
formulation with `r` inequalities if and only if it is the projection of a polytope `Q` with at most
`r` geometric facets [FioriniMassarPokuttaTiwaryDeWolf2015, Theorem 3]. -/
theorem hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsPolytope P) {r : ℕ} :
    HasExtendedFormulation P r ↔ HasPolytopeExtension P r :=
  ⟨fun h => h.hasPolytopeExtension_of_isPolytope hP, fun h => h.hasExtendedFormulation⟩

/-- **Yannakakis's factorization theorem (`r > 0`)**: for any `r > 0` and any polytope `P ⊆ ι → ℝ`
presented by finite H- and V-representations `(A, b)` and `V`, the following are equivalent:
(i) the slack matrix `A.slackMatrix b V` has nonnegative rank at most `r`;
(ii) `P` is the projection of a polytope with at most `r` geometric facets;
(iii) `P` has an extended formulation with `r` inequalities
[FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1, Theorem 3]. -/
theorem hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le {ι μ ν : Type*}
    [Fintype ι] [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ}
    {V : ν → ι → ℝ} (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull ℝ (Set.range V))
    {r : ℕ} (hr : 0 < r) :
    (HasExtendedFormulation P r ↔ HasPolytopeExtension P r) ∧
      (HasPolytopeExtension P r ↔ (A.slackMatrix b V).nonnegRank ≤ r) := by
  have hP : IsPolytope P := ⟨Set.range V, Set.finite_range V, hV⟩
  have h12 := hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope hP (r := r)
  have h13 : HasExtendedFormulation P r ↔ (A.slackMatrix b V).nonnegRank ≤ r :=
    (extensionComplexity_le_iff_hasExtendedFormulation.symm).trans
      (extensionComplexity_le_iff_nonnegRank_slackMatrix_le hA hV hr)
  exact ⟨h12, h12.symm.trans h13⟩

/-- **Yannakakis's factorization theorem (`dim P ≥ 1`)**: for any nontrivial polytope `P ⊆ ι → ℝ`
(equivalently `1 ≤ affineDim P`, matching [FioriniMassarPokuttaTiwaryDeWolf2015, Section 3.1,
Theorem 3]) presented by finite H- and V-representations `(A, b)` and `V`, the three conditions
(i) slack matrix nonnegative rank at most `r`, (ii) polytope extension with at most `r` facets, and
(iii) extended formulation with `r` inequalities are equivalent for every `r : ℕ`. -/
theorem hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
    {ι μ ν : Type*} [Fintype ι] [Finite μ] [Finite ν] {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ}
    {b : μ → ℝ} {V : ν → ι → ℝ} (hA : P = {x | A *ᵥ x ≤ b})
    (hV : P = convexHull ℝ (Set.range V)) (hP : P.Nontrivial) {r : ℕ} :
    (HasExtendedFormulation P r ↔ HasPolytopeExtension P r) ∧
      (HasPolytopeExtension P r ↔ (A.slackMatrix b V).nonnegRank ≤ r) := by
  have hPoly : IsPolytope P := ⟨Set.range V, Set.finite_range V, hV⟩
  have h12 := hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope hPoly (r := r)
  have h13 : HasExtendedFormulation P r ↔ (A.slackMatrix b V).nonnegRank ≤ r := by
    rw [← extensionComplexity_le_iff_hasExtendedFormulation,
      extensionComplexity_eq_nonnegRank_slackMatrix hA hV hP]
  exact ⟨h12, h12.symm.trans h13⟩

end YannakakisTheorem3
