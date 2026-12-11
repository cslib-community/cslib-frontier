/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension

set_option linter.privateModule false

/-!
# Tests for facet-count polytope extensions and Yannakakis's theorem

Verifies `HasPolytopeExtension`, `IsPolytope.ncard_facets_le_of_ineq_eq`,
`IsPolytope.exists_irredundant_facets_le`, and the three-way equivalences in
`FacetExtension.lean` on concrete instances:
* positive witness `[0, 1] ⊆ Fin 1 → ℝ` with full three-way equivalence at `r = 2`,
* negative sharpness witness `¬ HasPolytopeExtension [0, 1] 1`,
* the 6-facet hexagon admitting a `5`-facet polytope extension via its `5`-inequality extended
  formulation,
* zero-dimensional boundary witnesses (`{0}` and `∅` at `r = 0`),
* boundary `ncard_facets_le_of_ineq_eq`, `exists_irredundant_facets_le` (including `{0}` and `∅`),
  `HasExtendedFormulation.of_le`, `hasPolytopeExtension_of_affineImage`,
  `hasPolytopeExtension_of_nonnegRank_slackMatrix_le`, and `ncard_facets_image_of_injective`
  checks,
* linear-projection witness via `hasPolytopeExtension_of_linearImage`.
-/

open Matrix Set
open scoped BigOperators

namespace CslibFrontierTests.ExtendedFormulationFacet

open Cslib.Polyhedra

private abbrev unitA : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
private abbrev unitb : Fin 2 → ℝ := ![1, 0]
private abbrev unitV : Fin 2 → Fin 1 → ℝ := ![fun _ => 0, fun _ => 1]
private abbrev unitInterval : Set (Fin 1 → ℝ) := {x | unitA *ᵥ x ≤ unitb}

private lemma mem_unitInterval_iff (x : Fin 1 → ℝ) :
    x ∈ unitInterval ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp only [unitInterval, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two, mulVec, dotProduct,
    Fin.sum_univ_one, unitA, unitb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, neg_mul, neg_nonpos, and_comm]

private lemma unitInterval_eq_convexHull :
    unitInterval = convexHull ℝ (Set.range unitV) := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_unitInterval_iff] at hx
    have hmem : ∀ i : Fin 2, unitV i ∈ Set.range unitV := fun i => ⟨i, rfl⟩
    have hx_eq : x = (1 - x 0) • unitV 0 + x 0 • unitV 1 := by
      ext j
      fin_cases j
      norm_num [unitV]
    rw [hx_eq]
    exact convex_convexHull ℝ (Set.range unitV)
      (subset_convexHull ℝ _ (hmem 0)) (subset_convexHull ℝ _ (hmem 1))
      (sub_nonneg.2 hx.2) hx.1 (sub_add_cancel 1 (x 0))
  · refine convexHull_min (fun _ ⟨i, hi⟩ => ?_) ?_
    · subst hi
      rw [mem_unitInterval_iff]
      fin_cases i <;> norm_num [unitV]
    · intro x hx y hy a b ha hb hab
      rw [mem_unitInterval_iff] at hx hy ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
      nlinarith

private lemma unitInterval_nontrivial : unitInterval.Nontrivial :=
  ⟨fun _ => 0, (mem_unitInterval_iff _).2 ⟨le_rfl, zero_le_one⟩,
   fun _ => 1, (mem_unitInterval_iff _).2 ⟨zero_le_one, le_rfl⟩,
   fun h => by simpa only [zero_ne_one] using congrFun h 0⟩

private theorem unitInterval_affineDim_pos : 1 ≤ affineDim unitInterval :=
  affineDim_pos_iff_nontrivial.2 unitInterval_nontrivial

private lemma slackMatrix_unitInterval :
    unitA.slackMatrix unitb unitV = !![(1 : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.slackMatrix_apply, unitA, unitb, unitV, dotProduct, Fin.sum_univ_one]

/-- Positive non-vacuity instance: `[0, 1]` satisfies all three equivalent Theorem 3 conditions
at `r = 2`, giving `HasPolytopeExtension unitInterval 2`. -/
private theorem unitInterval_theorem3_two :
    HasExtendedFormulation unitInterval 2 ∧ HasPolytopeExtension unitInterval 2 ∧
      (unitA.slackMatrix unitb unitV).nonnegRank ≤ 2 := by
  have heq := hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
    (P := unitInterval) rfl unitInterval_eq_convexHull unitInterval_nontrivial (r := 2)
  have hEF : HasExtendedFormulation unitInterval 2 :=
    extensionComplexity_le_iff_hasExtendedFormulation.1 (by
      simpa only [Fintype.card_fin] using
        (isExtendedFormulation_setOf_mulVec_le unitA unitb).extensionComplexity_le)
  have hPE : HasPolytopeExtension unitInterval 2 := heq.1.1 hEF
  exact ⟨hEF, hPE, heq.2.1 hPE⟩

/-- Negative / sharpness witness: `[0, 1]` has `nonnegRank = 2 > 1`, so neither an extended
formulation nor a polytope extension with at most `1` facet exists. -/
private theorem unitInterval_not_one :
    ¬ HasExtendedFormulation unitInterval 1 ∧ ¬ HasPolytopeExtension unitInterval 1 := by
  have heq := hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
    (P := unitInterval) rfl unitInterval_eq_convexHull unitInterval_nontrivial (r := 1)
  have hnot_rk : ¬ (unitA.slackMatrix unitb unitV).nonnegRank ≤ 1 := by
    intro hrk
    obtain ⟨T, U, _, _, hTU⟩ := (Matrix.nonnegRank_le_iff).1 hrk
    rw [slackMatrix_unitInterval] at hTU
    have h00 : T 0 0 * U 0 0 = 1 := by
      have h := congrFun (congrFun hTU 0) 0
      norm_num [Matrix.mul_apply, Fin.sum_univ_one] at h
      exact h
    have h11 : T 1 0 * U 0 1 = 1 := by
      have h := congrFun (congrFun hTU 1) 1
      norm_num [Matrix.mul_apply, Fin.sum_univ_one] at h
      exact h
    have h01 : T 0 0 = 0 ∨ U 0 1 = 0 := by
      have h := congrFun (congrFun hTU 0) 1
      norm_num [Matrix.mul_apply, Fin.sum_univ_one] at h
      exact h
    rcases h01 with hT0 | hU1
    · rw [hT0, zero_mul] at h00; exact zero_ne_one h00
    · rw [hU1, mul_zero] at h11; exact zero_ne_one h11
  have hnotPE : ¬ HasPolytopeExtension unitInterval 1 := fun h => hnot_rk (heq.2.1 h)
  exact ⟨fun h => hnotPE (heq.1.1 h), hnotPE⟩

private abbrev hexA : Matrix (Fin 6) (Fin 2) ℝ :=
  !![1, 1; 0, 1; -1, 1; -1, -1; 0, -1; 1, -1]
private abbrev hexb : Fin 6 → ℝ := ![2, 1, 2, 2, 1, 2]
private abbrev hexagon : Set (Fin 2 → ℝ) := {x | hexA *ᵥ x ≤ hexb}

private lemma hexagon_coords_le {x : Fin 2 → ℝ} (hx : x ∈ hexagon) :
    x 0 + x 1 ≤ 2 ∧ x 1 ≤ 1 ∧ -x 0 + x 1 ≤ 2 ∧
      -x 0 - x 1 ≤ 2 ∧ -x 1 ≤ 1 ∧ x 0 - x 1 ≤ 2 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, hexA, hexb] at h0 h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma hexagon_isPolytope : IsPolytope hexagon := by
  refine isPolytope_iff_isHPolytope.2 ⟨?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.2 ⟨2, fun x hx => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexagon_coords_le hx
    intro i
    fin_cases i <;>
      simp only [Real.norm_eq_abs, abs_le] <;>
      norm_num <;>
      constructor <;>
      linarith
  · let ℓ : Fin 6 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
      { toFun := fun x => (hexA *ᵥ x) i - hexb i
        linear :=
          { toFun := fun x => (hexA *ᵥ x) i
            map_add' := fun u v => by simp only [mulVec_add, Pi.add_apply]
            map_smul' := fun c x => by simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]; rfl }
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, mulVec_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          ring }
    refine ⟨Set.range ℓ, Set.finite_range ℓ, ?_⟩
    ext x
    simp only [hexagon, Set.mem_ofPred_eq, Pi.le_def, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, sub_nonpos, ℓ, AffineMap.coe_mk]

/-- The 6-facet hexagon admits a polytope extension with at most `5` facets, produced by applying
`(iii) ⇒ (ii)` to its `5`-inequality extended formulation. -/
private theorem hexagon_hasPolytopeExtension_five : HasPolytopeExtension hexagon 5 := by
  let E : Matrix (Fin 5) (Fin 2) ℝ := !![0, 1; 0, -1; -1, 0; 0, 0; 1, 0]
  let F : Matrix (Fin 5) (Fin 1) ℝ := !![1; 1; -1; -1; -1]
  let g : Fin 5 → ℝ := ![1, 1, 1, 0, 1]
  have hEF : IsExtendedFormulation hexagon E F g (0 : Matrix (Fin 0) (Fin 2) ℝ)
      (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexagon_coords_le hx
      let z : ℝ := max (-x 0 - 1) (max 0 (x 0 - 1))
      refine ⟨fun _ => z, fun i => ?_, Subsingleton.elim _ _⟩
      have ha : -x 0 - 1 ≤ z := le_max_left _ _
      have hb : 0 ≤ z := le_max_of_le_right (le_max_left _ _)
      have hc : x 0 - 1 ≤ z := le_max_of_le_right (le_max_right _ _)
      have hd : x 1 + z ≤ 1 := by
        dsimp only [z]
        rcases le_total (-x 0 - 1) (max 0 (x 0 - 1)) with h | h
        · rw [max_eq_right h]
          rcases le_total 0 (x 0 - 1) with h' | h' <;>
            simp only [max_eq_right, max_eq_left, h'] <;> linarith
        · rw [max_eq_left h]; linarith
      have he : -x 1 + z ≤ 1 := by
        dsimp only [z]
        rcases le_total (-x 0 - 1) (max 0 (x 0 - 1)) with h | h
        · rw [max_eq_right h]
          rcases le_total 0 (x 0 - 1) with h' | h' <;>
            simp only [max_eq_right, max_eq_left, h'] <;> linarith
        · rw [max_eq_left h]; linarith
      fin_cases i <;>
        norm_num [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          E, F, g] <;>
        linarith
    · rintro ⟨y, hy, -⟩ i
      have r0 := hy 0
      have r1 := hy 1
      have r2 := hy 2
      have r3 := hy 3
      have r4 := hy 4
      norm_num [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        E, F, g] at r0 r1 r2 r3 r4
      fin_cases i <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_two, hexA, hexb] <;> linarith
  exact (HasExtendedFormulation.hasPolytopeExtension_of_isPolytope hexagon_isPolytope
    ⟨1, 0, E, F, g, 0, 0, 0, hEF⟩)

/-- Boundary `dim = 0` and empty witnesses: both `{0}` and `∅` violate `1 ≤ affineDim` and
`Nontrivial`, while still satisfying `(iii) ⇔ (ii)` at `r = 0`. -/
private theorem boundary_zero_dim :
    affineDim ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = 0 ∧
      ¬ 1 ≤ affineDim ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) ∧
      HasPolytopeExtension ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) 0 ∧
      HasExtendedFormulation ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) 0 ∧
      HasPolytopeExtension (∅ : Set (Fin 1 → ℝ)) 0 := by
  have hdim0 : affineDim ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = 0 := by
    rw [affineDim, vectorSpan_singleton, finrank_bot]
  have hsingP : IsPolytope ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) :=
    ⟨{0}, Set.finite_singleton 0, (convexHull_singleton 0).symm⟩
  have hempP : IsPolytope (∅ : Set (Fin 1 → ℝ)) := ⟨∅, Set.finite_empty, convexHull_empty.symm⟩
  have hsingEF : HasExtendedFormulation ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) 0 :=
    ⟨0, 1, 0, 0, 0, 1, 0, 0, fun x => by
      simp only [Set.mem_singleton_iff, zero_mulVec, add_zero, le_rfl, true_and, one_mulVec,
        exists_const]⟩
  have hempEF : HasExtendedFormulation (∅ : Set (Fin 1 → ℝ)) 0 :=
    ⟨0, 1, 0, 0, 0, 0, 0, 1, fun x => by
      simp only [Set.mem_empty_iff_false, zero_mulVec, add_zero, le_rfl, true_and, false_iff,
        not_exists]
      intro _ h
      have h0 : (0 : ℝ) = 1 := by
        simpa only [Pi.zero_apply, Pi.one_apply] using congrFun h 0
      exact zero_ne_one h0⟩
  exact ⟨hdim0, by omega, hsingEF.hasPolytopeExtension_of_isPolytope hsingP, hsingEF,
    hempEF.hasPolytopeExtension_of_isPolytope hempP⟩

/-- Linear-projection witness: projecting `[0, 1]` via negation preserves its `2`-facet polytope
extension via `hasPolytopeExtension_of_linearImage`. -/
private theorem linearImage_unitInterval_extension :
    HasPolytopeExtension ((- ·) '' unitInterval) 2 := by
  have h2 := unitInterval_theorem3_two.2.1
  rcases hasPolytopeExtension_iff_exists_linearImage.1 h2 with ⟨d, Q, π, hQ, hπ, hr⟩
  let negProj : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := (-LinearMap.id).comp π
  refine hasPolytopeExtension_of_linearImage hQ negProj ?_ hr
  ext x
  simp only [negProj, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
    Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨π z, hπ ▸ ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hπ ▸ hy
    exact ⟨z, hz, rfl⟩

/-- Direct checks for the irredundant-H-rep, facet-count, padding, affine-image, injective-image,
and `r > 0` slack-rank APIs on concrete polytopes. -/
private theorem concrete_facet_api_checks :
    (facets unitInterval).Finite ∧
      (facets unitInterval).ncard ≤ 2 ∧
      (∃ Lmin : Finset ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ),
        unitInterval = {z ∈ (affineSpan ℝ unitInterval : Set _) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0} ∧
        Lmin.card ≤ (facets unitInterval).ncard) ∧
      (∃ Lsing : Finset ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ),
        ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) =
          {z ∈ (affineSpan ℝ {(0 : Fin 1 → ℝ)} : Set _) | ∀ ℓ ∈ Lsing, ℓ z ≤ 0} ∧
        Lsing.card ≤ (facets ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ))).ncard) ∧
      HasExtendedFormulation unitInterval 3 ∧
      HasPolytopeExtension unitInterval 3 ∧
      HasPolytopeExtension unitInterval 2 ∧
      HasExtendedFormulation unitInterval 2 ∧
      (facets (AffineMap.id ℝ (Fin 1 → ℝ) '' unitInterval)).ncard = (facets unitInterval).ncard ∧
      HasPolytopeExtension ((- ·) '' unitInterval) 2 := by
  classical
  have hunitP : IsPolytope unitInterval :=
    ⟨Set.range unitV, Set.finite_range unitV, unitInterval_eq_convexHull⟩
  have hsingP : IsPolytope ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) :=
    ⟨{0}, Set.finite_singleton 0, (convexHull_singleton 0).symm⟩
  let unitℓ : Fin 2 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    ((LinearMap.proj i).comp unitA.mulVecLin).toAffineMap - AffineMap.const ℝ _ (unitb i)
  let L_ineq : Finset ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ) := Finset.univ.image unitℓ
  have hunitEq :
      unitInterval =
        {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧
          ∀ ℓ ∈ (∅ : Set ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ)), ℓ z = 0} := by
    ext x
    have hℓ (i : Fin 2) : unitℓ i x = (unitA *ᵥ x) i - unitb i := rfl
    simp only [unitInterval, L_ineq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, hℓ, sub_nonpos, Set.mem_empty_iff_false,
      IsEmpty.forall_iff, implies_true, and_true, Set.mem_ofPred_eq, Pi.le_def]
  have hncard : (facets unitInterval).ncard ≤ 2 :=
    (IsPolytope.ncard_facets_le_of_ineq_eq hunitP L_ineq Set.finite_empty hunitEq).trans
      ((Finset.card_image_le).trans_eq (Finset.card_fin 2))
  have hEF3 : HasExtendedFormulation unitInterval 3 :=
    unitInterval_theorem3_two.1.of_le (by decide)
  have hPE_aff : HasPolytopeExtension ((- ·) '' unitInterval) 2 :=
    hasPolytopeExtension_of_affineImage hunitP (-LinearMap.id : _ →ₗ[ℝ] _).toAffineMap rfl hncard
  have hPE3 : HasPolytopeExtension unitInterval 3 := by
    have hnonneg : (unitA.slackMatrix unitb unitV).nonnegRank ≤ 3 :=
      unitInterval_theorem3_two.2.2.trans (by decide)
    exact (hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le
      (P := unitInterval) rfl unitInterval_eq_convexHull (r := 3) (by decide)).2.2 hnonneg
  have hPE2 : HasPolytopeExtension unitInterval 2 :=
    hasPolytopeExtension_of_nonnegRank_slackMatrix_le rfl unitInterval_eq_convexHull
      unitInterval_theorem3_two.2.2
  have hiff := hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope hunitP (r := 2)
  exact ⟨IsPolytope.finite_facets hunitP, hncard,
    IsPolytope.exists_irredundant_facets_le hunitP,
    IsPolytope.exists_irredundant_facets_le hsingP,
    hEF3, hPE3, hiff.1 unitInterval_theorem3_two.1,
    HasPolytopeExtension.hasExtendedFormulation hPE2,
    ncard_facets_image_of_injective Function.injective_id unitInterval, hPE_aff⟩

end CslibFrontierTests.ExtendedFormulationFacet
