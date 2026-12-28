/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatchingHull
public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching

/-!
# Bipartite matching polytopes with prescribed coverage

In this independent formulation, requiring coverage of selected vertices amounts to saturating
the corresponding rows and columns of the fractional matching polytope. Its convex hull
description then uses only matching indicators that cover those vertices.

## Main definitions

* `matchingPolytopeWithCoverage` imposes unit row and column sums at prescribed vertices.

## Main results

* `matchingIndicator_mem_matchingPolytopeWithCoverage_iff` characterizes feasible indicators.
* `matchingPolytopeWithCoverage_eq_convexHull` gives the hull of indicators with prescribed
  coverage.
* `perfectMatchingPolytope_eq_convexHull` specializes this to coverage of every vertex.

## References

* `matchingIndicator_mem_matchingPolytope_iff` and `matchingPolytope_eq_convexHull` in
  `BipartiteMatchingHull.lean`.
* `mem_matchedLeft` and `mem_matchedRight` in `AugmentingPath.lean`, and
  `IsPerfectMatching` in `WeightedMatching.lean`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Fractional matchings of `G` with unit sums at the left vertices in `S` and the right
vertices in `T`. -/
@[expose] def matchingPolytopeWithCoverage (G : L × R → Bool) (S : Finset L) (T : Finset R) :
    Set (Matrix L R ℝ) :=
  {x | x ∈ matchingPolytope G ∧ (∀ i ∈ S, ∑ j, x i j = 1) ∧ ∀ j ∈ T, ∑ i, x i j = 1}

private theorem sum_indicator_eq_one_iff {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (h : ∀ i j, p i → p j → i = j) :
    (∑ i, if p i then (1 : ℝ) else 0) = 1 ↔ ∃ i, p i := by
  simp only [sum_boole, Nat.cast_eq_one, card_eq_one_iff_existsUnique, mem_filter, mem_univ,
    true_and]
  exact ⟨ExistsUnique.exists, fun ⟨i, hi⟩ => ⟨i, hi, fun j hj => h j i hj hi⟩⟩

variable [DecidableEq L] [DecidableEq R]

/-- A matching indicator meets the coverage constraints exactly when the matching covers all
prescribed vertices. -/
theorem matchingIndicator_mem_matchingPolytopeWithCoverage_iff
    (G : L × R → Bool) (S : Finset L) (T : Finset R) (M : Finset (L × R)) :
    matchingIndicator M ∈ matchingPolytopeWithCoverage G S T ↔
      IsMatching G M ∧ S ⊆ matchedLeft M ∧ T ⊆ matchedRight M := by
  change (matchingIndicator M ∈ matchingPolytope G ∧
    (∀ i ∈ S, ∑ j, matchingIndicator M i j = 1) ∧
    ∀ j ∈ T, ∑ i, matchingIndicator M i j = 1) ↔ _
  rw [matchingIndicator_mem_matchingPolytope_iff]
  refine and_congr_right fun hM => and_congr ?_ ?_
  · exact forall₂_congr fun i _ => (sum_indicator_eq_one_iff _ (hM.2.1 i)).trans
      mem_matchedLeft.symm
  · exact forall₂_congr fun j _ => (sum_indicator_eq_one_iff _ (fun i k => hM.2.2 i k j)).trans
      mem_matchedRight.symm

private theorem sum_weighted_sum {ι : Type*} [Fintype ι] (a b : ℝ) (f g : ι → ℝ) :
    (∑ i, (a * f i + b * g i)) = a * (∑ i, f i) + b * (∑ i, g i) := by
  rw [sum_add_distrib, mul_sum, mul_sum]

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
private theorem row_sum_combination (a b : ℝ) (x y : Matrix L R ℝ) (i : L) :
    (∑ j, (a • x + b • y) i j) = a * (∑ j, x i j) + b * (∑ j, y i j) :=
  sum_weighted_sum a b (x i) (y i)

omit [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem column_sum_combination (a b : ℝ) (x y : Matrix L R ℝ) (j : R) :
    (∑ i, (a • x + b • y) i j) = a * (∑ i, x i j) + b * (∑ i, y i j) :=
  sum_weighted_sum a b (fun i => x i j) (fun i => y i j)

private theorem eq_one_of_weighted_sum_eq_one {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (hsum : a * u + b * v = 1) : u = 1 := by
  refine hu.antisymm (le_of_not_gt fun hlt => ?_)
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
    (mul_le_mul_of_nonneg_left hv hb)
  rw [hsum, mul_one, mul_one, hab] at h
  exact (lt_irrefl 1) h

omit [DecidableEq L] [DecidableEq R] in
private theorem coverage_of_combination_left {G : L × R → Bool} {S : Finset L} {T : Finset R}
    {x y : Matrix L R ℝ} {a b : ℝ} (hx : x ∈ matchingPolytope G)
    (hy : y ∈ matchingPolytope G) (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : a • x + b • y ∈ matchingPolytopeWithCoverage G S T) :
    x ∈ matchingPolytopeWithCoverage G S T := by
  refine ⟨hx, fun i hi => ?_, fun j hj => ?_⟩
  · have hrow := h.2.1 i hi
    rw [row_sum_combination] at hrow
    exact eq_one_of_weighted_sum_eq_one ha hb hab (hx.2.2.1 i) (hy.2.2.1 i) hrow
  · have hcol := h.2.2 j hj
    rw [column_sum_combination] at hcol
    exact eq_one_of_weighted_sum_eq_one ha hb hab (hx.2.2.2 j) (hy.2.2.2 j) hcol

/-- Fractional matchings with prescribed coverage form the convex hull of indicators of
matchings that cover those vertices. -/
theorem matchingPolytopeWithCoverage_eq_convexHull
    (G : L × R → Bool) (S : Finset L) (T : Finset R) :
    matchingPolytopeWithCoverage G S T =
      convexHull ℝ (matchingIndicator '' {M | IsMatching G M ∧
        S ⊆ matchedLeft M ∧ T ⊆ matchedRight M}) := by
  let H := convexHull ℝ (matchingIndicator '' {M | IsMatching G M ∧
    S ⊆ matchedLeft M ∧ T ⊆ matchedRight M})
  have hconv : Convex ℝ (matchingPolytope G) := by
    rw [matchingPolytope_eq_convexHull G]
    exact convex_convexHull ℝ _
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  -- The implication is preserved by strict convex combinations because a unit sum in
  -- the combination forces a unit sum in each of its two constituents.
  · have hrestrict : matchingPolytope G ⊆
        {x | x ∈ matchingPolytope G ∧ (x ∈ matchingPolytopeWithCoverage G S T → x ∈ H)} := by
      refine (matchingPolytope_eq_convexHull G).le.trans
        (convexHull_min ?_ (convex_iff_forall_pos.mpr ?_))
      · rintro _ ⟨M, hM, rfl⟩
        refine ⟨(matchingIndicator_mem_matchingPolytope_iff G M).mpr hM, fun hx => ?_⟩
        exact subset_convexHull ℝ _ ⟨M,
          (matchingIndicator_mem_matchingPolytopeWithCoverage_iff G S T M).mp hx, rfl⟩
      · intro x hx y hy a b ha hb hab
        refine ⟨hconv hx.1 hy.1 ha.le hb.le hab, fun hz => ?_⟩
        have hx' := coverage_of_combination_left hx.1 hy.1 ha hb.le hab hz
        have hy' := coverage_of_combination_left hy.1 hx.1 hb ha.le
          (by rwa [add_comm b a]) (by rwa [add_comm (b • y) (a • x)])
        exact convex_convexHull ℝ _ (hx.2 hx') (hy.2 hy') ha.le hb.le hab
    intro x hx
    exact (hrestrict hx.1).2 hx
  · rintro _ ⟨M, hM, rfl⟩
    exact (matchingIndicator_mem_matchingPolytopeWithCoverage_iff G S T M).mpr hM
  · intro x hx y hy a b ha hb hab
    refine ⟨hconv hx.1 hy.1 ha hb hab, fun i hi => ?_, fun j hj => ?_⟩
    · rw [row_sum_combination, hx.2.1 i hi, hy.2.1 i hi, mul_one, mul_one, hab]
    · rw [column_sum_combination, hx.2.2 j hj, hy.2.2 j hj, mul_one, mul_one, hab]

/-- Fractional matchings saturating every vertex form the convex hull of perfect matching
indicators. -/
theorem perfectMatchingPolytope_eq_convexHull (G : L × R → Bool) :
    matchingPolytopeWithCoverage G univ univ =
      convexHull ℝ (matchingIndicator '' {M | IsPerfectMatching G M}) := by
  rw [matchingPolytopeWithCoverage_eq_convexHull]
  simp only [Finset.univ_subset_iff, IsPerfectMatching]

-- A single edge can cover prescribed vertices on both sides while leaving other vertices free.
private example :
    let G : Bool × Bool → Bool := fun _ => true
    let M : Finset (Bool × Bool) := {(false, true)}
    matchingIndicator M ∈ matchingPolytopeWithCoverage G {false} {true} ∧
      matchingIndicator M ∉ matchingPolytopeWithCoverage G univ univ := by
  intro G M
  rw [matchingIndicator_mem_matchingPolytopeWithCoverage_iff,
    matchingIndicator_mem_matchingPolytopeWithCoverage_iff]
  constructor <;> decide

-- The only left vertex is isolated, so its row cannot be saturated.
private example :
    matchingPolytopeWithCoverage (fun _ : Unit × Unit => false) univ univ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hzero := hx.1.2.1 () () rfl
  have hone := hx.2.1 () (mem_univ ())
  simp [hzero] at hone

end Cslib.Algorithms.Lean.MaxFlow
