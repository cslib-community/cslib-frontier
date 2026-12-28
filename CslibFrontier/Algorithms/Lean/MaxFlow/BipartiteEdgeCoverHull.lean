/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatchingHull
import CslibFrontier.Algorithms.Lean.MaxFlow.PerfectMatchingHull
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The unit-box bipartite edge-cover polytope

This independent formulation describes the convex hull of bipartite edge-cover indicators
by support constraints, bounds in `[0, 1]`, and lower bounds on the row and column sums.
The proof gives each possible edge a pair of auxiliary vertices. The complement of the
internal matching entry represents the edge-cover entry, with projection restricted to
graph edges.

## Main definitions

* `IsEdgeCover` says that a finite set of graph edges covers every vertex on both sides.
* `edgeCoverPolytope` is the fractional edge-cover region inside the unit box.

## Main results

* `matchingIndicator_mem_edgeCoverPolytope_iff` characterizes feasible indicators.
* `edgeCoverPolytope_eq_convexHull` identifies the region with the hull of edge-cover indicators.
* `edgeCoverPolytope_nonempty_iff` characterizes feasibility by the absence of isolated vertices.
* `exists_edgeCover_isLeast_iff` characterizes integral attainment for signed linear objectives.

## References

* `matchingPolytopeWithCoverage_eq_convexHull` in `PerfectMatchingHull.lean`.
* Mathlib's `AffineMap.image_convexHull`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix

variable {L R : Type*}

/-- An edge cover uses only graph edges and meets every vertex on both sides. -/
@[expose] def IsEdgeCover [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, G e = true) ∧ matchedLeft M = univ ∧ matchedRight M = univ

/-- The fractional bipartite edge covers with every entry in the unit interval. -/
@[expose] def edgeCoverPolytope [Fintype L] [Fintype R]
    (G : L × R → Bool) : Set (Matrix L R ℝ) :=
  {x | (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i j, G (i, j) = false → x i j = 0) ∧
    (∀ i, 1 ≤ ∑ j, x i j) ∧ ∀ j, 1 ≤ ∑ i, x i j}

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

private theorem one_le_sum_indicator_iff {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    1 ≤ (∑ t, if p t then (1 : ℝ) else 0) ↔ ∃ t, p t := by
  simp only [sum_boole, Nat.one_le_cast, one_le_card, filter_nonempty_iff, mem_univ, true_and]

/-- An indicator satisfies the unit-box edge-cover constraints exactly when its edge set
covers the graph. -/
theorem matchingIndicator_mem_edgeCoverPolytope_iff (G : L × R → Bool) (M : Finset (L × R)) :
    matchingIndicator M ∈ edgeCoverPolytope G ↔ IsEdgeCover G M := by
  constructor
  · intro ⟨_, hz, hr, hc⟩
    refine ⟨?_, univ_subset_iff.mp ?_, univ_subset_iff.mp ?_⟩
    · intro ⟨i, j⟩ hm
      cases h : G (i, j)
      · simpa [matchingIndicator, hm] using hz i j h
      · rfl
    · intro i _
      exact mem_matchedLeft.mpr ((one_le_sum_indicator_iff _).mp (hr i))
    · intro j _
      exact mem_matchedRight.mpr ((one_le_sum_indicator_iff _).mp (hc j))
  · intro ⟨hs, hl, hr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      by_cases he : (i, j) ∈ M <;> simp [matchingIndicator, he, zero_le_one]
    · intro i j h
      have hn : (i, j) ∉ M := fun hm => Bool.false_ne_true (h.symm.trans (hs _ hm))
      simp [matchingIndicator, hn]
    · intro i
      exact (one_le_sum_indicator_iff _).mpr (mem_matchedLeft.mp (hl ▸ mem_univ i))
    · intro j
      exact (one_le_sum_indicator_iff _).mpr (mem_matchedRight.mp (hr ▸ mem_univ j))

omit [DecidableEq L] [DecidableEq R] in
private theorem convex_edgeCoverPolytope (G : L × R → Bool) :
    Convex ℝ (edgeCoverPolytope G) := by
  intro x ⟨hx, hzx, hrx, hcx⟩ y ⟨hy, hzy, hry, hcy⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    change 0 ≤ a * x i j + b * y i j ∧ a * x i j + b * y i j ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha (hx i j).1) (mul_nonneg hb (hy i j).1), ?_⟩
    rw [← hab]
    simpa only [mul_one] using
      add_le_add (mul_le_mul_of_nonneg_left (hx i j).2 ha)
        (mul_le_mul_of_nonneg_left (hy i j).2 hb)
  · intro i j h
    change a * x i j + b * y i j = 0
    simp [hzx i j h, hzy i j h]
  all_goals
    intro v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [← hab]
    first
    | simpa only [mul_one] using
        add_le_add (mul_le_mul_of_nonneg_left (hrx v) ha) (mul_le_mul_of_nonneg_left (hry v) hb)
    | simpa only [mul_one] using
        add_le_add (mul_le_mul_of_nonneg_left (hcx v) ha) (mul_le_mul_of_nonneg_left (hcy v) hb)

-- Each pair has an internal edge. Only graph edges have external connections.
private def coverGadget (G : L × R → Bool) : (L ⊕ (L × R)) × (R ⊕ (L × R)) → Bool
  | (.inl _, .inl _) => false
  | (.inl i, .inr e) => G e && decide (e.1 = i)
  | (.inr e, .inl j) => G e && decide (e.2 = j)
  | (.inr e, .inr f) => decide (e = f)

private noncomputable def coverLift (x : Matrix L R ℝ) :
    Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ :=
  fromBlocks 0
    (of fun i e => if e.1 = i then x i e.2 / (∑ j, x i j) else 0)
    (of fun e j => if e.2 = j then x e.1 j / (∑ i, x i j) else 0)
    (diagonal fun e => 1 - x e.1 e.2)

private theorem coverLift_mem {G : L × R → Bool} {x : Matrix L R ℝ}
    (hx : x ∈ edgeCoverPolytope G) :
    coverLift x ∈ matchingPolytopeWithCoverage (coverGadget G)
      (univ.map ⟨Sum.inl, Sum.inl_injective⟩) (univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  obtain ⟨hb, hz, hr, hc⟩ := hx
  have row_pos i : 0 < ∑ j, x i j := zero_lt_one.trans_le (hr i)
  have col_pos j : 0 < ∑ i, x i j := zero_lt_one.trans_le (hc j)
  have row i : ∑ v, coverLift x (.inl i) v = 1 := by
    simp only [coverLift, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      Matrix.zero_apply, sum_const_zero, zero_add, of_apply, Fintype.sum_prod_type_right,
      sum_ite_eq', mem_univ, ite_true, ← sum_div, div_self (row_pos i).ne']
  have col j : ∑ u, coverLift x u (.inl j) = 1 := by
    simp only [coverLift, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      Matrix.zero_apply, sum_const_zero, zero_add, of_apply, Fintype.sum_prod_type,
      sum_ite_eq', mem_univ, ite_true, ← sum_div, div_self (col_pos j).ne']
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (i | e) (j | f) <;>
      simp only [coverLift, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, of_apply, diagonal_apply]
    · exact le_rfl
    · split <;> first | exact div_nonneg (hb i f.2).1 (row_pos i).le | exact le_rfl
    · split <;> first | exact div_nonneg (hb e.1 j).1 (col_pos j).le | exact le_rfl
    · split <;> first | exact sub_nonneg.mpr (hb e.1 e.2).2 | exact le_rfl
  · rintro (i | e) (j | f) h
    · rfl
    · by_cases hi : f.1 = i
      · subst i
        have hg : G f = false := by simpa [coverGadget] using h
        simp [coverLift, hz _ _ hg]
      · simp [coverLift, hi]
    · by_cases hj : e.2 = j
      · subst j
        have hg : G e = false := by simpa [coverGadget] using h
        simp [coverLift, hz _ _ hg]
      · simp [coverLift, hj]
    · have hne : e ≠ f := by simpa [coverGadget] using h
      simp [coverLift, hne]
  · rintro (i | e)
    · exact (row i).le
    · simp only [coverLift, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        of_apply, diagonal_apply, sum_ite_eq, mem_univ, ite_true]
      exact (add_le_add_left (div_le_self (hb e.1 e.2).1 (hc e.2)) _).trans_eq
        (add_sub_cancel _ _)
  · rintro (j | e)
    · exact (col j).le
    · simp only [coverLift, Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
        of_apply, diagonal_apply, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
      exact (add_le_add_left (div_le_self (hb e.1 e.2).1 (hr e.1)) _).trans_eq
        (add_sub_cancel _ _)
  · rintro _ hi
    obtain ⟨i, _, rfl⟩ := mem_map.mp hi
    exact row i
  · rintro _ hj
    obtain ⟨j, _, rfl⟩ := mem_map.mp hj
    exact col j

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private noncomputable def coverProjection (G : L × R → Bool) :
    Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ →ᵃ[ℝ] Matrix L R ℝ :=
  let internal : Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ →ₗ[ℝ] Matrix L R ℝ :=
    { toFun := fun A => of fun i j =>
        if G (i, j) = true then A (.inr (i, j)) (.inr (i, j)) else 0
      map_add' := fun A B => by
        ext i j
        by_cases h : G (i, j) = true <;> simp [h]
      map_smul' := fun c A => by
        ext i j
        by_cases h : G (i, j) = true <;> simp [h] }
  AffineMap.const ℝ _ (of fun i j => if G (i, j) = true then 1 else 0) - internal.toAffineMap

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem coverProjection_apply (G : L × R → Bool)
    (A : Matrix (L ⊕ (L × R)) (R ⊕ (L × R)) ℝ) (i : L) (j : R) :
    coverProjection G A i j =
      if G (i, j) = true then 1 - A (.inr (i, j)) (.inr (i, j)) else 0 := by
  by_cases h : G (i, j) = true <;> simp [coverProjection, h]

private theorem coverProjection_matchingIndicator {G : L × R → Bool}
    {M : Finset ((L ⊕ (L × R)) × (R ⊕ (L × R)))}
    (hM : IsMatching (coverGadget G) M)
    (hl : ∀ i : L, Sum.inl i ∈ matchedLeft M)
    (hr : ∀ j : R, Sum.inl j ∈ matchedRight M) :
    coverProjection G (matchingIndicator M) ∈ matchingIndicator '' {N | IsEdgeCover G N} := by
  let N : Finset (L × R) :=
    univ.filter fun e => G e = true ∧ (Sum.inr e, Sum.inr e) ∉ M
  have mem_N e : e ∈ N ↔ G e = true ∧ (Sum.inr e, Sum.inr e) ∉ M := by simp [N]
  refine ⟨N, ⟨fun e he => ((mem_N e).mp he).1, ?_, ?_⟩, ?_⟩
  · apply univ_subset_iff.mp
    intro i _
    obtain ⟨j | e, he⟩ := mem_matchedLeft.mp (hl i)
    · exact Bool.false_ne_true (hM.1 _ he) |>.elim
    · have hg : G e = true ∧ e.1 = i := by simpa [coverGadget] using hM.1 _ he
      have hn : (Sum.inr e, Sum.inr e) ∉ M := fun hi =>
        Sum.inl_ne_inr (hM.2.2 _ _ _ he hi)
      rcases e with ⟨i', j⟩
      exact mem_matchedLeft.mpr ⟨j, hg.2 ▸ (mem_N _).mpr ⟨hg.1, hn⟩⟩
  · apply univ_subset_iff.mp
    intro j _
    obtain ⟨i | e, he⟩ := mem_matchedRight.mp (hr j)
    · exact Bool.false_ne_true (hM.1 _ he) |>.elim
    · have hg : G e = true ∧ e.2 = j := by simpa [coverGadget] using hM.1 _ he
      have hn : (Sum.inr e, Sum.inr e) ∉ M := fun hi =>
        Sum.inl_ne_inr (hM.2.1 _ _ _ he hi)
      rcases e with ⟨i, j'⟩
      exact mem_matchedRight.mpr ⟨i, hg.2 ▸ (mem_N _).mpr ⟨hg.1, hn⟩⟩
  · ext i j
    rw [coverProjection_apply]
    by_cases hg : G (i, j) = true <;>
      by_cases hm : (Sum.inr (i, j), Sum.inr (i, j)) ∈ M <;>
      simp [matchingIndicator, mem_N, hg, hm]

/-- The unit-box bipartite edge-cover polytope is the convex hull of edge-cover indicators. -/
theorem edgeCoverPolytope_eq_convexHull (G : L × R → Bool) :
    edgeCoverPolytope G = convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_edgeCoverPolytope G))
  · intro x hx
    have hy := coverLift_mem hx
    rw [matchingPolytopeWithCoverage_eq_convexHull] at hy
    have hp := Set.mem_image_of_mem (coverProjection G) hy
    rw [(coverProjection G).image_convexHull] at hp
    have hproj : coverProjection G (coverLift x) = x := by
      ext i j
      rw [coverProjection_apply]
      cases h : G (i, j)
      · simpa only [h, Bool.false_eq_true, ite_false] using (hx.2.1 i j h).symm
      · simp [coverLift]
    rw [hproj] at hp
    refine convexHull_mono ?_ hp
    rintro _ ⟨_, ⟨M, ⟨hM, hl, hr⟩, rfl⟩, rfl⟩
    exact coverProjection_matchingIndicator hM
      (fun i => hl (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
      (fun j => hr (mem_map.mpr ⟨j, mem_univ _, rfl⟩))
  · rintro _ ⟨M, hM, rfl⟩
    exact (matchingIndicator_mem_edgeCoverPolytope_iff G M).mpr hM

private theorem exists_edgeCover_iff (G : L × R → Bool) :
    (∃ M, IsEdgeCover G M) ↔ (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  constructor
  · rintro ⟨M, hs, hl, hr⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, hj⟩ := mem_matchedLeft.mp (hl ▸ mem_univ i)
      exact ⟨j, hs _ hj⟩
    · obtain ⟨i, hi⟩ := mem_matchedRight.mp (hr ▸ mem_univ j)
      exact ⟨i, hs _ hi⟩
  · rintro ⟨hl, hr⟩
    let M := univ.filter fun e : L × R => G e = true
    have hm e : e ∈ M ↔ G e = true := by simp [M]
    refine ⟨M, fun e he => (hm e).mp he, univ_subset_iff.mp ?_, univ_subset_iff.mp ?_⟩
    · intro i _
      obtain ⟨j, hj⟩ := hl i
      exact mem_matchedLeft.mpr ⟨j, (hm _).mpr hj⟩
    · intro j _
      obtain ⟨i, hi⟩ := hr j
      exact mem_matchedRight.mpr ⟨i, (hm _).mpr hi⟩

omit [DecidableEq L] [DecidableEq R] in
/-- The unit-box edge-cover region is feasible exactly when every vertex has an incident edge. -/
theorem edgeCoverPolytope_nonempty_iff (G : L × R → Bool) :
    (edgeCoverPolytope G).Nonempty ↔
      (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  classical
  rw [edgeCoverPolytope_eq_convexHull, convexHull_nonempty_iff, Set.image_nonempty]
  exact exists_edgeCover_iff G

/-- Every real linear objective has a minimum on the unit-box region at an edge-cover indicator
exactly when the graph has no isolated vertices. The objective coefficients may have any sign. -/
theorem exists_edgeCover_isLeast_iff (G : L × R → Bool)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) :
    (∃ M, IsEdgeCover G M ∧
      IsLeast (objective '' edgeCoverPolytope G) (objective (matchingIndicator M))) ↔
      (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  rw [← exists_edgeCover_iff G]
  refine ⟨fun ⟨M, hM, _⟩ => ⟨M, hM⟩, ?_⟩
  intro h
  obtain ⟨M, hM, hmin⟩ := Set.exists_min_image {M | IsEdgeCover G M}
    (fun M => objective (matchingIndicator M)) (Set.toFinite _) h
  refine ⟨M, hM, ⟨⟨_, (matchingIndicator_mem_edgeCoverPolytope_iff G M).mpr hM, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [edgeCoverPolytope_eq_convexHull] at hx
  refine convexHull_min ?_ (convex_halfSpace_ge objective.isLinear _) hx
  rintro _ ⟨N, hN, rfl⟩
  exact hmin N hN

-- Both edges are forced by the two leaves of the star, and together share the center.
private example :
    let G : Unit × Bool → Bool := fun _ => true
    let M : Finset (Unit × Bool) := {((), false), ((), true)}
    (∀ x ∈ edgeCoverPolytope G, x = matchingIndicator M) ∧
      matchingIndicator M ∈ convexHull ℝ (matchingIndicator '' {N | IsEdgeCover G N}) ∧
      ¬ IsMatching G M := by
  intro G M
  refine ⟨?_, ?_, by decide⟩
  · intro x hx
    ext i j
    cases i
    have hlow : 1 ≤ x () j := by simpa using hx.2.2.2 j
    have hone := le_antisymm (hx.1 () j).2 hlow
    cases j <;> simpa [matchingIndicator, M] using hone
  · rw [← edgeCoverPolytope_eq_convexHull, matchingIndicator_mem_edgeCoverPolytope_iff]
    unfold IsEdgeCover
    decide

-- Two disconnected edges cover the graph. A positive entry between components is forbidden.
private example :
    let G : Bool × Bool → Bool := fun e => e.1 == e.2
    let H := convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M})
    matchingIndicator ({(false, false), (true, true)} : Finset (Bool × Bool)) ∈ H ∧
      (of fun (_ _ : Bool) => (1 : ℝ)) ∉ H := by
  intro G H
  dsimp only [H]
  rw [← edgeCoverPolytope_eq_convexHull]
  refine ⟨(matchingIndicator_mem_edgeCoverPolytope_iff _ _).mpr ?_, ?_⟩
  · unfold IsEdgeCover
    decide
  · intro h
    exact one_ne_zero (h.2.1 false true rfl)

-- The single left vertex is isolated when the right side is empty.
private example : edgeCoverPolytope (fun _ : Unit × Fin 0 => false) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rw [edgeCoverPolytope_nonempty_iff]
  exact fun h => isEmptyElim (h.1 ()).choose

-- With neither side inhabited, the empty cover supplies the unique matrix.
private example :
    matchingIndicator (∅ : Finset (Fin 0 × Fin 0)) ∈
      edgeCoverPolytope (fun _ => false) := by
  rw [matchingIndicator_mem_edgeCoverPolytope_iff]
  unfold IsEdgeCover
  decide

end Cslib.Algorithms.Lean.MaxFlow
