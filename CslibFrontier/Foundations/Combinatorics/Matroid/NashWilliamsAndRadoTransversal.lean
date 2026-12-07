/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frank's Pure-`ℤ` Weighted Matroid Intersection Duality, Rado's Transversal Theorem,
and Nash-Williams's Spanning-Tree Packing and Exact Graph Arboricity Theorems

Strictly zero-`Real` (`assert_not_exists Real`), zero-LP, computable finite matroid and graph
min–max duality theorems over `ℕ` and `ℤ`:

1. **Computable finite submodular-rank matroids (`FinRankMatroid`) and Frank's pure-`ℤ`
   weighted two-matroid intersection weight-splitting theorems** ([Frank1981]; [Edmonds1970];
   [Krogdahl1977]; [Schrijver2003]): both fixed-cardinality `k` and unconstrained signed-weight
   `w : E → ℤ` exact integer weight splitting `w = w₁ + w₂` certifying
   `max_{I ∈ ℐ₁ ∩ ℐ₂} w(I) = min_{w = w₁ + w₂} (M₁.maxIndepWeight w₁ + M₂.maxIndepWeight w₂)`
   (`frank_card_weighted_matroid_intersection`, `frank_weighted_matroid_intersection`,
   `frank_maxWeight_eq_min_optSum`) with zero linear programming and zero `Real`.
2. **Rado's matroid transversal `iff`, Rado–Ore defect transversal min–max, and pure-`ℤ`
   weighted Rado transversal potential duality** ([Rado1942]; [Ore1955]; [Frank1981];
   [Schrijver2003]): `rado_partial_transversal_minmax`, `rado_transversal_iff`,
   `rado_weighted_transversal_duality`.
3. **Computable graphic matroid (`graphicRankMatroid`), Nash-Williams–Tutte edge-disjoint
   spanning-tree packing `iff`, and Tutte–Nash-Williams `2k`-edge-connected theorem**
   ([NashWilliams1961]; [Tutte1961]; [Edmonds1965Lehman]):
   `graphicRankMatroid_indep_and_isBase_iff`, `nash_williams_spanning_tree_packing_iff`,
   `tutte_nash_williams_of_two_mul_edgeCut_le`, `spanning_tree_packing_completeGraph_iff`.
4. **Nash-Williams exact graph arboricity `iff` and closed-form evaluations**
   ([NashWilliams1964]): `nash_williams_arboricity_iff`, `graphArboricity`,
   `graphArboricity_le_iff`, `graphArboricity_completeGraph`,
   `graphArboricity_completeBipartiteGraph`, `graphArboricity_le_three_of_planar_density`.

## Relation to existing modules

* `FinRankMatroid` packages a finite matroid via its computable `ℕ`-valued submodular rank
  function `rk : Finset E → ℕ`, so `Indep`, `IsBase`, and `maxIndepWeight` remain strictly
  computable without `ℕ∞`-valued `Matroid.eRk`. Every `FinRankMatroid`
  converts computably to Mathlib's `Matroid` (`Mathlib.Combinatorics.Matroid.Basic`) via
  `FinRankMatroid.toMatroid`, preserving ground set, independence, and bases
  (`FinRankMatroid.toMatroid_indep_and_isBase_iff`).
* Unweighted Edmonds matroid intersection and Edmonds–Fulkerson matroid union on `Matroid`
  live in `CslibFrontier/Algorithms/Lean/Matroid/Intersection.lean` and
  `CslibFrontier/Algorithms/Lean/Matroid/Union.lean`; the unweighted intersection and `k`-copy
  union stepping stones used internally for Rado and Nash-Williams are kept `private` here.
* `graphicRankMatroid` computes rank directly from Mathlib's computable
  `Fintype.card (edgeSubsetGraph G F).ConnectedComponent`, and the Nash-Williams–Tutte
  tree-packing criterion quantifies directly over Mathlib's
  `Finpartition (Finset.univ : Finset V)`.

## Main definitions

* `Cslib.Combinatorics.MatroidDuality.FinRankMatroid`: computable finite submodular-rank matroid.
* `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.Indep`,
  `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.IsBase`,
  `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.toMatroid`,
  `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.IsWeightOpt`,
  `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.IsCardWeightOpt`,
  `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.maxIndepWeight`: independence, bases,
  Mathlib `Matroid` conversion, and `ℤ`-weight optimality predicates and value on `FinRankMatroid`.
* `Cslib.Combinatorics.MatroidDuality.edgeSubsetGraph`,
  `Cslib.Combinatorics.MatroidDuality.graphicRankMatroid`: spanning edge-subset subgraph and
  computable graphic (cycle) matroid of a finite `SimpleGraph`.
* `Cslib.Combinatorics.MatroidDuality.partitionCrossEdges`,
  `Cslib.Combinatorics.MatroidDuality.inducedEdgeFinset`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity`: cross-partition and induced edge sets
  and computable graph arboricity.

## Main results

* `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.indep_subset_and_augment`: heredity and
  Steinitz augmentation from submodular rank axioms.
* `Cslib.Combinatorics.MatroidDuality.FinRankMatroid.toMatroid_indep_and_isBase_iff`: exact
  agreement of `FinRankMatroid.toMatroid` with `Indep` and `IsBase` on `Finset E`.
* `Cslib.Combinatorics.MatroidDuality.frank_card_weighted_matroid_intersection`,
  `Cslib.Combinatorics.MatroidDuality.frank_weighted_matroid_intersection`,
  `Cslib.Combinatorics.MatroidDuality.frank_maxWeight_eq_min_optSum`: Frank's (1981) pure-`ℤ`
  weighted two-matroid intersection weight-splitting and min–max duality theorems.
* `Cslib.Combinatorics.MatroidDuality.rado_partial_transversal_minmax`,
  `Cslib.Combinatorics.MatroidDuality.rado_transversal_iff`,
  `Cslib.Combinatorics.MatroidDuality.rado_weighted_transversal_duality`: Rado–Ore defect
  min–max, Rado's (1942) matroid transversal theorem, and pure-`ℤ` weighted potential duality.
* `Cslib.Combinatorics.MatroidDuality.graphicRankMatroid_indep_and_isBase_iff`,
  `Cslib.Combinatorics.MatroidDuality.nash_williams_spanning_tree_packing_iff`,
  `Cslib.Combinatorics.MatroidDuality.tutte_nash_williams_of_two_mul_edgeCut_le`,
  `Cslib.Combinatorics.MatroidDuality.spanning_tree_packing_completeGraph_iff`: graphic matroid
  characterization, Nash-Williams–Tutte (1961) tree-packing theorem, `2k`-edge-connected
  corollary, and `K_n` packing threshold `k ≤ n / 2`.
* `Cslib.Combinatorics.MatroidDuality.nash_williams_arboricity_iff`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_le_iff`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_completeGraph`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_completeBipartiteGraph`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_le_three_of_planar_density`:
  Nash-Williams (1964) exact graph arboricity theorem and closed forms for `K_n`, `K_{m,n}`, and
  planar-density graphs.

## References

(Publication metadata and DOIs are verified in `references.bib`; exact internal theorem numbers and
page locators inside paywalled primary PDFs have not been directly inspected and are marked
`unverified` in the results registry.)

* [J. Edmonds, *Lehman's Switching Game and a Theorem of Tutte and
  Nash-Williams*][Edmonds1965Lehman] (*J. Res. Nat. Bur. Standards Sect. B* 69B(1–2), 1965,
  pp. 73–77)
* [J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*][Edmonds1970]
* [A. Frank, *A Weighted Matroid Intersection Algorithm*][Frank1981] (*J. Algorithms* 2(4), 1981,
  pp. 328–336)
* [S. Krogdahl, *The Dependence Graph for Bases in Matroids*][Krogdahl1977] (*Discrete Math.*
  19(1), 1977, pp. 47–59)
* [C. St. J. A. Nash-Williams, *Edge-Disjoint Spanning Trees of Finite Graphs*][NashWilliams1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 445–450)
* [C. St. J. A. Nash-Williams, *Decomposition of Finite Graphs into Forests*][NashWilliams1964]
  (*J. London Math. Soc.* s1-39(1), 1964, p. 12)
* [Ø. Ore, *Graphs and Matching Theorems*][Ore1955] (*Duke Math. J.* 22(4), 1955, pp. 625–639)
* [R. Rado, *A Theorem on Independence Relations*][Rado1942] (*Quart. J. Math.* os-13(1), 1942,
  pp. 83–89)
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
* [W. T. Tutte, *On the Problem of Decomposing a Graph into n Connected Factors*][Tutte1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 221–230)
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.MatroidDuality

open scoped BigOperators

universe u v

/-! ### 1. Computable finite rank-matroids & Frank's (1981) pure-`ℤ` weighted intersection -/

/-- A finite matroid on a `Fintype` ground set `E`, presented by its computable submodular
`ℕ`-valued rank function `rk : Finset E → ℕ`. -/
structure FinRankMatroid (E : Type u) [Fintype E] [DecidableEq E] where
  /-- Submodular rank function on finite subsets of `E`. -/
  rk : Finset E → ℕ
  /-- Empty set has rank zero. -/
  rk_empty : rk ∅ = 0
  /-- Rank is monotone with respect to subset inclusion. -/
  rk_mono : ∀ ⦃A B : Finset E⦄, A ⊆ B → rk A ≤ rk B
  /-- Inserting one element increases rank by at most one. -/
  rk_insert_le : ∀ (e : E) (A : Finset E), rk (insert e A) ≤ rk A + 1
  /-- Submodular inequality on finite subsets of `E`. -/
  rk_submod : ∀ A B : Finset E, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

/-- `I : Finset E` is independent in `M` iff `M.rk I = I.card`. -/
@[expose] def FinRankMatroid.Indep {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (I : Finset E) : Prop :=
  M.rk I = I.card

/-- Computable decidability instance for `FinRankMatroid.Indep`. -/
instance instDecidableFinRankMatroidIndep {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (I : Finset E) : Decidable (M.Indep I) :=
  inferInstanceAs (Decidable (M.rk I = I.card))

/-- `B : Finset E` is a base of `M` iff `B` is independent and `B.card = M.rk Finset.univ`. -/
@[expose] def FinRankMatroid.IsBase {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (B : Finset E) : Prop :=
  M.Indep B ∧ B.card = M.rk Finset.univ

/-- Computable decidability instance for `FinRankMatroid.IsBase`. -/
instance instDecidableFinRankMatroidIsBase {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (B : Finset E) : Decidable (M.IsBase B) :=
  inferInstanceAs (Decidable (M.Indep B ∧ B.card = M.rk Finset.univ))

private theorem rk_le_card {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (A : Finset E) : M.rk A ≤ A.card := by
  induction A using Finset.induction with
  | empty => simp only [M.rk_empty, Finset.card_empty, le_refl]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    exact (M.rk_insert_le e s).trans (Nat.add_le_add_right ih 1)

private theorem rk_union_le_add_card {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (A D : Finset E) : M.rk (A ∪ D) ≤ M.rk A + D.card := by
  induction D using Finset.induction with
  | empty => simp only [Finset.union_empty, Finset.card_empty, add_zero, le_refl]
  | insert e s he ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem he]
    have h1 := M.rk_insert_le e (A ∪ s)
    omega

private theorem rk_insert_eq_of_indep {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) {I : Finset E} (hI : M.Indep I) {e : E}
    (hnot : ¬ M.Indep (insert e I)) : M.rk (insert e I) = M.rk I := by
  by_cases he : e ∈ I
  · rw [Finset.insert_eq_of_mem he]
  · have hle : M.rk I ≤ M.rk (insert e I) := M.rk_mono (Finset.subset_insert e I)
    have hins : M.rk (insert e I) ≤ M.rk I + 1 := M.rk_insert_le e I
    have hcard : (insert e I).card = I.card + 1 := Finset.card_insert_of_notMem he
    have hne : M.rk (insert e I) ≠ (insert e I).card := hnot
    have hI' : M.rk I = I.card := hI
    omega

private theorem rk_union_eq_of_forall_insert_eq {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (A D : Finset E) (h : ∀ e ∈ D, M.rk (insert e A) = M.rk A) :
    M.rk (A ∪ D) = M.rk A := by
  induction D using Finset.induction with
  | empty => simp only [Finset.union_empty]
  | insert e s he ih =>
    have hs : M.rk (A ∪ s) = M.rk A := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    have heA : M.rk (insert e A) = M.rk A := h e (Finset.mem_insert_self e s)
    have hu : insert e A ∪ (A ∪ s) = A ∪ insert e s := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hi : M.rk A ≤ M.rk (insert e A ∩ (A ∪ s)) :=
      M.rk_mono (Finset.subset_inter (Finset.subset_insert e A) Finset.subset_union_left)
    have hsub := M.rk_submod (insert e A) (A ∪ s)
    have hlo : M.rk A ≤ M.rk (A ∪ insert e s) := M.rk_mono Finset.subset_union_left
    rw [hu, heA, hs] at hsub
    omega

/-- Independence heredity and Steinitz augmentation deduced from the submodular rank axioms. -/
theorem FinRankMatroid.indep_subset_and_augment {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) :
    M.Indep ∅ ∧
      (∀ ⦃I J : Finset E⦄, M.Indep J → I ⊆ J → M.Indep I) ∧
      (∀ ⦃I J : Finset E⦄, M.Indep I → M.Indep J → I.card < J.card →
        ∃ e ∈ J \ I, M.Indep (insert e I)) := by
  refine ⟨M.rk_empty, ?_, ?_⟩
  · intro I J hJ hIJ
    have hunion : I ∪ (J \ I) = J := Finset.union_sdiff_of_subset hIJ
    have hcard : (J \ I).card + I.card = J.card := Finset.card_sdiff_add_card_eq_card hIJ
    have h1 : M.rk J ≤ M.rk I + (J \ I).card := by
      have h := rk_union_le_add_card M I (J \ I)
      rwa [hunion] at h
    have h2 : M.rk I ≤ I.card := rk_le_card M I
    have hJ' : M.rk J = J.card := hJ
    unfold FinRankMatroid.Indep
    omega
  · intro I J hI hJ hlt
    refine Decidable.byContradiction fun hno => ?_
    have hall : ∀ e ∈ J \ I, M.rk (insert e I) = M.rk I := fun e he =>
      rk_insert_eq_of_indep M hI fun hind => hno ⟨e, he, hind⟩
    have hunion : M.rk (I ∪ (J \ I)) = M.rk I := rk_union_eq_of_forall_insert_eq M I (J \ I) hall
    have hsub : J ⊆ I ∪ (J \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact (Decidable.em (x ∈ I)).elim Or.inl (fun h => Or.inr ⟨hx, h⟩)
    have hle : M.rk J ≤ M.rk I := hunion ▸ M.rk_mono hsub
    have hI' : M.rk I = I.card := hI
    have hJ' : M.rk J = J.card := hJ
    omega

private theorem indep_subset {E : Type u} [Fintype E] [DecidableEq E]
    {M : FinRankMatroid E} {I J : Finset E} (hJ : M.Indep J) (hIJ : I ⊆ J) : M.Indep I :=
  M.indep_subset_and_augment.right.left hJ hIJ

private theorem indep_augment {E : Type u} [Fintype E] [DecidableEq E]
    {M : FinRankMatroid E} {I J : Finset E} (hI : M.Indep I) (hJ : M.Indep J)
    (hlt : I.card < J.card) : ∃ e ∈ J \ I, M.Indep (insert e I) :=
  M.indep_subset_and_augment.right.right hI hJ hlt

/-- `I` maximizes `∑ e ∈ J, w e` over all `M`-independent subsets `J : Finset E`. -/
@[expose] def FinRankMatroid.IsWeightOpt {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (w : E → ℤ) (I : Finset E) : Prop :=
  M.Indep I ∧ ∀ J : Finset E, M.Indep J → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- `I` maximizes `∑ e ∈ J, w e` over all `k`-element `M`-independent subsets `J : Finset E`. -/
@[expose] def FinRankMatroid.IsCardWeightOpt {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (w : E → ℤ) (k : ℕ) (I : Finset E) : Prop :=
  M.Indep I ∧ I.card = k ∧
    ∀ J : Finset E, M.Indep J → J.card = k → ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e

/-- Maximum `w`-weight `max_{J ∈ ℐ(M)} ∑_{e ∈ J} w e` (attained by at least `∅`, so `≥ 0`). -/
@[expose] def FinRankMatroid.maxIndepWeight {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (w : E → ℤ) : ℤ :=
  (Finset.univ.filter M.Indep).sup' ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.rk_empty⟩⟩
    fun J => ∑ e ∈ J, w e

/-- Brualdi's symmetric basis-exchange property for equal-cardinality independent sets. -/
private theorem brualdi_symm_exchange {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) {I J : Finset E} (hI : M.Indep I) (hJ : M.Indep J)
    (hcard : I.card = J.card) {y : E} (hyJ : y ∈ J) (hyI : y ∉ I) :
    ∃ x ∈ I \ J, M.Indep (insert y (I.erase x)) ∧ M.Indep (insert x (J.erase y)) := by
  by_cases hy_ind : M.Indep (insert y I)
  · have hJ' : M.Indep (J.erase y) := indep_subset hJ (Finset.erase_subset y J)
    have hlt : (J.erase y).card < I.card := by
      have hc := Finset.card_erase_of_mem hyJ
      have hpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨y, hyJ⟩
      omega
    obtain ⟨x, hx, hx_ind⟩ := indep_augment hJ' hI hlt
    rw [Finset.mem_sdiff, Finset.mem_erase] at hx
    have hxy : x ≠ y := fun h => hyI (h ▸ hx.left)
    have hxJ : x ∉ J := fun h => hx.right ⟨hxy, h⟩
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hx.left, hxJ⟩, ?_, hx_ind⟩
    exact indep_subset hy_ind (Finset.insert_subset_insert y (Finset.erase_subset x I))
  · let bad := I.powerset.filter fun C => ¬ M.Indep (insert y C)
    have hbad : bad.Nonempty :=
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl I), hy_ind⟩⟩
    obtain ⟨C₀, hC₀_mem, hC₀_min⟩ := bad.exists_min_image Finset.card hbad
    rw [Finset.mem_filter, Finset.mem_powerset] at hC₀_mem
    rcases hC₀_mem with ⟨hC₀I, hC₀_dep⟩
    have hC₀_ind : M.Indep C₀ := indep_subset hI hC₀I
    have hyC₀ : y ∉ C₀ := fun h => hyI (hC₀I h)
    have hswapI : ∀ x ∈ C₀, M.Indep (insert y (I.erase x)) := by
      intro x hxC₀
      have hsub : C₀.erase x ⊆ I := (Finset.erase_subset x C₀).trans hC₀I
      have hlt : (C₀.erase x).card < C₀.card := Finset.card_erase_lt_of_mem hxC₀
      have hmin_ind : M.Indep (insert y (C₀.erase x)) := by
        refine Decidable.byContradiction fun hnot => ?_
        have hm := hC₀_min (C₀.erase x)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hnot⟩)
        omega
      have hrk_min : M.rk (insert y (C₀.erase x)) = C₀.card := by
        have h1 : M.rk (insert y (C₀.erase x)) = (insert y (C₀.erase x)).card := hmin_ind
        rw [h1]
        finset_card [hyC₀, hxC₀]
      have hrk_C₀ : M.rk (insert y C₀) = C₀.card := by
        rw [rk_insert_eq_of_indep M hC₀_ind hC₀_dep, hC₀_ind]
      have hu : insert y I ⊆ insert y (I.erase x) ∪ insert y C₀ := by
        intro z hz
        rw [Finset.mem_union]
        rcases Finset.mem_insert.mp hz with rfl | hzI
        · exact Or.inl (Finset.mem_insert_self z _)
        · by_cases hzx : z = x
          · exact Or.inr (Finset.mem_insert_of_mem (hzx ▸ hxC₀))
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzI⟩))
      have hi : insert y (C₀.erase x) ⊆ insert y (I.erase x) ∩ insert y C₀ :=
        Finset.subset_inter
          (Finset.insert_subset_insert y (Finset.erase_subset_erase x hC₀I))
          (Finset.insert_subset_insert y (Finset.erase_subset x C₀))
      have hsubm := M.rk_submod (insert y (I.erase x)) (insert y C₀)
      have h1 : I.card ≤ M.rk (insert y (I.erase x) ∪ insert y C₀) := by
        calc I.card = M.rk I := hI.symm
          _ ≤ M.rk (insert y I) := M.rk_mono (Finset.subset_insert y I)
          _ ≤ M.rk (insert y (I.erase x) ∪ insert y C₀) := M.rk_mono hu
      have h2 : C₀.card ≤ M.rk (insert y (I.erase x) ∩ insert y C₀) :=
        hrk_min ▸ M.rk_mono hi
      have hcardA : (insert y (I.erase x)).card = I.card := by
        have hxI : x ∈ I := hC₀I hxC₀
        finset_card [hyI, hxI]
      have hleA : M.rk (insert y (I.erase x)) ≤ I.card :=
        hcardA ▸ rk_le_card M (insert y (I.erase x))
      unfold FinRankMatroid.Indep
      omega
    refine Decidable.byContradiction fun hno => ?_
    have hJe : M.Indep (J.erase y) := indep_subset hJ (Finset.erase_subset y J)
    have hall : ∀ x ∈ C₀, M.rk (insert x (J.erase y)) = M.rk (J.erase y) := by
      intro x hxC₀
      by_cases hxJ : x ∈ J
      · have hxy : x ≠ y := fun h => hyC₀ (h ▸ hxC₀)
        rw [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hxy, hxJ⟩)]
      · exact rk_insert_eq_of_indep M hJe fun hind =>
          hno ⟨x, Finset.mem_sdiff.mpr ⟨hC₀I hxC₀, hxJ⟩, hswapI x hxC₀, hind⟩
    have hrk_B : M.rk (J.erase y ∪ C₀) = J.card - 1 := by
      rw [rk_union_eq_of_forall_insert_eq M (J.erase y) C₀ hall, hJe, Finset.card_erase_of_mem hyJ]
    have hJ_sub : J ⊆ insert y C₀ ∪ (J.erase y ∪ C₀) := by
      intro z hz
      rw [Finset.mem_union]
      by_cases hzy : z = y
      · exact Or.inl (hzy ▸ Finset.mem_insert_self y C₀)
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzy, hz⟩))
    have hC₀_sub : C₀ ⊆ insert y C₀ ∩ (J.erase y ∪ C₀) :=
      Finset.subset_inter (Finset.subset_insert y C₀) Finset.subset_union_right
    have hrk_A : M.rk (insert y C₀) = M.rk C₀ := rk_insert_eq_of_indep M hC₀_ind hC₀_dep
    have hsubm := M.rk_submod (insert y C₀) (J.erase y ∪ C₀)
    have h1 : J.card ≤ M.rk (insert y C₀ ∪ (J.erase y ∪ C₀)) := hJ ▸ M.rk_mono hJ_sub
    have h2 : M.rk C₀ ≤ M.rk (insert y C₀ ∩ (J.erase y ∪ C₀)) := M.rk_mono hC₀_sub
    have hpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨y, hyJ⟩
    omega

private theorem exists_isBase_superset {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) {I : Finset E} (hI : M.Indep I) :
    ∃ B : Finset E, M.IsBase B ∧ I ⊆ B := by
  let cands : Finset (Finset E) := Finset.univ.filter fun J => M.Indep J ∧ I ⊆ J
  have hne : cands.Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI, Finset.Subset.refl I⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := cands.exists_max_image Finset.card hne
  rcases (Finset.mem_filter.mp hB_mem).right with ⟨hB_ind, hIB⟩
  refine ⟨B, ⟨hB_ind, ?_⟩, hIB⟩
  have hall : ∀ e ∈ Finset.univ \ B, M.rk (insert e B) = M.rk B := by
    intro e he
    have heB : e ∉ B := (Finset.mem_sdiff.mp he).right
    refine rk_insert_eq_of_indep M hB_ind fun hins => ?_
    have hmem : insert e B ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hins, hIB.trans (Finset.subset_insert e B)⟩
    have hle := hB_max (insert e B) hmem
    rw [Finset.card_insert_of_notMem heB] at hle
    omega
  have hunion := rk_union_eq_of_forall_insert_eq M B (Finset.univ \ B) hall
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ B), hB_ind] at hunion
  exact hunion.symm

/-- Convert a computable finite rank matroid `M : FinRankMatroid E` into the corresponding
Mathlib `Matroid E` on ground set `Set.univ`. -/
def FinRankMatroid.toMatroid {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) : Matroid E where
  E := Set.univ
  IsBase S := ∃ B : Finset E, (B : Set E) = S ∧ M.IsBase B
  Indep S := ∃ I : Finset E, (I : Set E) = S ∧ M.Indep I
  indep_iff' I := by
    constructor
    · rintro ⟨I', rfl, hI'⟩
      obtain ⟨B, hB, hIB⟩ := exists_isBase_superset M hI'
      exact ⟨(B : Set E), ⟨B, rfl, hB⟩, Finset.coe_subset.mpr hIB⟩
    · rintro ⟨_, ⟨B, rfl, hB⟩, hIB⟩
      let _ : DecidablePred (· ∈ I) := Classical.decPred _
      let I' : Finset E := Finset.univ.filter (· ∈ I)
      have hI_eq : (I' : Set E) = I := by
        ext x
        simp only [I', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨I', hI_eq, indep_subset hB.left (Finset.coe_subset.mp (hI_eq.symm ▸ hIB))⟩
  exists_isBase := by
    obtain ⟨B, hB, _⟩ := exists_isBase_superset M M.rk_empty
    exact ⟨(B : Set E), B, rfl, hB⟩
  isBase_exchange := by
    rintro _ _ ⟨B₁, rfl, hB₁⟩ ⟨B₂, rfl, hB₂⟩ a ⟨ha₁, ha₂⟩
    have ha₁' : a ∈ B₁ := Finset.mem_coe.mp ha₁
    have ha₂' : a ∉ B₂ := fun h => ha₂ (Finset.mem_coe.mpr h)
    obtain ⟨b, hb, _, hswap⟩ :=
      brualdi_symm_exchange M hB₂.left hB₁.left (hB₂.right.trans hB₁.right.symm) ha₁' ha₂'
    rcases Finset.mem_sdiff.mp hb with ⟨hb₂, hb₁⟩
    refine ⟨b, ⟨Finset.mem_coe.mpr hb₂, fun h => hb₁ (Finset.mem_coe.mp h)⟩,
      insert b (B₁.erase a), ?_, hswap, ?_⟩
    · ext x
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff]
    · have hb_er : b ∉ B₁.erase a := fun h => hb₁ (Finset.mem_of_mem_erase h)
      have hpos : 1 ≤ B₁.card := Finset.card_pos.mpr ⟨a, ha₁'⟩
      rw [Finset.card_insert_of_notMem hb_er, Finset.card_erase_of_mem ha₁']
      have hbc := hB₁.right
      omega
  maximality := by
    rintro X _ _ ⟨I, rfl, hI⟩ hIX
    let _ : DecidablePred (fun J : Finset E => M.Indep J ∧ I ⊆ J ∧ (J : Set E) ⊆ X) :=
      Classical.decPred _
    let cands : Finset (Finset E) :=
      Finset.univ.filter fun J => M.Indep J ∧ I ⊆ J ∧ (J : Set E) ⊆ X
    have hne : cands.Nonempty :=
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI, Finset.Subset.refl I, hIX⟩⟩
    obtain ⟨J, hJ_mem, hJ_max⟩ := cands.exists_max_image Finset.card hne
    rcases (Finset.mem_filter.mp hJ_mem).right with ⟨hJ_ind, hIJ, hJX⟩
    refine ⟨(J : Set E), Finset.coe_subset.mpr hIJ, ⟨⟨J, rfl, hJ_ind⟩, hJX⟩, ?_⟩
    rintro _ ⟨⟨K, rfl, hK_ind⟩, hKX⟩ hJK
    have hJK' : J ⊆ K := Finset.coe_subset.mp hJK
    have hK_mem : K ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK_ind, hIJ.trans hJK', hKX⟩
    have heq : J = K := Finset.eq_of_subset_of_card_le hJK' (hJ_max K hK_mem)
    exact Finset.coe_subset.mpr heq.symm.subset
  subset_ground _ _ := Set.subset_univ _

/-- `M.toMatroid` has ground set `Set.univ` and agrees with `M.Indep` and `M.IsBase` on finite
subsets `Finset E`. -/
theorem FinRankMatroid.toMatroid_indep_and_isBase_iff {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) :
    M.toMatroid.E = Set.univ ∧
      (∀ I : Finset E, M.toMatroid.Indep (I : Set E) ↔ M.Indep I) ∧
      (∀ B : Finset E, M.toMatroid.IsBase (B : Set E) ↔ M.IsBase B) :=
  ⟨rfl,
   fun I => ⟨fun ⟨_, hEq, hI'⟩ => Finset.coe_injective hEq ▸ hI', fun hI => ⟨I, rfl, hI⟩⟩,
   fun B => ⟨fun ⟨_, hEq, hB'⟩ => Finset.coe_injective hEq ▸ hB', fun hB => ⟨B, rfl, hB⟩⟩⟩

/-- Rado–Edmonds local single-swap optimality criterion for fixed-cardinality `k`. -/
private theorem isCardWeightOpt_of_forall_swap {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (w : E → ℤ) {I : Finset E} (hI : M.Indep I)
    (hswap : ∀ x ∈ I, ∀ y ∉ I, M.Indep (insert y (I.erase x)) → w y ≤ w x) :
    M.IsCardWeightOpt w I.card I := by
  refine ⟨hI, rfl, ?_⟩
  suffices ∀ (d : ℕ) (J : Finset E), M.Indep J → J.card = I.card → (J \ I).card = d →
      ∑ e ∈ J, w e ≤ ∑ e ∈ I, w e by
    intro J hJ hJcard
    exact this (J \ I).card J hJ hJcard rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro J hJ hJcard hd
    by_cases hne : (J \ I).Nonempty
    · obtain ⟨y, hy⟩ := hne
      rw [Finset.mem_sdiff] at hy
      obtain ⟨x, hx, hsw1, hsw2⟩ := brualdi_symm_exchange M hI hJ hJcard.symm hy.left hy.right
      rw [Finset.mem_sdiff] at hx
      have hw_le : w y ≤ w x := hswap x hx.left y hy.right hsw1
      let J' := insert x (J.erase y)
      have hJ'_card : J'.card = I.card := by
        have hxJ : x ∉ J := hx.right
        have hyJ : y ∈ J := hy.left
        dsimp only [J']
        finset_card [hxJ, hyJ, hJcard]
      have hJ'_sdiff : J' \ I = (J \ I).erase y := by
        ext z
        simp only [J', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzy, hzJ⟩, hzI⟩
          · exact absurd hx.left hzI
          · exact ⟨hzy, hzJ, hzI⟩
        · rintro ⟨hzy, hzJ, hzI⟩
          exact ⟨Or.inr ⟨hzy, hzJ⟩, hzI⟩
      have hd' : (J' \ I).card < d := by
        rw [← hd, hJ'_sdiff]
        exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr hy)
      have hrec := ih (J' \ I).card hd' J' hsw2 hJ'_card rfl
      have hsumJ : ∑ e ∈ J, w e = w y + ∑ e ∈ J.erase y, w e :=
        (Finset.add_sum_erase J w hy.left).symm
      have hsumJ' : ∑ e ∈ J', w e = w x + ∑ e ∈ J.erase y, w e :=
        Finset.sum_insert fun h => hx.right (Finset.mem_of_mem_erase h)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hJI : J = I := Finset.eq_of_subset_of_card_le hne (by omega)
      rw [hJI]

/-- Krogdahl's (1977) chordless exchange lemma: simultaneous exchange along a forward-chordless
sequence of swaps `(x_i, y_i)` preserves independence and cardinality. -/
private theorem krogdahl_chordless_exchange {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) {I : Finset E} (hI : M.Indep I) :
    ∀ {t : ℕ} (x y : Fin t → E),
      Function.Injective x →
      Function.Injective y →
      (∀ i : Fin t, x i ∈ I) →
      (∀ i : Fin t, y i ∉ I) →
      (∀ i : Fin t, M.Indep (insert (y i) (I.erase (x i)))) →
      (∀ i j : Fin t, i < j → ¬ M.Indep (insert (y j) (I.erase (x i)))) →
      M.Indep ((I \ Finset.univ.image x) ∪ Finset.univ.image y) ∧
        ((I \ Finset.univ.image x) ∪ Finset.univ.image y).card = I.card := by
  intro t
  induction t with
  | zero =>
    intro x y _ _ _ _ _ _
    have hx_emp : Finset.univ.image x = ∅ := by simp only [Finset.univ_eq_empty, Finset.image_empty]
    have hy_emp : Finset.univ.image y = ∅ := by simp only [Finset.univ_eq_empty, Finset.image_empty]
    rw [hx_emp, hy_emp, Finset.sdiff_empty, Finset.union_empty]
    exact ⟨hI, rfl⟩
  | succ s ih =>
    intro x y hx_inj hy_inj hxI hyI hdiag hchord
    let x' : Fin s → E := fun i => x i.succ
    let y' : Fin s → E := fun i => y i.succ
    obtain ⟨hJ, hJ_card⟩ := ih x' y'
      (fun a b h => Fin.succ_inj.mp (hx_inj h))
      (fun a b h => Fin.succ_inj.mp (hy_inj h))
      (fun i => hxI i.succ)
      (fun i => hyI i.succ)
      (fun i => hdiag i.succ)
      (fun a b hab => hchord a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab))
    let J := (I \ Finset.univ.image x') ∪ Finset.univ.image y'
    have hx0_not_x' : x 0 ∉ Finset.univ.image x' := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hi' : x i.succ = x 0 := hi
      exact Fin.succ_ne_zero i (hx_inj hi')
    have hx0_not_y' : x 0 ∉ Finset.univ.image y' := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hi' : y i.succ = x 0 := hi
      exact hyI i.succ (hi'.symm ▸ hxI 0)
    have hx0_J : x 0 ∈ J :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxI 0, hx0_not_x'⟩)
    have hy0_not_J : y 0 ∉ J := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hyI 0 (Finset.mem_sdiff.mp h1).left
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
        have hi' : y i.succ = y 0 := hi
        exact Fin.succ_ne_zero i (hy_inj hi')
    have hJe_eq : J.erase (x 0) = (I \ Finset.univ.image x) ∪ Finset.univ.image y' := by
      ext z
      simp only [J, x', y', Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hz0, ⟨hzI, hzx'⟩ | ⟨i, rfl⟩⟩
        · refine Or.inl ⟨hzI, ?_⟩
          rintro ⟨j, hj⟩
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · exact hz0 hj.symm
          · exact hzx' ⟨k, hj⟩
        · exact Or.inr ⟨i, rfl⟩
      · rintro (⟨hzI, hzx⟩ | ⟨i, rfl⟩)
        · exact ⟨fun h => hzx ⟨0, h.symm⟩, Or.inl ⟨hzI, fun ⟨k, hk⟩ => hzx ⟨k.succ, hk⟩⟩⟩
        · exact ⟨fun h => hyI i.succ (h ▸ hxI 0), Or.inr ⟨i, rfl⟩⟩
    have hins_eq :
        insert (y 0) (J.erase (x 0)) = (I \ Finset.univ.image x) ∪ Finset.univ.image y := by
      rw [hJe_eq]
      ext z
      simp only [y', Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | h | ⟨i, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨i.succ, rfl⟩
      · rintro (h | ⟨j, rfl⟩)
        · exact Or.inr (Or.inl h)
        · exact Fin.cases (Or.inl rfl) (fun i => Or.inr (Or.inr ⟨i, rfl⟩)) j
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨x 0, hxI 0⟩
    have hcard_eq : (insert (y 0) (J.erase (x 0))).card = I.card := by
      finset_card [hy0_not_J, hx0_J, hJ_card]
    rw [← hins_eq]
    refine ⟨?_, hcard_eq⟩
    have hIe : M.Indep (I.erase (x 0)) := indep_subset hI (Finset.erase_subset (x 0) I)
    have hJe : M.Indep (J.erase (x 0)) := indep_subset hJ (Finset.erase_subset (x 0) J)
    have hall : ∀ z ∈ J.erase (x 0), M.rk (insert z (I.erase (x 0))) = M.rk (I.erase (x 0)) := by
      intro z hz
      rw [hJe_eq, Finset.mem_union] at hz
      rcases hz with hzI | hzy
      · rw [Finset.mem_sdiff] at hzI
        have hz_ne : z ≠ x 0 := fun h =>
          hzI.right (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, h.symm⟩)
        rw [Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hz_ne, hzI.left⟩)]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzy
        exact rk_insert_eq_of_indep M hIe (hchord 0 i.succ (Fin.succ_pos i))
    have hrk_B : M.rk (I.erase (x 0) ∪ J.erase (x 0)) + 1 = I.card := by
      rw [rk_union_eq_of_forall_insert_eq M (I.erase (x 0)) (J.erase (x 0)) hall, hIe,
        Finset.card_erase_of_mem (hxI 0)]
      omega
    let A := insert (y 0) (J.erase (x 0))
    let B := I.erase (x 0) ∪ J.erase (x 0)
    have hsubU : insert (y 0) (I.erase (x 0)) ⊆ A ∪ B := by
      intro z hz
      rw [Finset.mem_union]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Or.inl (Finset.mem_insert_self (y 0) _)
      · exact Or.inr (Finset.mem_union_left _ hz')
    have hsubI : J.erase (x 0) ⊆ A ∩ B :=
      Finset.subset_inter (Finset.subset_insert (y 0) _) Finset.subset_union_right
    have h1 : I.card ≤ M.rk (A ∪ B) := by
      have hd0 : M.rk (insert (y 0) (I.erase (x 0))) = (insert (y 0) (I.erase (x 0))).card :=
        hdiag 0
      have hc0 : (insert (y 0) (I.erase (x 0))).card = I.card := by
        finset_card [hyI 0, hxI 0]
      calc I.card = M.rk (insert (y 0) (I.erase (x 0))) := (hd0.trans hc0).symm
        _ ≤ M.rk (A ∪ B) := M.rk_mono hsubU
    have h2 : I.card ≤ M.rk (A ∩ B) + 1 := by
      have hcJ : M.rk (J.erase (x 0)) + 1 = I.card := by
        rw [hJe, Finset.card_erase_of_mem hx0_J, hJ_card]
        omega
      have hm := M.rk_mono hsubI
      omega
    have hsubm : M.rk (A ∪ B) + M.rk (A ∩ B) ≤ M.rk A + M.rk B := M.rk_submod A B
    have hrk_B' : M.rk B + 1 = I.card := hrk_B
    have hleA : M.rk A ≤ I.card := hcard_eq ▸ rk_le_card M A
    have hgoal : M.rk A = I.card := by omega
    exact hgoal.trans hcard_eq.symm

/-- Submodular span-transfer helper: if `J` is independent of size `I.card`, every element of `J`
lies in `span(I)`, and `insert y₀ I` is independent (`y₀ ∉ I`), then `insert y₀ J` is
independent. -/
private theorem indep_insert_of_span_le {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) {I J : Finset E} {y₀ : E}
    (hI : M.Indep I) (hJ : M.Indep J) (hcard : J.card = I.card)
    (hspan : ∀ z ∈ J, ¬ M.Indep (insert z I) ∨ z ∈ I)
    (hyI : y₀ ∉ I) (hyJ : y₀ ∉ J) (hy_ind : M.Indep (insert y₀ I)) :
    M.Indep (insert y₀ J) := by
  have hall : ∀ z ∈ J, M.rk (insert z I) = M.rk I := by
    intro z hz
    rcases hspan z hz with hdep | hzI
    · exact rk_insert_eq_of_indep M hI hdep
    · rw [Finset.insert_eq_of_mem hzI]
  have hrk_U : M.rk (I ∪ J) = I.card := by
    rw [rk_union_eq_of_forall_insert_eq M I J hall, hI]
  have hsub1 : insert y₀ I ⊆ insert y₀ J ∪ (I ∪ J) := by
    intro z hz
    rw [Finset.mem_union]
    rcases Finset.mem_insert.mp hz with rfl | hzI
    · exact Or.inl (Finset.mem_insert_self z J)
    · exact Or.inr (Finset.mem_union_left J hzI)
  have hsub2 : J ⊆ insert y₀ J ∩ (I ∪ J) :=
    Finset.subset_inter (Finset.subset_insert y₀ J) Finset.subset_union_right
  have h1 : I.card + 1 ≤ M.rk (insert y₀ J ∪ (I ∪ J)) := by
    have hy_rk : M.rk (insert y₀ I) = (insert y₀ I).card := hy_ind
    calc I.card + 1 = (insert y₀ I).card := (Finset.card_insert_of_notMem hyI).symm
      _ = M.rk (insert y₀ I) := hy_rk.symm
      _ ≤ M.rk (insert y₀ J ∪ (I ∪ J)) := M.rk_mono hsub1
  have h2 : I.card ≤ M.rk (insert y₀ J ∩ (I ∪ J)) := by
    have hJ_rk : M.rk J = J.card := hJ
    calc I.card = M.rk J := (hJ_rk.trans hcard).symm
      _ ≤ M.rk (insert y₀ J ∩ (I ∪ J)) := M.rk_mono hsub2
  have hsubm := M.rk_submod (insert y₀ J) (I ∪ J)
  have hcA : (insert y₀ J).card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem hyJ, hcard]
  have hleA : M.rk (insert y₀ J) ≤ I.card + 1 := hcA ▸ rk_le_card M (insert y₀ J)
  have hgoal : M.rk (insert y₀ J) = I.card + 1 := by omega
  exact hgoal.trans hcA.symm

/-- Submodular peeling lemma for exchange-closed separators. -/
private theorem rk_eq_card_inter_of_no_swap {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) {I T : Finset E} (hI : M.Indep I)
    (hno_src : ∀ y ∈ T \ I, ¬ M.Indep (insert y I))
    (hno_swp : ∀ y ∈ T \ I, ∀ x ∈ I \ T, ¬ M.Indep (insert y (I.erase x))) :
    M.rk T = (I ∩ T).card := by
  have hpeel : ∀ (S : Finset E), S ⊆ I → ∀ y : E, y ∉ I → ¬ M.Indep (insert y I) →
      (∀ x ∈ S, ¬ M.Indep (insert y (I.erase x))) →
      M.rk (insert y (I \ S)) = (I \ S).card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _ y _ hdep _
      rw [Finset.sdiff_empty, rk_insert_eq_of_indep M hI hdep, hI]
    | insert x S' hxS' ih =>
      intro hSI y hyI hdep hsw
      have hS'I : S' ⊆ I := (Finset.subset_insert x S').trans hSI
      have hxI : x ∈ I := hSI (Finset.mem_insert_self x S')
      have ih_eq : M.rk (insert y (I \ S')) = (I \ S').card :=
        ih hS'I y hyI hdep fun z hz => hsw z (Finset.mem_insert_of_mem hz)
      have hx_sw := hsw x (Finset.mem_insert_self x S')
      have hIe : M.Indep (I.erase x) := indep_subset hI (Finset.erase_subset x I)
      have hposI : 1 ≤ I.card := Finset.card_pos.mpr ⟨x, hxI⟩
      have hrk_B : M.rk (insert y (I.erase x)) + 1 = I.card := by
        rw [rk_insert_eq_of_indep M hIe hx_sw, hIe, Finset.card_erase_of_mem hxI]
        omega
      have hrk_U : M.rk (insert y I) = I.card := by
        rw [rk_insert_eq_of_indep M hI hdep, hI]
      let A := insert y (I \ S')
      let B := insert y (I.erase x)
      have hu : insert y I ⊆ A ∪ B := by
        intro z hz
        rw [Finset.mem_union]
        rcases Finset.mem_insert.mp hz with rfl | hzI
        · exact Or.inl (Finset.mem_insert_self z _)
        · by_cases hzx : z = x
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzI, hzx ▸ hxS'⟩))
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzI⟩))
      have hi : insert y (I \ insert x S') ⊆ A ∩ B := by
        intro z hz
        rw [Finset.mem_inter]
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact ⟨Finset.mem_insert_self z _, Finset.mem_insert_self z _⟩
        · rw [Finset.mem_sdiff, Finset.mem_insert] at hzs
          exact ⟨Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨hzs.left, fun h => hzs.right (Or.inr h)⟩),
            Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h => hzs.right (Or.inl h), hzs.left⟩)⟩
      have hsubm : M.rk (A ∪ B) + M.rk (A ∩ B) ≤ M.rk A + M.rk B := M.rk_submod A B
      have h1 : I.card ≤ M.rk (A ∪ B) := hrk_U ▸ M.rk_mono hu
      have h2 : M.rk (insert y (I \ insert x S')) ≤ M.rk (A ∩ B) := M.rk_mono hi
      have hIdiff : M.Indep (I \ insert x S') := indep_subset hI Finset.sdiff_subset
      have hlo : (I \ insert x S').card ≤ M.rk (insert y (I \ insert x S')) := by
        have hid : M.rk (I \ insert x S') = (I \ insert x S').card := hIdiff
        exact hid ▸ M.rk_mono (Finset.subset_insert y (I \ insert x S'))
      have hx_mem : x ∈ I \ S' := Finset.mem_sdiff.mpr ⟨hxI, hxS'⟩
      have hcs : (I \ insert x S').card + 1 = (I \ S').card := by
        have heq : I \ insert x S' = (I \ S').erase x := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [heq, Finset.card_erase_of_mem hx_mem]
        have hpos : 1 ≤ (I \ S').card := Finset.card_pos.mpr ⟨x, hx_mem⟩
        omega
      have hrkA : M.rk A = (I \ S').card := ih_eq
      have hrkB : M.rk B + 1 = I.card := hrk_B
      omega
  have hsdiff_eq : I \ (I \ T) = I ∩ T := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hT_eq : (I ∩ T) ∪ (T \ I) = T := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hIT : M.Indep (I ∩ T) := indep_subset hI Finset.inter_subset_left
  have hall : ∀ y ∈ T \ I, M.rk (insert y (I ∩ T)) = M.rk (I ∩ T) := by
    intro y hy
    have hy' := Finset.mem_sdiff.mp hy
    have h1 := hpeel (I \ T) Finset.sdiff_subset y hy'.right (hno_src y hy) (hno_swp y hy)
    rw [hsdiff_eq] at h1
    rw [h1, hIT]
  calc M.rk T = M.rk ((I ∩ T) ∪ (T \ I)) := by rw [hT_eq]
    _ = M.rk (I ∩ T) := rk_union_eq_of_forall_insert_eq M (I ∩ T) (T \ I) hall
    _ = (I ∩ T).card := hIT

/-- Shared `(k + 1)`-optimality step from `k`-swap optimality on `I` and source bound `c`. -/
private theorem isCardWeightOpt_succ_of_swap_and_source {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (u : E → ℤ) (c : ℤ) {I J : Finset E} {yStar : E}
    (hI : M.Indep I)
    (hswap : ∀ x ∈ I, ∀ y ∉ I, M.Indep (insert y (I.erase x)) → u y ≤ u x)
    (hsrc : ∀ y ∉ I, M.Indep (insert y I) → u y ≤ c)
    (hJ_card : J.card = I.card)
    (hJ_sum : ∑ e ∈ J, u e = ∑ e ∈ I, u e)
    (hyJ : yStar ∉ J) (hy_ind : M.Indep (insert yStar J)) (hy_wt : u yStar = c) :
    M.IsCardWeightOpt u (I.card + 1) (insert yStar J) := by
  have hI_opt := isCardWeightOpt_of_forall_swap M u hI hswap
  refine ⟨hy_ind, by rw [Finset.card_insert_of_notMem hyJ, hJ_card], ?_⟩
  intro K hK hK_card
  obtain ⟨z, hz, hz_ind⟩ := indep_augment hI hK (by omega)
  rw [Finset.mem_sdiff] at hz
  have huz : u z ≤ c := hsrc z hz.right hz_ind
  have hKe_ind : M.Indep (K.erase z) := indep_subset hK (Finset.erase_subset z K)
  have hKe_card : (K.erase z).card = I.card := by
    rw [Finset.card_erase_of_mem hz.left]
    omega
  have hKe_le := hI_opt.right.right (K.erase z) hKe_ind hKe_card
  have hsumK : ∑ e ∈ K, u e = u z + ∑ e ∈ K.erase z, u e :=
    (Finset.add_sum_erase K u hz.left).symm
  have hsumIns : ∑ e ∈ insert yStar J, u e = u yStar + ∑ e ∈ J, u e :=
    Finset.sum_insert hyJ
  linarith

/-- Sorted-pair Krogdahl exchange helper: given a weight-tight family of swaps `(x i, y i)`
whose zero-slack forward chords are forbidden in increasing `tieKey`, sorting in increasing
`(u (x i), tieKey i)` eliminates all forward chords of any slack and preserves independence. -/
private theorem krogdahl_weighted_sorted_exchange {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (u : E → ℤ) {I : Finset E} (hI : M.Indep I)
    (hswap_le : ∀ x ∈ I, ∀ y ∉ I, M.Indep (insert y (I.erase x)) → u y ≤ u x)
    {t : ℕ} (x y : Fin t → E) (tieKey : Fin t → ℤ)
    (htie_inj : Function.Injective tieKey)
    (htie_bnd : ∀ i : Fin t, 0 ≤ tieKey i ∧ tieKey i ≤ t)
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxI : ∀ i : Fin t, x i ∈ I) (hyI : ∀ i : Fin t, y i ∉ I)
    (hdiag : ∀ i : Fin t, M.Indep (insert (y i) (I.erase (x i))))
    (htight : ∀ i : Fin t, u (x i) = u (y i))
    (hno_zero_chord : ∀ i j : Fin t, u (x i) = u (x j) → tieKey i < tieKey j →
      ¬ M.Indep (insert (y j) (I.erase (x i)))) :
    M.Indep ((I \ Finset.univ.image x) ∪ Finset.univ.image y) ∧
      ((I \ Finset.univ.image x) ∪ Finset.univ.image y).card = I.card := by
  let B : ℤ := (t : ℤ) + 1
  let key (i : Fin t) : ℤ := u (x i) * B + tieKey i
  have hkey_inj : Function.Injective key := by
    intro a b hab
    dsimp only [key, B] at hab
    have ha := htie_bnd a
    have hb := htie_bnd b
    have hw_eq : u (x a) = u (x b) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hlt)
          (by omega : (0 : ℤ) ≤ (t : ℤ) + 1)
        linarith
      · have hm := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hgt)
          (by omega : (0 : ℤ) ≤ (t : ℤ) + 1)
        linarith
    rw [hw_eq] at hab
    exact htie_inj (by linarith)
  let π : Equiv.Perm (Fin t) := Tuple.sort key
  have hπ_mono : StrictMono (key ∘ π) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey_inj.comp π.injective)
  have himg_comp : ∀ (f : Fin t → E), Finset.univ.image (f ∘ π) = Finset.univ.image f := by
    intro f
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨π a, ha⟩,
      fun ⟨i, hi⟩ => ⟨π.symm i, by rw [π.apply_symm_apply]; exact hi⟩⟩
  have hchord : ∀ a b : Fin t, a < b → ¬ M.Indep (insert (y (π b)) (I.erase (x (π a)))) := by
    intro a b hab hind
    have hsw := hswap_le (x (π a)) (hxI (π a)) (y (π b)) (hyI (π b)) hind
    rw [← htight (π b)] at hsw
    have hkl : key (π a) < key (π b) := hπ_mono hab
    dsimp only [key, B] at hkl
    have hpa := htie_bnd (π a)
    have hpb := htie_bnd (π b)
    have hw_eq : u (x (π a)) = u (x (π b)) := by
      by_contra hne
      have hlt : u (x (π b)) + 1 ≤ u (x (π a)) := by omega
      have hm := mul_le_mul_of_nonneg_right hlt (by omega : (0 : ℤ) ≤ (t : ℤ) + 1)
      linarith
    rw [hw_eq] at hkl
    exact hno_zero_chord (π a) (π b) hw_eq (by linarith) hind
  obtain ⟨hJ_ind, hJ_card⟩ := krogdahl_chordless_exchange M hI (x ∘ π) (y ∘ π)
    (hx_inj.comp π.injective) (hy_inj.comp π.injective)
    (fun a => hxI (π a)) (fun a => hyI (π a)) (fun a => hdiag (π a)) hchord
  rw [himg_comp x, himg_comp y] at hJ_ind hJ_card
  exact ⟨hJ_ind, hJ_card⟩

private abbrev WalkCode (E : Type u) [Fintype E] : Type u :=
  Σ m : Fin (Fintype.card E), Fin (m.val + 1) → E

private def wVert {E : Type u} [Fintype E] (p : WalkCode E) (r : ℕ) : E :=
  if hr : r < p.fst.val + 1 then p.snd ⟨r, hr⟩ else p.snd 0

private theorem wVert_lt {E : Type u} [Fintype E] (p : WalkCode E) {r : ℕ}
    (hr : r ≤ p.fst.val) : wVert p r = p.snd ⟨r, Nat.lt_succ_of_le hr⟩ := by
  unfold wVert
  have hr' : r < p.fst.val + 1 := Nat.lt_succ_of_le hr
  simp only [hr', ↓reduceDIte]

private def walkEnd {E : Type u} [Fintype E] (p : WalkCode E) : E :=
  wVert p p.fst.val

private def walkPrefix {E : Type u} [Fintype E] (p : WalkCode E) (j : ℕ)
    (hj : j ≤ p.fst.val) : WalkCode E :=
  ⟨⟨j, lt_of_le_of_lt hj p.fst.isLt⟩,
    fun r => p.snd ⟨r.val, lt_of_lt_of_le r.isLt (Nat.add_le_add_right hj 1)⟩⟩

private theorem wVert_walkPrefix {E : Type u} [Fintype E] (p : WalkCode E) {j : ℕ}
    (hj : j ≤ p.fst.val) {r : ℕ} (hr : r ≤ j) :
    wVert (walkPrefix p j hj) r = wVert p r := by
  rw [wVert_lt (walkPrefix p j hj) hr, wVert_lt p (hr.trans hj)]
  rfl

private def exchArc {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) (I : Finset E) (u v : E) : Prop :=
  (u ∈ I ∧ v ∉ I ∧ M₁.Indep (insert v (I.erase u))) ∨
    (u ∉ I ∧ v ∈ I ∧ M₂.Indep (insert u (I.erase v)))

private instance instDecidableExchArc {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) (I : Finset E) (u v : E) :
    Decidable (exchArc M₁ M₂ I u v) := by
  unfold exchArc
  infer_instance

private def exchArcCost {E : Type u} [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (u v : E) : ℤ :=
  if u ∈ I then w₁ u - w₁ v else w₂ v - w₂ u

private def isSimpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) (I X₁ : Finset E) (p : WalkCode E) : Prop :=
  Function.Injective p.snd ∧
    wVert p 0 ∈ X₁ ∧
    ∀ i ∈ Finset.range p.fst.val, exchArc M₁ M₂ I (wVert p i) (wVert p (i + 1))

private instance instDecidableIsSimpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) (I X₁ : Finset E) (p : WalkCode E) :
    Decidable (isSimpleExchWalk M₁ M₂ I X₁ p) := by
  unfold isSimpleExchWalk
  infer_instance

private theorem isSimpleExchWalk_inj {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I X₁ : Finset E} {p : WalkCode E}
    (hp : isSimpleExchWalk M₁ M₂ I X₁ p) {a b : ℕ}
    (ha : a ≤ p.fst.val) (hb : b ≤ p.fst.val) (heq : wVert p a = wVert p b) :
    a = b := by
  rw [wVert_lt p ha, wVert_lt p hb] at heq
  exact Fin.val_eq_of_eq (hp.left heq)

private def exchWalkCost {E : Type u} [Fintype E] [DecidableEq E]
    (I : Finset E) (w₁ w₂ : E → ℤ) (m₁ : ℤ) (p : WalkCode E) : ℤ :=
  (m₁ - w₁ (wVert p 0)) +
    ∑ i ∈ Finset.range p.fst.val, exchArcCost I w₁ w₂ (wVert p i) (wVert p (i + 1))

private theorem isCardWeightOpt_swap_le {E : Type u} [Fintype E] [DecidableEq E]
    {M : FinRankMatroid E} {w : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt : M.IsCardWeightOpt w k I) {x y : E} (hxI : x ∈ I) (hyI : y ∉ I)
    (hind : M.Indep (insert y (I.erase x))) : w y ≤ w x := by
  have hcard : (insert y (I.erase x)).card = k := by
    have hk := hOpt.right.left
    finset_card [hyI, hxI, hk]
  have hle := hOpt.right.right (insert y (I.erase x)) hind hcard
  have hs1 : ∑ e ∈ insert y (I.erase x), w e = w y + ∑ e ∈ I.erase x, w e :=
    Finset.sum_insert fun h => hyI (Finset.mem_of_mem_erase h)
  have hs2 : ∑ e ∈ I, w e = w x + ∑ e ∈ I.erase x, w e :=
    (Finset.add_sum_erase I w hxI).symm
  linarith

private theorem exchArcCost_nonneg {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I : Finset E} {w₁ w₂ : E → ℤ} {k : ℕ}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I)
    {u v : E} (harc : exchArc M₁ M₂ I u v) :
    0 ≤ exchArcCost I w₁ w₂ u v := by
  unfold exchArcCost
  rcases harc with ⟨huI, hvI, hind₁⟩ | ⟨huI, hvI, hind₂⟩
  · simp only [huI, ↓reduceIte]
    linarith [isCardWeightOpt_swap_le hOpt₁ huI hvI hind₁]
  · simp only [huI, ↓reduceIte]
    linarith [isCardWeightOpt_swap_le hOpt₂ hvI huI hind₂]

private theorem walkPrefix_valid_and_cost {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {k : ℕ} {m₁ : ℤ}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I)
    {p : WalkCode E} (hp : isSimpleExchWalk M₁ M₂ I X₁ p)
    {j : ℕ} (hj : j ≤ p.fst.val) :
    isSimpleExchWalk M₁ M₂ I X₁ (walkPrefix p j hj) ∧
      walkEnd (walkPrefix p j hj) = wVert p j ∧
      exchWalkCost I w₁ w₂ m₁ (walkPrefix p j hj) +
        (∑ t ∈ Finset.range (p.fst.val - j),
          exchArcCost I w₁ w₂ (wVert p (j + t)) (wVert p (j + t + 1))) =
        exchWalkCost I w₁ w₂ m₁ p ∧
      exchWalkCost I w₁ w₂ m₁ (walkPrefix p j hj) ≤ exchWalkCost I w₁ w₂ m₁ p := by
  have hvalid : isSimpleExchWalk M₁ M₂ I X₁ (walkPrefix p j hj) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      have hval := Fin.val_eq_of_eq (hp.left hab)
      exact Fin.ext hval
    · rw [wVert_walkPrefix p hj (Nat.zero_le j)]
      exact hp.right.left
    · intro i hi
      have hij : i < j := Finset.mem_range.mp hi
      rw [wVert_walkPrefix p hj (Nat.le_of_lt hij), wVert_walkPrefix p hj (by omega)]
      exact hp.right.right i (Finset.mem_range.mpr (lt_of_lt_of_le hij hj))
  have hend : walkEnd (walkPrefix p j hj) = wVert p j :=
    wVert_walkPrefix p hj (le_refl j)
  have hsplit : exchWalkCost I w₁ w₂ m₁ (walkPrefix p j hj) +
      (∑ t ∈ Finset.range (p.fst.val - j),
        exchArcCost I w₁ w₂ (wVert p (j + t)) (wVert p (j + t + 1))) =
      exchWalkCost I w₁ w₂ m₁ p := by
    unfold exchWalkCost
    have h0 : wVert (walkPrefix p j hj) 0 = wVert p 0 :=
      wVert_walkPrefix p hj (Nat.zero_le j)
    have hpre_sum :
        (∑ i ∈ Finset.range (walkPrefix p j hj).fst.val,
          exchArcCost I w₁ w₂ (wVert (walkPrefix p j hj) i)
            (wVert (walkPrefix p j hj) (i + 1))) =
        ∑ i ∈ Finset.range j, exchArcCost I w₁ w₂ (wVert p i) (wVert p (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i < j := Finset.mem_range.mp hi
      rw [wVert_walkPrefix p hj (Nat.le_of_lt hij), wVert_walkPrefix p hj (by omega)]
    rw [h0, hpre_sum, add_assoc]
    congr 1
    have hlen_eq : j + (p.fst.val - j) = p.fst.val := Nat.add_sub_of_le hj
    conv_rhs => rw [← hlen_eq, Finset.sum_range_add]
  have hnn : 0 ≤ ∑ t ∈ Finset.range (p.fst.val - j),
      exchArcCost I w₁ w₂ (wVert p (j + t)) (wVert p (j + t + 1)) :=
    Finset.sum_nonneg fun t ht => by
      have hlt : j + t < p.fst.val := by have := Finset.mem_range.mp ht; omega
      exact exchArcCost_nonneg hOpt₁ hOpt₂ (hp.right.right (j + t) (Finset.mem_range.mpr hlt))
  exact ⟨hvalid, hend, hsplit, by linarith⟩

private theorem extend_simpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {k : ℕ} {m₁ : ℤ}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I)
    {p : WalkCode E} (hp : isSimpleExchWalk M₁ M₂ I X₁ p)
    {w : E} (harc : exchArc M₁ M₂ I (walkEnd p) w) :
    ∃ q : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ q ∧ walkEnd q = w ∧
      exchWalkCost I w₁ w₂ m₁ q ≤
        exchWalkCost I w₁ w₂ m₁ p + exchArcCost I w₁ w₂ (walkEnd p) w := by
  by_cases hex : ∃ j ∈ Finset.range (p.fst.val + 1), wVert p j = w
  · obtain ⟨j, hj_mem, hj_eq⟩ := hex
    have hj : j ≤ p.fst.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    obtain ⟨hq, hend, _, hcost⟩ := walkPrefix_valid_and_cost hOpt₁ hOpt₂ hp hj
    have hnn := exchArcCost_nonneg hOpt₁ hOpt₂ harc
    exact ⟨walkPrefix p j hj, hq, hend.trans hj_eq, by linarith⟩
  · have hnot_mem : ∀ j : Fin (p.fst.val + 1), p.snd j ≠ w := by
      intro j hj_eq
      apply hex
      refine ⟨j.val, Finset.mem_range.mpr j.isLt, ?_⟩
      rw [wVert_lt p (Nat.lt_succ_iff.mp j.isLt)]
      exact hj_eq
    let g : Fin (p.fst.val + 2) → E := fun r =>
      if hr : r.val < p.fst.val + 1 then p.snd ⟨r.val, hr⟩ else w
    have hg_inj : Function.Injective g := by
      intro a b hab
      by_cases ha : a.val < p.fst.val + 1 <;> by_cases hb : b.val < p.fst.val + 1
      · simp only [g, ha, hb, ↓reduceDIte] at hab
        have hfin : (⟨a.val, ha⟩ : Fin (p.fst.val + 1)) = ⟨b.val, hb⟩ := hp.left hab
        exact Fin.ext (Fin.mk.inj hfin)
      · simp only [g, ha, hb, ↓reduceDIte] at hab
        exact absurd hab (hnot_mem ⟨a.val, ha⟩)
      · simp only [g, ha, hb, ↓reduceDIte] at hab
        exact absurd hab.symm (hnot_mem ⟨b.val, hb⟩)
      · exact Fin.ext (by omega)
    have hcard_le : p.fst.val + 2 ≤ Fintype.card E := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
    let q : WalkCode E := ⟨⟨p.fst.val + 1, by omega⟩, g⟩
    have hwq_le : ∀ {r : ℕ}, r ≤ p.fst.val → wVert q r = wVert p r := by
      intro r hr
      rw [wVert_lt q (by change r ≤ p.fst.val + 1; omega), wVert_lt p hr]
      change g ⟨r, _⟩ = p.snd ⟨r, _⟩
      have hr' : r < p.fst.val + 1 := Nat.lt_succ_of_le hr
      simp only [g, hr', ↓reduceDIte]
    have hwq_end : wVert q (p.fst.val + 1) = w := by
      rw [wVert_lt q (le_refl (p.fst.val + 1))]
      change g ⟨p.fst.val + 1, _⟩ = w
      have hnlt : ¬ p.fst.val + 1 < p.fst.val + 1 := lt_irrefl _
      simp only [g, hnlt, ↓reduceDIte]
    have hq_valid : isSimpleExchWalk M₁ M₂ I X₁ q := by
      refine ⟨hg_inj, ?_, ?_⟩
      · rw [hwq_le (Nat.zero_le _)]
        exact hp.right.left
      · intro i hi
        have hi_lt : i < p.fst.val + 1 := Finset.mem_range.mp hi
        by_cases hip : i < p.fst.val
        · rw [hwq_le (Nat.le_of_lt hip), hwq_le (by omega)]
          exact hp.right.right i (Finset.mem_range.mpr hip)
        · have hieq : i = p.fst.val := by omega
          rw [hieq, hwq_le (le_refl _), hwq_end]
          exact harc
    have hq_end : walkEnd q = w := hwq_end
    have hq_cost : exchWalkCost I w₁ w₂ m₁ q =
        exchWalkCost I w₁ w₂ m₁ p + exchArcCost I w₁ w₂ (walkEnd p) w := by
      unfold exchWalkCost
      have hq_len : q.fst.val = p.fst.val + 1 := rfl
      rw [hq_len, hwq_le (Nat.zero_le _), Finset.sum_range_succ, hwq_le (le_refl _), hwq_end,
        ← add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      have hip : i < p.fst.val := Finset.mem_range.mp hi
      rw [hwq_le (Nat.le_of_lt hip), hwq_le (by omega)]
    exact ⟨q, hq_valid, hq_end, hq_cost.le⟩

private theorem exists_zero_simpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {m₁ : ℤ}
    {y : E} (hy : y ∈ X₁) :
    ∃ p₀ : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ p₀ ∧ walkEnd p₀ = y ∧
      exchWalkCost I w₁ w₂ m₁ p₀ = m₁ - w₁ y := by
  have hn_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨y⟩
  let p₀ : WalkCode E := ⟨⟨0, hn_pos⟩, fun _ => y⟩
  have hp₀ : isSimpleExchWalk M₁ M₂ I X₁ p₀ := by
    refine ⟨fun a b _ => Fin.ext (by
        have ha := a.isLt; have hb := b.isLt; dsimp only [p₀] at ha hb; omega),
      ?_, fun _ hi => absurd (Finset.mem_range.mp hi) (Nat.not_lt_zero _)⟩
    rw [wVert_lt p₀ (le_refl 0)]
    exact hy
  refine ⟨p₀, hp₀, wVert_lt p₀ (le_refl 0), ?_⟩
  unfold exchWalkCost
  change (m₁ - w₁ (wVert p₀ 0)) + ∑ i ∈ Finset.range 0, _ = _
  rw [wVert_lt p₀ (le_refl 0), Finset.range_zero, Finset.sum_empty, add_zero]

private def shortcutIdx (a b r : ℕ) : ℕ :=
  if r ≤ a then r else r + (b - a - 1)

private theorem shortcutIdx_step {a b i : ℕ} (hab : a + 1 < b) :
    (i < a ∧ shortcutIdx a b i = i ∧ shortcutIdx a b (i + 1) = i + 1) ∨
    (i = a ∧ shortcutIdx a b i = a ∧ shortcutIdx a b (i + 1) = b) ∨
    (a < i ∧ shortcutIdx a b i = i + (b - a - 1) ∧
      shortcutIdx a b (i + 1) = i + (b - a - 1) + 1) := by
  by_cases hia : i < a
  · left
    refine ⟨hia, ?_, ?_⟩
    · simp only [shortcutIdx, Nat.le_of_lt hia, ↓reduceIte]
    · have h2 : i + 1 ≤ a := hia
      simp only [shortcutIdx, h2, ↓reduceIte]
  · by_cases hieq : i = a
    · right; left
      refine ⟨hieq, ?_, ?_⟩
      · simp only [shortcutIdx, hieq, le_refl, ↓reduceIte]
      · have hn2 : ¬ i + 1 ≤ a := by omega
        simp only [shortcutIdx, hn2, ↓reduceIte]
        omega
    · right; right
      have hn1 : ¬ i ≤ a := by omega
      have hn2 : ¬ i + 1 ≤ a := by omega
      refine ⟨by omega, ?_, ?_⟩
      · simp only [shortcutIdx, hn1, ↓reduceIte]
      · simp only [shortcutIdx, hn2, ↓reduceIte]
        omega

private theorem exists_shortcut_simpleExchWalk {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {m₁ : ℤ}
    {p : WalkCode E} (hp : isSimpleExchWalk M₁ M₂ I X₁ p)
    {a b : ℕ} (hab : a + 1 < b) (hb_le : b ≤ p.fst.val)
    (harc_ab : exchArc M₁ M₂ I (wVert p a) (wVert p b))
    {delta : E → ℤ}
    (hstep : ∀ {r : ℕ}, r < p.fst.val →
      delta (wVert p (r + 1)) - delta (wVert p r) =
        exchArcCost I w₁ w₂ (wVert p r) (wVert p (r + 1)))
    (heq_ab : delta (wVert p a) + exchArcCost I w₁ w₂ (wVert p a) (wVert p b) =
      delta (wVert p b)) :
    ∃ q : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ q ∧ walkEnd q = walkEnd p ∧
      exchWalkCost I w₁ w₂ m₁ q = exchWalkCost I w₁ w₂ m₁ p ∧ q.fst.val < p.fst.val := by
  let newLen : ℕ := p.fst.val - (b - a) + 1
  have hnew_lt : newLen < p.fst.val := by omega
  have hidx_le : ∀ {r : ℕ}, r ≤ newLen → shortcutIdx a b r ≤ p.fst.val := by
    intro r hr
    unfold shortcutIdx
    split_ifs with hra <;> omega
  let q : WalkCode E := ⟨⟨newLen, lt_trans hnew_lt p.fst.isLt⟩,
    fun r => wVert p (shortcutIdx a b r.val)⟩
  have hwq : ∀ {r : ℕ}, r ≤ newLen → wVert q r = wVert p (shortcutIdx a b r) :=
    fun hr => wVert_lt q hr
  have hq0 : wVert q 0 = wVert p 0 := by
    rw [hwq (Nat.zero_le _)]
    simp only [shortcutIdx, Nat.zero_le, ↓reduceIte]
  have hq_valid : isSimpleExchWalk M₁ M₂ I X₁ q := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      have h1 : shortcutIdx a b u.val ≤ p.fst.val := hidx_le (Nat.lt_succ_iff.mp u.isLt)
      have h2 : shortcutIdx a b v.val ≤ p.fst.val := hidx_le (Nat.lt_succ_iff.mp v.isLt)
      have hidx_eq := isSimpleExchWalk_inj hp h1 h2 huv
      unfold shortcutIdx at hidx_eq
      split_ifs at hidx_eq with hua hva hva <;> exact Fin.ext (by omega)
    · rw [hq0]
      exact hp.right.left
    · intro i hi
      have hi_lt : i < newLen := Finset.mem_range.mp hi
      rw [hwq (Nat.le_of_lt hi_lt), hwq (by omega)]
      rcases shortcutIdx_step hab (i := i) with ⟨hia, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨hai, h1, h2⟩
      · rw [h1, h2]
        exact hp.right.right i (Finset.mem_range.mpr (by omega))
      · rw [h1, h2]
        exact harc_ab
      · rw [h1, h2]
        exact hp.right.right (i + (b - a - 1)) (Finset.mem_range.mpr (by omega))
  have hq_end : walkEnd q = walkEnd p := by
    change wVert q newLen = wVert p p.fst.val
    rw [hwq (le_refl _)]
    have hnle : ¬ newLen ≤ a := by omega
    have hidx_last : shortcutIdx a b newLen = p.fst.val := by
      simp only [shortcutIdx, hnle, ↓reduceIte]; omega
    rw [hidx_last]
  have hq_step : ∀ i ∈ Finset.range newLen,
      exchArcCost I w₁ w₂ (wVert q i) (wVert q (i + 1)) =
        delta (wVert q (i + 1)) - delta (wVert q i) := by
    intro i hi
    have hi_lt : i < newLen := Finset.mem_range.mp hi
    rw [hwq (Nat.le_of_lt hi_lt), hwq (by omega)]
    rcases shortcutIdx_step hab (i := i) with ⟨hia, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨hai, h1, h2⟩
    · rw [h1, h2]; exact (hstep (by omega)).symm
    · rw [h1, h2]; linarith
    · rw [h1, h2]; exact (hstep (by omega)).symm
  have hq_cost : exchWalkCost I w₁ w₂ m₁ q = exchWalkCost I w₁ w₂ m₁ p := by
    unfold exchWalkCost
    have hsum_q : (∑ i ∈ Finset.range q.fst.val,
        exchArcCost I w₁ w₂ (wVert q i) (wVert q (i + 1))) =
        delta (walkEnd p) - delta (wVert p 0) := by
      change (∑ i ∈ Finset.range newLen, _) = _
      rw [Finset.sum_congr rfl hq_step, Finset.sum_range_sub (fun r => delta (wVert q r)) newLen]
      change delta (walkEnd q) - delta (wVert q 0) = _
      rw [hq_end, hq0]
    have hsum_p : (∑ i ∈ Finset.range p.fst.val,
        exchArcCost I w₁ w₂ (wVert p i) (wVert p (i + 1))) =
        delta (walkEnd p) - delta (wVert p 0) := by
      rw [Finset.sum_congr rfl fun i hi => (hstep (Finset.mem_range.mp hi)).symm,
        Finset.sum_range_sub (fun r => delta (wVert p r)) p.fst.val]
      rfl
    rw [hq0, hsum_q, hsum_p]
  exact ⟨q, hq_valid, hq_end, hq_cost, hnew_lt⟩

private theorem isCardWeightOpt_succ_of_swap_partition {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (w' : E → ℤ) (m : ℤ) {k t : ℕ} {I : Finset E}
    (hI : M.Indep I) (hI_card : I.card = k)
    (hw'_swap : ∀ x ∈ I, ∀ y ∉ I, M.Indep (insert y (I.erase x)) → w' y ≤ w' x)
    (hw'_X : ∀ y ∉ I, M.Indep (insert y I) → w' y ≤ m)
    {xSeq : Fin t → E} {ySeq : Fin (t + 1) → E}
    (hxSeq_inj : Function.Injective xSeq) (hySeq_inj : Function.Injective ySeq)
    (hxSeq_I : ∀ i : Fin t, xSeq i ∈ I) (hySeq_notI : ∀ j : Fin (t + 1), ySeq j ∉ I)
    {i₀ : Fin (t + 1)} {emb : Fin t → Fin (t + 1)}
    (hemb_inj : Function.Injective emb) (hemb_ne : ∀ i : Fin t, emb i ≠ i₀)
    (hemb_cover : ∀ j : Fin (t + 1), j = i₀ ∨ ∃ i : Fin t, emb i = j)
    (hJ_ind : M.Indep ((I \ Finset.univ.image xSeq) ∪ Finset.univ.image (ySeq ∘ emb)))
    (hJ_card : ((I \ Finset.univ.image xSeq) ∪ Finset.univ.image (ySeq ∘ emb)).card = I.card)
    (hy_not_X : ∀ i : Fin t, ¬ M.Indep (insert (ySeq (emb i)) I))
    (hy₀_ind : M.Indep (insert (ySeq i₀) I))
    (hw'_tight : ∀ i : Fin t, w' (xSeq i) = w' (ySeq (emb i)))
    (hw'_y₀ : w' (ySeq i₀) = m) :
    M.IsCardWeightOpt w' (k + 1) ((I \ Finset.univ.image xSeq) ∪ Finset.univ.image ySeq) := by
  let J := (I \ Finset.univ.image xSeq) ∪ Finset.univ.image (ySeq ∘ emb)
  have hy₀_not_J : ySeq i₀ ∉ J := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact hySeq_notI i₀ (Finset.mem_sdiff.mp h1).left
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      exact hemb_ne i (hySeq_inj hi)
  have hI'_eq : insert (ySeq i₀) J =
      (I \ Finset.univ.image xSeq) ∪ Finset.univ.image ySeq := by
    ext z
    simp only [J, Function.comp_apply, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | h | ⟨i, rfl⟩)
      · exact Or.inr ⟨i₀, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨emb i, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases hemb_cover j with rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, rfl⟩)
  have hI'_ind : M.Indep (insert (ySeq i₀) J) := by
    refine indep_insert_of_span_le M hI hJ_ind hJ_card ?_ (hySeq_notI i₀) hy₀_not_J hy₀_ind
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact Or.inr (Finset.mem_sdiff.mp h1).left
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact Or.inl (hy_not_X i)
  have hx_sub_I : Finset.univ.image xSeq ⊆ I := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hxSeq_I i
  have hdisj_J : Disjoint (I \ Finset.univ.image xSeq) (Finset.univ.image (ySeq ∘ emb)) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2
    exact hySeq_notI (emb i) (Finset.mem_sdiff.mp hz1).left
  have hsum_J : ∑ e ∈ J, w' e = ∑ e ∈ I, w' e := by
    have hs1 : ∑ e ∈ J, w' e =
        (∑ e ∈ I \ Finset.univ.image xSeq, w' e) +
        ∑ e ∈ Finset.univ.image (ySeq ∘ emb), w' e := Finset.sum_union hdisj_J
    have hs2 : (∑ e ∈ I \ Finset.univ.image xSeq, w' e) +
        ∑ e ∈ Finset.univ.image xSeq, w' e = ∑ e ∈ I, w' e := Finset.sum_sdiff hx_sub_I
    have hy_inj' : Function.Injective (ySeq ∘ emb) := hySeq_inj.comp hemb_inj
    rw [hs1, ← hs2, Finset.sum_image (fun a _ b _ h => hy_inj' h),
      Finset.sum_image (fun a _ b _ h => hxSeq_inj h)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hw'_tight i).symm
  rw [← hI'_eq, ← hI_card]
  exact isCardWeightOpt_succ_of_swap_and_source M w' m hI hw'_swap hw'_X
    hJ_card hsum_J hy₀_not_J hI'_ind hw'_y₀

private theorem rk_univ_eq_card_of_no_ext {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) {I : Finset E} (hI : M.Indep I)
    (hno : ¬ ((Finset.univ \ I).filter fun y => M.Indep (insert y I)).Nonempty) :
    M.rk Finset.univ = I.card := by
  rw [Finset.not_nonempty_iff_eq_empty] at hno
  have hM_univ : M.rk Finset.univ = (I ∩ Finset.univ).card := by
    refine rk_eq_card_inter_of_no_swap M hI ?_ ?_
    · intro y hy hind
      have hmem : y ∈ (Finset.univ \ I).filter fun y => M.Indep (insert y I) :=
        Finset.mem_filter.mpr ⟨hy, hind⟩
      rw [hno] at hmem
      exact Finset.notMem_empty y hmem
    · intro _ _ x hx
      exact absurd (Finset.mem_univ x) (Finset.mem_sdiff.mp hx).right
  rw [hM_univ, Finset.inter_univ]

/-- Extending a simple exchange walk `q` ending at `wVert pStar r` along the suffix of `pStar`
produces a simple exchange walk to `walkEnd pStar` whose cost increases by at most the suffix arc
costs of `pStar`. -/
private theorem exchWalk_suffix_extend {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I X₁ : Finset E} {w₁ w₂ : E → ℤ} {m₁ : ℤ} {k : ℕ}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I)
    {pStar : WalkCode E} (hpStar_val : isSimpleExchWalk M₁ M₂ I X₁ pStar) :
    ∀ (rem r : ℕ), r + rem = pStar.fst.val →
      ∀ (q : WalkCode E), isSimpleExchWalk M₁ M₂ I X₁ q → walkEnd q = wVert pStar r →
      ∃ q' : WalkCode E, isSimpleExchWalk M₁ M₂ I X₁ q' ∧ walkEnd q' = walkEnd pStar ∧
        exchWalkCost I w₁ w₂ m₁ q' ≤ exchWalkCost I w₁ w₂ m₁ q +
          ∑ s ∈ Finset.range rem,
            exchArcCost I w₁ w₂ (wVert pStar (r + s)) (wVert pStar (r + s + 1)) := by
  intro rem
  induction rem with
  | zero =>
    intro r hr q hqv hqend
    rw [Nat.add_zero] at hr
    subst hr
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨q, hqv, hqend, le_refl _⟩
  | succ m ihm =>
    intro r hr q hqv hqend
    have hr_lt : r < pStar.fst.val := by omega
    have harc_r : exchArc M₁ M₂ I (walkEnd q) (wVert pStar (r + 1)) := by
      rw [hqend]
      exact hpStar_val.right.right r (Finset.mem_range.mpr hr_lt)
    obtain ⟨q₁, hq₁v, hq₁end, hq₁cost⟩ := extend_simpleExchWalk hOpt₁ hOpt₂ hqv harc_r
    obtain ⟨q', hq'v, hq'end, hq'cost⟩ := ihm (r + 1) (by omega) q₁ hq₁v hq₁end
    rw [hqend] at hq₁cost
    have hsum_shift :
        exchArcCost I w₁ w₂ (wVert pStar r) (wVert pStar (r + 1)) +
          (∑ s ∈ Finset.range m,
            exchArcCost I w₁ w₂ (wVert pStar (r + 1 + s))
              (wVert pStar (r + 1 + s + 1))) =
        ∑ s ∈ Finset.range (m + 1),
          exchArcCost I w₁ w₂ (wVert pStar (r + s)) (wVert pStar (r + s + 1)) := by
      rw [Finset.sum_range_succ', add_comm, Nat.add_zero]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : r + 1 + s = r + (s + 1) := by omega
      rw [h1]
    exact ⟨q', hq'v, hq'end, by linarith⟩

/-- Telescoping step identity along a walk `pStar` whose vertex potentials `delta` agree with
prefix walk costs. -/
private theorem frank_prefix_step_of_delta {E : Type u} [Fintype E] [DecidableEq E]
    {I : Finset E} {w₁ w₂ delta : E → ℤ} {m₁ : ℤ} {pStar : WalkCode E}
    (hpref_delta : ∀ {j : ℕ} (hj : j ≤ pStar.fst.val),
      delta (wVert pStar j) = exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar j hj))
    {r : ℕ} (hr : r < pStar.fst.val) :
    delta (wVert pStar (r + 1)) - delta (wVert pStar r) =
      exchArcCost I w₁ w₂ (wVert pStar r) (wVert pStar (r + 1)) := by
  have h1 := hpref_delta (by omega : r + 1 ≤ pStar.fst.val)
  have h2 := hpref_delta (Nat.le_of_lt hr)
  rw [h1, h2]
  unfold exchWalkCost
  have h0_1 : wVert (walkPrefix pStar (r + 1) (by omega)) 0 = wVert pStar 0 :=
    wVert_walkPrefix pStar (by omega) (Nat.zero_le _)
  have h0_2 : wVert (walkPrefix pStar r (Nat.le_of_lt hr)) 0 = wVert pStar 0 :=
    wVert_walkPrefix pStar (Nat.le_of_lt hr) (Nat.zero_le _)
  have hs1 : (∑ i ∈ Finset.range (walkPrefix pStar (r + 1) (by omega)).fst.val,
      exchArcCost I w₁ w₂ (wVert (walkPrefix pStar (r + 1) (by omega)) i)
        (wVert (walkPrefix pStar (r + 1) (by omega)) (i + 1))) =
      (∑ i ∈ Finset.range r,
        exchArcCost I w₁ w₂ (wVert pStar i) (wVert pStar (i + 1))) +
      exchArcCost I w₁ w₂ (wVert pStar r) (wVert pStar (r + 1)) := by
    change (∑ i ∈ Finset.range (r + 1), _) = _
    rw [Finset.sum_range_succ, wVert_walkPrefix pStar (by omega) (Nat.le_succ r),
      wVert_walkPrefix pStar (by omega) (le_refl _)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    rw [wVert_walkPrefix pStar (by omega) (by omega),
      wVert_walkPrefix pStar (by omega) (by omega)]
  have hs2 : (∑ i ∈ Finset.range (walkPrefix pStar r (Nat.le_of_lt hr)).fst.val,
      exchArcCost I w₁ w₂ (wVert (walkPrefix pStar r (Nat.le_of_lt hr)) i)
        (wVert (walkPrefix pStar r (Nat.le_of_lt hr)) (i + 1))) =
      ∑ i ∈ Finset.range r,
        exchArcCost I w₁ w₂ (wVert pStar i) (wVert pStar (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : i < r := Finset.mem_range.mp hi
    rw [wVert_walkPrefix pStar (Nat.le_of_lt hr) (Nat.le_of_lt hir),
      wVert_walkPrefix pStar (Nat.le_of_lt hr) (by omega)]
  rw [h0_1, h0_2, hs1, hs2]
  ring

/-- Every optimal-swap-compatible `k`-element independent set has all weights `≥ m` where `m` is
the maximum weight on `X = {y ∉ I | M.Indep (insert y I)}`. -/
private theorem sup_ext_le_mem_of_isCardWeightOpt {E : Type u} [Fintype E] [DecidableEq E]
    {M : FinRankMatroid E} {w : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt : M.IsCardWeightOpt w k I)
    (hX_ne : ((Finset.univ \ I).filter fun y => M.Indep (insert y I)).Nonempty)
    {x : E} (hx : x ∈ I) :
    ((Finset.univ \ I).filter fun y => M.Indep (insert y I)).sup' hX_ne w ≤ w x :=
  Finset.sup'_le hX_ne w fun z hz => by
    rcases Finset.mem_filter.mp hz with ⟨hzs, hz_ind⟩
    exact isCardWeightOpt_swap_le hOpt hx (Finset.mem_sdiff.mp hzs).right
      (indep_subset hz_ind (Finset.insert_subset_insert z (Finset.erase_subset x I)))

/-- Along a minimum-cost, minimum-length augmenting walk `pStar`, no non-initial even vertex
`wVert pStar (idx + 1)` (preceded by `wVert pStar idx ∈ I`) can extend `I` in `M₁`. -/
private theorem frank_minAugWalk_no_intermediate_X₁ {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I)
    (hX₁_ne : ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).Nonempty)
    {m₂ : ℤ} {pStar : WalkCode E}
    (hpStar_val : isSimpleExchWalk M₁ M₂ I
      ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) pStar)
    (hpStar_X₂ : walkEnd pStar ∈ (Finset.univ \ I).filter fun y => M₂.Indep (insert y I))
    (hMin : ∀ q : WalkCode E,
      isSimpleExchWalk M₁ M₂ I ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) q →
      walkEnd q ∈ (Finset.univ \ I).filter (fun y => M₂.Indep (insert y I)) →
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) pStar +
        (m₂ - w₂ (walkEnd pStar)) ≤
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) q +
        (m₂ - w₂ (walkEnd q)))
    (hMinLen : ∀ q : WalkCode E,
      isSimpleExchWalk M₁ M₂ I ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) q →
      walkEnd q ∈ (Finset.univ \ I).filter (fun y => M₂.Indep (insert y I)) →
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) q +
        (m₂ - w₂ (walkEnd q)) =
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) pStar +
        (m₂ - w₂ (walkEnd pStar)) →
      pStar.fst.val ≤ q.fst.val)
    {idx : ℕ} (hidx_le : idx + 1 ≤ pStar.fst.val)
    (hxI : wVert pStar idx ∈ I) (hy_notI : wVert pStar (idx + 1) ∉ I) :
    ¬ M₁.Indep (insert (wVert pStar (idx + 1)) I) := by
  let X₁ : Finset E := (Finset.univ \ I).filter fun y => M₁.Indep (insert y I)
  let m₁ : ℤ := X₁.sup' hX₁_ne w₁
  intro hind
  let a0 : ℕ := idx + 1
  let sLen : ℕ := pStar.fst.val - a0
  let q : WalkCode E := ⟨⟨sLen, by omega⟩, fun r => wVert pStar (a0 + r.val)⟩
  have hwq : ∀ {r : ℕ}, r ≤ sLen → wVert q r = wVert pStar (a0 + r) := fun hr => wVert_lt q hr
  have hya_X₁ : wVert pStar a0 ∈ X₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notI⟩, hind⟩
  have hq_valid : isSimpleExchWalk M₁ M₂ I X₁ q := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      have hu : u.val < sLen + 1 := u.isLt
      have hv : v.val < sLen + 1 := v.isLt
      have hidx := isSimpleExchWalk_inj hpStar_val
        (a := a0 + u.val) (b := a0 + v.val) (by omega) (by omega) huv
      exact Fin.ext (by omega)
    · rw [hwq (Nat.zero_le _), Nat.add_zero]
      exact hya_X₁
    · intro r hr
      have hr_lt : r < sLen := Finset.mem_range.mp hr
      rw [hwq (Nat.le_of_lt hr_lt), hwq (by omega)]
      have hadd : a0 + (r + 1) = a0 + r + 1 := by omega
      rw [hadd]
      exact hpStar_val.right.right (a0 + r) (Finset.mem_range.mpr (by omega))
  have hq_end : walkEnd q = walkEnd pStar := by
    change wVert q sLen = wVert pStar pStar.fst.val
    rw [hwq (le_refl _)]
    have heq_end : a0 + sLen = pStar.fst.val := by omega
    rw [heq_end]
  obtain ⟨_, _, hp_split, _⟩ := walkPrefix_valid_and_cost hOpt₁ hOpt₂ hpStar_val hidx_le
  have hpref_ge : m₁ - w₁ (wVert pStar a0) ≤
      exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar a0 hidx_le) := by
    have hxi_m₁ : m₁ ≤ w₁ (wVert pStar idx) := sup_ext_le_mem_of_isCardWeightOpt hOpt₁ hX₁_ne hxI
    unfold exchWalkCost
    have h0_eq : wVert (walkPrefix pStar a0 hidx_le) 0 = wVert pStar 0 :=
      wVert_walkPrefix pStar hidx_le (Nat.zero_le _)
    have h0_nn : 0 ≤ m₁ - w₁ (wVert pStar 0) := by
      have := Finset.le_sup' w₁ hpStar_val.right.left
      linarith
    let fPre (r : ℕ) : ℤ :=
      exchArcCost I w₁ w₂ (wVert (walkPrefix pStar a0 hidx_le) r)
        (wVert (walkPrefix pStar a0 hidx_le) (r + 1))
    have hfPre_nn : ∀ r ∈ Finset.range (walkPrefix pStar a0 hidx_le).fst.val, 0 ≤ fPre r := by
      intro r hr
      have hrl : r < a0 := Finset.mem_range.mp hr
      dsimp only [fPre]
      rw [wVert_walkPrefix pStar hidx_le (Nat.le_of_lt hrl),
        wVert_walkPrefix pStar hidx_le (by omega)]
      exact exchArcCost_nonneg hOpt₁ hOpt₂
        (hpStar_val.right.right r (Finset.mem_range.mpr (by omega)))
    have hlast_mem : idx ∈ Finset.range (walkPrefix pStar a0 hidx_le).fst.val :=
      Finset.mem_range.mpr (by change idx < a0; omega)
    have hterm_le : fPre idx ≤ ∑ r ∈ Finset.range (walkPrefix pStar a0 hidx_le).fst.val, fPre r :=
      Finset.single_le_sum hfPre_nn hlast_mem
    dsimp only [fPre] at hterm_le
    rw [wVert_walkPrefix pStar hidx_le (by omega),
      wVert_walkPrefix pStar hidx_le (le_refl a0)] at hterm_le
    have harc_eq : exchArcCost I w₁ w₂ (wVert pStar idx) (wVert pStar a0) =
        w₁ (wVert pStar idx) - w₁ (wVert pStar a0) := by
      simp only [exchArcCost, hxI, ↓reduceIte]
    rw [h0_eq]
    linarith
  have hq_cost_eq : exchWalkCost I w₁ w₂ m₁ q =
      (m₁ - w₁ (wVert pStar a0)) +
      ∑ t ∈ Finset.range sLen,
        exchArcCost I w₁ w₂ (wVert pStar (a0 + t)) (wVert pStar (a0 + t + 1)) := by
    unfold exchWalkCost
    have hq0 : wVert q 0 = wVert pStar a0 := by rw [hwq (Nat.zero_le _), Nat.add_zero]
    rw [hq0]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < sLen := Finset.mem_range.mp hr
    rw [hwq (Nat.le_of_lt hr_lt), hwq (by omega)]
    have hadd : a0 + (r + 1) = a0 + r + 1 := by omega
    rw [hadd]
  have hq_X₂ : walkEnd q ∈ (Finset.univ \ I).filter fun y => M₂.Indep (insert y I) :=
    hq_end.symm ▸ hpStar_X₂
  have hD_le_q := hMin q hq_valid hq_X₂
  have hq_aug_le : exchWalkCost I w₁ w₂ m₁ q + (m₂ - w₂ (walkEnd q)) ≤
      exchWalkCost I w₁ w₂ m₁ pStar + (m₂ - w₂ (walkEnd pStar)) := by
    rw [hq_end, hq_cost_eq]
    change exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar a0 hidx_le) +
      ∑ t ∈ Finset.range sLen,
        exchArcCost I w₁ w₂ (wVert pStar (a0 + t)) (wVert pStar (a0 + t + 1)) = _ at hp_split
    linarith
  have hlen_ge := hMinLen q hq_valid hq_X₂ (le_antisymm hq_aug_le hD_le_q)
  change pStar.fst.val ≤ sLen at hlen_ge
  omega

/-- Along a minimum-cost, minimum-length augmenting walk `pStar`, no non-terminal even vertex
`wVert pStar j0` (followed by `wVert pStar (j0 + 1) ∈ I`) can extend `I` in `M₂`. -/
private theorem frank_minAugWalk_no_intermediate_X₂ {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I)
    (hX₂_ne : ((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).Nonempty)
    {m₁ : ℤ} {pStar : WalkCode E}
    (hpStar_val : isSimpleExchWalk M₁ M₂ I
      ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) pStar)
    (hpStar_X₂ : walkEnd pStar ∈ (Finset.univ \ I).filter fun y => M₂.Indep (insert y I))
    (hMin : ∀ q : WalkCode E,
      isSimpleExchWalk M₁ M₂ I ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) q →
      walkEnd q ∈ (Finset.univ \ I).filter (fun y => M₂.Indep (insert y I)) →
      exchWalkCost I w₁ w₂ m₁ pStar +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd pStar)) ≤
      exchWalkCost I w₁ w₂ m₁ q +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd q)))
    (hMinLen : ∀ q : WalkCode E,
      isSimpleExchWalk M₁ M₂ I ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) q →
      walkEnd q ∈ (Finset.univ \ I).filter (fun y => M₂.Indep (insert y I)) →
      exchWalkCost I w₁ w₂ m₁ q +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd q)) =
      exchWalkCost I w₁ w₂ m₁ pStar +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd pStar)) →
      pStar.fst.val ≤ q.fst.val)
    {j0 : ℕ} (hj0_lt : j0 < pStar.fst.val)
    (hy_notI : wVert pStar j0 ∉ I) (hxI : wVert pStar (j0 + 1) ∈ I) :
    ¬ M₂.Indep (insert (wVert pStar j0) I) := by
  let X₂ : Finset E := (Finset.univ \ I).filter fun y => M₂.Indep (insert y I)
  let m₂ : ℤ := X₂.sup' hX₂_ne w₂
  intro hind
  have hj0_le : j0 ≤ pStar.fst.val := Nat.le_of_lt hj0_lt
  obtain ⟨hq_valid, hq_end, hq_split, _⟩ := walkPrefix_valid_and_cost hOpt₁ hOpt₂ hpStar_val hj0_le
  have hyj_X₂ : wVert pStar j0 ∈ X₂ :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notI⟩, hind⟩
  have h0_mem : 0 ∈ Finset.range (pStar.fst.val - j0) := Finset.mem_range.mpr (by omega)
  have hfirst_le :
      exchArcCost I w₁ w₂ (wVert pStar (j0 + 0)) (wVert pStar (j0 + 0 + 1)) ≤
      ∑ s ∈ Finset.range (pStar.fst.val - j0),
        exchArcCost I w₁ w₂ (wVert pStar (j0 + s)) (wVert pStar (j0 + s + 1)) :=
    Finset.single_le_sum
      (fun s hs => by
        have hsl : j0 + s < pStar.fst.val := by have := Finset.mem_range.mp hs; omega
        exact exchArcCost_nonneg hOpt₁ hOpt₂
          (hpStar_val.right.right (j0 + s) (Finset.mem_range.mpr hsl)))
      h0_mem
  rw [Nat.add_zero] at hfirst_le
  have hfirst_eq : exchArcCost I w₁ w₂ (wVert pStar j0) (wVert pStar (j0 + 1)) =
      w₂ (wVert pStar (j0 + 1)) - w₂ (wVert pStar j0) := by
    simp only [exchArcCost, hy_notI, ↓reduceIte]
  have hxi_m₂ : m₂ ≤ w₂ (wVert pStar (j0 + 1)) := sup_ext_le_mem_of_isCardWeightOpt hOpt₂ hX₂_ne hxI
  have hend_m₂ : w₂ (walkEnd pStar) ≤ m₂ := Finset.le_sup' w₂ hpStar_X₂
  have hq_X₂ : walkEnd (walkPrefix pStar j0 hj0_le) ∈ X₂ := hq_end.symm ▸ hyj_X₂
  have hq_aug_le : exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar j0 hj0_le) +
        (m₂ - w₂ (walkEnd (walkPrefix pStar j0 hj0_le))) ≤
      exchWalkCost I w₁ w₂ m₁ pStar + (m₂ - w₂ (walkEnd pStar)) := by
    rw [hq_end]
    linarith
  have hD_le_q := hMin (walkPrefix pStar j0 hj0_le) hq_valid hq_X₂
  have hlen_ge := hMinLen (walkPrefix pStar j0 hj0_le) hq_valid hq_X₂
    (le_antisymm hq_aug_le hD_le_q)
  change pStar.fst.val ≤ j0 at hlen_ge
  omega

/-- Vertices along a simple exchange walk alternate between `Iᶜ` (even indices) and `I` (odd
indices). -/
private theorem isSimpleExchWalk_parity {E : Type u} [Fintype E] [DecidableEq E]
    {M₁ M₂ : FinRankMatroid E} {I : Finset E} {pStar : WalkCode E}
    (hpStar_val : isSimpleExchWalk M₁ M₂ I
      ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) pStar) :
    ∀ r : ℕ, r ≤ pStar.fst.val → (wVert pStar r ∈ I ↔ r % 2 = 1) := by
  intro r
  induction r with
  | zero =>
    intro _
    have h0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpStar_val.right.left).left).right
    simp only [h0, Nat.zero_mod, zero_ne_one]
  | succ r ihr =>
    intro hr
    have harc := hpStar_val.right.right r (Finset.mem_range.mpr (by omega))
    have prev := ihr (by omega)
    rcases harc with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · have hr1 : r % 2 = 1 := prev.mp h1
      simp only [h2, false_iff]
      omega
    · have hr0 : r % 2 ≠ 1 := fun h => h1 (prev.mpr h)
      simp only [h2, true_iff]
      omega

/-- Given dual potentials `delta` satisfying the swap and source/sink inequalities and matching
prefix walk costs along a minimum-cost, minimum-length augmenting walk `pStar`, augmenting `I`
along `pStar` produces a `(k + 1)`-weight-optimal common independent set for `(w₁ + delta,
w₂ - delta)`. -/
private theorem frank_augment_along_minWalk {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) {w₁ w₂ delta : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I)
    (hX₁_ne : ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).Nonempty)
    (hX₂_ne : ((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).Nonempty)
    {pStar : WalkCode E}
    (hpStar_val : isSimpleExchWalk M₁ M₂ I
      ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) pStar)
    (hpStar_X₂ : walkEnd pStar ∈ (Finset.univ \ I).filter fun y => M₂.Indep (insert y I))
    (hMin : ∀ q : WalkCode E,
      isSimpleExchWalk M₁ M₂ I ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) q →
      walkEnd q ∈ (Finset.univ \ I).filter (fun y => M₂.Indep (insert y I)) →
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) pStar +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd pStar)) ≤
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) q +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd q)))
    (hMinLen : ∀ q : WalkCode E,
      isSimpleExchWalk M₁ M₂ I ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) q →
      walkEnd q ∈ (Finset.univ \ I).filter (fun y => M₂.Indep (insert y I)) →
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) q +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd q)) =
      exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)).sup' hX₁_ne w₁) pStar +
        (((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)).sup' hX₂_ne w₂ -
          w₂ (walkEnd pStar)) →
      pStar.fst.val ≤ q.fst.val)
    (hw₁'_swap : ∀ x ∈ I, ∀ y ∉ I, M₁.Indep (insert y (I.erase x)) →
      w₁ y + delta y ≤ w₁ x + delta x)
    (hw₂'_swap : ∀ x ∈ I, ∀ y ∉ I, M₂.Indep (insert y (I.erase x)) →
      w₂ y - delta y ≤ w₂ x - delta x)
    (hw₁'_X₁ : ∀ y ∉ I, M₁.Indep (insert y I) →
      w₁ y + delta y ≤ ((Finset.univ \ I).filter fun z => M₁.Indep (insert z I)).sup' hX₁_ne w₁)
    (hw₂'_X₂ : ∀ y ∉ I, M₂.Indep (insert y I) →
      w₂ y - delta y ≤
        ((Finset.univ \ I).filter fun z => M₂.Indep (insert z I)).sup' hX₂_ne w₂ -
          (exchWalkCost I w₁ w₂
            (((Finset.univ \ I).filter fun z => M₁.Indep (insert z I)).sup' hX₁_ne w₁) pStar +
          (((Finset.univ \ I).filter fun z => M₂.Indep (insert z I)).sup' hX₂_ne w₂ -
            w₂ (walkEnd pStar))))
    (hpref_delta : ∀ {j : ℕ} (hj : j ≤ pStar.fst.val),
      delta (wVert pStar j) =
        exchWalkCost I w₁ w₂
          (((Finset.univ \ I).filter fun z => M₁.Indep (insert z I)).sup' hX₁_ne w₁)
          (walkPrefix pStar j hj)) :
    ∃ I' : Finset E,
      M₁.IsCardWeightOpt (fun v => w₁ v + delta v) (k + 1) I' ∧
      M₂.IsCardWeightOpt (fun v => w₂ v - delta v) (k + 1) I' := by
  let X₁ : Finset E := (Finset.univ \ I).filter fun y => M₁.Indep (insert y I)
  let X₂ : Finset E := (Finset.univ \ I).filter fun y => M₂.Indep (insert y I)
  let m₁ : ℤ := X₁.sup' hX₁_ne w₁
  let m₂ : ℤ := X₂.sup' hX₂_ne w₂
  let D : ℤ := exchWalkCost I w₁ w₂ m₁ pStar + (m₂ - w₂ (walkEnd pStar))
  let w₁' (v : E) : ℤ := w₁ v + delta v
  let w₂' (v : E) : ℤ := w₂ v - delta v
  have hpref_step : ∀ {r : ℕ} (hr : r < pStar.fst.val),
      delta (wVert pStar (r + 1)) - delta (wVert pStar r) =
        exchArcCost I w₁ w₂ (wVert pStar r) (wVert pStar (r + 1)) :=
    fun hr => frank_prefix_step_of_delta hpref_delta hr
  have hparity := isSimpleExchWalk_parity hpStar_val
  have hend_notI : walkEnd pStar ∉ I :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpStar_X₂).left).right
  have hlen_even : pStar.fst.val % 2 = 0 := by
    have hp := hparity pStar.fst.val (le_refl _)
    have hne1 : pStar.fst.val % 2 ≠ 1 := fun h1 => hend_notI (hp.mpr h1)
    omega
  let t : ℕ := pStar.fst.val / 2
  have hlen_eq : pStar.fst.val = 2 * t := by
    dsimp only [t]
    omega
  let ySeq (i : Fin (t + 1)) : E := wVert pStar (2 * i.val)
  let xSeq (i : Fin t) : E := wVert pStar (2 * i.val + 1)
  have hySeq_inj : Function.Injective ySeq := fun a b h => by
    have ha := a.isLt
    have hb := b.isLt
    have hv := isSimpleExchWalk_inj hpStar_val (by omega) (by omega) h
    exact Fin.ext (by omega)
  have hxSeq_inj : Function.Injective xSeq := fun a b h => by
    have ha := a.isLt
    have hb := b.isLt
    have hv := isSimpleExchWalk_inj hpStar_val (by omega) (by omega) h
    exact Fin.ext (by omega)
  have hySeq_notI : ∀ i : Fin (t + 1), ySeq i ∉ I := fun i hi => by
    have hi_lt := i.isLt
    have hp := (hparity (2 * i.val) (by omega)).mp hi
    omega
  have hxSeq_I : ∀ i : Fin t, xSeq i ∈ I := fun i => by
    have hi_lt := i.isLt
    exact (hparity (2 * i.val + 1) (by omega)).mpr (by omega)
  have harc_M₂ : ∀ i : Fin t, M₂.Indep (insert (ySeq i.castSucc) (I.erase (xSeq i))) := fun i => by
    have hi_lt := i.isLt
    rcases hpStar_val.right.right (2 * i.val) (Finset.mem_range.mpr (by omega)) with
      ⟨hIn, _, _⟩ | ⟨_, _, hind₂⟩
    · exact absurd hIn (hySeq_notI i.castSucc)
    · exact hind₂
  have harc_M₁ : ∀ i : Fin t, M₁.Indep (insert (ySeq i.succ) (I.erase (xSeq i))) := fun i => by
    have hi_lt := i.isLt
    rcases hpStar_val.right.right (2 * i.val + 1) (Finset.mem_range.mpr (by omega)) with
      ⟨_, _, hind₁⟩ | ⟨hNotIn, _, _⟩
    · exact hind₁
    · exact absurd (hxSeq_I i) hNotIn
  have hw₁'_tight : ∀ i : Fin t, w₁' (xSeq i) = w₁' (ySeq i.succ) := fun i => by
    have hi_lt := i.isLt
    have hs := hpref_step (r := 2 * i.val + 1) (by omega)
    have h2 : 2 * i.val + 1 + 1 = 2 * i.succ.val := by
      simp only [Fin.val_succ]
      omega
    rw [h2] at hs
    have hxI := hxSeq_I i
    change delta (ySeq i.succ) - delta (xSeq i) = exchArcCost I w₁ w₂ (xSeq i) (ySeq i.succ) at hs
    simp only [exchArcCost, hxI, ↓reduceIte] at hs
    dsimp only [w₁']
    linarith
  have hw₂'_tight : ∀ i : Fin t, w₂' (xSeq i) = w₂' (ySeq i.castSucc) := fun i => by
    have hi_lt := i.isLt
    have hs := hpref_step (r := 2 * i.val) (by omega)
    have hyI := hySeq_notI i.castSucc
    change delta (xSeq i) - delta (ySeq i.castSucc) =
      exchArcCost I w₁ w₂ (ySeq i.castSucc) (xSeq i) at hs
    simp only [exchArcCost, hyI, ↓reduceIte] at hs
    dsimp only [w₂']
    linarith
  have hw₁'_y0 : w₁' (ySeq 0) = m₁ := by
    have hd0 := hpref_delta (Nat.zero_le pStar.fst.val)
    have hcost0 : exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar 0 (Nat.zero_le _)) =
        m₁ - w₁ (wVert pStar 0) := by
      unfold exchWalkCost
      rw [wVert_walkPrefix pStar (Nat.zero_le _) (le_refl 0)]
      change _ + ∑ i ∈ Finset.range 0, _ = _
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [hcost0] at hd0
    change w₁ (wVert pStar 0) + delta (wVert pStar 0) = m₁
    linarith
  have hw₂'_yt : w₂' (ySeq (Fin.last t)) = m₂ - D := by
    have hdlast := hpref_delta (le_refl pStar.fst.val)
    obtain ⟨_, _, hsplit_full, _⟩ :=
      walkPrefix_valid_and_cost hOpt₁ hOpt₂ hpStar_val (le_refl pStar.fst.val)
    rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero] at hsplit_full
    rw [hsplit_full] at hdlast
    have hyt : ySeq (Fin.last t) = walkEnd pStar := by
      change wVert pStar (2 * t) = wVert pStar pStar.fst.val
      rw [hlen_eq]
    change w₂ (ySeq (Fin.last t)) - delta (ySeq (Fin.last t)) = m₂ - D
    rw [hyt]
    change delta (walkEnd pStar) = exchWalkCost I w₁ w₂ m₁ pStar at hdlast
    dsimp only [D]
    linarith
  have hno_zero_shortcut : ∀ {a b : ℕ}, a + 1 < b → b ≤ pStar.fst.val →
      exchArc M₁ M₂ I (wVert pStar a) (wVert pStar b) →
      delta (wVert pStar a) + exchArcCost I w₁ w₂ (wVert pStar a) (wVert pStar b) ≠
        delta (wVert pStar b) := by
    intro a b hab hb_le harc_ab heq_ab
    obtain ⟨q, hq_valid, hq_end, hq_cost, hq_lt⟩ :=
      exists_shortcut_simpleExchWalk hpStar_val hab hb_le harc_ab hpref_step heq_ab
    have hlen_ge := hMinLen q hq_valid (hq_end.symm ▸ hpStar_X₂) (by rw [hq_end, hq_cost])
    omega
  have hy_not_X₁ : ∀ i : Fin t, ¬ M₁.Indep (insert (ySeq i.succ) I) := fun i =>
    frank_minAugWalk_no_intermediate_X₁ hOpt₁ hOpt₂ hX₁_ne hpStar_val hpStar_X₂ hMin hMinLen
      (idx := 2 * i.val + 1) (by omega) (hxSeq_I i) (hySeq_notI i.succ)
  have hy_not_X₂ : ∀ i : Fin t, ¬ M₂.Indep (insert (ySeq i.castSucc) I) := fun i =>
    frank_minAugWalk_no_intermediate_X₂ hOpt₁ hOpt₂ hX₂_ne hpStar_val hpStar_X₂ hMin hMinLen
      (j0 := 2 * i.val) (by omega) (hySeq_notI i.castSucc) (hxSeq_I i)
  obtain ⟨hJ₁_ind, hJ₁_card⟩ := krogdahl_weighted_sorted_exchange M₁ w₁' hOpt₁.left hw₁'_swap
    xSeq (fun i => ySeq i.succ) (fun i => (i.val : ℤ))
    (fun a b h => Fin.ext (by
      dsimp only at h
      omega))
    (fun i => by omega)
    hxSeq_inj (fun a b h => Fin.succ_inj.mp (hySeq_inj h))
    hxSeq_I (fun i => hySeq_notI i.succ) harc_M₁ hw₁'_tight (by
      intro i j hw_eq hij hind
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      have hyj : wVert pStar (2 * j.val + 2) = ySeq j.succ := rfl
      have hzero : delta (wVert pStar (2 * i.val + 1)) +
          exchArcCost I w₁ w₂ (wVert pStar (2 * i.val + 1)) (wVert pStar (2 * j.val + 2)) =
          delta (wVert pStar (2 * j.val + 2)) := by
        rw [hyj]
        have hxI := hxSeq_I i
        have h1 : exchArcCost I w₁ w₂ (xSeq i) (ySeq j.succ) = w₁ (xSeq i) - w₁ (ySeq j.succ) := by
          simp only [exchArcCost, hxI, ↓reduceIte]
        have h2 := hw_eq.trans (hw₁'_tight j)
        dsimp only [w₁'] at h2
        change delta (xSeq i) + exchArcCost I w₁ w₂ (xSeq i) (ySeq j.succ) = delta (ySeq j.succ)
        linarith
      exact hno_zero_shortcut (a := 2 * i.val + 1) (b := 2 * j.val + 2) (by omega) (by omega)
        (by
          rw [hyj]
          exact Or.inl ⟨hxSeq_I i, hySeq_notI j.succ, hind⟩)
        hzero)
  obtain ⟨hJ₂_ind, hJ₂_card⟩ := krogdahl_weighted_sorted_exchange M₂ w₂' hOpt₂.left hw₂'_swap
    xSeq (fun i => ySeq i.castSucc) (fun i => (t : ℤ) - (i.val : ℤ))
    (fun a b h => Fin.ext (by
      dsimp only at h
      omega))
    (fun i => by omega)
    hxSeq_inj (fun a b h => Fin.castSucc_inj.mp (hySeq_inj h))
    hxSeq_I (fun i => hySeq_notI i.castSucc) harc_M₂ hw₂'_tight (by
      intro i j hw_eq hij hind
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      have hzero : delta (wVert pStar (2 * j.val)) +
          exchArcCost I w₁ w₂ (wVert pStar (2 * j.val)) (wVert pStar (2 * i.val + 1)) =
          delta (wVert pStar (2 * i.val + 1)) := by
        have hyI := hySeq_notI j.castSucc
        have h1 : exchArcCost I w₁ w₂ (ySeq j.castSucc) (xSeq i) =
            w₂ (xSeq i) - w₂ (ySeq j.castSucc) := by
          simp only [exchArcCost, hyI, ↓reduceIte]
        have h2 := hw_eq.trans (hw₂'_tight j)
        dsimp only [w₂'] at h2
        change delta (ySeq j.castSucc) +
          exchArcCost I w₁ w₂ (ySeq j.castSucc) (xSeq i) = delta (xSeq i)
        linarith
      exact hno_zero_shortcut (a := 2 * j.val) (b := 2 * i.val + 1) (by omega) (by omega)
        (Or.inr ⟨hySeq_notI j.castSucc, hxSeq_I i, hind⟩) hzero)
  let I' := (I \ Finset.univ.image xSeq) ∪ Finset.univ.image ySeq
  have hy0_ind₁ : M₁.Indep (insert (ySeq 0) I) :=
    (Finset.mem_filter.mp (hpStar_val.right.left : ySeq 0 ∈ X₁)).right
  have hyt_ind₂ : M₂.Indep (insert (ySeq (Fin.last t)) I) := by
    have hyt : ySeq (Fin.last t) = walkEnd pStar := by
      change wVert pStar (2 * t) = wVert pStar pStar.fst.val
      rw [hlen_eq]
    rw [hyt]
    exact (Finset.mem_filter.mp hpStar_X₂).right
  exact ⟨I',
    isCardWeightOpt_succ_of_swap_partition M₁ w₁' m₁ hOpt₁.left hOpt₁.right.left hw₁'_swap hw₁'_X₁
      hxSeq_inj hySeq_inj hxSeq_I hySeq_notI (Fin.succ_injective t) Fin.succ_ne_zero
      (fun j => Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j)
      hJ₁_ind hJ₁_card hy_not_X₁ hy0_ind₁ hw₁'_tight hw₁'_y0,
    isCardWeightOpt_succ_of_swap_partition M₂ w₂' (m₂ - D) hOpt₂.left hOpt₁.right.left hw₂'_swap
      hw₂'_X₂ hxSeq_inj hySeq_inj hxSeq_I hySeq_notI (Fin.castSucc_injective t) Fin.castSucc_ne_last
      (fun j => Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j)
      hJ₂_ind hJ₂_card hy_not_X₂ hyt_ind₂ hw₂'_tight hw₂'_yt⟩

/-- If a set `U` contains `X₁`, is closed under exchange arcs, and avoids `X₂`, then `Uᶜ` is an
exact rank separator `I.card = M₁.rk Uᶜ + M₂.rk Uᶜᶜ`. -/
private theorem frank_separator_of_closed_avoid_X₂ {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) {I U : Finset E} (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (hX₁_sub_U : ((Finset.univ \ I).filter fun y => M₁.Indep (insert y I)) ⊆ U)
    (hU_closed : ∀ {u v : E}, u ∈ U → exchArc M₁ M₂ I u v → v ∈ U)
    (hUX₂_empty : U ∩ ((Finset.univ \ I).filter fun y => M₂.Indep (insert y I)) = ∅) :
    I.card = M₁.rk Uᶜ + M₂.rk Uᶜᶜ := by
  have hM₁_Uc : M₁.rk Uᶜ = (I ∩ Uᶜ).card := by
    refine rk_eq_card_inter_of_no_swap M₁ hI₁ ?_ ?_
    · intro y hy hind
      rw [Finset.mem_sdiff, Finset.mem_compl] at hy
      exact hy.left (hX₁_sub_U
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy.right⟩, hind⟩))
    · intro y hy x hx hind
      rw [Finset.mem_sdiff, Finset.mem_compl] at hy hx
      have hxU : x ∈ U := Decidable.byContradiction hx.right
      exact hy.left (hU_closed hxU (Or.inl ⟨hx.left, hy.right, hind⟩))
  have hM₂_U : M₂.rk U = (I ∩ U).card := by
    refine rk_eq_card_inter_of_no_swap M₂ hI₂ ?_ ?_
    · intro y hy hind
      rw [Finset.mem_sdiff] at hy
      have hyX₂ : y ∈ (Finset.univ \ I).filter fun z => M₂.Indep (insert z I) :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy.right⟩, hind⟩
      have hmem : y ∈ U ∩ ((Finset.univ \ I).filter fun z => M₂.Indep (insert z I)) :=
        Finset.mem_inter.mpr ⟨hy.left, hyX₂⟩
      rw [hUX₂_empty] at hmem
      exact Finset.notMem_empty y hmem
    · intro y hy x hx hind
      rw [Finset.mem_sdiff] at hy hx
      exact hx.right (hU_closed hy.left (Or.inr ⟨hy.right, hx.left, hind⟩))
  rw [compl_compl, hM₁_Uc, hM₂_U, ← Finset.sdiff_eq_inter_compl]
  exact (Finset.card_sdiff_add_card_inter I U).symm

/-- Unified primal–dual single-augmentation or exact separator step: given `k`-weight-optimal
`(I, w₁, w₂)`, either there exists a separator `V : Finset E` certifying
`I.card = M₁.rk V + M₂.rk Vᶜ`, or there exists a `(k + 1)`-weight-optimal `(I', w₁', w₂')` with
`w₁' + w₂' = w₁ + w₂`. -/
private theorem frank_augment_or_separator {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
    (hOpt₁ : M₁.IsCardWeightOpt w₁ k I) (hOpt₂ : M₂.IsCardWeightOpt w₂ k I) :
    (∃ V : Finset E, I.card = M₁.rk V + M₂.rk Vᶜ) ∨
      ∃ (I' : Finset E) (w₁' w₂' : E → ℤ),
        (∀ e : E, w₁' e + w₂' e = w₁ e + w₂ e) ∧
        M₁.IsCardWeightOpt w₁' (k + 1) I' ∧
        M₂.IsCardWeightOpt w₂' (k + 1) I' := by
  have hI₁ : M₁.Indep I := hOpt₁.left
  have hI₂ : M₂.Indep I := hOpt₂.left
  let X₁ : Finset E := (Finset.univ \ I).filter fun y => M₁.Indep (insert y I)
  let X₂ : Finset E := (Finset.univ \ I).filter fun y => M₂.Indep (insert y I)
  by_cases hX₁_ne : X₁.Nonempty
  · by_cases hX₂_ne : X₂.Nonempty
    · let m₁ : ℤ := X₁.sup' hX₁_ne w₁
      let m₂ : ℤ := X₂.sup' hX₂_ne w₂
      let walksTo (v : E) : Finset (WalkCode E) :=
        Finset.univ.filter fun p => isSimpleExchWalk M₁ M₂ I X₁ p ∧ walkEnd p = v
      let U : Finset E := Finset.univ.filter fun v => (walksTo v).Nonempty
      have hX₁_sub_U : X₁ ⊆ U := by
        intro y hy
        obtain ⟨p₀, hp₀, hp₀_end, _⟩ :=
          exists_zero_simpleExchWalk (M₁ := M₁) (M₂ := M₂) (I := I) (w₁ := w₁) (w₂ := w₂)
            (m₁ := m₁) hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀, hp₀_end⟩⟩⟩
      have hU_closed : ∀ {u v : E}, u ∈ U → exchArc M₁ M₂ I u v → v ∈ U := by
        intro u v hu harc
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).right
        rcases (Finset.mem_filter.mp hp).right with ⟨hp_val, rfl⟩
        obtain ⟨q, hq_val, hq_end, _⟩ := extend_simpleExchWalk (m₁ := m₁) hOpt₁ hOpt₂ hp_val harc
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_val, hq_end⟩⟩⟩
      by_cases hUX₂_ne : (U ∩ X₂).Nonempty
      · right
        let dU (v : E) (hv : v ∈ U) : ℤ :=
          (walksTo v).inf' (Finset.mem_filter.mp hv).right (exchWalkCost I w₁ w₂ m₁)
        let augWalks : Finset (WalkCode E) :=
          Finset.univ.filter fun p => isSimpleExchWalk M₁ M₂ I X₁ p ∧ walkEnd p ∈ X₂
        have hAug_ne : augWalks.Nonempty := by
          obtain ⟨y, hy⟩ := hUX₂_ne
          rw [Finset.mem_inter] at hy
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hy.left).right
          rcases (Finset.mem_filter.mp hp).right with ⟨hpv, rfl⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpv, hy.right⟩⟩
        let augCost (p : WalkCode E) : ℤ :=
          exchWalkCost I w₁ w₂ m₁ p + (m₂ - w₂ (walkEnd p))
        obtain ⟨pMin, hpMin_mem, hpMin_le⟩ := augWalks.exists_min_image augCost hAug_ne
        let D : ℤ := augCost pMin
        let minAugWalks := augWalks.filter fun p => augCost p = D
        obtain ⟨pStar, hpStar_mem, hpStar_len⟩ := minAugWalks.exists_min_image
          (fun p => p.fst.val) ⟨pMin, Finset.mem_filter.mpr ⟨hpMin_mem, rfl⟩⟩
        have hpStar_aug : pStar ∈ augWalks := (Finset.mem_filter.mp hpStar_mem).left
        have hpStar_D : augCost pStar = D := (Finset.mem_filter.mp hpStar_mem).right
        rcases (Finset.mem_filter.mp hpStar_aug).right with ⟨hpStar_val, hpStar_X₂⟩
        have hdU_tri : ∀ {u v : E} (hu : u ∈ U) (harc : exchArc M₁ M₂ I u v),
            dU v (hU_closed hu harc) ≤ dU u hu + exchArcCost I w₁ w₂ u v := by
          intro u v hu harc
          obtain ⟨p, hp_mem, hp_eq⟩ :=
            (walksTo u).exists_mem_eq_inf' (Finset.mem_filter.mp hu).right (exchWalkCost I w₁ w₂ m₁)
          rcases (Finset.mem_filter.mp hp_mem).right with ⟨hpv, hpend⟩
          obtain ⟨q, hqv, hqend, hqcost⟩ :=
            extend_simpleExchWalk hOpt₁ hOpt₂ hpv (hpend.symm ▸ harc)
          rw [hpend] at hqcost
          have hinf : dU v (hU_closed hu harc) ≤ exchWalkCost I w₁ w₂ m₁ q :=
            Finset.inf'_le (exchWalkCost I w₁ w₂ m₁)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqv, hqend⟩)
          change (walksTo u).inf' _ _ = _ at hp_eq
          linarith
        let delta (v : E) : ℤ := if hv : v ∈ U then min (dU v hv) D else D
        let w₁' (v : E) : ℤ := w₁ v + delta v
        let w₂' (v : E) : ℤ := w₂ v - delta v
        have hdelta_tri : ∀ {u v : E}, exchArc M₁ M₂ I u v →
            delta v ≤ delta u + exchArcCost I w₁ w₂ u v := by
          intro u v harc
          have hnn := exchArcCost_nonneg hOpt₁ hOpt₂ harc
          by_cases hu : u ∈ U
          · have hv : v ∈ U := hU_closed hu harc
            simp only [delta, hu, hv, ↓reduceDIte]
            have htri := hdU_tri hu harc
            exact min_le_iff.mpr (by
              rcases le_total (dU u hu) D with hle | hle
              · rw [min_eq_left hle]; exact Or.inl (by linarith)
              · rw [min_eq_right hle]; exact Or.inr (by linarith))
          · simp only [delta, hu, ↓reduceDIte]
            by_cases hv : v ∈ U
            · simp only [hv, ↓reduceDIte]
              exact (min_le_right _ _).trans (by linarith)
            · simp only [hv, ↓reduceDIte]
              linarith
        have hw₁'_swap : ∀ x ∈ I, ∀ y ∉ I, M₁.Indep (insert y (I.erase x)) → w₁' y ≤ w₁' x := by
          intro x hx y hy hind
          have htri := hdelta_tri (Or.inl ⟨hx, hy, hind⟩)
          simp only [exchArcCost, hx, ↓reduceIte] at htri
          dsimp only [w₁']; linarith
        have hw₂'_swap : ∀ x ∈ I, ∀ y ∉ I, M₂.Indep (insert y (I.erase x)) → w₂' y ≤ w₂' x := by
          intro x hx y hy hind
          have htri := hdelta_tri (Or.inr ⟨hy, hx, hind⟩)
          simp only [exchArcCost, hy, ↓reduceIte] at htri
          dsimp only [w₂']; linarith
        have hw₁'_X₁ : ∀ y ∉ I, M₁.Indep (insert y I) → w₁' y ≤ m₁ := by
          intro y hy hind
          have hyX₁ : y ∈ X₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, hind⟩
          have hyU : y ∈ U := hX₁_sub_U hyX₁
          obtain ⟨p₀, hp₀_val, hp₀_end, hp₀_cost⟩ :=
            exists_zero_simpleExchWalk (M₁ := M₁) (M₂ := M₂) (I := I) (w₁ := w₁) (w₂ := w₂)
              (m₁ := m₁) hyX₁
          have hd_le : dU y hyU ≤ m₁ - w₁ y := hp₀_cost ▸ Finset.inf'_le (exchWalkCost I w₁ w₂ m₁)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_val, hp₀_end⟩)
          have hdel : delta y ≤ dU y hyU := by simp only [delta, hyU, ↓reduceDIte, min_le_left]
          dsimp only [w₁']; linarith
        have hw₂'_X₂ : ∀ y ∉ I, M₂.Indep (insert y I) → w₂' y ≤ m₂ - D := by
          intro y hy hind
          have hyX₂ : y ∈ X₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, hind⟩
          have hm₂_le : w₂ y ≤ m₂ := Finset.le_sup' w₂ hyX₂
          by_cases hyU : y ∈ U
          · obtain ⟨p, hp_mem, hp_eq⟩ :=
              (walksTo y).exists_mem_eq_inf' (Finset.mem_filter.mp hyU).right
                (exchWalkCost I w₁ w₂ m₁)
            rcases (Finset.mem_filter.mp hp_mem).right with ⟨hpv, hpend⟩
            have hD_le : D ≤ dU y hyU + (m₂ - w₂ y) := by
              have h1 := hpMin_le p
                (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpv, hpend.symm ▸ hyX₂⟩)
              unfold augCost at h1
              rw [hpend] at h1
              change (walksTo y).inf' _ _ = _ at hp_eq
              linarith
            have hdel : D - (m₂ - w₂ y) ≤ delta y := by
              simp only [delta, hyU, ↓reduceDIte]
              exact le_min (by linarith) (by linarith)
            dsimp only [w₂']; linarith
          · simp only [w₂', delta, hyU, ↓reduceDIte]; linarith
        have hpref_delta : ∀ {j : ℕ} (hj : j ≤ pStar.fst.val),
            delta (wVert pStar j) = exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar j hj) := by
          intro j hj
          obtain ⟨hpj_val, hpj_end, hpj_split, _⟩ :=
            walkPrefix_valid_and_cost hOpt₁ hOpt₂ hpStar_val hj
          have hpj_mem : walkPrefix pStar j hj ∈ walksTo (wVert pStar j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj_val, hpj_end⟩
          have hjU : wVert pStar j ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨walkPrefix pStar j hj, hpj_mem⟩⟩
          have hd_upper : dU (wVert pStar j) hjU ≤
              exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar j hj) :=
            Finset.inf'_le _ hpj_mem
          obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ :=
            (walksTo (wVert pStar j)).exists_mem_eq_inf' (Finset.mem_filter.mp hjU).right
              (exchWalkCost I w₁ w₂ m₁)
          rcases (Finset.mem_filter.mp hq₀_mem).right with ⟨hq₀v, hq₀end⟩
          obtain ⟨q', hq'v, hq'end, hq'cost⟩ :=
            exchWalk_suffix_extend hOpt₁ hOpt₂ hpStar_val (pStar.fst.val - j) j
              (Nat.add_sub_of_le hj) q₀ hq₀v hq₀end
          have hD_le_q' : D ≤ augCost q' :=
            hpMin_le q' (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hq'v, hq'end.symm ▸ hpStar_X₂⟩)
          unfold augCost at hD_le_q'
          rw [hq'end] at hD_le_q'
          have hD' : exchWalkCost I w₁ w₂ m₁ pStar + (m₂ - w₂ (walkEnd pStar)) = D := hpStar_D
          have hd_eq : dU (wVert pStar j) hjU =
              exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar j hj) := by
            change (walksTo (wVert pStar j)).inf' _ _ = _ at hq₀_eq
            linarith
          have hle_D : exchWalkCost I w₁ w₂ m₁ (walkPrefix pStar j hj) ≤ D := by
            have h2 : w₂ (walkEnd pStar) ≤ m₂ := Finset.le_sup' w₂ hpStar_X₂
            have hnn : 0 ≤ ∑ s ∈ Finset.range (pStar.fst.val - j),
                exchArcCost I w₁ w₂ (wVert pStar (j + s)) (wVert pStar (j + s + 1)) :=
              Finset.sum_nonneg fun s hs => by
                have hlt : j + s < pStar.fst.val := by have := Finset.mem_range.mp hs; omega
                exact exchArcCost_nonneg hOpt₁ hOpt₂
                  (hpStar_val.right.right (j + s) (Finset.mem_range.mpr hlt))
            linarith
          simp only [delta, hjU, ↓reduceDIte, hd_eq, min_eq_left hle_D]
        obtain ⟨I', hOpt₁', hOpt₂'⟩ := frank_augment_along_minWalk M₁ M₂ hOpt₁ hOpt₂ hX₁_ne hX₂_ne
          hpStar_val hpStar_X₂
          (fun q hqv hqX₂ => by
            change augCost pStar ≤ augCost q
            rw [hpStar_D]
            exact hpMin_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqv, hqX₂⟩))
          (fun q hqv hqX₂ hqeq => hpStar_len q
            (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqv, hqX₂⟩, hqeq.trans hpStar_D⟩))
          hw₁'_swap hw₂'_swap hw₁'_X₁ (by simpa only [← hpStar_D] using hw₂'_X₂) hpref_delta
        exact ⟨I', w₁', w₂', fun e => by dsimp only [w₁', w₂']; ring, hOpt₁', hOpt₂'⟩
      · -- U ∩ X₂ = ∅: V := Uᶜ is an exact separator!
        exact Or.inl ⟨Uᶜ, frank_separator_of_closed_avoid_X₂ M₁ M₂ hI₁ hI₂ hX₁_sub_U hU_closed
          (Finset.not_nonempty_iff_eq_empty.mp hUX₂_ne)⟩
    · -- X₂ = ∅: V := ∅ (`Vᶜ = Finset.univ`) certifies I.card = M₁.rk ∅ + M₂.rk univ
      left
      refine ⟨∅, ?_⟩
      rw [Finset.compl_empty, M₁.rk_empty, zero_add, rk_univ_eq_card_of_no_ext M₂ hI₂ hX₂_ne]
  · -- X₁ = ∅: V := Finset.univ (`Vᶜ = ∅`) certifies I.card = M₁.rk univ + M₂.rk ∅
    left
    refine ⟨Finset.univ, ?_⟩
    rw [Finset.compl_univ, M₂.rk_empty, add_zero, rk_univ_eq_card_of_no_ext M₁ hI₁ hX₁_ne]

/-- **Frank's Fixed-Cardinality Pure-`ℤ` Weighted Matroid Intersection Theorem** ([Frank1981];
[Edmonds1970]; [Schrijver2003]): if `M₁` and `M₂` admit a common independent set of size `k`, then
for every integer weight function `w : E → ℤ` there exist a common `k`-element independent set `I`
and an exact integer weight splitting `w = w₁ + w₂` such that `I` simultaneously maximizes `w₁`
over `k`-independent sets of `M₁` and `w₂` over `k`-independent sets of `M₂`. -/
theorem frank_card_weighted_matroid_intersection {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) (w : E → ℤ) {k : ℕ}
    (hk : ∃ I₀ : Finset E, M₁.Indep I₀ ∧ M₂.Indep I₀ ∧ I₀.card = k) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      M₁.IsCardWeightOpt w₁ k I ∧
      M₂.IsCardWeightOpt w₂ k I := by
  induction k with
  | zero =>
    refine ⟨∅, w, fun _ => 0, fun e => add_zero (w e), ⟨M₁.rk_empty, rfl, ?_⟩,
      ⟨M₂.rk_empty, rfl, ?_⟩⟩
    · intro J _ hJ
      rw [Finset.card_eq_zero.mp hJ]
    · intro J _ hJ
      rw [Finset.card_eq_zero.mp hJ]
  | succ k ih =>
    obtain ⟨I₀, hI₀1, hI₀2, hI₀_card⟩ := hk
    have hI₀_ne : I₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀⟩ := hI₀_ne
    obtain ⟨I, w₁, w₂, hw_sum, hOpt₁, hOpt₂⟩ := ih
      ⟨I₀.erase e₀, indep_subset hI₀1 (Finset.erase_subset e₀ I₀),
        indep_subset hI₀2 (Finset.erase_subset e₀ I₀), by
          rw [Finset.card_erase_of_mem he₀]; omega⟩
    rcases frank_augment_or_separator M₁ M₂ hOpt₁ hOpt₂ with ⟨V, hsep⟩ |
        ⟨I', w₁', w₂', hw'_sum, hOpt₁', hOpt₂'⟩
    · exfalso
      have hr1 : (I₀ ∩ V).card ≤ M₁.rk V := by
        have hi : M₁.Indep (I₀ ∩ V) := indep_subset hI₀1 Finset.inter_subset_left
        exact hi ▸ M₁.rk_mono Finset.inter_subset_right
      have hr2 : (I₀ \ V).card ≤ M₂.rk Vᶜ := by
        rw [Finset.sdiff_eq_inter_compl]
        have hi : M₂.Indep (I₀ ∩ Vᶜ) := indep_subset hI₀2 Finset.inter_subset_left
        exact hi ▸ M₂.rk_mono Finset.inter_subset_right
      have hsp := Finset.card_sdiff_add_card_inter I₀ V
      have hIc := hOpt₁.right.left
      omega
    · exact ⟨I', w₁', w₂', fun e => (hw'_sum e).trans (hw_sum e), hOpt₁', hOpt₂'⟩

/-- Private unweighted Edmonds matroid intersection witness and separator stepping stone on
`FinRankMatroid` (unweighted intersection on Mathlib's `Matroid` lives in
`CslibFrontier/Algorithms/Lean/Matroid/Intersection.lean`). -/
private theorem exists_commonIndep_card_eq_rk_add_rk {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) :
    ∃ (I V : Finset E), M₁.Indep I ∧ M₂.Indep I ∧ I.card = M₁.rk V + M₂.rk Vᶜ := by
  let common := (Finset.univ : Finset (Finset E)).filter fun I => M₁.Indep I ∧ M₂.Indep I
  have hne : common.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, M₁.rk_empty, M₂.rk_empty⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := common.exists_max_image Finset.card hne
  rcases (Finset.mem_filter.mp hI_mem).right with ⟨hI₁, hI₂⟩
  have hOpt₁ : M₁.IsCardWeightOpt (fun _ => 0) I.card I :=
    ⟨hI₁, rfl, fun _ _ _ => by simp only [Finset.sum_const_zero, le_refl]⟩
  have hOpt₂ : M₂.IsCardWeightOpt (fun _ => 0) I.card I :=
    ⟨hI₂, rfl, fun _ _ _ => by simp only [Finset.sum_const_zero, le_refl]⟩
  rcases frank_augment_or_separator M₁ M₂ hOpt₁ hOpt₂ with ⟨V, hsep⟩ |
      ⟨I', _, _, _, hOpt₁', hOpt₂'⟩
  · exact ⟨I, V, hI₁, hI₂, hsep⟩
  · exfalso
    have hI'_mem : I' ∈ common :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ I', hOpt₁'.left, hOpt₂'.left⟩
    have hle := hI_max I' hI'_mem
    have hcard' := hOpt₁'.right.left
    omega

/-- Free extension of `M` by `m` coloop elements on `E ⊕ Fin m`. -/
private def addFreeMatroid {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (m : ℕ) : FinRankMatroid (E ⊕ Fin m) where
  rk S := M.rk S.toLeft + S.toRight.card
  rk_empty := by
    simp only [Finset.toLeft, Finset.toRight, Finset.filterMap_empty, M.rk_empty,
      Finset.card_empty, add_zero]
  rk_mono _ _ hAB :=
    Nat.add_le_add (M.rk_mono (Finset.toLeft_subset_toLeft hAB))
      (Finset.card_le_card (Finset.toRight_subset_toRight hAB))
  rk_insert_le x A := by
    cases x with
    | inl e =>
      rw [Finset.toLeft_insert_inl, Finset.toRight_insert_inl]
      have hins := M.rk_insert_le e A.toLeft
      omega
    | inr d =>
      rw [Finset.toLeft_insert_inr, Finset.toRight_insert_inr]
      have hc := Finset.card_insert_le d A.toRight
      omega
  rk_submod A B := by
    rw [Finset.toLeft_union, Finset.toLeft_inter, Finset.toRight_union, Finset.toRight_inter]
    have hs := M.rk_submod A.toLeft B.toLeft
    have hc := Finset.card_union_add_card_inter A.toRight B.toRight
    omega

private theorem addFreeMatroid_indep_iff {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (m : ℕ) (S : Finset (E ⊕ Fin m)) :
    (addFreeMatroid M m).Indep S ↔ M.Indep S.toLeft := by
  unfold FinRankMatroid.Indep addFreeMatroid
  dsimp only
  rw [← Finset.card_toLeft_add_card_toRight (u := S)]
  have hle := rk_le_card M S.toLeft
  omega

/-- **Frank's Unconstrained Pure-`ℤ` Weighted Two-Matroid Intersection Weight-Splitting Theorem**
([Frank1981]; [Edmonds1970]; [Schrijver2003]): for any two finite matroids `M₁, M₂` on `E` and any
signed integer weights `w : E → ℤ`, there exist `I : Finset E` and `w₁ w₂ : E → ℤ` with
`w = w₁ + w₂` such that `I` is simultaneously `w₁`-optimal in `M₁` and `w₂`-optimal in `M₂`. -/
theorem frank_weighted_matroid_intersection {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) (w : E → ℤ) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      M₁.IsWeightOpt w₁ I ∧
      M₂.IsWeightOpt w₂ I := by
  let n := Fintype.card E
  let M₁' := addFreeMatroid M₁ (n + 2)
  let M₂' := addFreeMatroid M₂ (n + 2)
  let wExt : E ⊕ Fin (n + 2) → ℤ := Sum.elim w (fun _ => 0)
  let I₀ : Finset (E ⊕ Fin (n + 2)) :=
    (∅ : Finset E).disjSum ((Finset.univ : Finset (Fin (n + 2))).erase (Fin.last (n + 1)))
  have hI₀_left : I₀.toLeft = ∅ := Finset.toLeft_disjSum
  have hI₀_card : I₀.card = n + 1 := by
    rw [Finset.card_disjSum, Finset.card_empty, zero_add,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, u₁, u₂, hu_sum, hOpt₁, hOpt₂⟩ :=
    frank_card_weighted_matroid_intersection M₁' M₂' wExt
      ⟨I₀, (addFreeMatroid_indep_iff M₁ (n + 2) I₀).mpr (hI₀_left.symm ▸ M₁.rk_empty),
        (addFreeMatroid_indep_iff M₂ (n + 2) I₀).mpr (hI₀_left.symm ▸ M₂.rk_empty), hI₀_card⟩
  let I : Finset E := S.toLeft
  let D : Finset (Fin (n + 2)) := S.toRight
  have hI₁ : M₁.Indep I := (addFreeMatroid_indep_iff M₁ (n + 2) S).mp hOpt₁.left
  have hI₂ : M₂.Indep I := (addFreeMatroid_indep_iff M₂ (n + 2) S).mp hOpt₂.left
  have hS_card : I.card + D.card = n + 1 :=
    Finset.card_toLeft_add_card_toRight.trans hOpt₁.right.left
  have hI_le : I.card ≤ n := Finset.card_le_univ I
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hDc_ne : Dᶜ.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨d₀, hd₀⟩ := hD_ne
  obtain ⟨d₁, hd₁⟩ := hDc_ne
  have hswap_eq : ∀ d ∈ D, ∀ d' ∈ Dᶜ, u₁ (.inr d) = u₁ (.inr d') := by
    intro d hd d' hd'
    rw [Finset.mem_compl] at hd'
    have hd_S : Sum.inr d ∈ S := Finset.mem_toRight.mp hd
    have hd'_S : Sum.inr d' ∉ S := fun h => hd' (Finset.mem_toRight.mpr h)
    let S' := insert (Sum.inr d') (S.erase (Sum.inr d))
    have hS'_left : S'.toLeft = I := by
      dsimp only [S', I]
      rw [Finset.toLeft_insert_inr]
      ext e
      simp only [Finset.mem_toLeft, Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and]
    have hS'_card : S'.card = n + 1 := by
      have hSc := hOpt₁.right.left
      dsimp only [S']
      finset_card [hd'_S, hd_S, hSc]
    have hle₁ := hOpt₁.right.right S'
      ((addFreeMatroid_indep_iff M₁ (n + 2) S').mpr (hS'_left.symm ▸ hI₁)) hS'_card
    have hle₂ := hOpt₂.right.right S'
      ((addFreeMatroid_indep_iff M₂ (n + 2) S').mpr (hS'_left.symm ▸ hI₂)) hS'_card
    have hs1_1 : ∑ x ∈ S', u₁ x = u₁ (.inr d') + ∑ x ∈ S.erase (Sum.inr d), u₁ x :=
      Finset.sum_insert fun h => hd'_S (Finset.mem_of_mem_erase h)
    have hs1_2 : ∑ x ∈ S, u₁ x = u₁ (.inr d) + ∑ x ∈ S.erase (Sum.inr d), u₁ x :=
      (Finset.add_sum_erase S u₁ hd_S).symm
    have hs2_1 : ∑ x ∈ S', u₂ x = u₂ (.inr d') + ∑ x ∈ S.erase (Sum.inr d), u₂ x :=
      Finset.sum_insert fun h => hd'_S (Finset.mem_of_mem_erase h)
    have hs2_2 : ∑ x ∈ S, u₂ x = u₂ (.inr d) + ∑ x ∈ S.erase (Sum.inr d), u₂ x :=
      (Finset.add_sum_erase S u₂ hd_S).symm
    have hz_d : u₁ (.inr d) + u₂ (.inr d) = 0 := hu_sum (.inr d)
    have hz_d' : u₁ (.inr d') + u₂ (.inr d') = 0 := hu_sum (.inr d')
    linarith
  let c : ℤ := u₁ (.inr d₀)
  have hu₁_inr : ∀ d : Fin (n + 2), u₁ (.inr d) = c := by
    intro d
    by_cases hd : d ∈ D
    · exact (hswap_eq d hd d₁ hd₁).trans (hswap_eq d₀ hd₀ d₁ hd₁).symm
    · exact (hswap_eq d₀ hd₀ d (Finset.mem_compl.mpr hd)).symm
  have hu₂_inr : ∀ d : Fin (n + 2), u₂ (.inr d) = -c := by
    intro d
    have hz := hu_sum (.inr d)
    have h1 := hu₁_inr d
    change u₁ (.inr d) + u₂ (.inr d) = 0 at hz
    linarith
  let w₁ (e : E) : ℤ := u₁ (.inl e) - c
  let w₂ (e : E) : ℤ := u₂ (.inl e) + c
  have hlift_opt : ∀ (M : FinRankMatroid E) (u : E ⊕ Fin (n + 2) → ℤ) (s : ℤ),
      (addFreeMatroid M (n + 2)).IsCardWeightOpt u (n + 1) S →
      (∀ d : Fin (n + 2), u (.inr d) = s) →
      M.IsWeightOpt (fun e => u (.inl e) - s) I := by
    intro M u s hOpt hu_const
    refine ⟨(addFreeMatroid_indep_iff M (n + 2) S).mp hOpt.left, ?_⟩
    intro J hJ
    have hJ_le : J.card ≤ n := Finset.card_le_univ J
    obtain ⟨DJ, _, hDJ_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (n + 2)))) (n := n + 1 - J.card)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    let SJ : Finset (E ⊕ Fin (n + 2)) := J.disjSum DJ
    have hSJ_left : SJ.toLeft = J := Finset.toLeft_disjSum
    have hSJ_card : SJ.card = n + 1 := by
      rw [Finset.card_disjSum, hDJ_card]
      omega
    have hSJ_le := hOpt.right.right SJ
      ((addFreeMatroid_indep_iff M (n + 2) SJ).mpr (hSJ_left.symm ▸ hJ)) hSJ_card
    have hsum_SJ : ∑ x ∈ SJ, u x = (∑ e ∈ J, u (.inl e)) + ((n + 1 - J.card : ℕ) : ℤ) * s := by
      rw [Finset.sum_disjSum, Finset.sum_congr rfl fun d _ => hu_const d, Finset.sum_const,
        hDJ_card, nsmul_eq_mul]
    have hsum_S : ∑ x ∈ S, u x = (∑ e ∈ I, u (.inl e)) + (D.card : ℤ) * s := by
      rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
        Finset.sum_congr rfl fun d _ => hu_const d, Finset.sum_const, nsmul_eq_mul]
    have hsh_J : (∑ e ∈ J, (u (.inl e) - s)) = (∑ e ∈ J, u (.inl e)) - (J.card : ℤ) * s := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsh_I : (∑ e ∈ I, (u (.inl e) - s)) = (∑ e ∈ I, u (.inl e)) - (I.card : ℤ) * s := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hDJ_int : ((n + 1 - J.card : ℕ) : ℤ) + (J.card : ℤ) = (n : ℤ) + 1 := by omega
    have hD_int : (D.card : ℤ) + (I.card : ℤ) = (n : ℤ) + 1 := by omega
    have hlin : ((n + 1 - J.card : ℕ) : ℤ) * s + (J.card : ℤ) * s =
        (D.card : ℤ) * s + (I.card : ℤ) * s := by
      calc ((n + 1 - J.card : ℕ) : ℤ) * s + (J.card : ℤ) * s
          = (((n + 1 - J.card : ℕ) : ℤ) + (J.card : ℤ)) * s := by ring
        _ = ((D.card : ℤ) + (I.card : ℤ)) * s := by rw [hDJ_int, hD_int]
        _ = (D.card : ℤ) * s + (I.card : ℤ) * s := by ring
    linarith
  have hOpt_w₁ : M₁.IsWeightOpt w₁ I := hlift_opt M₁ u₁ c hOpt₁ hu₁_inr
  have hOpt_w₂ : M₂.IsWeightOpt w₂ I := by
    have h := hlift_opt M₂ u₂ (-c) hOpt₂ hu₂_inr
    have hfn : (fun e : E => u₂ (.inl e) - -c) = w₂ := by
      funext e; dsimp only [w₂]; ring
    rwa [hfn] at h
  refine ⟨I, w₁, w₂, fun e => ?_, hOpt_w₁, hOpt_w₂⟩
  have he := hu_sum (.inl e)
  change u₁ (.inl e) + u₂ (.inl e) = w e at he
  dsimp only [w₁, w₂]
  linarith

private theorem maxIndepWeight_eq_of_isWeightOpt {E : Type u} [Fintype E] [DecidableEq E]
    {M : FinRankMatroid E} {w : E → ℤ} {I : Finset E} (hOpt : M.IsWeightOpt w I) :
    M.maxIndepWeight w = ∑ e ∈ I, w e := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun J hJ => hOpt.right J (Finset.mem_filter.mp hJ).right
  · exact Finset.le_sup' (fun J => ∑ e ∈ J, w e)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hOpt.left⟩)

private theorem sum_le_maxIndepWeight {E : Type u} [Fintype E] [DecidableEq E]
    {M : FinRankMatroid E} (w : E → ℤ) {J : Finset E} (hJ : M.Indep J) :
    ∑ e ∈ J, w e ≤ M.maxIndepWeight w :=
  Finset.le_sup' (fun K => ∑ e ∈ K, w e) (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)

/-- **Strong integer min–max duality for weighted two-matroid intersection** ([Frank1981];
[Edmonds1970]; [Schrijver2003]):
`max_{I ∈ ℐ₁ ∩ ℐ₂} w(I) = min_{w = w₁ + w₂} (M₁.maxIndepWeight w₁ + M₂.maxIndepWeight w₂)`, with
both primal maximum and integer dual minimum attained simultaneously. -/
theorem frank_maxWeight_eq_min_optSum {E : Type u} [Fintype E] [DecidableEq E]
    (M₁ M₂ : FinRankMatroid E) (w : E → ℤ) :
    (∀ (J : Finset E) (u₁ u₂ : E → ℤ),
      M₁.Indep J → M₂.Indep J → (∀ e : E, u₁ e + u₂ e = w e) →
      ∑ e ∈ J, w e ≤ M₁.maxIndepWeight u₁ + M₂.maxIndepWeight u₂) ∧
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      M₁.Indep I ∧ M₂.Indep I ∧ (∀ e : E, w₁ e + w₂ e = w e) ∧
      ∑ e ∈ I, w e = M₁.maxIndepWeight w₁ + M₂.maxIndepWeight w₂ := by
  refine ⟨?_, ?_⟩
  · intro J u₁ u₂ hJ₁ hJ₂ hsum
    have hsplit : ∑ e ∈ J, w e = (∑ e ∈ J, u₁ e) + ∑ e ∈ J, u₂ e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => (hsum e).symm
    have h1 := sum_le_maxIndepWeight u₁ hJ₁
    have h2 := sum_le_maxIndepWeight u₂ hJ₂
    linarith
  · obtain ⟨I, w₁, w₂, hsum, hOpt₁, hOpt₂⟩ := frank_weighted_matroid_intersection M₁ M₂ w
    refine ⟨I, w₁, w₂, hOpt₁.left, hOpt₂.left, hsum, ?_⟩
    rw [maxIndepWeight_eq_of_isWeightOpt hOpt₁, maxIndepWeight_eq_of_isWeightOpt hOpt₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => (hsum e).symm

/-! ### 2. Rado's (1942) matroid transversal `iff`, defect min–max, & weighted duality -/

/-- Incidence-fiber unit-capacity partition matroid on `ι × E` restricted to
`{(i, e) | e ∈ A i}`. -/
private def radoFiberMatroid {E : Type u} {ι : Type v} [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (A : ι → Finset E) : FinRankMatroid (ι × E) where
  rk S := ((S.filter fun p => p.snd ∈ A p.fst).image Prod.fst).card
  rk_empty := by simp only [Finset.filter_empty, Finset.image_empty, Finset.card_empty]
  rk_mono X Y hXY :=
    Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset_filter _ hXY))
  rk_insert_le p X := by
    have hsub : ((insert p X).filter fun q => q.snd ∈ A q.fst).image Prod.fst ⊆
        insert p.fst ((X.filter fun q => q.snd ∈ A q.fst).image Prod.fst) := by
      intro i hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hq).left with rfl | hqX
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨q, Finset.mem_filter.mpr ⟨hqX, (Finset.mem_filter.mp hq).right⟩, rfl⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rk_submod X Y := by
    let P (S : Finset (ι × E)) := (S.filter fun q => q.snd ∈ A q.fst).image Prod.fst
    have hu : P (X ∪ Y) = P X ∪ P Y := by
      simp only [P, Finset.filter_union, Finset.image_union]
    have hi : P (X ∩ Y) ⊆ P X ∩ P Y := by
      intro i hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
      rcases Finset.mem_inter.mp (Finset.mem_filter.mp hq).left with ⟨hqX, hqY⟩
      have hqA := (Finset.mem_filter.mp hq).right
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqX, hqA⟩, rfl⟩,
         Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqY, hqA⟩, rfl⟩⟩
    change (P (X ∪ Y)).card + (P (X ∩ Y)).card ≤ (P X).card + (P Y).card
    have hle := Finset.card_le_card hi
    have hcu := Finset.card_union_add_card_inter (P X) (P Y)
    rw [hu]
    omega

/-- Pullback of `M` along `Prod.snd : ι × E → E`. -/
private def radoPullbackMatroid {E : Type u} {ι : Type v} [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (M : FinRankMatroid E) : FinRankMatroid (ι × E) where
  rk S := M.rk (S.image Prod.snd)
  rk_empty := by simp only [Finset.image_empty, M.rk_empty]
  rk_mono X Y hXY := M.rk_mono (Finset.image_subset_image hXY)
  rk_insert_le p X := by
    rw [Finset.image_insert]
    exact M.rk_insert_le p.snd (X.image Prod.snd)
  rk_submod X Y := by
    rw [Finset.image_union]
    have hi : (X ∩ Y).image Prod.snd ⊆ X.image Prod.snd ∩ Y.image Prod.snd :=
      Finset.image_inter_subset Prod.snd X Y
    have hm := M.rk_mono hi
    have hs := M.rk_submod (X.image Prod.snd) (Y.image Prod.snd)
    omega

private theorem radoFiberMatroid_indep_iff {E : Type u} {ι : Type v} [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (A : ι → Finset E) (S : Finset (ι × E)) :
    (radoFiberMatroid A).Indep S ↔
      (∀ p ∈ S, p.snd ∈ A p.fst) ∧ Set.InjOn Prod.fst (S : Set (ι × E)) := by
  let F := S.filter fun p => p.snd ∈ A p.fst
  change (F.image Prod.fst).card = S.card ↔ _
  have hF_le : F.card ≤ S.card := Finset.card_filter_le _ _
  have himg_le : (F.image Prod.fst).card ≤ F.card := Finset.card_image_le
  constructor
  · intro heq
    have hFS_card : F.card = S.card := by omega
    have hFS : F = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by omega)
    have hall : ∀ p ∈ S, p.snd ∈ A p.fst := by
      intro p hp
      have hpF : p ∈ F := hFS.symm ▸ hp
      exact (Finset.mem_filter.mp hpF).right
    rw [hFS] at heq
    exact ⟨hall, Finset.injOn_of_card_image_eq heq⟩
  · rintro ⟨hall, hinj⟩
    have hFS : F = S := Finset.filter_eq_self.mpr hall
    rw [hFS]
    exact Finset.card_image_of_injOn hinj

private theorem radoPullbackMatroid_indep_iff {E : Type u} {ι : Type v} [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι] (M : FinRankMatroid E) (S : Finset (ι × E)) :
    (radoPullbackMatroid M).Indep S ↔
      Set.InjOn Prod.snd (S : Set (ι × E)) ∧ M.Indep (S.image Prod.snd) := by
  unfold FinRankMatroid.Indep radoPullbackMatroid
  dsimp only
  have hrk_le : M.rk (S.image Prod.snd) ≤ (S.image Prod.snd).card := rk_le_card M _
  have himg_le : (S.image Prod.snd).card ≤ S.card := Finset.card_image_le
  constructor
  · intro heq
    have hc : (S.image Prod.snd).card = S.card := by omega
    exact ⟨Finset.injOn_of_card_image_eq hc, by omega⟩
  · rintro ⟨hinj, hind⟩
    exact hind.trans (Finset.card_image_of_injOn hinj)

private theorem commonIndep_to_partialTransversal {E : Type u} {ι : Type v}
    [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (M : FinRankMatroid E) (A : ι → Finset E) {S : Finset (ι × E)}
    (h1 : (radoFiberMatroid A).Indep S) (h2 : (radoPullbackMatroid M).Indep S) :
    ∃ (J : Finset ι) (f : J → E),
      J.card = S.card ∧
      Function.Injective f ∧
      (∀ j : J, f j ∈ A j.val) ∧
      M.Indep (Finset.univ.image f) ∧
      ∀ w : ι → E → ℤ, (∑ j : J, w j.val (f j)) = ∑ p ∈ S, w p.fst p.snd := by
  rcases (radoFiberMatroid_indep_iff A S).mp h1 with ⟨hall, hinj₁⟩
  rcases (radoPullbackMatroid_indep_iff M S).mp h2 with ⟨hinj₂, hindM⟩
  let J : Finset ι := S.image Prod.fst
  have hJ_card : J.card = S.card := Finset.card_image_of_injOn hinj₁
  have hex_pair : ∀ j : J, ∃ p ∈ S, p.fst = j.val :=
    fun j => Finset.mem_image.mp j.property
  let pairOf (j : J) : ι × E := (hex_pair j).choose
  have hpair_mem : ∀ j : J, pairOf j ∈ S := fun j => (hex_pair j).choose_spec.left
  have hpair_fst : ∀ j : J, (pairOf j).fst = j.val := fun j => (hex_pair j).choose_spec.right
  let f (j : J) : E := (pairOf j).snd
  have hpair_eq : ∀ j : J, pairOf j = (j.val, f j) :=
    fun j => Prod.ext (hpair_fst j) rfl
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hp : pairOf a = pairOf b := hinj₂ (hpair_mem a) (hpair_mem b) hab
    exact Subtype.ext ((hpair_fst a).symm.trans (congrArg Prod.fst hp |>.trans (hpair_fst b)))
  have hf_memA : ∀ j : J, f j ∈ A j.val := by
    intro j
    have hm := hall (pairOf j) (hpair_mem j)
    rwa [hpair_fst j] at hm
  have himg_eq : Finset.univ.image f = S.image Prod.snd := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨pairOf j, hpair_mem j, rfl⟩
    · rintro ⟨p, hpS, rfl⟩
      let j : J := ⟨p.fst, Finset.mem_image_of_mem Prod.fst hpS⟩
      have hp_eq : pairOf j = p := hinj₁ (hpair_mem j) hpS (hpair_fst j)
      exact ⟨j, congrArg Prod.snd hp_eq⟩
  refine ⟨J, f, hJ_card, hf_inj, hf_memA, himg_eq ▸ hindM, ?_⟩
  intro w
  refine Finset.sum_bij (fun (j : J) _ => pairOf j)
    (fun j _ => hpair_mem j)
    (fun a _ b _ h => Subtype.ext
      ((hpair_fst a).symm.trans ((congrArg Prod.fst h).trans (hpair_fst b))))
    (fun p hpS => by
      let j : J := ⟨p.fst, Finset.mem_image_of_mem Prod.fst hpS⟩
      exact ⟨j, Finset.mem_univ j, hinj₁ (hpair_mem j) hpS (hpair_fst j)⟩)
    (fun j _ => by rw [hpair_fst j])

/-- **Rado–Ore Defect Matroid Transversal Min–Max Theorem** ([Rado1942]; [Ore1955];
[Schrijver2003]): for any finite matroid `M` on `E` and finite family `A : ι → Finset E`, the
maximum domain size `J₀.card` of an injective `M`-independent partial transversal `f : J₀ → E`
(`f j ∈ A j.val`) equals `min_{K ⊆ ι} (M.rk (⋃_{i ∈ K} A i) + |ι \ K|)`. -/
theorem rado_partial_transversal_minmax {E : Type u} {ι : Type v} [Fintype E] [DecidableEq E]
    [Fintype ι] (M : FinRankMatroid E) (A : ι → Finset E) :
    (∀ (J : Finset ι) (f : J → E) (K : Finset ι),
      Function.Injective f → (∀ j : J, f j ∈ A j.val) →
      M.Indep (Finset.univ.image f) →
      J.card ≤ M.rk (K.biUnion A) + (Fintype.card ι - K.card)) ∧
    ∃ (J₀ K : Finset ι) (f : J₀ → E),
      Function.Injective f ∧ (∀ j : J₀, f j ∈ A j.val) ∧
      M.Indep (Finset.univ.image f) ∧
      J₀.card = M.rk (K.biUnion A) + (Fintype.card ι - K.card) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  have hweak : ∀ (J : Finset ι) (f : J → E) (K : Finset ι),
      Function.Injective f → (∀ j : J, f j ∈ A j.val) →
      M.Indep (Finset.univ.image f) →
      J.card ≤ M.rk (K.biUnion A) + (Fintype.card ι - K.card) := by
    intro J f K hf_inj hfA hInd
    let J₁ : Finset J := Finset.univ.filter fun j : J => j.val ∈ K
    let J₂ : Finset J := Finset.univ.filter fun j : J => j.val ∉ K
    have hsplit : J₁.card + J₂.card = J.card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J))
        (fun j : J => j.val ∈ K)
      simpa only [Finset.card_univ, Fintype.card_coe] using h
    have hJ₁_le : J₁.card ≤ M.rk (K.biUnion A) := by
      have himg_sub1 : J₁.image f ⊆ Finset.univ.image f :=
        Finset.image_subset_image (Finset.subset_univ J₁)
      have himg_ind : M.Indep (J₁.image f) := indep_subset hInd himg_sub1
      have himg_card : (J₁.image f).card = J₁.card :=
        Finset.card_image_of_injective J₁ hf_inj
      have himg_sub2 : J₁.image f ⊆ K.biUnion A := by
        intro e he
        obtain ⟨j, hj₁, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_biUnion.mpr ⟨j.val, (Finset.mem_filter.mp hj₁).right, hfA j⟩
      calc J₁.card = (J₁.image f).card := himg_card.symm
        _ = M.rk (J₁.image f) := himg_ind.symm
        _ ≤ M.rk (K.biUnion A) := M.rk_mono himg_sub2
    have hJ₂_le : J₂.card ≤ Fintype.card ι - K.card := by
      have himg_sub : J₂.image Subtype.val ⊆ Kᶜ := by
        intro i hi
        obtain ⟨j, hj₂, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_compl.mpr (Finset.mem_filter.mp hj₂).right
      have hc : (J₂.image Subtype.val).card = J₂.card :=
        Finset.card_image_of_injective J₂ Subtype.val_injective
      have hle_compl : J₂.card ≤ Kᶜ.card := by finset_card [hc, himg_sub]
      rw [Finset.card_compl] at hle_compl
      exact hle_compl
    omega
  refine ⟨hweak, ?_⟩
  obtain ⟨S, U, hS₂, hS₁, hsep⟩ :=
    exists_commonIndep_card_eq_rk_add_rk (radoPullbackMatroid M) (radoFiberMatroid A)
  obtain ⟨J₀, f, hJ₀_card, hf_inj, hfA, hInd, _⟩ :=
    commonIndep_to_partialTransversal M A hS₁ hS₂
  let K : Finset ι := Finset.univ.filter fun i => ∀ e ∈ A i, (i, e) ∈ U
  have hrk₁ : M.rk (K.biUnion A) ≤ (radoPullbackMatroid M).rk U := by
    change M.rk (K.biUnion A) ≤ M.rk (U.image Prod.snd)
    refine M.rk_mono ?_
    intro e he
    obtain ⟨i, hiK, heA⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_image.mpr ⟨(i, e), (Finset.mem_filter.mp hiK).right e heA, rfl⟩
  have hrk₂ : Fintype.card ι - K.card ≤ (radoFiberMatroid A).rk Uᶜ := by
    change Fintype.card ι - K.card ≤ ((Uᶜ.filter fun p => p.snd ∈ A p.fst).image Prod.fst).card
    rw [← Finset.card_compl]
    refine Finset.card_le_card fun i hiKc => ?_
    rw [Finset.mem_compl, Finset.mem_filter] at hiKc
    have hnot : ¬ ∀ e ∈ A i, (i, e) ∈ U := fun h => hiKc ⟨Finset.mem_univ i, h⟩
    have hex : ∃ e ∈ A i, (i, e) ∉ U := Decidable.byContradiction fun hno =>
      hnot fun e he => Decidable.byContradiction fun hU => hno ⟨e, he, hU⟩
    obtain ⟨e, heA, heU⟩ := hex
    exact Finset.mem_image.mpr
      ⟨(i, e), Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr heU, heA⟩, rfl⟩
  have hw := hweak J₀ f K hf_inj hfA hInd
  have hhi : M.rk (K.biUnion A) + (Fintype.card ι - K.card) ≤ J₀.card := by
    calc M.rk (K.biUnion A) + (Fintype.card ι - K.card)
        ≤ (radoPullbackMatroid M).rk U + (radoFiberMatroid A).rk Uᶜ := Nat.add_le_add hrk₁ hrk₂
      _ = S.card := hsep.symm
      _ = J₀.card := hJ₀_card.symm
  exact ⟨J₀, K, f, hf_inj, hfA, hInd, le_antisymm hw hhi⟩

/-- **Rado's Matroid Transversal Theorem** ([Rado1942]): `A` admits an injective `M`-independent
transversal `f : ι → E` (`∀ i, f i ∈ A i`) if and only if `J.card ≤ M.rk (J.biUnion A)` for every
`J : Finset ι`. -/
theorem rado_transversal_iff {E : Type u} {ι : Type v} [Fintype E] [DecidableEq E]
    [Fintype ι] (M : FinRankMatroid E) (A : ι → Finset E) :
    (∃ f : ι → E, Function.Injective f ∧ (∀ i : ι, f i ∈ A i) ∧
        M.Indep (Finset.univ.image f)) ↔
      ∀ J : Finset ι, J.card ≤ M.rk (J.biUnion A) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  constructor
  · rintro ⟨f, hf_inj, hfA, hInd⟩ J
    have hsub1 : J.image f ⊆ Finset.univ.image f :=
      Finset.image_subset_image (Finset.subset_univ J)
    have hindJ : M.Indep (J.image f) := indep_subset hInd hsub1
    have hsub2 : J.image f ⊆ J.biUnion A := by
      intro e he
      obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨i, hiJ, hfA i⟩
    calc J.card = (J.image f).card := (Finset.card_image_of_injective J hf_inj).symm
      _ = M.rk (J.image f) := hindJ.symm
      _ ≤ M.rk (J.biUnion A) := M.rk_mono hsub2
  · intro hall
    obtain ⟨J₀, K, f, hf_inj, hfA, hInd, hJ₀_eq⟩ := (rado_partial_transversal_minmax M A).right
    have hK_le : K.card ≤ M.rk (K.biUnion A) := hall K
    have hK_univ : K.card ≤ Fintype.card ι := Finset.card_le_univ K
    have hJ₀_le : J₀.card ≤ Fintype.card ι := Finset.card_le_univ J₀
    have hJ₀_full : J₀.card = Fintype.card ι := by omega
    have hJ₀_univ : J₀ = Finset.univ := Finset.eq_univ_of_card J₀ hJ₀_full
    let g (i : ι) : E := f ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩
    have hg_inj : Function.Injective g := fun a b h =>
      congrArg Subtype.val (hf_inj h)
    have himg : Finset.univ.image g = Finset.univ.image f := by
      ext e
      simp only [g, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩, hi⟩,
        fun ⟨j, hj⟩ => ⟨j.val, hj⟩⟩
    exact ⟨g, hg_inj, fun i => hfA ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩, himg.symm ▸ hInd⟩

private theorem exists_mem_eq_posSup {α : Type*} (S : Finset α) (f : α → ℤ)
    (hpos : 0 < if h : S.Nonempty then max 0 (S.sup' h f) else 0) :
    ∃ a ∈ S, (if h : S.Nonempty then max 0 (S.sup' h f) else 0) = f a := by
  by_cases hne : S.Nonempty
  · simp only [hne, ↓reduceDIte] at hpos ⊢
    obtain ⟨a, haS, ha_eq⟩ := S.exists_mem_eq_sup' hne f
    have hgt : 0 < f a := by
      change S.sup' hne f = _ at ha_eq
      rcases max_choice 0 (S.sup' hne f) with hm | hm <;> linarith
    refine ⟨a, haS, ?_⟩
    rw [ha_eq, max_eq_right (le_of_lt hgt)]
  · simp only [hne, ↓reduceDIte, lt_irrefl] at hpos

/-- **Weighted Rado Transversal Pure-`ℤ` Potential Duality** ([Rado1942]; [Frank1981];
[Schrijver2003]): for arbitrary incidence weights `w : ι → E → ℤ`, weak and strong duality hold
between injective `M`-independent partial transversals and non-negative index potentials
`p : ι → ℤ` (`p ≥ 0`) paired with element potentials `u : E → ℤ` satisfying `w i e ≤ p i + u e`
for all `e ∈ A i`. -/
theorem rado_weighted_transversal_duality {E : Type u} {ι : Type v} [Fintype E] [DecidableEq E]
    [Fintype ι] (M : FinRankMatroid E) (A : ι → Finset E) (w : ι → E → ℤ) :
    (∀ (J' : Finset ι) (f' : J' → E) (p' : ι → ℤ) (u' : E → ℤ),
      Function.Injective f' → (∀ j : J', f' j ∈ A j.val) → M.Indep (Finset.univ.image f') →
      (∀ i : ι, 0 ≤ p' i) → (∀ i : ι, ∀ e ∈ A i, w i e ≤ p' i + u' e) →
      (∑ j : J', w j.val (f' j)) ≤ (∑ i : ι, p' i) + M.maxIndepWeight u') ∧
    ∃ (J : Finset ι) (f : J → E) (p : ι → ℤ) (u : E → ℤ),
      Function.Injective f ∧ (∀ j : J, f j ∈ A j.val) ∧ M.Indep (Finset.univ.image f) ∧
      (∀ i : ι, 0 ≤ p i) ∧ (∀ i : ι, ∀ e ∈ A i, w i e ≤ p i + u e) ∧
      (∑ j : J, w j.val (f j)) = (∑ i : ι, p i) + M.maxIndepWeight u := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  have hweak : ∀ (J' : Finset ι) (f' : J' → E) (p' : ι → ℤ) (u' : E → ℤ),
      Function.Injective f' → (∀ j : J', f' j ∈ A j.val) → M.Indep (Finset.univ.image f') →
      (∀ i : ι, 0 ≤ p' i) → (∀ i : ι, ∀ e ∈ A i, w i e ≤ p' i + u' e) →
      (∑ j : J', w j.val (f' j)) ≤ (∑ i : ι, p' i) + M.maxIndepWeight u' := by
    intro J' f' p' u' hf'_inj hf'A hInd' hp'_nn hcov
    have hstep : (∑ j : J', w j.val (f' j)) ≤
        (∑ j : J', p' j.val) + ∑ j : J', u' (f' j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hcov j.val (f' j) (hf'A j)
    have hp_le : (∑ j : J', p' j.val) ≤ ∑ i : ι, p' i := by
      have heq : (∑ j : J', p' j.val) = ∑ i ∈ J', p' i := by
        simpa only [Finset.univ_eq_attach] using J'.sum_attach p'
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg hp'_nn
    have hu_le : (∑ j : J', u' (f' j)) ≤ M.maxIndepWeight u' := by
      have himg : ∑ e ∈ Finset.univ.image f', u' e = ∑ j : J', u' (f' j) :=
        Finset.sum_image fun a _ b _ h => hf'_inj h
      rw [← himg]
      exact sum_le_maxIndepWeight u' hInd'
    linarith
  refine ⟨hweak, ?_⟩
  let wProd (q : ι × E) : ℤ := w q.fst q.snd
  obtain ⟨S, w₁, w₂, hS₁, hS₂, hw_split, hS_opt⟩ :=
    (frank_maxWeight_eq_min_optSum (radoFiberMatroid A) (radoPullbackMatroid M) wProd).right
  obtain ⟨J, f, _, hf_inj, hfA, hInd, hf_sum⟩ :=
    commonIndep_to_partialTransversal M A hS₁ hS₂
  let p (i : ι) : ℤ :=
    if h : (A i).Nonempty then max 0 ((A i).sup' h fun e => w₁ (i, e)) else 0
  let fib (e : E) : Finset ι := Finset.univ.filter fun i : ι => e ∈ A i
  let u (e : E) : ℤ :=
    if h : (fib e).Nonempty then max 0 ((fib e).sup' h fun i => w₂ (i, e)) else 0
  have hp_nn : ∀ i : ι, 0 ≤ p i := by
    intro i
    dsimp only [p]
    split_ifs <;> simp only [le_max_iff, le_refl, true_or]
  have hu_nn : ∀ e : E, 0 ≤ u e := by
    intro e
    dsimp only [u]
    split_ifs <;> simp only [le_max_iff, le_refl, true_or]
  have hcov : ∀ i : ι, ∀ e ∈ A i, w i e ≤ p i + u e := by
    intro i e heA
    have hAi_ne : (A i).Nonempty := ⟨e, heA⟩
    have hfib_ne : (fib e).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heA⟩⟩
    have h1 : w₁ (i, e) ≤ p i := by
      simp only [p, hAi_ne, ↓reduceDIte]
      exact (Finset.le_sup' (fun e' => w₁ (i, e')) heA).trans (le_max_right 0 _)
    have h2 : w₂ (i, e) ≤ u e := by
      simp only [u, hfib_ne, ↓reduceDIte]
      exact (Finset.le_sup' (fun i' => w₂ (i', e))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heA⟩)).trans (le_max_right 0 _)
    have hsp := hw_split (i, e)
    change w₁ (i, e) + w₂ (i, e) = w i e at hsp
    linarith
  -- Bound ∑ i, p i ≤ (radoFiberMatroid A).maxIndepWeight w₁
  have hp_sum_le : (∑ i : ι, p i) ≤ (radoFiberMatroid A).maxIndepWeight w₁ := by
    let posI : Finset ι := Finset.univ.filter fun i => 0 < p i
    have hex_e : ∀ i : posI, ∃ e ∈ A i.val, p i.val = w₁ (i.val, e) := fun i =>
      exists_mem_eq_posSup (A i.val) (fun e => w₁ (i.val, e))
        (Finset.mem_filter.mp i.property).right
    let pick₁ (i : posI) : ι × E := (i.val, (hex_e i).choose)
    let S₁ : Finset (ι × E) := Finset.univ.image pick₁
    have hS₁_ind : (radoFiberMatroid A).Indep S₁ := by
      refine (radoFiberMatroid_indep_iff A S₁).mpr ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact (hex_e i).choose_spec.left
      · intro q₁ hq₁ q₂ hq₂ hfst
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hq₂
        have hi : i₁ = i₂ := Subtype.ext hfst
        rw [hi]
    have hsum_S₁ : ∑ q ∈ S₁, w₁ q = ∑ i : ι, p i := by
      have hinj : Function.Injective pick₁ := fun a b h =>
        Subtype.ext (congrArg Prod.fst h)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have h1 : (∑ i : posI, w₁ (pick₁ i)) = ∑ i : posI, p i.val :=
        Finset.sum_congr rfl fun i _ => (hex_e i).choose_spec.right.symm
      have h2 : (∑ i : posI, p i.val) = ∑ i ∈ posI, p i := by
        simpa only [Finset.univ_eq_attach] using posI.sum_attach p
      have h3 : (∑ i ∈ posI, p i) = ∑ i : ι, p i := by
        refine Finset.sum_subset (Finset.subset_univ posI) fun i _ hi_not => ?_
        have hle : p i ≤ 0 := by
          simp only [posI, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
          exact hi_not
        exact le_antisymm hle (hp_nn i)
      rw [h1, h2, h3]
    rw [← hsum_S₁]
    exact sum_le_maxIndepWeight w₁ hS₁_ind
  -- Bound M.maxIndepWeight u ≤ (radoPullbackMatroid M).maxIndepWeight w₂
  have hu_opt_le : M.maxIndepWeight u ≤ (radoPullbackMatroid M).maxIndepWeight w₂ := by
    refine Finset.sup'_le _ _ fun K hK_mem => ?_
    have hK : M.Indep K := (Finset.mem_filter.mp hK_mem).right
    let Kpos : Finset E := K.filter fun e => 0 < u e
    have hKpos : M.Indep Kpos := indep_subset hK (Finset.filter_subset _ K)
    have hK_sum : ∑ e ∈ K, u e = ∑ e ∈ Kpos, u e := by
      refine (Finset.sum_subset (Finset.filter_subset _ K) fun e heK he_not => ?_).symm
      have hle : u e ≤ 0 := by
        change ¬ e ∈ Kpos at he_not
        simp only [Kpos, Finset.mem_filter, heK, true_and, not_lt] at he_not
        exact he_not
      exact le_antisymm hle (hu_nn e)
    have hex_i : ∀ e : Kpos, ∃ i : ι, e.val ∈ A i ∧ u e.val = w₂ (i, e.val) := fun e => by
      obtain ⟨i, hifib, hi_eq⟩ := exists_mem_eq_posSup (fib e.val) (fun i => w₂ (i, e.val))
        (Finset.mem_filter.mp e.property).right
      exact ⟨i, (Finset.mem_filter.mp hifib).right, hi_eq⟩
    let pick₂ (e : Kpos) : ι × E := ((hex_i e).choose, e.val)
    let S₂ : Finset (ι × E) := Finset.univ.image pick₂
    have hS₂_ind : (radoPullbackMatroid M).Indep S₂ := by
      refine (radoPullbackMatroid_indep_iff M S₂).mpr ⟨?_, ?_⟩
      · intro q₁ hq₁ q₂ hq₂ hsnd
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hq₂
        have he : e₁ = e₂ := Subtype.ext hsnd
        rw [he]
      · have himg : S₂.image Prod.snd = Kpos := by
          ext e
          simp only [S₂, pick₂, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨q, ⟨x, hxq⟩, hqe⟩
            rw [← hqe, ← hxq]
            exact x.property
          · intro heK
            exact ⟨((hex_i ⟨e, heK⟩).choose, e), ⟨⟨e, heK⟩, rfl⟩, rfl⟩
        exact himg.symm ▸ hKpos
    have hsum_S₂ : ∑ q ∈ S₂, w₂ q = ∑ e ∈ Kpos, u e := by
      have hinj : Function.Injective pick₂ := fun a b h =>
        Subtype.ext (congrArg Prod.snd h)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have h1 : (∑ e : Kpos, w₂ (pick₂ e)) = ∑ e : Kpos, u e.val :=
        Finset.sum_congr rfl fun e _ => (hex_i e).choose_spec.right.symm
      rw [h1]
      simpa only [Finset.univ_eq_attach] using Kpos.sum_attach u
    rw [hK_sum, ← hsum_S₂]
    exact sum_le_maxIndepWeight w₂ hS₂_ind
  have hw_le := hweak J f p u hf_inj hfA hInd hp_nn hcov
  have hprim : ∑ j : J, w j.val (f j) = ∑ q ∈ S, wProd q := hf_sum w
  refine ⟨J, f, p, u, hf_inj, hfA, hInd, hp_nn, hcov, ?_⟩
  linarith

/-! ### 3. Graphic matroid, Nash-Williams (1961) spanning-tree packing, & `2k`-edge-connectivity -/

/-- Direct sum of `k` copies of `M` on `Fin k × E` (private stepping stone for `k`-matroid
partition and base packing; general matroid union on Mathlib's `Matroid` lives in
`CslibFrontier/Algorithms/Lean/Matroid/Union.lean`). -/
private def sumCopiesMatroid {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (k : ℕ) : FinRankMatroid (Fin k × E) where
  rk S := ∑ i : Fin k, M.rk ((S.filter fun p => p.fst = i).image Prod.snd)
  rk_empty := by
    simp only [Finset.filter_empty, Finset.image_empty, M.rk_empty, Finset.sum_const_zero]
  rk_mono X Y hXY :=
    Finset.sum_le_sum fun i _ =>
      M.rk_mono (Finset.image_subset_image (Finset.filter_subset_filter _ hXY))
  rk_insert_le p X := by
    have hle : ∀ i : Fin k,
        M.rk (((insert p X).filter fun q => q.fst = i).image Prod.snd) ≤
        M.rk ((X.filter fun q => q.fst = i).image Prod.snd) + (if p.fst = i then 1 else 0) := by
      intro i
      by_cases hpi : p.fst = i
      · simp only [hpi, ↓reduceIte]
        have hf : ((insert p X).filter fun q => q.fst = i) =
            insert p (X.filter fun q => q.fst = i) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun r => Or.inl r) (fun hX => Or.inr ⟨hX, h2⟩),
            fun h => h.elim (fun r => ⟨Or.inl r, r ▸ hpi⟩) (fun ⟨hX, h2⟩ => ⟨Or.inr hX, h2⟩)⟩
        rw [hf, Finset.image_insert]
        exact M.rk_insert_le p.snd _
      · simp only [hpi, ↓reduceIte, add_zero]
        have hf : ((insert p X).filter fun q => q.fst = i) =
            X.filter fun q => q.fst = i := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun r => absurd (r ▸ h2) hpi) id, h2⟩,
            fun ⟨hX, h2⟩ => ⟨Or.inr hX, h2⟩⟩
        rw [hf]
    calc (∑ i : Fin k, M.rk (((insert p X).filter fun q => q.fst = i).image Prod.snd))
        ≤ ∑ i : Fin k,
            (M.rk ((X.filter fun q => q.fst = i).image Prod.snd) +
              if p.fst = i then 1 else 0) :=
          Finset.sum_le_sum fun i _ => hle i
      _ = (∑ i : Fin k, M.rk ((X.filter fun q => q.fst = i).image Prod.snd)) + 1 := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rk_submod X Y := by
    have hpt : ∀ i : Fin k,
        M.rk (((X ∪ Y).filter fun q => q.fst = i).image Prod.snd) +
          M.rk (((X ∩ Y).filter fun q => q.fst = i).image Prod.snd) ≤
        M.rk ((X.filter fun q => q.fst = i).image Prod.snd) +
          M.rk ((Y.filter fun q => q.fst = i).image Prod.snd) := by
      intro i
      rw [Finset.filter_union, Finset.image_union]
      have hi : ((X ∩ Y).filter fun q => q.fst = i).image Prod.snd ⊆
          ((X.filter fun q => q.fst = i).image Prod.snd) ∩
            ((Y.filter fun q => q.fst = i).image Prod.snd) := by
        intro e he
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_filter.mp hq with ⟨hqXY, hqi⟩
        rcases Finset.mem_inter.mp hqXY with ⟨hqX, hqY⟩
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqX, hqi⟩, rfl⟩,
           Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqY, hqi⟩, rfl⟩⟩
      have hm := M.rk_mono hi
      have hs := M.rk_submod ((X.filter fun q => q.fst = i).image Prod.snd)
        ((Y.filter fun q => q.fst = i).image Prod.snd)
      omega
    calc (∑ i : Fin k, M.rk (((X ∪ Y).filter fun q => q.fst = i).image Prod.snd)) +
          ∑ i : Fin k, M.rk (((X ∩ Y).filter fun q => q.fst = i).image Prod.snd)
        = ∑ i : Fin k,
            (M.rk (((X ∪ Y).filter fun q => q.fst = i).image Prod.snd) +
              M.rk (((X ∩ Y).filter fun q => q.fst = i).image Prod.snd)) :=
          Finset.sum_add_distrib.symm
      _ ≤ ∑ i : Fin k,
            (M.rk ((X.filter fun q => q.fst = i).image Prod.snd) +
              M.rk ((Y.filter fun q => q.fst = i).image Prod.snd)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i : Fin k, M.rk ((X.filter fun q => q.fst = i).image Prod.snd)) +
            ∑ i : Fin k, M.rk ((Y.filter fun q => q.fst = i).image Prod.snd) :=
          Finset.sum_add_distrib

/-- Unit-capacity partition matroid on `Prod.snd : Fin k × E → E`. -/
private def projSndPartitionMatroid (E : Type u) [Fintype E] [DecidableEq E] (k : ℕ) :
    FinRankMatroid (Fin k × E) where
  rk S := (S.image Prod.snd).card
  rk_empty := by simp only [Finset.image_empty, Finset.card_empty]
  rk_mono X Y hXY := Finset.card_le_card (Finset.image_subset_image hXY)
  rk_insert_le p X := by
    rw [Finset.image_insert]
    exact Finset.card_insert_le p.snd (X.image Prod.snd)
  rk_submod X Y := by
    rw [Finset.image_union]
    have hi := Finset.card_le_card (Finset.image_inter_subset Prod.snd X Y)
    have hcu := Finset.card_union_add_card_inter (X.image Prod.snd) (Y.image Prod.snd)
    omega

private theorem sumCopiesMatroid_indep_iff {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (k : ℕ) (S : Finset (Fin k × E)) :
    (sumCopiesMatroid M k).Indep S ↔
      ∀ i : Fin k, M.Indep ((S.filter fun p => p.fst = i).image Prod.snd) := by
  let fib (i : Fin k) := S.filter fun p => p.fst = i
  have hfib_inj : ∀ i : Fin k, Set.InjOn Prod.snd (fib i : Set (Fin k × E)) := by
    intro i p₁ hp₁ p₂ hp₂ hsnd
    have h1 := (Finset.mem_filter.mp hp₁).right
    have h2 := (Finset.mem_filter.mp hp₂).right
    exact Prod.ext (h1.trans h2.symm) hsnd
  have hfib_card : ∀ i : Fin k, ((fib i).image Prod.snd).card = (fib i).card :=
    fun i => Finset.card_image_of_injOn (hfib_inj i)
  have hS_card : ∑ i : Fin k, (fib i).card = S.card := by
    have hbi : Finset.univ.biUnion fib = S := by
      ext p
      simp only [fib, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨p.fst, hp, rfl⟩⟩
    rw [← hbi, Finset.card_biUnion]
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    exact hij ((Finset.mem_filter.mp hp₁).right.symm.trans (Finset.mem_filter.mp hp₂).right)
  have hterm_le : ∀ i : Fin k, M.rk ((fib i).image Prod.snd) ≤ (fib i).card :=
    fun i => (rk_le_card M _).trans (hfib_card i).le
  change (∑ i : Fin k, M.rk ((fib i).image Prod.snd)) = S.card ↔
    ∀ i : Fin k, M.rk ((fib i).image Prod.snd) = ((fib i).image Prod.snd).card
  rw [← hS_card]
  constructor
  · intro hsum i
    have heq := (Finset.sum_eq_sum_iff_of_le fun j _ => hterm_le j).mp hsum i (Finset.mem_univ i)
    exact heq.trans (hfib_card i).symm
  · intro hall
    exact Finset.sum_congr rfl fun i _ => (hall i).trans (hfib_card i)

private theorem exists_sumCopies_union_minmax {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (k : ℕ) :
    ∃ (I : Fin k → Finset E) (T : Finset E),
      (∀ i : Fin k, M.Indep (I i)) ∧
      Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      (Finset.univ.biUnion I).card = ∑ i : Fin k, (I i).card ∧
      (Finset.univ \ T).card + k * M.rk T ≤ ∑ i : Fin k, (I i).card := by
  obtain ⟨S, U, hS₁, hS₂, hsep⟩ :=
    exists_commonIndep_card_eq_rk_add_rk (sumCopiesMatroid M k) (projSndPartitionMatroid E k)
  let T : Finset E := Finset.univ.filter fun e => ∀ i : Fin k, (i, e) ∈ U
  have hrk₁ : k * M.rk T ≤ (sumCopiesMatroid M k).rk U := by
    change k * M.rk T ≤ ∑ i : Fin k, M.rk ((U.filter fun p => p.fst = i).image Prod.snd)
    have hle_i : ∀ i : Fin k, M.rk T ≤ M.rk ((U.filter fun p => p.fst = i).image Prod.snd) := by
      intro i
      refine M.rk_mono fun e heT => ?_
      exact Finset.mem_image.mpr
        ⟨(i, e), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heT).right i, rfl⟩, rfl⟩
    calc k * M.rk T = ∑ _ : Fin k, M.rk T := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin k, M.rk ((U.filter fun p => p.fst = i).image Prod.snd) :=
          Finset.sum_le_sum fun i _ => hle_i i
  have hrk₂ : (Finset.univ \ T).card ≤ (projSndPartitionMatroid E k).rk Uᶜ := by
    change (Finset.univ \ T).card ≤ (Uᶜ.image Prod.snd).card
    refine Finset.card_le_card fun e heTc => ?_
    have hnot : ¬ ∀ i : Fin k, (i, e) ∈ U :=
      fun h => (Finset.mem_sdiff.mp heTc).right (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
    have hex : ∃ i : Fin k, (i, e) ∉ U := Decidable.byContradiction fun hno =>
      hnot fun i => Decidable.byContradiction fun hi => hno ⟨i, hi⟩
    obtain ⟨i, hiU⟩ := hex
    exact Finset.mem_image.mpr ⟨(i, e), Finset.mem_compl.mpr hiU, rfl⟩
  let I (i : Fin k) : Finset E := (S.filter fun p => p.fst = i).image Prod.snd
  have hInd := (sumCopiesMatroid_indep_iff M k S).mp hS₁
  have hinj₂ : Set.InjOn Prod.snd (S : Set (Fin k × E)) :=
    Finset.injOn_of_card_image_eq hS₂
  have hDisj : Pairwise (fun i j => Disjoint (I i) (I j)) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨p₂, hp₂, hp_snd⟩ := Finset.mem_image.mp he₂
    have hp_eq : p₁ = p₂ := hinj₂ (Finset.mem_filter.mp hp₁).left
      (Finset.mem_filter.mp hp₂).left hp_snd.symm
    exact hij ((Finset.mem_filter.mp hp₁).right.symm.trans
      (hp_eq ▸ (Finset.mem_filter.mp hp₂).right))
  have hsum_I : ∑ i : Fin k, (I i).card = S.card := by
    have h1 : ∑ i : Fin k, M.rk (I i) = S.card := hS₁
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => (hInd i).symm
  have hbi_card : (Finset.univ.biUnion I).card = ∑ i : Fin k, (I i).card :=
    Finset.card_biUnion fun i _ j _ hij => hDisj hij
  refine ⟨I, T, hInd, hDisj, hbi_card, ?_⟩
  omega

private theorem exists_indep_partition_iff {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (k : ℕ) :
    (∃ I : Fin k → Finset E,
        (∀ i : Fin k, M.Indep (I i)) ∧
        Pairwise (fun i j => Disjoint (I i) (I j)) ∧
        Finset.univ.biUnion I = Finset.univ) ↔
      ∀ T : Finset E, T.card ≤ k * M.rk T := by
  constructor
  · rintro ⟨I, hInd, hDisj, hUnion⟩ T
    have hT_eq : Finset.univ.biUnion (fun i : Fin k => I i ∩ T) = T := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, heT⟩
        exact heT
      · intro heT
        have heU : e ∈ Finset.univ.biUnion I := hUnion.symm ▸ Finset.mem_univ e
        obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp heU
        exact ⟨i, hei, heT⟩
    have hcard_T : T.card = ∑ i : Fin k, (I i ∩ T).card := by
      conv_lhs => rw [← hT_eq]
      exact Finset.card_biUnion fun i _ j _ hij =>
        (hDisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
    have hle_i : ∀ i : Fin k, (I i ∩ T).card ≤ M.rk T := by
      intro i
      have hi : M.Indep (I i ∩ T) := indep_subset (hInd i) Finset.inter_subset_left
      exact hi ▸ M.rk_mono Finset.inter_subset_right
    calc T.card = ∑ i : Fin k, (I i ∩ T).card := hcard_T
      _ ≤ ∑ _ : Fin k, M.rk T := Finset.sum_le_sum fun i _ => hle_i i
      _ = k * M.rk T := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro hall
    obtain ⟨I, T, hInd, hDisj, hbi_card, hlow⟩ := exists_sumCopies_union_minmax M k
    have hT_le := hall T
    have hT_univ : T.card ≤ Fintype.card E := Finset.card_le_univ T
    have hsdiff_card : (Finset.univ \ T).card = Fintype.card E - T.card := by
      rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl]
    have hbi_le : (Finset.univ.biUnion I).card ≤ Fintype.card E := Finset.card_le_univ _
    have hbi_full : (Finset.univ.biUnion I).card = Fintype.card E := by omega
    exact ⟨I, hInd, hDisj, Finset.eq_univ_of_card _ hbi_full⟩

private theorem exists_disjoint_bases_iff {E : Type u} [Fintype E] [DecidableEq E]
    (M : FinRankMatroid E) (k : ℕ) :
    (∃ B : Fin k → Finset E,
        (∀ i : Fin k, M.IsBase (B i)) ∧
        Pairwise (fun i j => Disjoint (B i) (B j))) ↔
      ∀ T : Finset E, k * M.rk Finset.univ ≤ (Finset.univ \ T).card + k * M.rk T := by
  constructor
  · rintro ⟨B, hBase, hDisj⟩ T
    have hbi_sub : Finset.univ.biUnion (fun i : Fin k => B i \ T) ⊆ Finset.univ \ T := by
      intro e he
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, (Finset.mem_sdiff.mp hei).right⟩
    have hsum_sdiff : (∑ i : Fin k, (B i \ T).card) ≤ (Finset.univ \ T).card := by
      rw [← Finset.card_biUnion fun i _ j _ hij =>
        (hDisj hij).mono Finset.sdiff_subset Finset.sdiff_subset]
      exact Finset.card_le_card hbi_sub
    have hle_i : ∀ i : Fin k, M.rk Finset.univ ≤ (B i \ T).card + M.rk T := by
      intro i
      have hsp := Finset.card_sdiff_add_card_inter (B i) T
      have hi : M.Indep (B i ∩ T) := indep_subset (hBase i).left Finset.inter_subset_left
      have hr : (B i ∩ T).card ≤ M.rk T := hi ▸ M.rk_mono Finset.inter_subset_right
      have hbc := (hBase i).right
      omega
    calc k * M.rk Finset.univ = ∑ _ : Fin k, M.rk Finset.univ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin k, ((B i \ T).card + M.rk T) := Finset.sum_le_sum fun i _ => hle_i i
      _ = (∑ i : Fin k, (B i \ T).card) + k * M.rk T := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (Finset.univ \ T).card + k * M.rk T := Nat.add_le_add_right hsum_sdiff _
  · intro hall
    obtain ⟨B, T, hInd_B, hDisj_B, _, hlow_union⟩ := exists_sumCopies_union_minmax M k
    have hle_univ : ∀ i : Fin k, (B i).card ≤ M.rk Finset.univ := fun i =>
      (hInd_B i) ▸ M.rk_mono (Finset.subset_univ (B i))
    have hsum_le : ∑ i : Fin k, (B i).card ≤ k * M.rk Finset.univ := by
      calc ∑ i : Fin k, (B i).card ≤ ∑ _ : Fin k, M.rk Finset.univ :=
            Finset.sum_le_sum fun i _ => hle_univ i
        _ = k * M.rk Finset.univ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hlow := hall T
    have hsum_eq : ∑ i : Fin k, (B i).card = ∑ _ : Fin k, M.rk Finset.univ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hB_card : ∀ i : Fin k, (B i).card = M.rk Finset.univ := fun i =>
      (Finset.sum_eq_sum_iff_of_le fun j _ => hle_univ j).mp hsum_eq i (Finset.mem_univ i)
    exact ⟨B, fun i => ⟨hInd_B i, hB_card i⟩, hDisj_B⟩

/-- Spanning subgraph of `V` generated by a subset `F : Finset G.edgeFinset` of edges of `G`. -/
@[expose] def edgeSubsetGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((F.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))

/-- Computable decidable adjacency for `edgeSubsetGraph G F`. -/
instance instDecidableRelEdgeSubsetGraphAdj {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset) :
    DecidableRel (edgeSubsetGraph G F).Adj :=
  inferInstanceAs (DecidableRel
    (SimpleGraph.fromEdgeSet ((F.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))).Adj)

private instance instDecidableRelReachableSetoid {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : DecidableRel H.reachableSetoid.r :=
  inferInstanceAs (DecidableRel H.Reachable)

private instance instDecidableEqConnectedComponent {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : DecidableEq H.ConnectedComponent :=
  @Quotient.decidableEq V H.reachableSetoid (instDecidableRelReachableSetoid H)

private theorem card_connectedComponent_le_card {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fintype.card H.ConnectedComponent ≤ Fintype.card V :=
  Fintype.card_le_of_surjective H.connectedComponentMk Quot.exists_rep

private theorem card_parts_ofSetoid_reachable {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Finpartition.ofSetoid H.reachableSetoid).parts.card = Fintype.card H.ConnectedComponent := by
  let P := Finpartition.ofSetoid H.reachableSetoid
  have hpart_eq : ∀ u w : V, P.part u = P.part w ↔ H.Reachable u w := fun u w =>
    (P.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ w)).symm.trans
      ((Finpartition.mem_part_ofSetoid_iff_rel (s := H.reachableSetoid)).trans
        ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩)
  let toPart : H.ConnectedComponent → Finset V :=
    SimpleGraph.ConnectedComponent.lift P.part fun u w p _ => (hpart_eq u w).mpr ⟨p⟩
  refine (Finset.card_bij (fun (c : H.ConnectedComponent) _ => toPart c)
    (fun c _ => SimpleGraph.ConnectedComponent.ind
      (fun v => P.part_mem.mpr (Finset.mem_univ v)) c)
    (fun c₁ _ c₂ _ heq => by
      revert heq
      refine SimpleGraph.ConnectedComponent.ind₂ (fun u w heq => ?_) c₁ c₂
      exact SimpleGraph.ConnectedComponent.sound ((hpart_eq u w).mp heq))
    (fun C hC => by
      obtain ⟨v, hvC⟩ := P.nonempty_of_mem_parts hC
      exact ⟨H.connectedComponentMk v, Finset.mem_univ _, P.part_eq_of_mem hC hvC⟩)).symm

private theorem edgeSubsetGraph_adj_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset) (u w : V) :
    (edgeSubsetGraph G F).Adj u w ↔ s(u, w) ∈ F.image Subtype.val := by
  unfold edgeSubsetGraph
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  constructor
  · exact fun h => h.left
  · intro hm
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm
    have hadj : G.Adj u w := by
      rw [← SimpleGraph.mem_edgeSet, ← he]
      exact SimpleGraph.mem_edgeFinset.mp e.property
    exact ⟨hm, hadj.ne⟩

private theorem edgeSubsetGraph_insert_eq_sup {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset)
    (e : G.edgeFinset) {u w : V} (he : e.val = s(u, w)) :
    edgeSubsetGraph G (insert e F) = edgeSubsetGraph G F ⊔ SimpleGraph.edge u w := by
  have hadjG : G.Adj u w := by
    have hm := SimpleGraph.mem_edgeFinset.mp e.property
    rwa [he, SimpleGraph.mem_edgeSet] at hm
  have hne : u ≠ w := hadjG.ne
  ext x y
  rw [SimpleGraph.sup_adj, edgeSubsetGraph_adj_iff, edgeSubsetGraph_adj_iff,
    Finset.image_insert, Finset.mem_insert, he, SimpleGraph.edge_adj]
  constructor
  · rintro (h1 | h2)
    · exact Or.inr ⟨Sym2.eq_iff.mp h1, fun hxy => hne (by
        subst hxy
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)⟩
    · exact Or.inl h2
  · rintro (h2 | ⟨h1, _⟩)
    · exact Or.inr h2
    · exact Or.inl (Sym2.eq_iff.mpr h1)

/-- Exact component-count effect of inserting one edge `e = s(u, w)`: unchanged if
`H.Reachable u w`, and decreases by `1` otherwise. -/
private theorem card_connectedComponent_insert_edge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset)
    (e : G.edgeFinset) {u w : V} (he : e.val = s(u, w)) :
    if (edgeSubsetGraph G F).Reachable u w then
      Fintype.card (edgeSubsetGraph G (insert e F)).ConnectedComponent =
        Fintype.card (edgeSubsetGraph G F).ConnectedComponent
    else
      Fintype.card (edgeSubsetGraph G (insert e F)).ConnectedComponent + 1 =
        Fintype.card (edgeSubsetGraph G F).ConnectedComponent ∧
        2 ≤ Fintype.card (edgeSubsetGraph G F).ConnectedComponent := by
  let H := edgeSubsetGraph G F
  let H' := edgeSubsetGraph G (insert e F)
  have hsup : H' = H ⊔ SimpleGraph.edge u w := edgeSubsetGraph_insert_eq_sup G F e he
  have hle : H ≤ H' := hsup ▸ le_sup_left
  have hreach_iff : ∀ x y : V,
      H'.Reachable x y ↔
        H.Reachable x y ∨ (H.Reachable x u ∧ H.Reachable w y) ∨
          (H.Reachable x w ∧ H.Reachable u y) := by
    intro x y
    constructor
    · rintro ⟨p⟩
      have hwalk : ∀ {a b : V} (q : H'.Walk a b),
          H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable w b) ∨
            (H.Reachable a w ∧ H.Reachable u b) := by
        intro a b q
        induction q with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons a c b hadj _ ih =>
          have hadj' : H.Adj a c ∨ (SimpleGraph.edge u w).Adj a c := by
            have h := hadj; rw [hsup, SimpleGraph.sup_adj] at h; exact h
          rcases hadj' with hH | hedge
          · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (hH.reachable.trans h1)
            · exact Or.inr (Or.inl ⟨hH.reachable.trans h1, h2⟩)
            · exact Or.inr (Or.inr ⟨hH.reachable.trans h1, h2⟩)
          · rw [SimpleGraph.edge_adj] at hedge
            rcases hedge.left with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
              · exact Or.inl h2
            · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
              · exact Or.inl h2
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
      exact hwalk p
    · have hadj_uw : H'.Adj u w := by
        rw [hsup, SimpleGraph.sup_adj]
        have hadjG : G.Adj u w := by
          have hm := SimpleGraph.mem_edgeFinset.mp e.property
          rwa [he, SimpleGraph.mem_edgeSet] at hm
        exact Or.inr ((SimpleGraph.edge_adj u w u w).mpr ⟨Or.inl ⟨rfl, rfl⟩, hadjG.ne⟩)
      rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1.mono hle
      · exact (h1.mono hle).trans (hadj_uw.reachable.trans (h2.mono hle))
      · exact (h1.mono hle).trans (hadj_uw.symm.reachable.trans (h2.mono hle))
  let φ : H.ConnectedComponent → H'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  by_cases hruw : H.Reachable u w
  · simp only [H, hruw, ↓reduceIte]
    have hbij : Function.Bijective φ := by
      refine ⟨fun c₁ c₂ heq => ?_, SimpleGraph.ConnectedComponent.surjective_map_ofLE hle⟩
      revert heq
      refine SimpleGraph.ConnectedComponent.ind₂ (fun x y heq => ?_) c₁ c₂
      have hr' : H'.Reachable x y := SimpleGraph.ConnectedComponent.exact heq
      rw [hreach_iff] at hr'
      exact SimpleGraph.ConnectedComponent.sound
        (hr'.elim id fun h' => h'.elim
          (fun ⟨h1, h2⟩ => h1.trans (hruw.trans h2))
          (fun ⟨h1, h2⟩ => h1.trans (hruw.symm.trans h2)))
    exact (Fintype.card_of_bijective hbij).symm
  · simp only [H, hruw, ↓reduceIte]
    let cu : H.ConnectedComponent := H.connectedComponentMk u
    let cw : H.ConnectedComponent := H.connectedComponentMk w
    have hcu_ne_cw : cu ≠ cw := fun h => hruw (SimpleGraph.ConnectedComponent.exact h)
    let S : Finset H.ConnectedComponent := Finset.univ.erase cw
    have hbij_card : S.card = Fintype.card H'.ConnectedComponent := by
      refine Finset.card_bij (fun c _ => φ c) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro c₁ hc₁ c₂ hc₂ heq
        have hne₁ : c₁ ≠ cw := (Finset.mem_erase.mp hc₁).left
        have hne₂ : c₂ ≠ cw := (Finset.mem_erase.mp hc₂).left
        refine SimpleGraph.ConnectedComponent.ind₂
          (β := fun a b => φ a = φ b → a ≠ cw → b ≠ cw → a = b)
          (fun x y hxy hnx hny => ?_) c₁ c₂ heq hne₁ hne₂
        have hr' : H'.Reachable x y := SimpleGraph.ConnectedComponent.exact hxy
        rw [hreach_iff] at hr'
        rcases hr' with hxy' | ⟨_, hwy⟩ | ⟨hxw, _⟩
        · exact SimpleGraph.ConnectedComponent.sound hxy'
        · exact absurd (SimpleGraph.ConnectedComponent.sound hwy.symm) hny
        · exact absurd (SimpleGraph.ConnectedComponent.sound hxw) hnx
      · intro c' _
        refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c'
        by_cases hxw : H.Reachable x w
        · refine ⟨cu, Finset.mem_erase.mpr ⟨hcu_ne_cw, Finset.mem_univ _⟩, ?_⟩
          exact SimpleGraph.ConnectedComponent.sound
            ((hreach_iff u x).mpr (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl u, hxw.symm⟩)))
        · refine ⟨H.connectedComponentMk x,
            Finset.mem_erase.mpr ⟨fun h => hxw (SimpleGraph.ConnectedComponent.exact h),
              Finset.mem_univ _⟩, rfl⟩
    have hS_card : S.card = Fintype.card H.ConnectedComponent - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ cw), Finset.card_univ]
    have hge2 : 2 ≤ Fintype.card H.ConnectedComponent :=
      Finset.one_lt_card.mpr ⟨cu, Finset.mem_univ _, cw, Finset.mem_univ _, hcu_ne_cw⟩
    change Fintype.card H'.ConnectedComponent + 1 = Fintype.card H.ConnectedComponent ∧
      2 ≤ Fintype.card H.ConnectedComponent
    omega

private theorem graphicRk_insert {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset)
    (e : G.edgeFinset) {u w : V} (he : e.val = s(u, w)) :
    Fintype.card V - Fintype.card (edgeSubsetGraph G (insert e F)).ConnectedComponent =
      if (edgeSubsetGraph G F).Reachable u w then
        Fintype.card V - Fintype.card (edgeSubsetGraph G F).ConnectedComponent
      else
        Fintype.card V - Fintype.card (edgeSubsetGraph G F).ConnectedComponent + 1 := by
  have hc_le := card_connectedComponent_le_card (edgeSubsetGraph G F)
  have hins := card_connectedComponent_insert_edge G F e he
  by_cases hr : (edgeSubsetGraph G F).Reachable u w
  · simp only [hr, ↓reduceIte] at hins ⊢
    rw [hins]
  · simp only [hr, ↓reduceIte] at hins ⊢
    omega

private theorem graphicRk_empty {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V - Fintype.card (edgeSubsetGraph G ∅).ConnectedComponent = 0 := by
  have hbij : Function.Bijective (edgeSubsetGraph G ∅).connectedComponentMk := by
    refine ⟨fun u w h => ?_, Quot.exists_rep⟩
    rcases SimpleGraph.ConnectedComponent.exact h with ⟨p⟩
    cases p with
    | nil => rfl
    | cons hadj _ =>
      rw [edgeSubsetGraph_adj_iff, Finset.image_empty] at hadj
      exact absurd hadj (Finset.notMem_empty _)
  rw [← Fintype.card_of_bijective hbij, Nat.sub_self]

private theorem graphicRk_mono {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset G.edgeFinset} (hAB : A ⊆ B) :
    Fintype.card V - Fintype.card (edgeSubsetGraph G A).ConnectedComponent ≤
      Fintype.card V - Fintype.card (edgeSubsetGraph G B).ConnectedComponent := by
  have hstep : ∀ D : Finset G.edgeFinset,
      Fintype.card V - Fintype.card (edgeSubsetGraph G A).ConnectedComponent ≤
      Fintype.card V - Fintype.card (edgeSubsetGraph G (A ∪ D)).ConnectedComponent := by
    intro D
    induction D using Finset.induction with
    | empty => simp only [Finset.union_empty, le_refl]
    | insert e S _ ih =>
      rw [Finset.union_insert]
      rcases e with ⟨eVal, heProp⟩
      induction eVal using Sym2.ind with
      | _ u w =>
        rw [graphicRk_insert G (A ∪ S) ⟨s(u, w), heProp⟩ rfl]
        split_ifs <;> omega
  have hu : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  exact hu ▸ hstep (B \ A)

private theorem graphicRk_insert_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeFinset) (A : Finset G.edgeFinset) :
    Fintype.card V - Fintype.card (edgeSubsetGraph G (insert e A)).ConnectedComponent ≤
      Fintype.card V - Fintype.card (edgeSubsetGraph G A).ConnectedComponent + 1 := by
  rcases e with ⟨eVal, heProp⟩
  induction eVal using Sym2.ind with
  | _ u w =>
    rw [graphicRk_insert G A ⟨s(u, w), heProp⟩ rfl]
    split_ifs <;> omega

private theorem graphicRk_submod {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset G.edgeFinset) :
    Fintype.card V - Fintype.card (edgeSubsetGraph G (A ∪ B)).ConnectedComponent +
      (Fintype.card V - Fintype.card (edgeSubsetGraph G (A ∩ B)).ConnectedComponent) ≤
    (Fintype.card V - Fintype.card (edgeSubsetGraph G A).ConnectedComponent) +
      (Fintype.card V - Fintype.card (edgeSubsetGraph G B).ConnectedComponent) := by
  suffices ∀ (A₀ C D : Finset G.edgeFinset),
      Fintype.card V - Fintype.card (edgeSubsetGraph G (A₀ ∪ (C ∪ D))).ConnectedComponent +
        (Fintype.card V - Fintype.card (edgeSubsetGraph G A₀).ConnectedComponent) ≤
      (Fintype.card V - Fintype.card (edgeSubsetGraph G (A₀ ∪ C)).ConnectedComponent) +
        (Fintype.card V - Fintype.card (edgeSubsetGraph G (A₀ ∪ D)).ConnectedComponent) by
    have hA : (A ∩ B) ∪ (A \ B) = A := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hB : (A ∩ B) ∪ (B \ A) = B := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hAB : (A ∩ B) ∪ ((A \ B) ∪ (B \ A)) = A ∪ B := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h := this (A ∩ B) (A \ B) (B \ A)
    rwa [hA, hB, hAB] at h
  intro A₀ C D
  induction D using Finset.induction with
  | empty =>
    simp only [Finset.union_empty]
    omega
  | insert e S _ ih =>
    have hu1 : A₀ ∪ (C ∪ insert e S) = insert e (A₀ ∪ (C ∪ S)) := by
      rw [Finset.union_insert, Finset.union_insert]
    have hu2 : A₀ ∪ insert e S = insert e (A₀ ∪ S) := Finset.union_insert e A₀ S
    rw [hu1, hu2]
    rcases e with ⟨eVal, heProp⟩
    induction eVal using Sym2.ind with
    | _ u w =>
      rw [graphicRk_insert G (A₀ ∪ (C ∪ S)) ⟨s(u, w), heProp⟩ rfl,
        graphicRk_insert G (A₀ ∪ S) ⟨s(u, w), heProp⟩ rfl]
      have hle_sub : edgeSubsetGraph G (A₀ ∪ S) ≤ edgeSubsetGraph G (A₀ ∪ (C ∪ S)) := by
        intro x y hxy
        rw [edgeSubsetGraph_adj_iff] at hxy ⊢
        refine Finset.image_subset_image ?_ hxy
        intro f hf
        rcases Finset.mem_union.mp hf with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      by_cases hrS : (edgeSubsetGraph G (A₀ ∪ S)).Reachable u w
      · have hrCS : (edgeSubsetGraph G (A₀ ∪ (C ∪ S))).Reachable u w := hrS.mono hle_sub
        simp only [hrS, hrCS, ↓reduceIte]
        exact ih
      · simp only [hrS, ↓reduceIte]
        split_ifs <;> omega

/-- The computable **graphic (cycle) matroid** on `G.edgeFinset`, with rank
`rk F = Fintype.card V - Fintype.card (edgeSubsetGraph G F).ConnectedComponent`. -/
def graphicRankMatroid {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : FinRankMatroid G.edgeFinset where
  rk F := Fintype.card V - Fintype.card (edgeSubsetGraph G F).ConnectedComponent
  rk_empty := graphicRk_empty G
  rk_mono _ _ hAB := graphicRk_mono G hAB
  rk_insert_le e A := graphicRk_insert_le G e A
  rk_submod A B := graphicRk_submod G A B

private theorem edgeSubsetGraph_le_and_edgeSet {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset) :
    edgeSubsetGraph G F ≤ G ∧
      (edgeSubsetGraph G F).edgeSet =
        ((F.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V)) := by
  refine ⟨?_, ?_⟩
  · intro u w hadj
    rw [edgeSubsetGraph_adj_iff] at hadj
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hadj
    have hm := SimpleGraph.mem_edgeFinset.mp e.property
    rwa [he, SimpleGraph.mem_edgeSet] at hm
  · unfold edgeSubsetGraph
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext z
    simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
    intro hz
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp e.property)

private theorem disjoint_edgeSubsetGraph_of_disjoint {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset G.edgeFinset}
    (hDisj : Disjoint A B) :
    Disjoint (edgeSubsetGraph G A).edgeSet (edgeSubsetGraph G B).edgeSet := by
  rw [(edgeSubsetGraph_le_and_edgeSet G A).right, (edgeSubsetGraph_le_and_edgeSet G B).right,
    Finset.disjoint_coe]
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨e₂, he₂, hval⟩ := Finset.mem_image.mp hz₂
  exact Finset.disjoint_left.mp hDisj he₁ (Subtype.ext hval.symm ▸ he₂)

/-- Explicit rank law, acyclicity characterization of independence, and spanning-tree
characterization of bases for `graphicRankMatroid G`. -/
theorem graphicRankMatroid_indep_and_isBase_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset G.edgeFinset) :
    (graphicRankMatroid G).rk F =
        Fintype.card V - Fintype.card (edgeSubsetGraph G F).ConnectedComponent ∧
      ((graphicRankMatroid G).Indep F ↔ (edgeSubsetGraph G F).IsAcyclic) ∧
      (G.Connected → ((graphicRankMatroid G).IsBase F ↔ (edgeSubsetGraph G F).IsTree)) := by
  have hrk_def : ∀ S : Finset G.edgeFinset,
      (graphicRankMatroid G).rk S =
        Fintype.card V - Fintype.card (edgeSubsetGraph G S).ConnectedComponent :=
    fun _ => rfl
  have hind_iff : ∀ S : Finset G.edgeFinset,
      (graphicRankMatroid G).Indep S ↔ (edgeSubsetGraph G S).IsAcyclic := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have hbot : edgeSubsetGraph G ∅ = ⊥ := by
        ext u w
        simp only [edgeSubsetGraph_adj_iff, Finset.image_empty, Finset.notMem_empty,
          SimpleGraph.bot_adj]
      rw [hbot]
      exact ⟨fun _ => SimpleGraph.isAcyclic_bot, fun _ => (graphicRankMatroid G).rk_empty⟩
    | insert e A heA ih =>
      rcases e with ⟨eVal, heProp⟩
      induction eVal using Sym2.ind with
      | _ u w =>
        have hadjG : G.Adj u w := SimpleGraph.mem_edgeFinset.mp heProp
        have hnot_adjA : ¬ (edgeSubsetGraph G A).Adj u w := by
          rw [edgeSubsetGraph_adj_iff]
          intro hm
          obtain ⟨e', he'A, he'_eq⟩ := Finset.mem_image.mp hm
          have hee' : e' = ⟨s(u, w), heProp⟩ := Subtype.ext he'_eq
          exact heA (hee' ▸ he'A)
        have hacyc_ins : (edgeSubsetGraph G (insert ⟨s(u, w), heProp⟩ A)).IsAcyclic ↔
            (edgeSubsetGraph G A).IsAcyclic ∧ ¬ (edgeSubsetGraph G A).Reachable u w := by
          rw [edgeSubsetGraph_insert_eq_sup G A ⟨s(u, w), heProp⟩ rfl,
            SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
          exact and_congr_right fun _ =>
            ⟨fun h hr => (h hr).elim hadjG.ne hnot_adjA, fun hnr hr => absurd hr hnr⟩
        have hind_ins : (graphicRankMatroid G).Indep (insert ⟨s(u, w), heProp⟩ A) ↔
            (graphicRankMatroid G).Indep A ∧ ¬ (edgeSubsetGraph G A).Reachable u w := by
          unfold FinRankMatroid.Indep
          rw [hrk_def (insert ⟨s(u, w), heProp⟩ A), graphicRk_insert G A ⟨s(u, w), heProp⟩ rfl,
            Finset.card_insert_of_notMem heA, ← hrk_def A]
          have hle := rk_le_card (graphicRankMatroid G) A
          by_cases hr : (edgeSubsetGraph G A).Reachable u w
          · simp only [hr, ↓reduceIte, not_true_eq_false, and_false, iff_false]
            omega
          · simp only [hr, ↓reduceIte, not_false_eq_true, and_true]
            omega
        rw [hind_ins, hacyc_ins, ih]
  refine ⟨rfl, hind_iff F, ?_⟩
  intro hGconn
  have hV_ne : Nonempty V := hGconn.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have huniv_eq : edgeSubsetGraph G Finset.univ = G := by
    ext x y
    rw [edgeSubsetGraph_adj_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he⟩
      have hm := SimpleGraph.mem_edgeFinset.mp e.property
      rwa [he, SimpleGraph.mem_edgeSet] at hm
    · intro hxy
      exact ⟨⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy⟩, rfl⟩
  have hc_univ : Fintype.card (edgeSubsetGraph G Finset.univ).ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card, huniv_eq]
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr hGconn
  have hrk_univ : (graphicRankMatroid G).rk Finset.univ = Fintype.card V - 1 := by
    rw [hrk_def Finset.univ, hc_univ]
  have hedge_ncard : (edgeSubsetGraph G F).edgeSet.ncard = F.card := by
    rw [(edgeSubsetGraph_le_and_edgeSet G F).right, Set.ncard_coe_finset,
      Finset.card_image_of_injective F Subtype.val_injective]
  unfold FinRankMatroid.IsBase
  rw [hind_iff F, hrk_univ, SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
    hedge_ncard, Nat.card_eq_fintype_card]
  exact and_congr_right fun _ => by omega

/-- Edges of `G.edgeFinset` crossing between distinct blocks of a vertex partition
`P : Finpartition (Finset.univ : Finset V)` (not contained in any single block `C ∈ P.parts`). -/
@[expose] def partitionCrossEdges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ¬ ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C

private theorem exists_edgeSubsetGraph_eq_of_le {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph V} (hHG : H ≤ G) :
    ∃ F : Finset G.edgeFinset, edgeSubsetGraph G F = H ∧
      ∀ e : G.edgeFinset, e ∈ F ↔ e.val ∈ H.edgeSet := by
  let _ : DecidablePred (· ∈ H.edgeSet) := Classical.decPred _
  let F : Finset G.edgeFinset := Finset.univ.filter fun e => e.val ∈ H.edgeSet
  refine ⟨F, ?_, fun e => by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]⟩
  ext u w
  rw [edgeSubsetGraph_adj_iff]
  simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, heH, he⟩
    rwa [he, SimpleGraph.mem_edgeSet] at heH
  · intro huw
    exact ⟨⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr (hHG huw)⟩, huw, rfl⟩

/-- **Nash-Williams–Tutte Edge-Disjoint Spanning-Tree Packing Theorem** ([NashWilliams1961];
[Tutte1961]; [Edmonds1965Lehman]): a finite nonempty simple graph `G` contains `k` pairwise
edge-disjoint spanning trees if and only if every vertex partition
`P : Finpartition (Finset.univ : Finset V)` has at least `k * (P.parts.card - 1)` crossing edges
in `G`. -/
theorem nash_williams_spanning_tree_packing_iff {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ T : Fin k → SimpleGraph V,
        (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      ∀ P : Finpartition (Finset.univ : Finset V),
        k * (P.parts.card - 1) ≤ (partitionCrossEdges G P).card := by
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_le, implies_true, iff_true]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k' =>
    by_cases hGconn : G.Connected
    · have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
      have hrk_univ : (graphicRankMatroid G).rk Finset.univ = Fintype.card V - 1 := by
        obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hGconn.exists_isTree_le
        obtain ⟨F₀, hF₀_eq, _⟩ := exists_edgeSubsetGraph_eq_of_le hT₀_le
        have hF₀_base : (graphicRankMatroid G).IsBase F₀ :=
          ((graphicRankMatroid_indep_and_isBase_iff G F₀).right.right hGconn).mpr
            (hF₀_eq.symm ▸ hT₀_tree)
        have hncard := hT₀_tree.ncard_edgeSet_add_one
        rw [← hF₀_eq, (edgeSubsetGraph_le_and_edgeSet G F₀).right, Set.ncard_coe_finset,
          Finset.card_image_of_injective F₀ Subtype.val_injective,
          Nat.card_eq_fintype_card] at hncard
        have hbc := hF₀_base.right
        omega
      -- Translate tree packing ↔ (k' + 1) disjoint bases of graphicRankMatroid G
      have htree_iff_bases :
          (∃ T : Fin (k' + 1) → SimpleGraph V,
              (∀ i : Fin (k' + 1), T i ≤ G ∧ (T i).IsTree) ∧
              Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
            ∃ B : Fin (k' + 1) → Finset G.edgeFinset,
              (∀ i : Fin (k' + 1), (graphicRankMatroid G).IsBase (B i)) ∧
              Pairwise fun i j => Disjoint (B i) (B j) := by
        constructor
        · rintro ⟨T, hT, hDisjT⟩
          have hex : ∀ i : Fin (k' + 1), ∃ B : Finset G.edgeFinset,
              edgeSubsetGraph G B = T i ∧ ∀ e : G.edgeFinset, e ∈ B ↔ e.val ∈ (T i).edgeSet :=
            fun i => exists_edgeSubsetGraph_eq_of_le (hT i).left
          let B (i : Fin (k' + 1)) : Finset G.edgeFinset := (hex i).choose
          refine ⟨B, fun i => ?_, fun i j hij => ?_⟩
          · rw [(graphicRankMatroid_indep_and_isBase_iff G (B i)).right.right hGconn,
              (hex i).choose_spec.left]
            exact (hT i).right
          · refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
            exact Set.disjoint_left.mp (hDisjT hij)
              (((hex i).choose_spec.right e).mp he₁) (((hex j).choose_spec.right e).mp he₂)
        · rintro ⟨B, hBase, hDisjB⟩
          let T (i : Fin (k' + 1)) : SimpleGraph V := edgeSubsetGraph G (B i)
          refine ⟨T, fun i => ⟨(edgeSubsetGraph_le_and_edgeSet G (B i)).left, ?_⟩,
            fun i j hij => ?_⟩
          · exact ((graphicRankMatroid_indep_and_isBase_iff G (B i)).right.right hGconn).mp
              (hBase i)
          · exact disjoint_edgeSubsetGraph_of_disjoint G (hDisjB hij)
      rw [htree_iff_bases, exists_disjoint_bases_iff, hrk_univ]
      have hlin_of : ∀ T : Finset G.edgeFinset,
          (k' + 1) * (Fintype.card V - 1) =
            (k' + 1) * (Fintype.card V - Fintype.card (edgeSubsetGraph G T).ConnectedComponent) +
              (k' + 1) * (Fintype.card (edgeSubsetGraph G T).ConnectedComponent - 1) := by
        intro T
        have hc_le_V := card_connectedComponent_le_card (edgeSubsetGraph G T)
        have hc_pos : 1 ≤ Fintype.card (edgeSubsetGraph G T).ConnectedComponent := Fintype.card_pos
        rw [← Nat.mul_add]
        congr 1
        omega
      constructor
      · intro hmat P
        let T : Finset G.edgeFinset :=
          Finset.univ.filter fun e => ∃ C ∈ P.parts, ∀ v ∈ e.val, v ∈ C
        have hsdiff_card : (Finset.univ \ T).card = (partitionCrossEdges G P).card := by
          refine Finset.card_bij (fun (e : G.edgeFinset) _ => e.val)
            (fun e he => ?_)
            (fun a _ b _ h => Subtype.ext h)
            (fun z hz => ?_)
          · have hnot : ¬ e ∈ T := (Finset.mem_sdiff.mp he).right
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            exact Finset.mem_filter.mpr ⟨e.property, hnot⟩
          · rcases Finset.mem_filter.mp hz with ⟨hzG, hnotP⟩
            refine ⟨⟨z, hzG⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hnotP
        have hreach_mem : ∀ {C : Finset V}, C ∈ P.parts → ∀ {v w : V}, v ∈ C →
            (edgeSubsetGraph G T).Reachable v w → w ∈ C := by
          intro C hCP v w hvC hvw
          rcases hvw with ⟨p⟩
          have hwalk : ∀ {x y : V} (q : (edgeSubsetGraph G T).Walk x y), x ∈ C → y ∈ C := by
            intro x y q
            induction q with
            | nil => exact id
            | @cons x z y hadj _ ih =>
              intro hxC
              rw [edgeSubsetGraph_adj_iff] at hadj
              obtain ⟨e, heT, he_eq⟩ := Finset.mem_image.mp hadj
              obtain ⟨C', hC'P, hC'e⟩ := (Finset.mem_filter.mp heT).right
              have hC'eq : C' = C :=
                P.eq_of_mem_parts hC'P hCP (hC'e x (he_eq ▸ Sym2.mem_mk_left x z)) hxC
              exact ih (hC'eq ▸ hC'e z (he_eq ▸ Sym2.mem_mk_right x z))
          exact hwalk p hvC
        have hP_le_c : P.parts.card ≤ Fintype.card (edgeSubsetGraph G T).ConnectedComponent := by
          let toComp (C : {X // X ∈ P.parts}) : (edgeSubsetGraph G T).ConnectedComponent :=
            (edgeSubsetGraph G T).connectedComponentMk (P.nonempty_of_mem_parts C.property).choose
          have hto_inj : Function.Injective toComp := by
            intro C₁ C₂ heq
            have hr : (edgeSubsetGraph G T).Reachable
                (P.nonempty_of_mem_parts C₁.property).choose
                (P.nonempty_of_mem_parts C₂.property).choose :=
              SimpleGraph.ConnectedComponent.exact heq
            have hv₂_C₁ : (P.nonempty_of_mem_parts C₂.property).choose ∈ C₁.val :=
              hreach_mem C₁.property (P.nonempty_of_mem_parts C₁.property).choose_spec hr
            exact Subtype.ext (P.eq_of_mem_parts C₁.property C₂.property hv₂_C₁
              (P.nonempty_of_mem_parts C₂.property).choose_spec)
          simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toComp hto_inj
        have hm := hmat T
        have hrk_T : (graphicRankMatroid G).rk T =
            Fintype.card V - Fintype.card (edgeSubsetGraph G T).ConnectedComponent := rfl
        rw [hrk_T, hsdiff_card] at hm
        have hmul_mono : (k' + 1) * (P.parts.card - 1) ≤
            (k' + 1) * (Fintype.card (edgeSubsetGraph G T).ConnectedComponent - 1) :=
          Nat.mul_le_mul_left (k' + 1) (Nat.sub_le_sub_right hP_le_c 1)
        have hlin := hlin_of T
        omega
      · intro hpart T
        let P := Finpartition.ofSetoid (edgeSubsetGraph G T).reachableSetoid
        have hP_card : P.parts.card = Fintype.card (edgeSubsetGraph G T).ConnectedComponent :=
          card_parts_ofSetoid_reachable (edgeSubsetGraph G T)
        have hcross_le : (partitionCrossEdges G P).card ≤ (Finset.univ \ T).card := by
          have hsub : partitionCrossEdges G P ⊆ (Finset.univ \ T).image Subtype.val := by
            intro e
            induction e using Sym2.ind with
            | _ u w =>
              intro he
              rcases Finset.mem_filter.mp he with ⟨heG, hnotP⟩
              let eSub : G.edgeFinset := ⟨s(u, w), heG⟩
              have hnotT : eSub ∉ T := by
                intro heT
                have hadj : (edgeSubsetGraph G T).Adj u w := by
                  rw [edgeSubsetGraph_adj_iff]
                  exact Finset.mem_image.mpr ⟨eSub, heT, rfl⟩
                refine hnotP ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u), fun v hv => ?_⟩
                rcases Sym2.mem_iff.mp hv with rfl | rfl
                · exact P.mem_part (Finset.mem_univ v)
                · exact (Finpartition.mem_part_ofSetoid_iff_rel
                    (s := (edgeSubsetGraph G T).reachableSetoid)).mpr hadj.reachable
              exact Finset.mem_image.mpr
                ⟨eSub, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT⟩, rfl⟩
          calc (partitionCrossEdges G P).card
              ≤ ((Finset.univ \ T).image Subtype.val).card := Finset.card_le_card hsub
            _ = (Finset.univ \ T).card := Finset.card_image_of_injective _ Subtype.val_injective
        have hp_le := hpart P
        rw [hP_card] at hp_le
        have hrk_T : (graphicRankMatroid G).rk T =
            Fintype.card V - Fintype.card (edgeSubsetGraph G T).ConnectedComponent := rfl
        rw [hrk_T]
        have hlin := hlin_of T
        omega
    · -- Disconnected G: both sides are False for k' + 1 ≥ 1
      constructor
      · rintro ⟨T, hT, _⟩
        exact absurd ((hT 0).right.connected.mono (hT 0).left) hGconn
      · intro hpart
        exfalso
        let P := Finpartition.ofSetoid G.reachableSetoid
        have hP_card : P.parts.card = Fintype.card G.ConnectedComponent :=
          card_parts_ofSetoid_reachable G
        have hc_ne1 : Fintype.card G.ConnectedComponent ≠ 1 := fun h =>
          hGconn (SimpleGraph.card_connectedComponent_eq_one_iff.mp
            (Nat.card_eq_fintype_card.trans h))
        have hc_pos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
        have hcross_emp : partitionCrossEdges G P = ∅ := by
          ext e
          simp only [partitionCrossEdges, Finset.mem_filter, Finset.notMem_empty, iff_false,
            not_and, Decidable.not_not]
          induction e using Sym2.ind with
          | _ u w =>
            intro heG
            have hadj : G.Adj u w := SimpleGraph.mem_edgeFinset.mp heG
            refine ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u), fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact P.mem_part (Finset.mem_univ v)
            · exact (Finpartition.mem_part_ofSetoid_iff_rel
                (s := G.reachableSetoid)).mpr hadj.reachable
        have hle := hpart P
        rw [hP_card, hcross_emp, Finset.card_empty] at hle
        have hge1 : 1 ≤ (k' + 1) * (Fintype.card G.ConnectedComponent - 1) :=
          Nat.mul_pos (Nat.succ_pos k') (by omega)
        omega

/-- **Tutte–Nash-Williams `2k`-Edge-Connected Theorem** ([NashWilliams1961]; [Tutte1961]): if every
proper nonempty vertex subset `S ⊂ V` has at least `2 * k` boundary edges
`{e ∈ G.edgeFinset | ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)}`, then `G` contains `k` pairwise
edge-disjoint spanning trees. -/
theorem tutte_nash_williams_of_two_mul_edgeCut_le {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      2 * k ≤ (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)).card) :
    ∃ T : Fin k → SimpleGraph V,
      (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
      Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet := by
  rw [nash_williams_spanning_tree_packing_iff]
  intro P
  by_cases hP_le1 : P.parts.card ≤ 1
  · have hsub0 : P.parts.card - 1 = 0 := by omega
    rw [hsub0, Nat.mul_zero]
    exact Nat.zero_le _
  · let cutOf (S : Finset V) : Finset (Sym2 V) :=
      G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)
    have hproper : ∀ C ∈ P.parts, C ≠ Finset.univ := by
      intro C hCP hC_univ
      have hex_other : ∃ C' ∈ P.parts, C' ≠ C := by
        have hgt : 1 < P.parts.card := by omega
        obtain ⟨C₁, hC₁, C₂, hC₂, hne12⟩ := Finset.one_lt_card.mp hgt
        by_cases h1 : C₁ = C
        · exact ⟨C₂, hC₂, fun h2 => hne12 (h1.trans h2.symm)⟩
        · exact ⟨C₁, hC₁, h1⟩
      obtain ⟨C', hC'P, hC'ne⟩ := hex_other
      obtain ⟨x, hxC'⟩ := P.nonempty_of_mem_parts hC'P
      have hxC : x ∈ C := hC_univ ▸ Finset.mem_univ x
      exact Finset.disjoint_left.mp (P.disjoint hC'P hCP hC'ne) hxC' hxC
    -- Double-count pairs (C, e) ∈ P.parts ×ˢ partitionCrossEdges G P with e ∈ cutOf C
    let rel (p : Finset V × Sym2 V) : Prop := p.snd ∈ cutOf p.fst
    let pairs := (P.parts ×ˢ partitionCrossEdges G P).filter rel
    have hcut_sub_cross : ∀ C ∈ P.parts, cutOf C ⊆ partitionCrossEdges G P := by
      intro C hCP e he
      rcases Finset.mem_filter.mp he with ⟨heG, u, huC, w, hwCc, rfl⟩
      refine Finset.mem_filter.mpr ⟨heG, ?_⟩
      rintro ⟨C', hC'P, hall⟩
      have hC'eq : C' = C := P.eq_of_mem_parts hC'P hCP (hall u (Sym2.mem_mk_left u w)) huC
      exact (Finset.mem_compl.mp hwCc) (hC'eq ▸ hall w (Sym2.mem_mk_right u w))
    have hsum_left : pairs.card = ∑ C ∈ P.parts, (cutOf C).card := by
      have hbi : pairs = P.parts.biUnion (fun C => (cutOf C).image fun e => (C, e)) := by
        ext ⟨C, e⟩
        simp only [pairs, rel, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hCP, _⟩, heC⟩
          exact ⟨C, hCP, e, heC, rfl, rfl⟩
        · rintro ⟨C', hC'P, e', he'C', rfl, rfl⟩
          exact ⟨⟨hC'P, hcut_sub_cross C' hC'P he'C'⟩, he'C'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun C _ => Finset.card_image_of_injective _ fun a b h =>
          congrArg Prod.snd h
      · intro C₁ _ C₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        obtain ⟨_, _, hp₁_eq⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, hp₂_eq⟩ := Finset.mem_image.mp hp₂
        exact hne ((congrArg Prod.fst hp₁_eq).trans (congrArg Prod.fst hp₂_eq).symm)
    have hsum_right : pairs.card = 2 * (partitionCrossEdges G P).card := by
      have hfib_two : ∀ e ∈ partitionCrossEdges G P,
          (P.parts.filter fun C => e ∈ cutOf C).card = 2 := by
        intro e
        induction e using Sym2.ind with
        | _ u w =>
          intro he
          rcases Finset.mem_filter.mp he with ⟨heG, hnotP⟩
          let Cu := P.part u
          let Cw := P.part w
          have hCuP : Cu ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u)
          have hCwP : Cw ∈ P.parts := P.part_mem.mpr (Finset.mem_univ w)
          have huCu : u ∈ Cu := P.mem_part (Finset.mem_univ u)
          have hwCw : w ∈ Cw := P.mem_part (Finset.mem_univ w)
          have hCu_ne_Cw : Cu ≠ Cw := fun heq => hnotP ⟨Cu, hCuP, fun v hv => by
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact huCu
            · exact heq.symm ▸ hwCw⟩
          have hfilt_eq : (P.parts.filter fun C => s(u, w) ∈ cutOf C) = {Cu, Cw} := by
            ext C
            simp only [cutOf, Finset.mem_filter, heG, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hCP, x, hxC, y, hyCc, heq_s⟩
              rcases Sym2.eq_iff.mp heq_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (P.part_eq_of_mem hCP hxC).symm
              · exact Or.inr (P.part_eq_of_mem hCP hxC).symm
            · rintro (rfl | rfl)
              · refine ⟨hCuP, u, huCu, w, Finset.mem_compl.mpr fun hwCu =>
                  hCu_ne_Cw (P.part_eq_of_mem hCuP hwCu).symm, rfl⟩
              · refine ⟨hCwP, w, hwCw, u, Finset.mem_compl.mpr fun huCw =>
                  hCu_ne_Cw (P.part_eq_of_mem hCwP huCw), Sym2.eq_swap⟩
          rw [hfilt_eq]
          exact Finset.card_pair hCu_ne_Cw
      have hbi : pairs = (partitionCrossEdges G P).biUnion
          (fun e => (P.parts.filter fun C => e ∈ cutOf C).image fun C => (C, e)) := by
        ext ⟨C, e⟩
        simp only [pairs, rel, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hCP, heX⟩, heC⟩
          exact ⟨e, heX, C, ⟨hCP, heC⟩, rfl, rfl⟩
        · rintro ⟨e', he'X, C', ⟨hC'P, he'C'⟩, hCe, hee⟩
          rw [← hCe, ← hee]
          exact ⟨⟨hC'P, he'X⟩, he'C'⟩
      rw [hbi, Finset.card_biUnion]
      · calc ∑ e ∈ partitionCrossEdges G P,
              ((P.parts.filter fun C => e ∈ cutOf C).image fun C => (C, e)).card
            = ∑ _ ∈ partitionCrossEdges G P, 2 := Finset.sum_congr rfl fun e he => by
                rw [Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h,
                  hfib_two e he]
          _ = 2 * (partitionCrossEdges G P).card := by
                simp only [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro e₁ _ e₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        obtain ⟨_, _, hp₁_eq⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, hp₂_eq⟩ := Finset.mem_image.mp hp₂
        exact hne ((congrArg Prod.snd hp₁_eq).trans (congrArg Prod.snd hp₂_eq).symm)
    have hsum_ge : P.parts.card * (2 * k) ≤ ∑ C ∈ P.parts, (cutOf C).card := by
      calc P.parts.card * (2 * k) = ∑ _ ∈ P.parts, 2 * k := by
            simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ C ∈ P.parts, (cutOf C).card :=
            Finset.sum_le_sum fun C hCP => hcut C (P.nonempty_of_mem_parts hCP) (hproper C hCP)
    have hmul_le : 2 * (k * (P.parts.card - 1)) ≤ P.parts.card * (2 * k) := by
      calc 2 * (k * (P.parts.card - 1)) = (P.parts.card - 1) * (2 * k) := by ring
        _ ≤ P.parts.card * (2 * k) := Nat.mul_le_mul_right (2 * k) (Nat.sub_le P.parts.card 1)
    omega

/-- Edges of `G.edgeFinset` with both endpoints in `S : Finset V`. -/
@[expose] def inducedEdgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset ∩ S.sym2

private theorem mem_inducedEdgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdgeFinset G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  rw [inducedEdgeFinset, Finset.mem_inter, Finset.mem_sym2_iff]

private theorem mem_partitionCrossEdges {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} {e : Sym2 V} :
    e ∈ partitionCrossEdges G P ↔ e ∈ G.edgeFinset ∧ ¬ ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C :=
  Finset.mem_filter

/-- Induced-edge count of `⊤ : SimpleGraph V` on any vertex subset `S : Finset V`:
`2 * #E(⊤[S]) = #S * (#S - 1)`. -/
private theorem two_mul_card_inducedEdgeFinset_top {V : Type u} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    2 * (inducedEdgeFinset (⊤ : SimpleGraph V) S).card = S.card * (S.card - 1) := by
  have hcard : (inducedEdgeFinset (⊤ : SimpleGraph V) S).card = S.card.choose 2 := by
    rw [inducedEdgeFinset, ← SimpleGraph.filter_edgeFinset_toFinset_subset,
      SimpleGraph.card_filter_edgeFinset_toFinset_subset]
    have hind : (⊤ : SimpleGraph V).induce (S : Set V) = ⊤ := SimpleGraph.induce_top (S : Set V)
    have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := (S : Set V))
    rw [← Set.toFinset_card (S : Set V), Finset.toFinset_coe] at htop
    rw [← htop]
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, hind]
  rw [hcard, Nat.choose_two_right]
  have hdvd : 2 ∣ S.card * (S.card - 1) := by
    rcases Nat.even_or_odd S.card with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (S.card - 1), by rw [hm]; ring⟩
    · have h1 : S.card - 1 = 2 * m := by omega
      exact ⟨S.card * m, by rw [h1]; ring⟩
  exact Nat.mul_div_cancel' hdvd

/-- Exact spanning-tree packing threshold of `K_n` (`2 ≤ n`): `K_n` has `k` pairwise edge-disjoint
spanning trees if and only if `k ≤ n / 2`. -/
theorem spanning_tree_packing_completeGraph_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∃ T : Fin k → SimpleGraph (Fin n),
        (∀ i : Fin k, (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      k ≤ n / 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have htop_equiv :
      (∃ T : Fin k → SimpleGraph (Fin n),
          (∀ i : Fin k, (T i).IsTree) ∧
          Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
        ∃ T : Fin k → SimpleGraph (Fin n),
          (∀ i : Fin k, T i ≤ (⊤ : SimpleGraph (Fin n)) ∧ (T i).IsTree) ∧
          Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet :=
    ⟨fun ⟨T, hT, hD⟩ => ⟨T, fun i => ⟨le_top, hT i⟩, hD⟩,
     fun ⟨T, hT, hD⟩ => ⟨T, fun i => (hT i).right, hD⟩⟩
  have h2top : 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
    have h := two_mul_card_inducedEdgeFinset_top (Finset.univ : Finset (Fin n))
    have huniv : inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) Finset.univ =
        (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e
      simp only [mem_inducedEdgeFinset, Finset.mem_univ, implies_true, and_true]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h
    exact h
  rw [htop_equiv, nash_williams_spanning_tree_packing_iff]
  constructor
  · intro hpart
    let P : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
    have hP_card : P.parts.card = n := by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]
    have hcross_eq : partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P =
        (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u w =>
        simp only [partitionCrossEdges, Finset.mem_filter, and_iff_left_iff_imp]
        rintro heT ⟨C, hCP, hall⟩
        obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hCP
        have hne : u ≠ w := SimpleGraph.mem_edgeFinset.mp heT
        have hu : u = v := Finset.mem_singleton.mp (hall u (Sym2.mem_mk_left u w))
        have hw : w = v := Finset.mem_singleton.mp (hall w (Sym2.mem_mk_right u w))
        exact hne (hu.trans hw.symm)
    have hle := hpart P
    rw [hP_card, hcross_eq] at hle
    have hmul : 2 * k * (n - 1) ≤ n * (n - 1) := by
      have h2 := Nat.mul_le_mul_left 2 hle
      rw [h2top] at h2
      calc 2 * k * (n - 1) = 2 * (k * (n - 1)) := by ring
        _ ≤ n * (n - 1) := h2
    have hn1_pos : 0 < n - 1 := by omega
    have h2k : 2 * k ≤ n := Nat.le_of_mul_le_mul_right hmul hn1_pos
    omega
  · intro hk P
    by_cases hP_le1 : P.parts.card ≤ 1
    · have h0 : P.parts.card - 1 = 0 := by omega
      rw [h0, Nat.mul_zero]
      exact Nat.zero_le _
    · -- Split edgeFinset of ⊤ into cross-edges and disjoint induced edge sets on C ∈ P.parts
      let inside := inducedEdgeFinset (⊤ : SimpleGraph (Fin n))
      have hpart_edges : (⊤ : SimpleGraph (Fin n)).edgeFinset =
          partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P ∪ P.parts.biUnion inside := by
        ext e
        simp only [inside, Finset.mem_union, Finset.mem_biUnion,
          mem_partitionCrossEdges, mem_inducedEdgeFinset]
        constructor
        · intro heT
          by_cases hex : ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C
          · obtain ⟨C, hCP, hall⟩ := hex
            exact Or.inr ⟨C, hCP, heT, hall⟩
          · exact Or.inl ⟨heT, hex⟩
        · rintro (h1 | h2)
          · exact h1.left
          · obtain ⟨_, _, h2'⟩ := h2
            exact h2'.left
      have hdisj_cross : Disjoint (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P)
          (P.parts.biUnion inside) := by
        refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
        obtain ⟨C, hCP, heC⟩ := Finset.mem_biUnion.mp he2
        exact (mem_partitionCrossEdges.mp he1).right ⟨C, hCP, (mem_inducedEdgeFinset.mp heC).right⟩
      have hdisj_in : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint inside := by
        intro C₁ h₁ C₂ h₂ hne
        refine Finset.disjoint_left.mpr fun e => ?_
        induction e using Sym2.ind with
        | _ u w =>
          intro he₁ he₂
          have hu₁ := (mem_inducedEdgeFinset.mp he₁).right u (Sym2.mem_mk_left u w)
          have hu₂ := (mem_inducedEdgeFinset.mp he₂).right u (Sym2.mem_mk_left u w)
          exact Finset.disjoint_left.mp (P.disjoint h₁ h₂ hne) hu₁ hu₂
      have hedge_split : 2 * (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P).card +
          (∑ C ∈ P.parts, C.card * (C.card - 1)) = n * (n - 1) := by
        have h1 : (⊤ : SimpleGraph (Fin n)).edgeFinset.card =
            (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P).card +
              ∑ C ∈ P.parts, (inside C).card := by
          conv_lhs => rw [hpart_edges]
          rw [Finset.card_union_of_disjoint hdisj_cross, Finset.card_biUnion hdisj_in]
        have h2in : 2 * (∑ C ∈ P.parts, (inside C).card) =
            ∑ C ∈ P.parts, C.card * (C.card - 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun C _ => two_mul_card_inducedEdgeFinset_top C
        omega
      -- Convexity bound: ∑_{C ∈ Q} s_C (s_C - 1) ≤ (∑ s_C - #Q + 1) * (∑ s_C - #Q)
      have hconv : ∀ Q : Finset (Finset (Fin n)), Q.Nonempty → (∀ C ∈ Q, 1 ≤ C.card) →
          (∑ C ∈ Q, C.card * (C.card - 1)) ≤
            (∑ C ∈ Q, C.card - Q.card + 1) * (∑ C ∈ Q, C.card - Q.card) := by
        intro Q
        induction Q using Finset.induction with
        | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
        | insert C Q' hCQ' ih =>
          intro _ hposQ
          have hC_pos : 1 ≤ C.card := hposQ C (Finset.mem_insert_self C Q')
          by_cases hQ'_ne : Q'.Nonempty
          · have hQ'_pos : ∀ D ∈ Q', 1 ≤ D.card :=
              fun D hD => hposQ D (Finset.mem_insert_of_mem hD)
            have hrec := ih hQ'_ne hQ'_pos
            have hQ'_sum_ge : Q'.card ≤ ∑ D ∈ Q', D.card := by
              calc Q'.card = ∑ _ ∈ Q', 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ D ∈ Q', D.card := Finset.sum_le_sum fun D hD => hQ'_pos D hD
            rw [Finset.sum_insert hCQ', Finset.sum_insert hCQ',
              Finset.card_insert_of_notMem hCQ']
            let X := C.card - 1
            let Y := (∑ D ∈ Q', D.card) - Q'.card
            have hCX : C.card * (C.card - 1) = (X + 1) * X := by
              have hc1 : C.card = X + 1 := by dsimp only [X]; omega
              rw [hc1, Nat.add_sub_cancel]
            have hS1 : C.card + (∑ D ∈ Q', D.card) - (Q'.card + 1) = X + Y := by
              dsimp only [X, Y]; omega
            rw [hCX, hS1]
            have hrec' : (∑ D ∈ Q', D.card * (D.card - 1)) ≤ (Y + 1) * Y := hrec
            have halg : (X + 1) * X + (Y + 1) * Y + 2 * X * Y = (X + Y + 1) * (X + Y) := by ring
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hQ'_ne]
            rw [Finset.insert_empty, Finset.sum_singleton, Finset.sum_singleton,
              Finset.card_singleton]
            have hsub : C.card - 1 + 1 = C.card := by omega
            rw [hsub]
      have hsum_P : (∑ C ∈ P.parts, C.card) = n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using P.sum_card_parts
      have hP_le_n : P.parts.card ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card
      have hP_ne : P.parts.Nonempty := Finset.card_pos.mp (by omega)
      have hP_pos : ∀ C ∈ P.parts, 1 ≤ C.card :=
        fun C hC => Finset.card_pos.mpr (P.nonempty_of_mem_parts hC)
      have hc_bound := hconv P.parts hP_ne hP_pos
      rw [hsum_P] at hc_bound
      let p := P.parts.card
      have hp_def : p = P.parts.card := rfl
      have hc_bound' : (∑ C ∈ P.parts, C.card * (C.card - 1)) ≤ (n - p + 1) * (n - p) := hc_bound
      have hid_int : (((n - p : ℕ) : ℤ) + 1) * ((n - p : ℕ) : ℤ) +
          ((p - 1 : ℕ) : ℤ) * ((2 * n - p : ℕ) : ℤ) =
          (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hP_le_n, Nat.cast_sub (by omega : 1 ≤ p),
          Nat.cast_sub (by omega : p ≤ 2 * n), Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        ring
      have hid_nat : (n - p + 1) * (n - p) + (p - 1) * (2 * n - p) = n * (n - 1) := by
        exact_mod_cast hid_int
      have hnp_ge : n ≤ 2 * n - p := by omega
      have h2k_le_n : 2 * k ≤ n := by omega
      have hprod_ge : 2 * (k * (P.parts.card - 1)) ≤ (p - 1) * (2 * n - p) := by
        rw [← hp_def]
        calc 2 * (k * (p - 1)) = (p - 1) * (2 * k) := by ring
          _ ≤ (p - 1) * n := Nat.mul_le_mul_left (p - 1) h2k_le_n
          _ ≤ (p - 1) * (2 * n - p) := Nat.mul_le_mul_left (p - 1) hnp_ge
      omega

/-! ### 4. Nash-Williams (1964) exact graph arboricity `iff` & closed-form evaluations -/

/-- **Nash-Williams Exact Graph Arboricity Theorem** ([NashWilliams1964]): the edges of a finite
simple graph `G` can be partitioned into `k` acyclic subgraphs (forests) if and only if
`(inducedEdgeFinset G S).card ≤ k * (S.card - 1)` for every `S : Finset V` with `2 ≤ S.card`. -/
theorem nash_williams_arboricity_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet) ↔
      ∀ S : Finset V, 2 ≤ S.card → (inducedEdgeFinset G S).card ≤ k * (S.card - 1) := by
  -- Translate forest partition of G ↔ k-independent partition of graphicRankMatroid G
  have hforest_iff_mat :
      (∃ F : Fin k → SimpleGraph V,
          (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
          (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
          (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet) ↔
        ∃ I : Fin k → Finset G.edgeFinset,
          (∀ i : Fin k, (graphicRankMatroid G).Indep (I i)) ∧
          Pairwise (fun i j => Disjoint (I i) (I j)) ∧
          Finset.univ.biUnion I = Finset.univ := by
    constructor
    · rintro ⟨F, hF, hDisjF, hUnionF⟩
      have hex : ∀ i : Fin k, ∃ I : Finset G.edgeFinset,
          edgeSubsetGraph G I = F i ∧ ∀ e : G.edgeFinset, e ∈ I ↔ e.val ∈ (F i).edgeSet :=
        fun i => exists_edgeSubsetGraph_eq_of_le (hF i).left
      let I (i : Fin k) : Finset G.edgeFinset := (hex i).choose
      refine ⟨I, fun i => ?_, fun i j hij => ?_, ?_⟩
      · rw [(graphicRankMatroid_indep_and_isBase_iff G (I i)).right.left,
          (hex i).choose_spec.left]
        exact (hF i).right
      · refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
        exact Set.disjoint_left.mp (hDisjF hij)
          (((hex i).choose_spec.right e).mp he₁) (((hex j).choose_spec.right e).mp he₂)
      · ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have heG : e.val ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp e.property
        rw [← hUnionF, Set.mem_iUnion] at heG
        obtain ⟨i, hei⟩ := heG
        exact ⟨i, ((hex i).choose_spec.right e).mpr hei⟩
    · rintro ⟨I, hInd, hDisjI, hUnionI⟩
      let F (i : Fin k) : SimpleGraph V := edgeSubsetGraph G (I i)
      refine ⟨F, fun i => ⟨(edgeSubsetGraph_le_and_edgeSet G (I i)).left,
        ((graphicRankMatroid_indep_and_isBase_iff G (I i)).right.left).mp (hInd i)⟩,
        fun i j hij => ?_, ?_⟩
      · exact disjoint_edgeSubsetGraph_of_disjoint G (hDisjI hij)
      · ext z
        simp only [F, Set.mem_iUnion, (edgeSubsetGraph_le_and_edgeSet G _).right,
          Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨i, e, _, rfl⟩
          exact SimpleGraph.mem_edgeFinset.mp e.property
        · intro hzG
          let e : G.edgeFinset := ⟨z, SimpleGraph.mem_edgeFinset.mpr hzG⟩
          have heU : e ∈ Finset.univ.biUnion I := hUnionI.symm ▸ Finset.mem_univ e
          obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp heU
          exact ⟨i, e, hei, rfl⟩
  rw [hforest_iff_mat, exists_indep_partition_iff]
  constructor
  · intro hmat S hS2
    let T : Finset G.edgeFinset := Finset.univ.filter fun e => ∀ v ∈ e.val, v ∈ S
    have hT_card : T.card = (inducedEdgeFinset G S).card := by
      refine Finset.card_bij (fun (e : G.edgeFinset) _ => e.val)
        (fun e he => mem_inducedEdgeFinset.mpr ⟨e.property, (Finset.mem_filter.mp he).right⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (mem_inducedEdgeFinset.mp hz).left⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_inducedEdgeFinset.mp hz).right⟩, rfl⟩)
    -- Every vertex outside S is isolated in edgeSubsetGraph G T, giving ≥ (#V - #S) + 1 components
    have houtside_iso : ∀ v ∈ Sᶜ, ∀ w : V, (edgeSubsetGraph G T).Reachable v w → w = v := by
      rintro v hvSc w ⟨p⟩
      cases p with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        rw [edgeSubsetGraph_adj_iff] at hadj
        obtain ⟨e, heT, he_eq⟩ := Finset.mem_image.mp hadj
        have hvS : v ∈ S := (Finset.mem_filter.mp heT).right v (he_eq ▸ Sym2.mem_mk_left v z)
        exact absurd hvS (Finset.mem_compl.mp hvSc)
    obtain ⟨s₀, hs₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hinj : Set.InjOn (edgeSubsetGraph G T).connectedComponentMk
        ((insert s₀ Sᶜ : Finset V) : Set V) := by
      intro x hx y hy heq
      have hr : (edgeSubsetGraph G T).Reachable x y := SimpleGraph.ConnectedComponent.exact heq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxSc <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hySc
      · rfl
      · exact houtside_iso y hySc x hr.symm
      · exact (houtside_iso x hxSc y hr).symm
      · exact (houtside_iso x hxSc y hr).symm
    have hs₀_not_Sc : s₀ ∉ Sᶜ := fun h => (Finset.mem_compl.mp h) hs₀S
    have hc_ge : (Fintype.card V - S.card) + 1 ≤
        Fintype.card (edgeSubsetGraph G T).ConnectedComponent := by
      calc (Fintype.card V - S.card) + 1 = Sᶜ.card + 1 := by rw [Finset.card_compl]
        _ = (insert s₀ Sᶜ).card := (Finset.card_insert_of_notMem hs₀_not_Sc).symm
        _ = ((insert s₀ Sᶜ).image (edgeSubsetGraph G T).connectedComponentMk).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (edgeSubsetGraph G T).ConnectedComponent := Finset.card_le_univ _
    have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hrk_le : (graphicRankMatroid G).rk T ≤ S.card - 1 := by
      change Fintype.card V - Fintype.card (edgeSubsetGraph G T).ConnectedComponent ≤ S.card - 1
      omega
    calc (inducedEdgeFinset G S).card = T.card := hT_card.symm
      _ ≤ k * (graphicRankMatroid G).rk T := hmat T
      _ ≤ k * (S.card - 1) := Nat.mul_le_mul_left k hrk_le
  · intro hall T
    let P := Finpartition.ofSetoid (edgeSubsetGraph G T).reachableSetoid
    let P₂ := P.parts.filter fun C => 2 ≤ C.card
    -- Every edge of T lies inside a unique component C ∈ P₂
    have hT_sub : T.image Subtype.val ⊆ P₂.biUnion (inducedEdgeFinset G) := by
      intro z hz
      obtain ⟨e, heT, rfl⟩ := Finset.mem_image.mp hz
      rcases e with ⟨eVal, heProp⟩
      induction eVal using Sym2.ind with
      | _ u w =>
        have hadjG : G.Adj u w := SimpleGraph.mem_edgeFinset.mp heProp
        have hadjT : (edgeSubsetGraph G T).Adj u w := by
          rw [edgeSubsetGraph_adj_iff]
          exact Finset.mem_image.mpr ⟨⟨s(u, w), heProp⟩, heT, rfl⟩
        let Cu := P.part u
        have hu_Cu : u ∈ Cu := P.mem_part (Finset.mem_univ u)
        have hw_Cu : w ∈ Cu := (Finpartition.mem_part_ofSetoid_iff_rel
          (s := (edgeSubsetGraph G T).reachableSetoid)).mpr hadjT.reachable
        have hCu_card : 2 ≤ Cu.card :=
          Finset.one_lt_card.mpr ⟨u, hu_Cu, w, hw_Cu, hadjG.ne⟩
        have hCu_P₂ : Cu ∈ P₂ := Finset.mem_filter.mpr
          ⟨P.part_mem.mpr (Finset.mem_univ u), hCu_card⟩
        refine Finset.mem_biUnion.mpr ⟨Cu, hCu_P₂, mem_inducedEdgeFinset.mpr ⟨heProp, ?_⟩⟩
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    have hT_le_sum : T.card ≤ ∑ C ∈ P₂, (inducedEdgeFinset G C).card := by
      calc T.card = (T.image Subtype.val).card :=
            (Finset.card_image_of_injective T Subtype.val_injective).symm
        _ ≤ (P₂.biUnion (inducedEdgeFinset G)).card := Finset.card_le_card hT_sub
        _ ≤ ∑ C ∈ P₂, (inducedEdgeFinset G C).card := Finset.card_biUnion_le
    -- Rank identity: #V - #P.parts = ∑_{C ∈ P.parts} (C.card - 1) = ∑_{C ∈ P₂} (C.card - 1)
    have hrk_sum : (graphicRankMatroid G).rk T = ∑ C ∈ P₂, (C.card - 1) := by
      have hsum_V : (∑ C ∈ P.parts, C.card) = Fintype.card V := by
        simpa only [Finset.card_univ] using P.sum_card_parts
      have hP_card : P.parts.card = Fintype.card (edgeSubsetGraph G T).ConnectedComponent :=
        card_parts_ofSetoid_reachable (edgeSubsetGraph G T)
      have hsum_split : (∑ C ∈ P.parts, C.card) = (∑ C ∈ P.parts, (C.card - 1)) + P.parts.card := by
        have h1 : ∀ C ∈ P.parts, C.card = (C.card - 1) + 1 := fun C hC => by
          have hp := Finset.card_pos.mpr (P.nonempty_of_mem_parts hC)
          omega
        calc ∑ C ∈ P.parts, C.card = ∑ C ∈ P.parts, ((C.card - 1) + 1) := Finset.sum_congr rfl h1
          _ = (∑ C ∈ P.parts, (C.card - 1)) + P.parts.card := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_const, smul_eq_mul, mul_one]
      have hP_to_P₂ : (∑ C ∈ P.parts, (C.card - 1)) = ∑ C ∈ P₂, (C.card - 1) := by
        refine (Finset.sum_subset (Finset.filter_subset _ P.parts) fun C hCP hnot => ?_).symm
        have hlt2 : ¬ 2 ≤ C.card := fun h2 => hnot (Finset.mem_filter.mpr ⟨hCP, h2⟩)
        omega
      change Fintype.card V - Fintype.card (edgeSubsetGraph G T).ConnectedComponent =
        ∑ C ∈ P₂, (C.card - 1)
      omega
    calc T.card ≤ ∑ C ∈ P₂, (inducedEdgeFinset G C).card := hT_le_sum
      _ ≤ ∑ C ∈ P₂, k * (C.card - 1) :=
          Finset.sum_le_sum fun C hC => hall C (Finset.mem_filter.mp hC).right
      _ = k * ∑ C ∈ P₂, (C.card - 1) := (Finset.mul_sum _ _ _).symm
      _ = k * (graphicRankMatroid G).rk T := by rw [hrk_sum]

/-- Exact **arboricity** of a finite simple graph `G`: the minimum `k : ℕ` for which `G.edgeSet`
can be partitioned into `k` forests, given explicitly by Nash-Williams's computable ceiling
supremum `sup_{S ⊆ V, #S ≥ 2} ⌈#E(G[S]) / (#S - 1)⌉`. -/
@[expose] def graphArboricity {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter fun S => 2 ≤ S.card).sup fun S =>
    ((inducedEdgeFinset G S).card + S.card - 2) / (S.card - 1)

/-- `G` decomposes into `k` forests if and only if `graphArboricity G ≤ k`. -/
theorem graphArboricity_le_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    graphArboricity G ≤ k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet := by
  rw [nash_williams_arboricity_iff, graphArboricity, Finset.sup_le_iff]
  have hceil_iff : ∀ m d k : ℕ, 1 ≤ d → ((m + d - 1) / d ≤ k ↔ m ≤ k * d) := by
    intro m d k hd
    constructor
    · intro hle
      have hdiv := Nat.div_add_mod (m + d - 1) d
      have hmod : (m + d - 1) % d < d := Nat.mod_lt _ hd
      have hmul : d * ((m + d - 1) / d) ≤ d * k := Nat.mul_le_mul_left d hle
      have hk_comm : d * k = k * d := Nat.mul_comm d k
      omega
    · intro hle
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have hk_comm : k * d = d * k := Nat.mul_comm k d
      omega
  constructor
  · intro hsup S hS2
    have hmem : S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => 2 ≤ S.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS2⟩
    have h1 := hsup S hmem
    have hsub : (inducedEdgeFinset G S).card + S.card - 2 =
        (inducedEdgeFinset G S).card + (S.card - 1) - 1 := by omega
    rw [hsub] at h1
    exact (hceil_iff _ (S.card - 1) k (by omega)).mp h1
  · intro hall S hmem
    have hS2 : 2 ≤ S.card := (Finset.mem_filter.mp hmem).right
    have hsub : (inducedEdgeFinset G S).card + S.card - 2 =
        (inducedEdgeFinset G S).card + (S.card - 1) - 1 := by omega
    rw [hsub]
    exact (hceil_iff _ (S.card - 1) k (by omega)).mpr (hall S hS2)

/-- Exact arboricity of complete graphs: `K_n` has arboricity `⌈n / 2⌉ = (n + 1) / 2` for
`2 ≤ n`. -/
theorem graphArboricity_completeGraph (n : ℕ) (hn : 2 ≤ n) :
    graphArboricity (⊤ : SimpleGraph (Fin n)) = (n + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [graphArboricity_le_iff, nash_williams_arboricity_iff]
    intro S hS2
    have h2e := two_mul_card_inducedEdgeFinset_top S
    have hS_le_n : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have hS_le_2k : S.card ≤ 2 * ((n + 1) / 2) := by omega
    have hmul : 2 * (inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) S).card ≤
        2 * (((n + 1) / 2) * (S.card - 1)) := by
      rw [h2e]
      calc S.card * (S.card - 1) ≤ (2 * ((n + 1) / 2)) * (S.card - 1) :=
            Nat.mul_le_mul_right (S.card - 1) hS_le_2k
        _ = 2 * (((n + 1) / 2) * (S.card - 1)) := by ring
    omega
  · -- Attainment at S = Finset.univ
    have huniv_mem : (Finset.univ : Finset (Fin n)) ∈
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => 2 ≤ S.card) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Finset.card_univ, Fintype.card_fin]; exact hn⟩
    have hle_sup : ((inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) Finset.univ).card +
          (Finset.univ : Finset (Fin n)).card - 2) /
          ((Finset.univ : Finset (Fin n)).card - 1) ≤
        graphArboricity (⊤ : SimpleGraph (Fin n)) :=
      Finset.le_sup (f := fun S : Finset (Fin n) =>
        ((inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) S).card + S.card - 2) / (S.card - 1))
        huniv_mem
    have hcard_univ : (inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) Finset.univ).card =
        n * (n - 1) / 2 := by
      have h2 := two_mul_card_inducedEdgeFinset_top (Finset.univ : Finset (Fin n))
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    rw [hcard_univ, Finset.card_univ, Fintype.card_fin] at hle_sup
    have hval : (n * (n - 1) / 2 + n - 2) / (n - 1) = (n + 1) / 2 := by
      have hd_pos : 0 < n - 1 := by omega
      by_cases hpar : n % 2 = 0
      · let q := n / 2
        have hq_def : q = n / 2 := rfl
        have hn_eq : n = 2 * q := by omega
        have hq_ge : 1 ≤ q := by omega
        have hm_eq : n * (n - 1) / 2 = q * (n - 1) := by
          have hprod : n * (n - 1) = 2 * (q * (n - 1)) := by rw [hn_eq]; ring
          rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
        have hnum : q * (n - 1) + n - 2 = (n - 1) * q + (n - 2) := by
          have h1 : q * (n - 1) = (n - 1) * q := Nat.mul_comm _ _
          omega
        rw [hm_eq, hnum, Nat.mul_add_div hd_pos]
        have hlt : (n - 2) / (n - 1) = 0 := Nat.div_eq_of_lt (by omega)
        omega
      · let q := n / 2
        have hq_def : q = n / 2 := rfl
        have hn_eq : n = 2 * q + 1 := by omega
        have hq_ge : 1 ≤ q := by omega
        have hm_eq : n * (n - 1) / 2 = n * q := by
          have hn1 : n - 1 = 2 * q := by omega
          have hprod : n * (n - 1) = 2 * (n * q) := by rw [hn1]; ring
          rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
        have hnum : n * q + n - 2 = (n - 1) * (q + 1) + (q - 1) := by
          have hn1 : n - 1 = 2 * q := by omega
          have hge2 : 2 ≤ n * q + n := by omega
          have hid_int : ((n * q + n - 2 : ℕ) : ℤ) =
              (((n - 1) * (q + 1) + (q - 1) : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hge2, Nat.cast_sub (by omega : 1 ≤ n),
              Nat.cast_sub hq_ge]
            rw [hn_eq]
            push_cast
            ring
          exact Int.ofNat.inj hid_int
        rw [hm_eq, hnum, Nat.mul_add_div hd_pos]
        have hlt : (q - 1) / (n - 1) = 0 := Nat.div_eq_of_lt (by omega)
        omega
    rw [← hval]
    exact hle_sup

/-- Exact arboricity of complete bipartite graphs: `completeBipartiteGraph (Fin m) (Fin n)` has
arboricity `⌈m n / (m + n - 1)⌉ = (m * n + m + n - 2) / (m + n - 1)` for `1 ≤ m, 1 ≤ n`. -/
theorem graphArboricity_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    graphArboricity (completeBipartiteGraph (Fin m) (Fin n)) =
      (m * n + m + n - 2) / (m + n - 1) := by
  have hbip_edges : ∀ S : Finset (Fin m ⊕ Fin n),
      (inducedEdgeFinset (completeBipartiteGraph (Fin m) (Fin n)) S).card =
        S.toLeft.card * S.toRight.card := by
    intro S
    rw [← Finset.card_product]
    refine (Finset.card_bij
      (fun (p : Fin m × Fin n) _ => s(Sum.inl p.fst, Sum.inr p.snd))
      (fun p hp => ?_)
      (fun p₁ _ p₂ _ heq => ?_)
      (fun e => ?_)).symm
    · rcases Finset.mem_product.mp hp with ⟨hl, hr⟩
      have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl p.fst) (Sum.inr p.snd) :=
        Or.inl ⟨rfl, rfl⟩
      refine mem_inducedEdgeFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact Finset.mem_toLeft.mp hl
      · exact Finset.mem_toRight.mp hr
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    · induction e using Sym2.ind with
      | _ u w =>
        intro he
        rcases mem_inducedEdgeFinset.mp he with ⟨heB, heS⟩
        have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj u w :=
          SimpleGraph.mem_edgeFinset.mp heB
        cases u with
        | inl i =>
          cases w with
          | inl j =>
            exfalso
            rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Bool.noConfusion h
          | inr j =>
            refine ⟨(i, j), Finset.mem_product.mpr
              ⟨Finset.mem_toLeft.mpr (heS _ (Sym2.mem_mk_left _ _)),
               Finset.mem_toRight.mpr (heS _ (Sym2.mem_mk_right _ _))⟩, rfl⟩
        | inr j =>
          cases w with
          | inl i =>
            refine ⟨(i, j), Finset.mem_product.mpr
              ⟨Finset.mem_toLeft.mpr (heS _ (Sym2.mem_mk_right _ _)),
               Finset.mem_toRight.mpr (heS _ (Sym2.mem_mk_left _ _))⟩,
              Sym2.eq_swap⟩
          | inr i =>
            exfalso
            rcases hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Bool.noConfusion h
  let kOpt := (m * n + m + n - 2) / (m + n - 1)
  refine le_antisymm ?_ ?_
  · rw [graphArboricity_le_iff, nash_williams_arboricity_iff]
    intro S hS2
    rw [hbip_edges S]
    let a := S.toLeft.card
    let b := S.toRight.card
    have ha_def : a = S.toLeft.card := rfl
    have hb_def : b = S.toRight.card := rfl
    have hS_ab : S.card = a + b := Finset.card_toLeft_add_card_toRight.symm
    have ha_le : a ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S.toLeft
    have hb_le : b ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S.toRight
    rw [← ha_def, ← hb_def, hS_ab]
    by_cases hab0 : a = 0 ∨ b = 0
    · rcases hab0 with ha0 | hb0
      · rw [ha0, Nat.zero_mul]; exact Nat.zero_le _
      · rw [hb0, Nat.mul_zero]; exact Nat.zero_le _
    · have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hdom : a * b * (m + n - 1) ≤ m * n * (a + b - 1) := by
        have hid_int : (m : ℤ) * n * ((a : ℤ) + b - 1) - (a : ℤ) * b * ((m : ℤ) + n - 1) =
            (a : ℤ) * ((n : ℤ) - b) * ((a : ℤ) - 1) +
              (b : ℤ) * ((m : ℤ) - a) * ((b : ℤ) - 1) +
              ((m : ℤ) - a) * ((n : ℤ) - b) * ((a : ℤ) + b - 1) := by ring
        have hnn1 : (0 : ℤ) ≤ (a : ℤ) * ((n : ℤ) - b) * ((a : ℤ) - 1) :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        have hnn2 : (0 : ℤ) ≤ (b : ℤ) * ((m : ℤ) - a) * ((b : ℤ) - 1) :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        have hnn3 : (0 : ℤ) ≤ ((m : ℤ) - a) * ((n : ℤ) - b) * ((a : ℤ) + b - 1) :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        have hle_int : ((a * b * (m + n - 1) : ℕ) : ℤ) ≤ ((m * n * (a + b - 1) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ m + n), Nat.cast_sub (by omega : 1 ≤ a + b)]
          linarith
        exact Int.ofNat_le.mp hle_int
      have hd_pos : 0 < m + n - 1 := by omega
      have hmn_le : m * n ≤ kOpt * (m + n - 1) := by
        let N := m * n + m + n - 2
        have hN_add : N + 1 = m * n + (m + n - 1) - 1 + 1 := by dsimp only [N]; omega
        have hdiv := Nat.div_add_mod N (m + n - 1)
        have hmod := Nat.mod_lt N hd_pos
        have hk_eq : N / (m + n - 1) = kOpt := rfl
        rw [hk_eq, Nat.mul_comm] at hdiv
        have hN_ge : m * n + (m + n - 1) ≤ N + 2 := by dsimp only [N]; omega
        omega
      have hchain : a * b * (m + n - 1) ≤ (kOpt * (a + b - 1)) * (m + n - 1) := by
        calc a * b * (m + n - 1) ≤ m * n * (a + b - 1) := hdom
          _ ≤ (kOpt * (m + n - 1)) * (a + b - 1) := Nat.mul_le_mul_right _ hmn_le
          _ = (kOpt * (a + b - 1)) * (m + n - 1) := by ring
      exact Nat.le_of_mul_le_mul_right hchain hd_pos
  · -- Attainment at S = Finset.univ
    have hcard_univ : (Finset.univ : Finset (Fin m ⊕ Fin n)).card = m + n := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have huniv_mem : (Finset.univ : Finset (Fin m ⊕ Fin n)) ∈
        (Finset.univ : Finset (Finset (Fin m ⊕ Fin n))).filter (fun S => 2 ≤ S.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcard_univ]; omega⟩
    have hle_sup :
        ((inducedEdgeFinset (completeBipartiteGraph (Fin m) (Fin n)) Finset.univ).card +
          (Finset.univ : Finset (Fin m ⊕ Fin n)).card - 2) /
          ((Finset.univ : Finset (Fin m ⊕ Fin n)).card - 1) ≤
        graphArboricity (completeBipartiteGraph (Fin m) (Fin n)) :=
      Finset.le_sup (f := fun S : Finset (Fin m ⊕ Fin n) =>
        ((inducedEdgeFinset (completeBipartiteGraph (Fin m) (Fin n)) S).card + S.card - 2) /
          (S.card - 1))
        huniv_mem
    have hL_univ : (Finset.univ : Finset (Fin m ⊕ Fin n)).toLeft = Finset.univ := by
      ext i; simp only [Finset.mem_toLeft, Finset.mem_univ]
    have hR_univ : (Finset.univ : Finset (Fin m ⊕ Fin n)).toRight = Finset.univ := by
      ext j; simp only [Finset.mem_toRight, Finset.mem_univ]
    rw [hbip_edges Finset.univ, hL_univ, hR_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin, hcard_univ, ← Nat.add_assoc] at hle_sup
    exact hle_sup

/-- Planar-density arboricity bound: any finite simple graph `G` satisfying
`(inducedEdgeFinset G S).card ≤ 3 * S.card - 6` for every `S : Finset V` with `3 ≤ S.card` has
`graphArboricity G ≤ 3`. -/
theorem graphArboricity_le_three_of_planar_density {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : ∀ S : Finset V, 3 ≤ S.card → (inducedEdgeFinset G S).card ≤ 3 * S.card - 6) :
    graphArboricity G ≤ 3 := by
  rw [graphArboricity_le_iff, nash_williams_arboricity_iff]
  intro S hS2
  by_cases hS3 : 3 ≤ S.card
  · have hp := hplanar S hS3
    omega
  · have hS_eq2 : S.card = 2 := by omega
    obtain ⟨u, w, hne, rfl⟩ := Finset.card_eq_two.mp hS_eq2
    have hsub : inducedEdgeFinset G {u, w} ⊆ {s(u, w)} := by
      intro e
      induction e using Sym2.ind with
      | _ x y =>
        intro he
        rcases mem_inducedEdgeFinset.mp he with ⟨heG, hall⟩
        have hxy : x ≠ y := (SimpleGraph.mem_edgeFinset.mp heG).ne
        have hx := hall x (Sym2.mem_mk_left x y)
        have hy := hall y (Sym2.mem_mk_right x y)
        rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rw [Finset.mem_singleton]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hxy
    have hle1 : (inducedEdgeFinset G {u, w}).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    rw [Finset.card_pair hne]
    omega

end Cslib.Combinatorics.MatroidDuality
