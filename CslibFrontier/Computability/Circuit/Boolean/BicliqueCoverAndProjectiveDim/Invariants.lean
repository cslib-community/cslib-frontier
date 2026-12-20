/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.Slice
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Combinatorics.RectangleFreeMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
import CslibFrontier.Tactic.FinIndex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Extremal Matrix Invariants: Biclique Covers, Star Covers, and Projective Dimension

This module defines pure extremal-graph and linear-algebraic complexity measures on finite Boolean
matrices together with their core Zarankiewicz rectangle/co-biclique bounds, general counting
upper bounds, and the bipartite truth-table bridge to Boolean functions and languages.

## Main definitions

* `Cslib.maxRowWeight`, `Cslib.maxColWeight`: maximum row and column `true`-weights of a finite
  Boolean matrix.
* `Cslib.IsBicliqueCover`, `Cslib.bicliqueCoverNumber`: monochromatic biclique covers and the
  biclique cover number `bc(A)` [Jukna2012].
* `Cslib.CoBicliqueClause`, `Cslib.IsBipartiteStarCover`, `Cslib.bipartiteStarCoverCost`:
  two-level union-of-intersections co-biclique / star covers and cost `sc₂(A)`
  [PudlakRodlSavicky1988], [Jukna2006].
* `Cslib.IsBipartiteProjRep`, `Cslib.bipartiteProjDim`: Pudlák–Rödl subspace-intersection
  representations and bipartite projective dimension `pd_K(A)` over a division ring `K`
  [PudlakRodl1992].
* `Cslib.Circuits.Boolean.splitMatrix`, `Cslib.Circuits.Boolean.languageOfBipartiteFamily`:
  bipartite truth-table matrix of a Boolean function and all-length language of a bipartite matrix
  family.

## Main results

* `Cslib.card_mul_le_max_deg_of_allTrue`: elementary `K_{s+1,t+1}`-free degree bound for a single
  monochromatic rectangle.
* `Cslib.boolMatrixWeight_le_three_pow_cobiclique_of_bipartiteFree` and
  `Cslib.boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree`: the `3 ^ d` degree-aware and
  `2 ^ d` global-cardinality co-biclique atom-partition bounds [PudlakRodlSavicky1988],
  [Jukna2012].
* `Cslib.two_pow_sq_le_of_forall_bipartiteStarCoverCost_le`: general counting inequality for
  two-level star covers [PudlakRodlSavicky1988].
* `Cslib.two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le`: general counting inequality for
  `ZMod 2` projective dimension [PudlakRodl1992].

## Implementation notes

* The three minimization invariants (`bicliqueCoverNumber`, `bipartiteStarCoverCost`,
  `bipartiteProjDim`) are defined via `Nat.find` on a row-finite matrix `[Finite U]` (witnessed by
  row stars or coordinate subspaces), with paired `_le_of_...` and `exists_...` interface lemmas so
  callers never unfold `Nat.find`.
* `two_pow_sq_le_of_forall_bipartiteStarCoverCost_le` encodes a two-level star cover as a flat
  sequence of `StarCodeEntry N` instructions decoded through a named `StarDecodeState`, keeping all
  encoding details private and avoiding nested tuple projections.
* `two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le` factors out dimension monotonicity of
  projective representations (`exists_isBipartiteProjRep_of_le`) and finite-dimensional spanning
  tuples (`exists_span_range_eq`) over any division ring `K`.

## References

* [S. Jukna, *On graph complexity*][Jukna2006]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [P. Pudlák, V. Rödl, *A combinatorial approach to complexity*][PudlakRodl1992]
* [P. Pudlák, V. Rödl, P. Savický, *Graph complexity*][PudlakRodlSavicky1988]
-/

public section

namespace Cslib

open Finset

/-! ### Section 1: Monochromatic biclique covers and co-biclique atom bounds -/

section BicliqueCovers

variable {U V : Type*}

/-- Maximum number of `true` entries in any row of a finite Boolean matrix `A`. -/
@[expose] def maxRowWeight [Fintype U] [Fintype V] (A : Matrix U V Bool) : ℕ :=
  univ.sup fun u : U => #(univ.filter fun v : V => A u v = true)

/-- Maximum number of `true` entries in any column of a finite Boolean matrix `A`. -/
@[expose] def maxColWeight [Fintype U] [Fintype V] (A : Matrix U V Bool) : ℕ :=
  univ.sup fun v : V => #(univ.filter fun u : U => A u v = true)

/-- A family of `k` combinatorial rectangles `X i × Y i` forms a *monochromatic biclique cover* of
`A : Matrix U V Bool` when every rectangle lies in `A⁻¹(true)` and their union covers all `true`
entries of `A` [Jukna2012]. -/
structure IsBicliqueCover (A : Matrix U V Bool) {k : ℕ}
    (X : Fin k → Set U) (Y : Fin k → Set V) : Prop where
  /-- Every rectangle `X i × Y i` lies inside `A⁻¹(true)`. -/
  monochromatic : ∀ i u v, u ∈ X i → v ∈ Y i → A u v = true
  /-- Every `true` entry of `A` belongs to some rectangle `X i × Y i`. -/
  covers : ∀ u v, A u v = true → ∃ i, u ∈ X i ∧ v ∈ Y i

private theorem isBicliqueCover_rowStars [Fintype U] (A : Matrix U V Bool) :
    IsBicliqueCover A
      (fun i : Fin (Fintype.card U) => {(Fintype.equivFin U).symm i})
      (fun i : Fin (Fintype.card U) => {v : V | A ((Fintype.equivFin U).symm i) v = true}) where
  monochromatic _ _ _ hu hv := hu ▸ hv
  covers u _ huv := ⟨Fintype.equivFin U u, by simp, by simpa using huv⟩

private theorem exists_isBicliqueCover [Finite U] (A : Matrix U V Bool) :
    ∃ k : ℕ, ∃ (X : Fin k → Set U) (Y : Fin k → Set V), IsBicliqueCover A X Y := by
  let _ := Fintype.ofFinite U
  exact ⟨Fintype.card U, _, _, isBicliqueCover_rowStars A⟩

/-- The *biclique cover number* `bc(A)` of a row-finite Boolean matrix `A`: the minimum `k : ℕ`
admitting a monochromatic biclique cover of `A` by `k` rectangles [Jukna2012]. -/
noncomputable def bicliqueCoverNumber [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBicliqueCover A)

/-- Any monochromatic biclique cover of `A` of size `k` bounds `bicliqueCoverNumber A ≤ k`. -/
theorem bicliqueCoverNumber_le_of_isBicliqueCover [Finite U]
    {A : Matrix U V Bool} {k : ℕ} {X : Fin k → Set U} {Y : Fin k → Set V}
    (hcov : IsBicliqueCover A X Y) : bicliqueCoverNumber A ≤ k :=
  open scoped Classical in
  Nat.find_min' (exists_isBicliqueCover A) ⟨X, Y, hcov⟩

/-- `bicliqueCoverNumber A` is attained by a monochromatic biclique cover of `A`. -/
theorem exists_isBicliqueCover_bicliqueCoverNumber [Finite U] (A : Matrix U V Bool) :
    ∃ (X : Fin (bicliqueCoverNumber A) → Set U) (Y : Fin (bicliqueCoverNumber A) → Set V),
      IsBicliqueCover A X Y :=
  open scoped Classical in
  Nat.find_spec (exists_isBicliqueCover A)

/-- Every `U × V` Boolean matrix is covered by at most `min (Fintype.card U) (Fintype.card V)`
row or column stars. -/
theorem bicliqueCoverNumber_le_min_card [Fintype U] [Fintype V] (A : Matrix U V Bool) :
    bicliqueCoverNumber A ≤ min (Fintype.card U) (Fintype.card V) :=
  le_min (bicliqueCoverNumber_le_of_isBicliqueCover (isBicliqueCover_rowStars A))
    (bicliqueCoverNumber_le_of_isBicliqueCover
      (X := fun j => {u | A u ((Fintype.equivFin V).symm j) = true})
      (Y := fun j => {(Fintype.equivFin V).symm j})
      ⟨fun _ _ _ hu hv => hv ▸ hu,
        fun _ v huv => ⟨Fintype.equivFin V v, by simpa using huv, by simp⟩⟩)

private lemma le_or_le_of_allTrue {s t : ℕ} {A : Matrix U V Bool}
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true))
    {X : Finset U} {Y : Finset V} (hrect : ∀ u ∈ X, ∀ v ∈ Y, A u v = true) :
    #X ≤ s ∨ #Y ≤ t := by
  by_contra h
  push Not at h
  obtain ⟨I, hIX, hIs⟩ := exists_subset_card_eq h.1
  obtain ⟨J, hJY, hJt⟩ := exists_subset_card_eq h.2
  exact hfree I J hIs hJt fun u hu v hv => hrect u (hIX hu) v (hJY hv)

/-- Core Zarankiewicz bound on a single monochromatic rectangle `X ×ˢ Y` in a `K_{s+1,t+1}`-free
Boolean matrix `A`. -/
theorem card_mul_le_max_deg_of_allTrue [Fintype U] [Fintype V]
    (A : Matrix U V Bool) {s t : ℕ}
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true))
    (X : Finset U) (Y : Finset V) (hrect : ∀ u ∈ X, ∀ v ∈ Y, A u v = true) :
    #X * #Y ≤ max (s * maxRowWeight A) (t * maxColWeight A) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  rcases le_or_le_of_allTrue hfree hrect with hX | hY
  · exact (Nat.mul_le_mul hX
      ((card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, hrect u₀ hu₀ v hv⟩).trans
        (le_sup (f := fun u => #(univ.filter fun v => A u v = true)) (mem_univ u₀)))).trans
      (le_max_left _ _)
  · exact (mul_comm t _ ▸ Nat.mul_le_mul
      ((card_le_card fun u hu => mem_filter.mpr ⟨mem_univ u, hrect u hu v₀ hv₀⟩).trans
        (le_sup (f := fun v => #(univ.filter fun u => A u v = true)) (mem_univ v₀))) hY).trans
      (le_max_right _ _)

private lemma card_biUnion_filter_card_le {W : Type*} [DecidableEq W] {d : ℕ}
    (part : (Fin d → Bool) → Finset W) (r : ℕ) :
    #((univ.filter fun a : Fin d → Bool => #(part a) ≤ r).biUnion part) ≤ 2 ^ d * r := by
  refine card_biUnion_le.trans ((sum_le_sum fun a ha => (mem_filter.mp ha).2).trans ?_)
  simpa [sum_const] using
    Nat.mul_le_mul_right r (card_le_univ (univ.filter fun a : Fin d → Bool => #(part a) ≤ r))

/-- Number of coordinatewise-disjoint pairs of `d`-bit Boolean vectors equals `3 ^ d`. -/
private lemma card_disjointBoolFunPairs (d : ℕ) :
    #(univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) =>
      ∀ i : Fin d, ¬ (p.1 i = true ∧ p.2 i = true)) = 3 ^ d := by
  let e : {p : (Fin d → Bool) × (Fin d → Bool) // ∀ i, ¬ (p.1 i = true ∧ p.2 i = true)} ≃
      (Fin d → {q : Bool × Bool // ¬ (q.1 = true ∧ q.2 = true)}) :=
    { toFun := fun ⟨p, hp⟩ i => ⟨(p.1 i, p.2 i), hp i⟩
      invFun := fun f => ⟨(fun i => (f i).val.1, fun i => (f i).val.2), fun i => (f i).property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card {q : Bool × Bool // ¬ (q.1 = true ∧ q.2 = true)} = 3 by decide]

/-- Boolean-atom signatures from a co-biclique cover of `H ≤ A`: every `true` entry of `H` maps to
a coordinatewise-disjoint pair of `d`-bit vectors, and every disjoint pair yields an all-`true`
rectangle in `A`. -/
private theorem exists_cobiclique_atom_signatures [Finite U]
    (A H : Matrix U V Bool) {d : ℕ}
    (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d) :
    ∃ (atomU : U → Fin d → Bool) (atomV : V → Fin d → Bool),
      (∀ u v, H u v = true → ∀ i : Fin d, ¬ (atomU u i = true ∧ atomV v i = true)) ∧
      (∀ a b : Fin d → Bool, (∀ i : Fin d, ¬ (a i = true ∧ b i = true)) →
        ∀ u v, atomU u = a → atomV v = b → A u v = true) := by
  classical
  obtain ⟨X₀, Y₀, hcov₀⟩ := exists_isBicliqueCover_bicliqueCoverNumber (H.map (!·))
  let k := bicliqueCoverNumber (H.map (!·))
  refine ⟨fun u i => if h : i.val < k then decide (u ∈ X₀ ⟨i.val, h⟩) else false,
    fun v i => if h : i.val < k then decide (v ∈ Y₀ ⟨i.val, h⟩) else false, ?_, ?_⟩
  · intro u v hH i ⟨ha, hb⟩
    dsimp only at ha hb
    split_ifs at ha hb with hi
    simpa [hH] using
      hcov₀.monochromatic ⟨i.val, hi⟩ u v (of_decide_eq_true ha) (of_decide_eq_true hb)
  · rintro a b hdisj u v rfl rfl
    refine hHA u v (by_contra fun hH => ?_)
    obtain ⟨i₀, hu₀, hv₀⟩ := hcov₀.covers u v (by simp [Bool.eq_false_iff.mpr hH])
    exact hdisj ⟨i₀.val, i₀.isLt.trans_le hbc⟩
      ⟨by simp [k, i₀.isLt, hu₀], by simp [k, i₀.isLt, hv₀]⟩

/-- Degree-aware `3 ^ d` co-biclique atom-partition bound for `K_{s+1,t+1}`-free matrices
[PudlakRodlSavicky1988], [Jukna2012]. -/
theorem boolMatrixWeight_le_three_pow_cobiclique_of_bipartiteFree
    [Fintype U] [Fintype V] (A H : Matrix U V Bool) {s t d : ℕ}
    (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight H ≤
      3 ^ d * max (s * maxRowWeight A) (t * maxColWeight A) := by
  classical
  obtain ⟨atomU, atomV, hdisj_of_H, hA_of_disj⟩ := exists_cobiclique_atom_signatures A H hHA hbc
  let partU a := univ.filter fun u => atomU u = a
  let partV b := univ.filter fun v => atomV v = b
  let validPairs := univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) =>
    ∀ i : Fin d, ¬ (p.1 i = true ∧ p.2 i = true)
  have hcover : (univ.filter fun p : U × V => H p.1 p.2 = true) ⊆
      validPairs.biUnion fun p => partU p.1 ×ˢ partV p.2 := fun ⟨u, v⟩ hp =>
    mem_biUnion.mpr ⟨(atomU u, atomV v),
      mem_filter.mpr ⟨mem_univ _, hdisj_of_H u v (mem_filter.mp hp).2⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ u, rfl⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩⟩
  refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun p hp => ?_).trans
    (by rw [sum_const, card_disjointBoolFunPairs, smul_eq_mul])
  rw [card_product]
  exact card_mul_le_max_deg_of_allTrue A hfree (partU p.1) (partV p.2) fun u hu v hv =>
    hA_of_disj p.1 p.2 (mem_filter.mp hp).2 u v (mem_filter.mp hu).2 (mem_filter.mp hv).2

/-- Global-cardinality `2 ^ d` co-biclique atom-partition bound for `K_{s+1,t+1}`-free matrices
[PudlakRodlSavicky1988], [Jukna2012]. -/
theorem boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree
    [Fintype U] [Fintype V] (A H : Matrix U V Bool) {s t d : ℕ}
    (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight H ≤
      2 ^ d * (s * Fintype.card V + t * Fintype.card U) := by
  classical
  obtain ⟨atomU, atomV, hdisj_of_H, hA_of_disj⟩ := exists_cobiclique_atom_signatures A H hHA hbc
  let partU a := univ.filter fun u => atomU u = a
  let partV b := univ.filter fun v => atomV v = b
  let smallU := (univ.filter fun a => #(partU a) ≤ s).biUnion partU
  let smallV := (univ.filter fun b => #(partV b) ≤ t).biUnion partV
  have hcover : (univ.filter fun p : U × V => H p.1 p.2 = true) ⊆
      (smallU ×ˢ univ) ∪ (univ ×ˢ smallV) := by
    rintro ⟨u, v⟩ hp
    rcases le_or_le_of_allTrue hfree (X := partU (atomU u)) (Y := partV (atomV v))
        (fun u' hu' v' hv' => hA_of_disj _ _ (hdisj_of_H u v (mem_filter.mp hp).2) u' v'
          (mem_filter.mp hu').2 (mem_filter.mp hv').2) with hU | hV
    · exact mem_union_left _
        (mem_product.mpr ⟨mem_biUnion.mpr ⟨atomU u, by simp [hU], by simp [partU]⟩, mem_univ v⟩)
    · exact mem_union_right _
        (mem_product.mpr ⟨mem_univ u, mem_biUnion.mpr ⟨atomV v, by simp [hV], by simp [partV]⟩⟩)
  have hle : boolMatrixWeight H ≤ #smallU * Fintype.card V + Fintype.card U * #smallV := by
    simpa [boolMatrixWeight, card_product] using (card_le_card hcover).trans (card_union_le _ _)
  exact (hle.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (card_biUnion_filter_card_le partU s))
    (Nat.mul_le_mul_left _ (card_biUnion_filter_card_le partV t)))).trans_eq (by ring)

end BicliqueCovers

/-! ### Section 2: Bipartite two-level star covers and general counting bound -/

section StarCovers

variable {U V : Type*}

/-- A single *co-biclique* `(rowSet × V) ∪ (U × colSet)` on `U × V` [PudlakRodlSavicky1988],
[Jukna2006]. -/
structure CoBicliqueClause (U V : Type*) where
  /-- Covered subset of left vertices `U`. -/
  rowSet : Set U
  /-- Covered subset of right vertices `V`. -/
  colSet : Set V

/-- Two-level union-of-intersections co-biclique cover of `A : Matrix U V Bool`. -/
@[expose] def IsBipartiteStarCover (A : Matrix U V Bool)
    (terms : List (List (CoBicliqueClause U V))) : Prop :=
  ∀ u v, A u v = true ↔ ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet

private theorem exists_isBipartiteStarCover [Finite U] (A : Matrix U V Bool) :
    ∃ cost : ℕ, ∃ terms : List (List (CoBicliqueClause U V)),
      IsBipartiteStarCover A terms ∧ (terms.map fun t => 1 + t.length).sum ≤ cost := by
  classical
  let _ := Fintype.ofFinite U
  let terms : List (List (CoBicliqueClause U V)) :=
    (univ : Finset U).toList.map fun u => [⟨{u}, ∅⟩, ⟨∅, {v | A u v = true}⟩]
  refine ⟨_, terms, fun u v => ?_, le_rfl⟩
  simp [terms]

/-- Pure bipartite two-level co-biclique / star cover cost `sc₂(A)` on a row-finite Boolean matrix
`A` [PudlakRodlSavicky1988], [Jukna2006]: minimum of `∑_{t ∈ terms} (1 + t.length)` over all
two-level co-biclique covers `terms` of `A`. -/
noncomputable def bipartiteStarCoverCost [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBipartiteStarCover A)

/-- Any two-level co-biclique cover `terms` of `A` bounds `bipartiteStarCoverCost A`. -/
theorem bipartiteStarCoverCost_le_of_isBipartiteStarCover [Finite U]
    {A : Matrix U V Bool} {terms : List (List (CoBicliqueClause U V))}
    (hcov : IsBipartiteStarCover A terms) :
    bipartiteStarCoverCost A ≤ (terms.map fun t => 1 + t.length).sum :=
  open scoped Classical in
  Nat.find_min' (exists_isBipartiteStarCover A) ⟨terms, hcov, le_rfl⟩

/-- `bipartiteStarCoverCost A` is attained by a two-level co-biclique cover of `A`. -/
theorem exists_isBipartiteStarCover_bipartiteStarCoverCost [Finite U] (A : Matrix U V Bool) :
    ∃ terms : List (List (CoBicliqueClause U V)),
      IsBipartiteStarCover A terms ∧
      (terms.map fun t => 1 + t.length).sum ≤ bipartiteStarCoverCost A :=
  open scoped Classical in
  Nat.find_spec (exists_isBipartiteStarCover A)

section StarCoverCounting

/-- Running state of the sequential co-biclique star-cover decoder: `acc` records whether a prior
term accepted `(u, v)`, `inTerm` records whether a term is open, and `cur` tracks whether every
clause read so far in the open term covers `(u, v)`. -/
private structure StarDecodeState where
  acc : Bool
  inTerm : Bool
  cur : Bool

/-- Whether the decoder state accepts `(u, v)` once the instruction stream ends. -/
private def StarDecodeState.accept (st : StarDecodeState) : Bool :=
  st.acc || (st.inTerm && st.cur)

/-- One instruction in a flat star-cover encoding: either a term delimiter (`isNewTerm = true`) or
a single co-biclique clause `(rowSet, colSet)` (`isNewTerm = false`). -/
private structure StarCodeEntry (N : ℕ) where
  rowSet : Finset (Fin N)
  colSet : Finset (Fin N)
  isNewTerm : Bool

private def starCodeEntryEquiv (N : ℕ) :
    StarCodeEntry N ≃ Finset (Fin N) × Finset (Fin N) × Bool where
  toFun e := (e.rowSet, e.colSet, e.isNewTerm)
  invFun := fun (r, c, b) => ⟨r, c, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def starDecodeStep {N : ℕ} (u v : Fin N) (st : StarDecodeState)
    (inst : StarCodeEntry N) : StarDecodeState :=
  if inst.isNewTerm then
    ⟨st.accept, true, true⟩
  else
    ⟨st.acc, st.inTerm, st.cur && decide (u ∈ inst.rowSet ∨ v ∈ inst.colSet)⟩

private noncomputable def starEncodeClause {N : ℕ}
    (c : CoBicliqueClause (Fin N) (Fin N)) : StarCodeEntry N :=
  open scoped Classical in
  ⟨univ.filter (· ∈ c.rowSet), univ.filter (· ∈ c.colSet), false⟩

private noncomputable def starEncodeTerms {N : ℕ}
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) : List (StarCodeEntry N) :=
  terms.flatMap fun t => ⟨∅, ∅, true⟩ :: t.map starEncodeClause

private theorem length_starEncodeTerms {N : ℕ}
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) :
    (starEncodeTerms terms).length = (terms.map fun t => 1 + t.length).sum := by
  simp [starEncodeTerms, List.length_flatMap, Nat.add_comm]

open scoped Classical in
private theorem foldl_starDecode_clauseList {N : ℕ} (u v : Fin N) (acc : Bool)
    (t : List (CoBicliqueClause (Fin N) (Fin N))) (cur : Bool) :
    (t.map starEncodeClause).foldl (starDecodeStep u v) ⟨acc, true, cur⟩ =
      ⟨acc, true, cur && decide (∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet)⟩ := by
  induction t generalizing cur with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, starDecodeStep, starEncodeClause,
      Bool.false_eq_true, ↓reduceIte, ih, StarDecodeState.mk.injEq, true_and]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, mem_filter, mem_univ, true_and,
      List.mem_cons, forall_eq_or_imp]
    tauto

open scoped Classical in
private theorem eval_foldl_starEncodeTerms_iff {N : ℕ} (u v : Fin N)
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) :
    ((starEncodeTerms terms).foldl (starDecodeStep u v) ⟨false, false, false⟩).accept = true ↔
      ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet := by
  suffices ∀ st : StarDecodeState,
      ((starEncodeTerms terms).foldl (starDecodeStep u v) st).accept = true ↔
        (st.accept = true ∨ ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet) by
    simpa [StarDecodeState.accept] using this ⟨false, false, false⟩
  induction terms with
  | nil => exact fun st => by simp [starEncodeTerms]
  | cons t ts ih =>
    intro st
    rw [show starEncodeTerms (t :: ts) =
          (⟨∅, ∅, true⟩ :: t.map starEncodeClause) ++ starEncodeTerms ts
        from rfl, List.foldl_append, List.foldl_cons,
      show starDecodeStep u v st ⟨∅, ∅, true⟩ = ⟨st.accept, true, true⟩ from rfl,
      foldl_starDecode_clauseList, ih]
    simp only [StarDecodeState.accept, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, exists_eq_or_imp]
    tauto

private theorem foldl_starDecode_replicate_noop {N : ℕ} (u v : Fin N) (k : ℕ)
    (st : StarDecodeState) :
    (List.replicate k (⟨univ, univ, false⟩ : StarCodeEntry N)).foldl (starDecodeStep u v) st =
      st := by
  cases st
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, starDecodeStep] using ih

end StarCoverCounting

/-- General counting inequality for two-level star covers [PudlakRodlSavicky1988]: if every
`N × N` Boolean matrix has `bipartiteStarCoverCost A ≤ C`, then
`2 ^ (N * N) ≤ 2 ^ ((2 * N + 1) * C)`. -/
theorem two_pow_sq_le_of_forall_bipartiteStarCoverCost_le {N C : ℕ}
    (hC : ∀ A : Matrix (Fin N) (Fin N) Bool, bipartiteStarCoverCost A ≤ C) :
    2 ^ (N * N) ≤ 2 ^ ((2 * N + 1) * C) := by
  classical
  let _ : Fintype (StarCodeEntry N) := Fintype.ofEquiv _ (starCodeEntryEquiv N).symm
  let decode : (Fin C → StarCodeEntry N) → Matrix (Fin N) (Fin N) Bool := fun code =>
    Matrix.of fun u v =>
      ((List.ofFn code).foldl (starDecodeStep u v) ⟨false, false, false⟩).accept
  have hsurj : Function.Surjective decode := fun A => by
    obtain ⟨terms, hcov, hlen⟩ := exists_isBipartiteStarCover_bipartiteStarCoverCost A
    let l := starEncodeTerms terms ++
      List.replicate (C - (starEncodeTerms terms).length) ⟨univ, univ, false⟩
    have hl : l.length = C := by
      simpa [l, length_starEncodeTerms] using Nat.add_sub_of_le (hlen.trans (hC A))
    refine ⟨fun i => l[i.val]'(by omega), Matrix.ext fun u v => ?_⟩
    have hlist : List.ofFn (fun i : Fin C => l[i.val]'(by omega)) = l :=
      List.ext_getElem (by simp [hl]) fun _ _ _ => List.getElem_ofFn _
    rw [Bool.eq_iff_iff]
    simp only [decode, Matrix.of_apply, hlist, l, List.foldl_append,
      foldl_starDecode_replicate_noop]
    exact (eval_foldl_starEncodeTerms_iff u v terms).trans (hcov u v).symm
  have hcard_entry : Fintype.card (StarCodeEntry N) = 2 ^ (2 * N + 1) := by
    rw [Fintype.card_congr (starCodeEntryEquiv N)]
    simp [← pow_add, ← pow_succ, two_mul, add_assoc]
  have hle := Fintype.card_le_of_surjective decode hsurj
  change Fintype.card (Fin N → Fin N → Bool) ≤ _ at hle
  simpa [hcard_entry, ← pow_mul] using hle

end StarCovers

/-! ### Section 3: Pudlák–Rödl bipartite projective dimension -/

section ProjectiveDim

variable {U V : Type*}

/-- Subspace-intersection representation of `A : Matrix U V Bool` in `K ^ d` [PudlakRodl1992]:
`A u v = true` iff `L u ⊓ R v ≠ ⊥`. -/
@[expose] def IsBipartiteProjRep (K : Type*) [DivisionRing K]
    (A : Matrix U V Bool) (d : ℕ)
    (L : U → Submodule K (Fin d → K)) (R : V → Submodule K (Fin d → K)) : Prop :=
  ∀ u v, A u v = true ↔ L u ⊓ R v ≠ ⊥

private theorem exists_projRep_card_left (K : Type*) [DivisionRing K]
    [Fintype U] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (Fintype.card U) → K))
      (R : V → Submodule K (Fin (Fintype.card U) → K)),
      IsBipartiteProjRep K A (Fintype.card U) L R := by
  classical
  let e := Fintype.equivFin U
  refine ⟨fun u => Submodule.span K {Pi.single (e u) (1 : K)},
    fun v => { carrier := {w | ∀ u, A u v = false → w (e u) = 0}
               add_mem' := fun ha hb u hu => by simp [ha u hu, hb u hu]
               zero_mem' := fun _ _ => rfl
               smul_mem' := fun _ _ hx u hu => by simp [hx u hu] },
    fun u v => ⟨fun huv hbot => ?_, fun hne => ?_⟩⟩
  · let x : Fin (Fintype.card U) → K := Pi.single (e u) (1 : K)
    have hmem : x ∈ (⊥ : Submodule K (Fin (Fintype.card U) → K)) := hbot ▸
      ⟨Submodule.subset_span rfl, fun u' hu' =>
        Pi.single_eq_of_ne (fun h => by simp [e.injective h, huv] at hu') _⟩
    simpa [x] using congrFun ((Submodule.mem_bot K).mp hmem) (e u)
  · obtain ⟨z, ⟨hzL, hzR⟩, hzne⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzL
    by_contra hfalse
    exact hzne (by simp [show c = 0 by simpa using hzR u (Bool.eq_false_iff.mpr hfalse)])

private theorem exists_isBipartiteProjRep (K : Type*) [DivisionRing K]
    [Finite U] (A : Matrix U V Bool) :
    ∃ d : ℕ, ∃ (L : U → Submodule K (Fin d → K)) (R : V → Submodule K (Fin d → K)),
      IsBipartiteProjRep K A d L R := by
  let _ := Fintype.ofFinite U
  exact ⟨Fintype.card U, exists_projRep_card_left K A⟩

/-- **Pudlák–Rödl bipartite projective dimension** `pd_K(A)` of a row-finite Boolean matrix `A` over
a division ring `K` [PudlakRodl1992]: the minimum ambient dimension `d` admitting subspaces
`L : U → Submodule K (Fin d → K)` and `R : V → Submodule K (Fin d → K)` with
`A u v = true ↔ L u ⊓ R v ≠ ⊥`. -/
noncomputable def bipartiteProjDim (K : Type*) [DivisionRing K]
    [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBipartiteProjRep K A)

/-- Any subspace-intersection representation of `A` in `K ^ d` bounds `bipartiteProjDim K A ≤ d`. -/
theorem bipartiteProjDim_le_of_isBipartiteProjRep {K : Type*} [DivisionRing K]
    [Finite U] {A : Matrix U V Bool} {d : ℕ}
    {L : U → Submodule K (Fin d → K)} {R : V → Submodule K (Fin d → K)}
    (hrep : IsBipartiteProjRep K A d L R) : bipartiteProjDim K A ≤ d :=
  open scoped Classical in
  Nat.find_min' (exists_isBipartiteProjRep K A) ⟨L, R, hrep⟩

/-- `bipartiteProjDim K A` is attained by a subspace-intersection representation of `A`. -/
theorem exists_isBipartiteProjRep_bipartiteProjDim (K : Type*) [DivisionRing K]
    [Finite U] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (bipartiteProjDim K A) → K))
      (R : V → Submodule K (Fin (bipartiteProjDim K A) → K)),
      IsBipartiteProjRep K A (bipartiteProjDim K A) L R :=
  open scoped Classical in
  Nat.find_spec (exists_isBipartiteProjRep K A)

/-- Trivial coordinate-subspace ceiling: over every division ring `K`,
`bipartiteProjDim K A ≤ min (Fintype.card U) (Fintype.card V)`. -/
theorem bipartiteProjDim_le_min_card (K : Type*) [DivisionRing K]
    [Fintype U] [Fintype V] (A : Matrix U V Bool) :
    bipartiteProjDim K A ≤ min (Fintype.card U) (Fintype.card V) := by
  obtain ⟨L₁, R₁, h₁⟩ := exists_projRep_card_left K A
  obtain ⟨R₂, L₂, h₂⟩ := exists_projRep_card_left K A.transpose
  exact le_min (bipartiteProjDim_le_of_isBipartiteProjRep h₁)
    (bipartiteProjDim_le_of_isBipartiteProjRep (L := L₂) (R := R₂) fun u v => by
      rw [← Matrix.transpose_apply A v u, h₂ v u, inf_comm])

/-- Every subspace of `K ^ D` over a division ring `K` is spanned by a `D`-tuple of vectors. -/
private theorem exists_span_range_eq (K : Type*) [DivisionRing K] {D : ℕ}
    (S : Submodule K (Fin D → K)) :
    ∃ b : Fin D → Fin D → K, S = Submodule.span K (Set.range b) := by
  have hr : Module.finrank K S ≤ D := (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun K)
  let B := Module.finBasis K S
  refine ⟨fun i => if h : i.val < Module.finrank K S then (B ⟨i.val, h⟩).val else 0,
    le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · have hS : Submodule.span K (Set.range (S.subtype ∘ B)) = S := by
      rw [Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    exact hS.ge.trans (Submodule.span_mono fun _ ⟨j, hj⟩ =>
      ⟨⟨j.val, j.isLt.trans_le hr⟩, by simpa [j.isLt] using hj⟩)
  · rintro _ ⟨i, rfl⟩
    dsimp only
    split_ifs with h
    · exact (B ⟨i.val, h⟩).property
    · exact S.zero_mem

/-- Monotonicity of projective representations in ambient dimension: any `d`-dimensional
representation embeds into `K ^ D` whenever `d ≤ D`. -/
private theorem exists_isBipartiteProjRep_of_le (K : Type*) [DivisionRing K]
    {A : Matrix U V Bool} {d D : ℕ} (hdD : d ≤ D)
    {L₀ : U → Submodule K (Fin d → K)} {R₀ : V → Submodule K (Fin d → K)}
    (hrep₀ : IsBipartiteProjRep K A d L₀ R₀) :
    ∃ (L : U → Submodule K (Fin D → K)) (R : V → Submodule K (Fin D → K)),
      IsBipartiteProjRep K A D L R := by
  let ι : (Fin d → K) →ₗ[K] (Fin D → K) :=
    { toFun := fun w i => if h : i.val < d then w ⟨i.val, h⟩ else 0
      map_add' := fun _ _ => funext fun i => by by_cases h : i.val < d <;> simp [h]
      map_smul' := fun _ _ => funext fun i => by by_cases h : i.val < d <;> simp [h] }
  have hι : Function.Injective ι := fun x y hxy => funext fun j => by
    simpa [ι, j.isLt] using congrFun hxy ⟨j.val, j.isLt.trans_le hdD⟩
  refine ⟨fun u => (L₀ u).map ι, fun v => (R₀ v).map ι, fun u v => ?_⟩
  simp only [hrep₀ u v, ← Submodule.map_inf ι hι, ne_eq, Submodule.eq_bot_iff,
    Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    map_eq_zero_iff ι hι]

/-- General counting inequality for `bipartiteProjDim` over `ZMod 2` [PudlakRodl1992]: if every
`N × N` Boolean matrix has `bipartiteProjDim (ZMod 2) A ≤ D`, then
`2 ^ (N * N) ≤ 2 ^ (2 * N * (D * D))`. -/
theorem two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le {N D : ℕ}
    (hD : ∀ A : Matrix (Fin N) (Fin N) Bool, bipartiteProjDim (ZMod 2) A ≤ D) :
    2 ^ (N * N) ≤ 2 ^ (2 * N * (D * D)) := by
  classical
  let Gen := (Fin N → Fin D → Fin D → ZMod 2) × (Fin N → Fin D → Fin D → ZMod 2)
  let decode : Gen → Matrix (Fin N) (Fin N) Bool := fun g =>
    Matrix.of fun u v => decide (Submodule.span (ZMod 2) (Set.range (g.1 u)) ⊓
      Submodule.span (ZMod 2) (Set.range (g.2 v)) ≠ ⊥)
  have hsurj : Function.Surjective decode := fun A => by
    obtain ⟨L₀, R₀, hrep₀⟩ := exists_isBipartiteProjRep_bipartiteProjDim (ZMod 2) A
    obtain ⟨L, R, hrep⟩ := exists_isBipartiteProjRep_of_le (ZMod 2) (hD A) hrep₀
    choose bL hbL using fun u => exists_span_range_eq (ZMod 2) (L u)
    choose bR hbR using fun v => exists_span_range_eq (ZMod 2) (R v)
    exact ⟨(bL, bR), Matrix.ext fun u v => by
      rw [Bool.eq_iff_iff]
      simp only [decode, Matrix.of_apply, ← hbL u, ← hbR v, decide_eq_true_eq]
      exact (hrep u v).symm⟩
  have hle := Fintype.card_le_of_surjective decode hsurj
  change Fintype.card (Fin N → Fin N → Bool) ≤ _ at hle
  simp only [Gen, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ZMod.card, ← pow_mul, ← pow_add] at hle
  exact hle.trans_eq (congrArg (2 ^ ·) (by ring))

end ProjectiveDim

end Cslib

/-! ### Section 4: Bipartite truth-table matrices and languages -/

namespace Cslib.Circuits.Boolean

/-- Bipartite `2^{m₁} × 2^{m₂}` truth-table matrix of `f : BooleanFunction (m₁ + m₂)` under the
canonical split `Fin.append u v`. -/
@[expose] def splitMatrix {m₁ m₂ : ℕ} (f : BooleanFunction (m₁ + m₂)) :
    Matrix (BitString m₁) (BitString m₂) Bool :=
  Matrix.of fun u v => f (Fin.append u v)

/-- All-length language `L_G : Language Bool` associated to a family of `2^m × 2^m` Boolean
matrices `G m`, evaluating `G (n / 2)` on the first `n / 2` bits and next `n / 2` bits of an `n`-bit
word (projecting odd slices onto `G (n / 2)` by ignoring the trailing bit). -/
@[expose] def languageOfBipartiteFamily
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) : Language Bool :=
  Language.ofSlices fun n x =>
    G (n / 2) (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨n / 2 + j.val, by omega⟩)

/-- Congruence helper for evaluating a dependent family `G` across an index equality `m' = m`. -/
theorem bipartiteFamily_congr
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    {m' m : ℕ} (hm : m' = m) {u' v' : BitString m'} {u v : BitString m}
    (hu : ∀ i : Fin m, u' (Fin.cast hm.symm i) = u i)
    (hv : ∀ j : Fin m, v' (Fin.cast hm.symm j) = v j) :
    G m' u' v' = G m u v := by
  subst hm
  exact congrArg₂ (G _) (funext hu) (funext hv)

/-- On even input lengths `2 * m`, the slice of `languageOfBipartiteFamily G` recovers `G m` via
`Fin.append u v`. -/
theorem slice_two_mul_languageOfBipartiteFamily
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) (m : ℕ) (u v : BitString m) :
    (languageOfBipartiteFamily G).slice (2 * m)
      (fun k => (Fin.append u v) (Fin.cast (Nat.two_mul m) k)) = G m u v := by
  rw [languageOfBipartiteFamily, Language.slice_ofSlices]
  exact bipartiteFamily_congr G (by omega) (fun i => Fin.append_left u v i) fun j => by
    simpa only [show Fin.cast (Nat.two_mul m)
        ⟨(2 * m) / 2 + (Fin.cast (by omega : (2 * m) / 2 = m).symm j).val, by omega⟩ =
        Fin.natAdd m j by fin_index] using Fin.append_right u v j

end Cslib.Circuits.Boolean
