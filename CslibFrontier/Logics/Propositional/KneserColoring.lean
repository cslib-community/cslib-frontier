/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.KneserTucker
public import CslibFrontier.Logics.Propositional.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Graph and Kneser graph coloring CNF formulas

For any finite simple graph `G : SimpleGraph V` with a linear order on `V` and `c : ℕ`,
`Cslib.Logic.PL.CNF.graphColoringCNF G c` is a propositional CNF encoding `c`-colorability of `G`
over variables `V × Fin c`, mirroring `CNF.pigeonhole`:

* `CNF.graphVertexClause c v`: vertex `v` receives at least one color in `Fin c` (width `c`).
* `CNF.graphEdgeClause u v j`: adjacent vertices `u` and `v` do not both receive color `j`
  (width `2`).

Specializing `graphColoringCNF` to `SimpleGraph.kneserGraph n k` under the canonical `subsetMask`
linear order `CNF.kSubsetLinearOrder n k` yields `Cslib.Logic.PL.CNF.kneserColoringCNF n k c` over
variables `{S : Finset (Fin n) // S.card = k} × Fin c`, with `CNF.kneserVertexClause` and
`CNF.kneserEdgeClause`.

## Main results

* `Cslib.Logic.PL.CNF.satisfiable_graphColoringCNF_iff_colorable`:
  `graphColoringCNF G c` is satisfiable iff `G.Colorable c`.
* `Cslib.Logic.PL.CNF.satisfiable_kneserColoringCNF_iff_colorable`:
  `kneserColoringCNF n k c` is satisfiable iff `(SimpleGraph.kneserGraph n k).Colorable c`.
* `Cslib.Logic.PL.CNF.satisfiable_kneserColoringCNF_iff`: for `1 ≤ k` and `2 * k ≤ n`,
  `kneserColoringCNF n k c` is satisfiable iff `n - 2 * k + 2 ≤ c`
  ([Lovasz1978]; [Matousek2004, Section 2]).
* `Cslib.Logic.PL.CNF.not_satisfiable_kneserColoringCNF`: `kneserColoringCNF n k (n - 2 * k + 1)`
  is unsatisfiable when `1 ≤ k` and `2 * k ≤ n`.
* `Cslib.Logic.PL.CNF.kneserColoringCNF_length`,
  `Cslib.Logic.PL.CNF.length_le_of_mem_kneserColoringCNF`: exact clause count
  `n.choose k + c * (n.choose k * (n - k).choose k / 2)` and clause-width bound `max c 2`.
* `Cslib.Logic.PL.CNF.relabel_pigeonhole_eq`: at `k = 1`, `CNF.pigeonhole n c` relabeled along the
  canonical singleton equivalence equals `kneserColoringCNF n 1 c`.

## Scope

This module defines the generic `graphColoringCNF G c` and its specialization
`kneserColoringCNF n k c`, proves exact satisfiability across all `1 ≤ k ∧ 2 * k ≤ n`, and
establishes the `k = 1` isomorphism `relabel_pigeonhole_eq` with `CNF.pigeonhole`. Proof-complexity
lower bounds for arbitrary `(c + 1)`-colorable graphs and for `kneserColoringCNF` across all `k ≥ 1`
are studied in related modules.

## References

* [L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*][Lovasz1978].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Section 2.
-/

public section

namespace Cslib.Logic.PL

namespace CNF

/-! ### Generic finite simple-graph coloring CNF formulas -/

/-- Vertex clause of `graphColoringCNF G c`: vertex `v` receives at least one color in `Fin c`. -/
def graphVertexClause {V : Type*} (c : ℕ) (v : V) : Clause (V × Fin c) :=
  (List.finRange c).map fun j => ((v, j), true)

/-- Edge clause of `graphColoringCNF G c`: adjacent vertices `u` and `v` cannot both have color
`j`. -/
def graphEdgeClause {V : Type*} {c : ℕ} (u v : V) (j : Fin c) : Clause (V × Fin c) :=
  [((u, j), false), ((v, j), false)]

/-- Unfolding equation for `graphVertexClause`. -/
theorem graphVertexClause_eq {V : Type*} (c : ℕ) (v : V) :
    graphVertexClause c v = (List.finRange c).map fun j => ((v, j), true) := by rfl

/-- Unfolding equation for `graphEdgeClause`. -/
theorem graphEdgeClause_eq {V : Type*} {c : ℕ} (u v : V) (j : Fin c) :
    graphEdgeClause u v j = [((u, j), false), ((v, j), false)] := by rfl

/-- The **graph coloring CNF formula** encoding `c`-colorability of a finite simple graph `G` with
a linear order on its vertex type `V`. -/
@[nospecialize]
def graphColoringCNF {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) : CNF (V × Fin c) :=
  let verts := (Finset.univ : Finset V).sort (· ≤ ·)
  verts.map (graphVertexClause c) ++
    (List.finRange c).flatMap fun j =>
      verts.flatMap fun u =>
        (verts.filter fun v => decide (u < v ∧ G.Adj u v)).map fun v =>
          graphEdgeClause u v j

/-- The clauses of `graphColoringCNF G c` are its vertex clauses and ordered-pair edge clauses. -/
theorem mem_graphColoringCNF {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {cl : Clause (V × Fin c)} :
    cl ∈ graphColoringCNF G c ↔
      (∃ v : V, cl = graphVertexClause c v) ∨
        ∃ u v : V, ∃ j : Fin c, u < v ∧ G.Adj u v ∧ cl = graphEdgeClause u v j := by
  simp only [graphColoringCNF, List.mem_append, List.mem_map, Finset.mem_sort, Finset.mem_univ,
    true_and, List.mem_flatMap, List.mem_finRange, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨j, u, v, ⟨hlt, hadj⟩, rfl⟩)
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨u, v, j, hlt, hadj, rfl⟩]
  · rintro (⟨v, rfl⟩ | ⟨u, v, j, hlt, hadj, rfl⟩)
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨j, u, v, ⟨hlt, hadj⟩, rfl⟩]

/-- `graphVertexClause c v` holds under `σ` iff `σ (v, j) = true` for some color `j`. -/
@[simp] theorem eval_graphVertexClause {V : Type*} {c : ℕ}
    (σ : V × Fin c → Bool) (v : V) :
    (graphVertexClause c v).eval σ = true ↔ ∃ j, σ (v, j) = true := by
  simp [graphVertexClause, Clause.eval_eq_true_iff]

/-- `graphEdgeClause u v j` holds under `σ` iff at most one of `u, v` receives color `j`. -/
@[simp] theorem eval_graphEdgeClause {V : Type*} {c : ℕ}
    (σ : V × Fin c → Bool) (u v : V) (j : Fin c) :
    (graphEdgeClause u v j).eval σ = true ↔ σ (u, j) = false ∨ σ (v, j) = false := by
  simp [graphEdgeClause]

/-- **Semantics of `graphColoringCNF`**: `σ` satisfies `graphColoringCNF G c` iff every vertex
receives at least one color and no two adjacent vertices share a color. -/
theorem eval_graphColoringCNF_eq_true_iff {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} (σ : V × Fin c → Bool) :
    (graphColoringCNF G c).eval σ = true ↔
      (∀ v : V, ∃ j : Fin c, σ (v, j) = true) ∧
        ∀ u v : V, ∀ j : Fin c, G.Adj u v → σ (u, j) = true → σ (v, j) = true → False := by
  rw [eval_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun v => (eval_graphVertexClause σ v).1
        (h _ (mem_graphColoringCNF.2 (.inl ⟨v, rfl⟩))),
      fun u v j hadj hu hv => ?_⟩
    rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
    · have := h _ (mem_graphColoringCNF.2 (.inr ⟨u, v, j, hlt, hadj, rfl⟩))
      simp_all
    · have := h _ (mem_graphColoringCNF.2 (.inr ⟨v, u, j, hlt, hadj.symm, rfl⟩))
      simp_all
  · rintro ⟨hv, he⟩ _ hcl
    rcases mem_graphColoringCNF.1 hcl with ⟨v, rfl⟩ | ⟨u, v, j, -, hadj, rfl⟩
    · exact (eval_graphVertexClause σ v).2 (hv v)
    · rw [eval_graphEdgeClause]
      by_contra! h
      exact he u v j hadj (by simpa using h.1) (by simpa using h.2)

/-- `graphColoringCNF G c` is satisfiable iff `G` is `c`-colorable. -/
theorem satisfiable_graphColoringCNF_iff_colorable {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    (graphColoringCNF G c).Satisfiable ↔ G.Colorable c := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hv, he⟩ := (eval_graphColoringCNF_eq_true_iff σ).1 hσ
    choose col hcol using hv
    refine Nonempty.intro (SimpleGraph.Coloring.mk col ?_)
    intro u v hadj hEq
    exact he u v (col u) hadj (hcol u) (hEq ▸ hcol v)
  · rintro ⟨col⟩
    refine ⟨fun p => decide (col p.1 = p.2), (eval_graphColoringCNF_eq_true_iff _).2
      ⟨fun v => ⟨col v, by simp⟩, fun u v j hadj hu hv => ?_⟩⟩
    simp only [decide_eq_true_eq] at hu hv
    exact col.valid hadj (hu.trans hv.symm)

/-- Length of a vertex clause of `graphColoringCNF`. -/
@[simp] theorem length_graphVertexClause {V : Type*} (c : ℕ) (v : V) :
    (graphVertexClause c v).length = c := by
  simp [graphVertexClause]

/-- Length of an edge clause of `graphColoringCNF`. -/
@[simp] theorem length_graphEdgeClause {V : Type*} {c : ℕ} (u v : V) (j : Fin c) :
    (graphEdgeClause u v j).length = 2 := by
  simp [graphEdgeClause]

/-- Every clause of `graphColoringCNF G c` has width at most `max c 2`. -/
theorem length_le_of_mem_graphColoringCNF {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {cl : Clause (V × Fin c)}
    (hcl : cl ∈ graphColoringCNF G c) :
    cl.length ≤ max c 2 := by
  rcases mem_graphColoringCNF.1 hcl with ⟨v, rfl⟩ | ⟨u, v, j, -, -, rfl⟩ <;> simp

/-! ### Canonical `<`-ordering and enumeration of `k`-subsets -/

/-- Canonical binary bitmask of a subset `S : Finset (Fin n)`: `∑ i ∈ S, 2 ^ i.val`. -/
def subsetMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private lemma sum_two_pow_lt_of_lt :
    ∀ m (C : Finset ℕ), (∀ x ∈ C, x < m) → ∑ x ∈ C, 2 ^ x < 2 ^ m
  | 0, C, hC => by
    have : C = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero x (hC x hx)
    simp [this]
  | m + 1, C, hC => by
    have hsub : ∀ x ∈ C.erase m, x < m := fun x hx => by
      have hx' := Finset.mem_erase.1 hx
      have hlt := hC x hx'.2
      omega
    have ih := sum_two_pow_lt_of_lt m (C.erase m) hsub
    by_cases hm : m ∈ C
    · have hsum := Finset.add_sum_erase C (fun x => 2 ^ x) hm
      rw [← hsum, Nat.pow_succ, Nat.mul_two]
      omega
    · rw [Finset.erase_eq_of_notMem hm] at ih
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

private lemma subsetMask_lt_of_sdiff {n : ℕ} {A B : Finset (Fin n)} (hAB : A ≠ B) :
    subsetMask (A \ B) ≠ subsetMask (B \ A) := by
  classical
  have hne : ((A \ B) ∪ (B \ A)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    exact hAB (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hemp.1)
      (Finset.sdiff_eq_empty_iff_subset.1 hemp.2))
  let m : Fin n := ((A \ B) ∪ (B \ A)).max' hne
  have hm_mem := Finset.max'_mem _ hne
  have hbound : ∀ (X : Finset (Fin n)), X ⊆ (A \ B) ∪ (B \ A) → m ∉ X →
      subsetMask X < 2 ^ m.val := by
    intro X hX hmX
    have hlt : ∀ x ∈ X.image Fin.val, x < m.val := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have hle : y ≤ m := Finset.le_max' _ y (hX hy)
      have hne_y : y ≠ m := fun h => hmX (h ▸ hy)
      exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne_y)
    have himg : ∑ x ∈ X.image Fin.val, 2 ^ x = subsetMask X :=
      Finset.sum_image fun x _ y _ h => Fin.ext h
    rw [← himg]
    exact sum_two_pow_lt_of_lt m.val _ hlt
  rcases Finset.mem_union.1 hm_mem with hmA | hmB
  · have hm_not_B : m ∉ B \ A := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 hmA).1
    have hlt := hbound (B \ A) Finset.subset_union_right hm_not_B
    have hge : 2 ^ m.val ≤ subsetMask (A \ B) :=
      Finset.single_le_sum (f := fun i : Fin n => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hmA
    omega
  · have hm_not_A : m ∉ A \ B := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 hmB).1
    have hlt := hbound (A \ B) Finset.subset_union_left hm_not_A
    have hge : 2 ^ m.val ≤ subsetMask (B \ A) :=
      Finset.single_le_sum (f := fun i : Fin n => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hmB
    omega

/-- `subsetMask` is injective on `Finset (Fin n)`. -/
theorem subsetMask_injective {n : ℕ} : Function.Injective (subsetMask (n := n)) := by
  classical
  intro A B heq
  by_contra hAB
  have hpartA : subsetMask A = subsetMask (A \ B) + subsetMask (A ∩ B) := by
    rw [subsetMask, subsetMask, subsetMask,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hpartB : subsetMask B = subsetMask (B \ A) + subsetMask (B ∩ A) := by
    rw [subsetMask, subsetMask, subsetMask,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  rw [Finset.inter_comm B A] at hpartB
  exact subsetMask_lt_of_sdiff hAB (by omega)

/-- Canonical `LinearOrder` on `k`-element subsets of `Fin n` induced by `subsetMask`. -/
@[instance_reducible]
def kSubsetLinearOrder (n k : ℕ) : LinearOrder {S : Finset (Fin n) // S.card = k} :=
  LinearOrder.lift' (fun S => subsetMask S.val) fun _ _ h => Subtype.ext (subsetMask_injective h)

private def kSubsetLe {n k : ℕ} (S T : {S : Finset (Fin n) // S.card = k}) : Prop :=
  subsetMask S.val ≤ subsetMask T.val

private instance {n k : ℕ} : DecidableRel (kSubsetLe (n := n) (k := k)) := fun S T =>
  inferInstanceAs (Decidable (subsetMask S.val ≤ subsetMask T.val))

private instance {n k : ℕ} : IsTrans {S : Finset (Fin n) // S.card = k} kSubsetLe where
  trans _ _ _ := Nat.le_trans

private instance {n k : ℕ} : Std.Total (kSubsetLe (n := n) (k := k)) where
  total _ _ := Nat.le_total _ _

private instance {n k : ℕ} : Std.Antisymm (kSubsetLe (n := n) (k := k)) where
  antisymm _ _ h₁ h₂ := Subtype.ext (subsetMask_injective (Nat.le_antisymm h₁ h₂))

private def kSubsetList (n k : ℕ) : List {S : Finset (Fin n) // S.card = k} :=
  (Finset.univ : Finset {S : Finset (Fin n) // S.card = k}).sort kSubsetLe

@[instance_reducible]
private def kneserAdjDec (n k : ℕ) : DecidableRel (SimpleGraph.kneserGraph n k).Adj :=
  fun S T => decidable_of_iff (S ≠ T ∧ Disjoint S.val T.val) (SimpleGraph.kneserGraph_adj S T).symm

private lemma mem_kSubsetList {n k : ℕ} (S : {S : Finset (Fin n) // S.card = k}) :
    S ∈ kSubsetList n k := by
  simp [kSubsetList]

private lemma nodup_kSubsetList (n k : ℕ) : (kSubsetList n k).Nodup :=
  Finset.sort_nodup _ kSubsetLe

private lemma length_kSubsetList (n k : ℕ) : (kSubsetList n k).length = Nat.choose n k := by
  rw [kSubsetList, Finset.length_sort, Finset.card_univ, Fintype.card_finset_len,
    Fintype.card_fin]

/-- Canonical equivalence between `Fin n` and `1`-element subsets of `Fin n`. -/
def singletonEquiv (n : ℕ) : Fin n ≃ {S : Finset (Fin n) // S.card = 1} where
  toFun i := ⟨{i}, Finset.card_singleton i⟩
  invFun S := S.val.min' (Finset.card_pos.1 (by rw [S.property]; exact Nat.one_pos))
  left_inv i := by simp
  right_inv S := by
    apply Subtype.ext
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 S.property
    simp [hx]

@[simp]
private lemma subsetMask_singleton {n : ℕ} (i : Fin n) :
    subsetMask ({i} : Finset (Fin n)) = 2 ^ i.val := by
  simp [subsetMask]

private lemma kSubsetList_one (n : ℕ) :
    kSubsetList n 1 = (List.finRange n).map (singletonEquiv n) := by
  let L := (List.finRange n).map (singletonEquiv n)
  have hnd : L.Nodup := (List.nodup_finRange n).map (singletonEquiv n).injective
  have hperm : List.Perm (kSubsetList n 1) L := by
    rw [List.perm_iff_count]
    intro S
    have hc1 : 0 < (kSubsetList n 1).count S := List.count_pos_iff.2 (mem_kSubsetList S)
    have hl1 : (kSubsetList n 1).count S ≤ 1 :=
      List.nodup_iff_count_le_one.1 (nodup_kSubsetList n 1) S
    have hm2 : S ∈ L := List.mem_map.2 ⟨(singletonEquiv n).symm S,
      List.mem_finRange _, (singletonEquiv n).apply_symm_apply S⟩
    have hc2 : 0 < L.count S := List.count_pos_iff.2 hm2
    have hl2 : L.count S ≤ 1 := List.nodup_iff_count_le_one.1 hnd S
    omega
  have hp1 : (kSubsetList n 1).Pairwise kSubsetLe := Finset.pairwise_sort _ kSubsetLe
  have hp2 : L.Pairwise kSubsetLe := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [L, List.length_map, List.length_finRange] at ha hb
    simp only [L, List.getElem_map, List.getElem_finRange]
    change subsetMask ({⟨a, ha⟩} : Finset (Fin n)) ≤ subsetMask ({⟨b, hb⟩} : Finset (Fin n))
    simp only [subsetMask_singleton]
    exact Nat.pow_le_pow_right (by omega) hab.le
  exact hperm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 => Subtype.ext (subsetMask_injective (Nat.le_antisymm h1 h2))) hp1 hp2

/-! ### Kneser graph coloring CNF clauses and formula -/

/-- Vertex clause of `kneserColoringCNF`: `k`-subset `S` receives at least one color in `Fin c`. -/
def kneserVertexClause {n k : ℕ} (c : ℕ) (S : {S : Finset (Fin n) // S.card = k}) :
    Clause ({S : Finset (Fin n) // S.card = k} × Fin c) :=
  graphVertexClause c S

/-- Edge clause of `kneserColoringCNF`: disjoint `k`-subsets `S` and `T` cannot both have color
`j`. -/
def kneserEdgeClause {n k c : ℕ} (S T : {S : Finset (Fin n) // S.card = k}) (j : Fin c) :
    Clause ({S : Finset (Fin n) // S.card = k} × Fin c) :=
  graphEdgeClause S T j

/-- Unfolding equation for `kneserVertexClause`. -/
theorem kneserVertexClause_eq {n k : ℕ} (c : ℕ) (S : {S : Finset (Fin n) // S.card = k}) :
    kneserVertexClause c S = (List.finRange c).map fun j => ((S, j), true) := by rfl

/-- Unfolding equation for `kneserEdgeClause`. -/
theorem kneserEdgeClause_eq {n k c : ℕ} (S T : {S : Finset (Fin n) // S.card = k})
    (j : Fin c) :
    kneserEdgeClause S T j = [((S, j), false), ((T, j), false)] := by rfl

/-- The **Kneser coloring formula** encoding `c`-colorability of `SimpleGraph.kneserGraph n k`,
defined as the specialization of `graphColoringCNF` under `kSubsetLinearOrder n k`. -/
def kneserColoringCNF (n k c : ℕ) :
    CNF ({S : Finset (Fin n) // S.card = k} × Fin c) :=
  letI := kSubsetLinearOrder n k
  letI := kneserAdjDec n k
  graphColoringCNF (SimpleGraph.kneserGraph n k) c

/-- `kneserColoringCNF n k c` coincides with `graphColoringCNF (SimpleGraph.kneserGraph n k) c`
under `kSubsetLinearOrder n k` for any `DecidableRel` instance on Kneser adjacency. -/
theorem kneserColoringCNF_eq_graphColoringCNF (n k c : ℕ)
    [DecidableRel (SimpleGraph.kneserGraph n k).Adj] :
    kneserColoringCNF n k c =
      @graphColoringCNF _ _ (kSubsetLinearOrder n k) (SimpleGraph.kneserGraph n k) _ c := by
  unfold kneserColoringCNF
  congr 1

private lemma kneserColoringCNF_eq_list (n k c : ℕ) :
    kneserColoringCNF n k c =
      (kSubsetList n k).map (kneserVertexClause c) ++
        (List.finRange c).flatMap fun j =>
          (kSubsetList n k).flatMap fun S =>
            ((kSubsetList n k).filter fun T =>
              decide (subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val)).map fun T =>
                kneserEdgeClause S T j := by
  let _ := kSubsetLinearOrder n k
  let _ := kneserAdjDec n k
  unfold kneserColoringCNF graphColoringCNF
  change (kSubsetList n k).map (kneserVertexClause c) ++ _ = _
  congr 1
  congr 1
  funext j
  congr 1
  funext S
  congr 1
  refine List.filter_congr fun T _ => ?_
  simp only [decide_eq_decide, SimpleGraph.kneserGraph_adj]
  change (subsetMask S.val < subsetMask T.val ∧ S ≠ T ∧ Disjoint S.val T.val) ↔
    subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val
  constructor
  · rintro ⟨hlt, -, hdisj⟩; exact ⟨hlt, hdisj⟩
  · rintro ⟨hlt, hdisj⟩
    exact ⟨hlt, fun h => Nat.lt_irrefl _ (h ▸ hlt), hdisj⟩

/-- The clauses of `kneserColoringCNF n k c` are its vertex clauses and ordered-pair edge
clauses. -/
theorem mem_kneserColoringCNF {n k c : ℕ}
    {cl : Clause ({S : Finset (Fin n) // S.card = k} × Fin c)} :
    cl ∈ kneserColoringCNF n k c ↔
      (∃ S, cl = kneserVertexClause c S) ∨
        ∃ S T j, subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val ∧
          cl = kneserEdgeClause S T j := by
  let _ := kSubsetLinearOrder n k
  let _ := kneserAdjDec n k
  change cl ∈ graphColoringCNF (SimpleGraph.kneserGraph n k) c ↔ _
  rw [mem_graphColoringCNF]
  constructor
  · rintro (⟨S, rfl⟩ | ⟨S, T, j, hlt, hadj, rfl⟩)
    · exact Or.inl ⟨S, rfl⟩
    · exact Or.inr ⟨S, T, j, hlt, (SimpleGraph.kneserGraph_adj S T).1 hadj |>.2, rfl⟩
  · rintro (⟨S, rfl⟩ | ⟨S, T, j, hlt, hdisj, rfl⟩)
    · exact Or.inl ⟨S, rfl⟩
    · have hne : S ≠ T := fun h => Nat.lt_irrefl _ (h ▸ hlt)
      exact Or.inr ⟨S, T, j, hlt, (SimpleGraph.kneserGraph_adj S T).2 ⟨hne, hdisj⟩, rfl⟩

/-- `kneserVertexClause c S` holds under `σ` iff `σ (S, j) = true` for some color `j`. -/
@[simp] theorem eval_kneserVertexClause {n k c : ℕ}
    (σ : {S : Finset (Fin n) // S.card = k} × Fin c → Bool)
    (S : {S : Finset (Fin n) // S.card = k}) :
    (kneserVertexClause c S).eval σ = true ↔ ∃ j, σ (S, j) = true :=
  eval_graphVertexClause σ S

/-- `kneserEdgeClause S T j` holds under `σ` iff at most one of `S, T` receives color `j`. -/
@[simp] theorem eval_kneserEdgeClause {n k c : ℕ}
    (σ : {S : Finset (Fin n) // S.card = k} × Fin c → Bool)
    (S T : {S : Finset (Fin n) // S.card = k}) (j : Fin c) :
    (kneserEdgeClause S T j).eval σ = true ↔ σ (S, j) = false ∨ σ (T, j) = false :=
  eval_graphEdgeClause σ S T j

/-- **Semantics of `kneserColoringCNF`**: `σ` satisfies the formula iff it assigns every `k`-subset
at least one color and never assigns the same color to two disjoint `k`-subsets. -/
theorem eval_kneserColoringCNF_eq_true_iff {n k c : ℕ}
    (σ : {S : Finset (Fin n) // S.card = k} × Fin c → Bool) :
    (kneserColoringCNF n k c).eval σ = true ↔
      (∀ S, ∃ j, σ (S, j) = true) ∧
        ∀ S T j, Disjoint S.val T.val → σ (S, j) = true → σ (T, j) = true → S = T := by
  let _ := kSubsetLinearOrder n k
  let _ := kneserAdjDec n k
  change (graphColoringCNF (SimpleGraph.kneserGraph n k) c).eval σ = true ↔ _
  rw [eval_graphColoringCNF_eq_true_iff]
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨hv, fun S T j hdisj hS hT => by_contra fun hne => ?_⟩
    exact he S T j ((SimpleGraph.kneserGraph_adj S T).2 ⟨hne, hdisj⟩) hS hT
  · rintro ⟨hv, he⟩
    refine ⟨hv, fun S T j hadj hS hT => ?_⟩
    obtain ⟨hne, hdisj⟩ := (SimpleGraph.kneserGraph_adj S T).1 hadj
    exact hne (he S T j hdisj hS hT)

/-! ### Equivalence with `SimpleGraph.kneserGraph.Colorable` and Lovász–Kneser threshold -/

/-- `kneserColoringCNF n k c` is satisfiable iff `SimpleGraph.kneserGraph n k` is `c`-colorable. -/
theorem satisfiable_kneserColoringCNF_iff_colorable (n k c : ℕ) :
    (kneserColoringCNF n k c).Satisfiable ↔ (SimpleGraph.kneserGraph n k).Colorable c := by
  let _ := kSubsetLinearOrder n k
  let _ := kneserAdjDec n k
  exact satisfiable_graphColoringCNF_iff_colorable (SimpleGraph.kneserGraph n k) c

/-- **Lovász–Kneser CNF threshold** ([Lovasz1978]; [Matousek2004, Section 2]):
for `1 ≤ k` and `2 * k ≤ n`, `kneserColoringCNF n k c` is satisfiable iff `n - 2 * k + 2 ≤ c`. -/
theorem satisfiable_kneserColoringCNF_iff {n k c : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneserColoringCNF n k c).Satisfiable ↔ n - 2 * k + 2 ≤ c := by
  rw [satisfiable_kneserColoringCNF_iff_colorable]
  constructor
  · intro hc
    by_contra! hlt
    have hle : c ≤ n - 2 * k + 1 := by omega
    exact SimpleGraph.not_kneserGraph_colorable hk hn (hc.mono hle)
  · intro hle
    exact (SimpleGraph.kneserGraph_colorable hk hn).mono hle

/-- At the critical color count `n - 2 * k + 1`, `kneserColoringCNF` is unsatisfiable. -/
theorem not_satisfiable_kneserColoringCNF {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (kneserColoringCNF n k (n - 2 * k + 1)).Satisfiable := by
  rw [satisfiable_kneserColoringCNF_iff hk hn]
  omega

/-! ### Clause width and exact clause count -/

/-- Length of a vertex clause of `kneserColoringCNF`. -/
@[simp] theorem length_kneserVertexClause {n k : ℕ} (c : ℕ)
    (S : {S : Finset (Fin n) // S.card = k}) :
    (kneserVertexClause c S).length = c :=
  length_graphVertexClause c S

/-- Length of an edge clause of `kneserColoringCNF`. -/
@[simp] theorem length_kneserEdgeClause {n k c : ℕ}
    (S T : {S : Finset (Fin n) // S.card = k}) (j : Fin c) :
    (kneserEdgeClause S T j).length = 2 :=
  length_graphEdgeClause S T j

/-- Every clause of `kneserColoringCNF n k c` has width at most `max c 2`. -/
theorem length_le_of_mem_kneserColoringCNF {n k c : ℕ}
    {cl : Clause ({S : Finset (Fin n) // S.card = k} × Fin c)}
    (hcl : cl ∈ kneserColoringCNF n k c) :
    cl.length ≤ max c 2 := by
  let _ := kSubsetLinearOrder n k
  let _ := kneserAdjDec n k
  exact length_le_of_mem_graphColoringCNF hcl

/-- Exact clause count of `kneserColoringCNF n k c`:
`n.choose k + c * (n.choose k * (n - k).choose k / 2)`. -/
theorem kneserColoringCNF_length (n k c : ℕ) :
    (kneserColoringCNF n k c).length =
      Nat.choose n k + c * (Nat.choose n k * Nat.choose (n - k) k / 2) := by
  classical
  let V := {S : Finset (Fin n) // S.card = k}
  let ltSet : Finset (V × V) :=
    Finset.univ.filter fun p => subsetMask p.1.val < subsetMask p.2.val ∧ Disjoint p.1.val p.2.val
  let gtSet : Finset (V × V) :=
    Finset.univ.filter fun p => subsetMask p.2.val < subsetMask p.1.val ∧ Disjoint p.1.val p.2.val
  have hrow (S : V) :
      ((kSubsetList n k).filter fun T =>
        decide (subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val)).length =
      (Finset.univ.filter fun T : V =>
        subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val).card := by
    rw [← List.toFinset_card_of_nodup ((nodup_kSubsetList n k).filter _)]
    congr 1; ext T; simp [mem_kSubsetList]
  have hsum : (∑ S : V, (Finset.univ.filter fun T : V =>
        subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val).card) = ltSet.card := by
    simp only [ltSet, Finset.card_filter, Fintype.sum_prod_type]
  have hedge_len :
      ((List.finRange c).flatMap fun j =>
        (kSubsetList n k).flatMap fun S =>
          ((kSubsetList n k).filter fun T =>
            decide (subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val)).map fun T =>
              kneserEdgeClause (c := c) S T j).length = c * ltSet.card := by
    simp only [List.length_flatMap, List.length_map, hrow]
    have hflat : ((kSubsetList n k).map fun S => (Finset.univ.filter fun T : V =>
        subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val).card).sum = ltSet.card := by
      rw [← hsum, ← Finset.sum_map_toList]
      exact (List.Perm.sum_eq ((Finset.sort_perm_toList _ _).map _))
    simp only [hflat, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  have hcard : ltSet.card = Nat.choose n k * Nat.choose (n - k) k / 2 := by
    by_cases hk0 : k = 0
    · subst hk0
      have hlt0 : ltSet = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun ⟨S, T⟩ h => by
        simp only [ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
        rw [Finset.card_eq_zero.1 S.property, Finset.card_eq_zero.1 T.property] at h
        exact Nat.lt_irrefl _ h.1
      rw [hlt0, Finset.card_empty, Nat.sub_zero, Nat.choose_zero_right]
    · have hgt_eq : gtSet.card = ltSet.card :=
        Finset.card_bij (fun p _ => (p.2, p.1))
          (fun _ h => by simp_all [ltSet, gtSet, Disjoint.symm])
          (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun ⟨S, T⟩ h => ⟨(T, S), by simp_all [ltSet, gtSet, Disjoint.symm], rfl⟩)
      have hunion :
          ltSet ∪ gtSet = Finset.univ.filter fun p : V × V => Disjoint p.1.val p.2.val := by
        ext ⟨S, T⟩
        simp only [ltSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h.elim And.right And.right, fun hdisj => ?_⟩
        rcases lt_or_gt_of_ne (fun hmask => by
          have hST : S.val = T.val := subsetMask_injective hmask
          obtain ⟨x, hx⟩ := Finset.card_pos.1 (S.property.symm ▸ Nat.pos_of_ne_zero hk0)
          exact Finset.disjoint_left.1 hdisj hx (hST ▸ hx)) with h | h
        · exact Or.inl ⟨h, hdisj⟩
        · exact Or.inr ⟨h, hdisj⟩
      have hdisj_lg : Disjoint ltSet gtSet :=
        Finset.disjoint_left.2 fun _ h1 h2 => by
          simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hfiber (S : V) :
          (Finset.univ.filter fun T : V => Disjoint S.val T.val).card = Nat.choose (n - k) k := by
        trans (Finset.powersetCard k (Finset.univ \ S.val)).card
        · refine Finset.card_bij (fun T _ => T.val)
            (fun T hT => Finset.mem_powersetCard.2 ⟨Finset.subset_sdiff.2
              ⟨Finset.subset_univ _, (Finset.mem_filter.1 hT).2.symm⟩, T.property⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun A hA => ⟨⟨A, (Finset.mem_powersetCard.1 hA).2⟩, Finset.mem_filter.2
              ⟨Finset.mem_univ _, (Finset.subset_sdiff.1 (Finset.mem_powersetCard.1 hA).1).2.symm⟩,
              rfl⟩)
        · rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, S.property]
      have hall_card : (Finset.univ.filter fun p : V × V => Disjoint p.1.val p.2.val).card =
          Nat.choose n k * Nat.choose (n - k) k := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        simp only [← Finset.card_filter, hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          V, Fintype.card_finset_len, Fintype.card_fin]
      have htwo : 2 * ltSet.card = Nat.choose n k * Nat.choose (n - k) k := by
        rw [← hall_card, ← hunion, Finset.card_union_of_disjoint hdisj_lg, hgt_eq]; omega
      omega
  rw [kneserColoringCNF_eq_list, List.length_append, List.length_map, length_kSubsetList, hedge_len,
    hcard]

/-! ### Exact `k = 1` isomorphism with `CNF.pigeonhole` and Haken resolution lower bound -/

/-- At `k = 1`, relabeling `CNF.pigeonhole n c` along `singletonEquiv n` produces
`kneserColoringCNF n 1 c` identically. -/
theorem relabel_pigeonhole_eq (n c : ℕ) :
    (pigeonhole n c).relabel (Prod.map (singletonEquiv n) id) = kneserColoringCNF n 1 c := by
  let f : Fin n × Fin c → {S : Finset (Fin n) // S.card = 1} × Fin c :=
    Prod.map (singletonEquiv n) id
  have hvert : ((List.finRange n).map (pigeonClause c)).map (Clause.relabel f) =
      (kSubsetList n 1).map (kneserVertexClause c) := by
    rw [kSubsetList_one, List.map_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [f, pigeonClause, kneserVertexClause, graphVertexClause, Clause.relabel, List.map_map,
      Function.comp_def, singletonEquiv]
  have hedge_item (j : Fin c) (i : Fin n) :
      (((List.finRange n).filter (i < ·)).map fun i' =>
        (holeClause i i' j).relabel f) =
      ((kSubsetList n 1).filter fun T =>
        decide (subsetMask (singletonEquiv n i).val < subsetMask T.val ∧
          Disjoint (singletonEquiv n i).val T.val)).map
        fun T => kneserEdgeClause (singletonEquiv n i) T j := by
    rw [kSubsetList_one, List.filter_map, List.map_map]
    congr 1
    refine List.filter_congr fun i' _ => ?_
    change decide (i < i') = decide (subsetMask ({i} : Finset (Fin n)) <
      subsetMask ({i'} : Finset (Fin n)) ∧ Disjoint ({i} : Finset (Fin n)) {i'})
    simp only [subsetMask_singleton, Finset.disjoint_singleton, ne_eq, decide_eq_decide]
    constructor
    · intro hlt
      exact ⟨Nat.pow_lt_pow_right one_lt_two hlt, fun h => hlt.ne h⟩
    · rintro ⟨hlt, _⟩
      exact (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
  have hedge : ((List.finRange c).flatMap fun j => (List.finRange n).flatMap fun i =>
        ((List.finRange n).filter (i < ·)).map fun i' => holeClause i i' j).map
        (Clause.relabel f) =
      (List.finRange c).flatMap fun j => (kSubsetList n 1).flatMap fun S =>
        ((kSubsetList n 1).filter fun T =>
          decide (subsetMask S.val < subsetMask T.val ∧ Disjoint S.val T.val)).map
          fun T => kneserEdgeClause S T j := by
    simp only [List.map_flatMap]
    congr 1
    funext j
    rw [kSubsetList_one, List.flatMap_map]
    congr 1
    funext i
    rw [List.map_map, ← kSubsetList_one]
    simpa [Function.comp_def] using hedge_item j i
  change (pigeonhole n c).map (Clause.relabel f) = kneserColoringCNF n 1 c
  rw [pigeonhole, kneserColoringCNF_eq_list, List.map_append, hvert, hedge]

end CNF

end Cslib.Logic.PL
