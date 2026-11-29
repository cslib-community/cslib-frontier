/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Degree Layered DAG Partitioning via Edge-Subdivision Cables

This module develops finite directed acyclic graph quotients, multi-step edge subdivisions, and a
cable-subdivision partitioning theorem that reduces the quotient in-degree of any bounded-in-degree
DAG to an arbitrary target bound `d' ∈ [2, d + 1]` while preserving strict layering and bounded
block size.

Given a finite DAG `G` on `s ≥ 1` vertices of maximum in-degree at most `d > 1`, target quotient
in-degree `d' ∈ [2, d + 1]`, and block size `b` with `d ≤ (d' - 1) * b`, partitioning a topological
order into initial intervals of width `b₀ = ⌊(d' - 1) * b / d⌋` and subdividing long inter-block
edges into `d' - 1` parallel cable chains of bandwidth `b` yields a subdivision `G'` and partition
`P` such that:

* every block has cardinality at most `b`;
* every vertex of the quotient digraph `G' / P` has in-degree at most `d'`;
* `G' / P` is a strictly layered `Cslib.LayeredDigraph` with at most `⌈s / b₀⌉` layers.

The module also provides the simpler consecutive-interval quotient (`naiveBlockPartition`,
`naiveQuotient_dag_and_inDegree_le`) with in-degree bound `d * b`.

## Main definitions

* `Cslib.Digraph.IsDAG`, `inNeighbors`, `inDegree`,
  `maxInDegree`, `quotientDigraph`: DAG and quotient-digraph primitives.
* `Cslib.Digraph.IsSubdivision`, `multiSubDigraph`:
  edge subdivisions preserving original vertex labels via an embedding `ι : V ↪ V'`.
* `Cslib.Digraph.cableSubdivision`, `cablePartition`,
  `cableLayeredDigraph`: cable subdivision and strictly layered quotient construction.
* `Cslib.Digraph.naiveBlockPartition`: consecutive-interval
  partition of a topologically sorted DAG.

## Main results

* `Cslib.Digraph.exists_topologicalOrder`: every finite DAG
  admits a topological ordering.
* `Cslib.Digraph.exists_lowDegree_dag_partition`: existence of a
  subdivision and partition with block size `≤ b`, quotient in-degree `≤ d'`, and at most
  `⌈s / ⌊(d' - 1) * b / d⌋⌉` strict layers.
* `Cslib.Digraph.exists_lowDegree_dag_partition_two`:
  specialization to quotient in-degree `≤ 2` with directed path-length bound.
* `Cslib.Digraph.naiveQuotient_dag_and_inDegree_le`:
  topological ordering and `d * b` in-degree bound for the naive interval quotient.
-/

public section

namespace Cslib.Digraph

universe u

/-! ### Digraph Primitives, Quotients, Acyclicity, and Topological Sort -/

/-- A digraph is a DAG if its adjacency relation has no directed cycles. -/
@[expose] def IsDAG {V : Type*} (G : Digraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen G.Adj v v

/-- The finite set of incoming neighbors of a vertex `v` in `G`. -/
@[expose] noncomputable def inNeighbors {V : Type*} [Fintype V] (G : Digraph V) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ G.Adj u v

/-- The in-degree of a vertex `v` in a finite digraph `G`. -/
@[expose] noncomputable def inDegree {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  (inNeighbors G v).card

theorem mem_inNeighbors {V : Type*} [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ inNeighbors G v ↔ G.Adj u v := by
  classical
  simp [inNeighbors]

/-- The maximum in-degree of a finite digraph `G` (returning `0` on the empty graph). -/
noncomputable def maxInDegree {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  Finset.univ.sup (inDegree G)

theorem inDegree_le_maxInDegree {V : Type*} [Fintype V] (G : Digraph V) (v : V) :
    inDegree G v ≤ maxInDegree G :=
  Finset.le_sup (f := inDegree G) (Finset.mem_univ v)

/-- The quotient digraph `G / P` with respect to a partition map `P : V → Q`: parts
`q₁ ≠ q₂` are connected iff some `u, v` with `P u = q₁`, `P v = q₂` satisfy `G.Adj u v`.
Duplicate edges are collapsed and self-loops are discarded. -/
@[expose] def quotientDigraph {V Q : Type*} (G : Digraph V) (P : V → Q) : Digraph Q where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ u v, P u = q₁ ∧ P v = q₂ ∧ G.Adj u v

/-- Ancestor count `|{u | u →* v}|` of a vertex `v` in a finite digraph `G`. -/
noncomputable def ancestorCount {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u ↦ Relation.ReflTransGen G.Adj u v).card

/-- In a finite DAG, every edge strictly increases the ancestor count. -/
theorem ancestorCount_lt_of_adj {V : Type*} [Fintype V] {G : Digraph V} (hDAG : IsDAG G)
    {u v : V} (hadj : G.Adj u v) : ancestorCount G u < ancestorCount G v := by
  classical
  unfold ancestorCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨v, by simp [Relation.ReflTransGen.refl], ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hvu
    exact hDAG v (Relation.TransGen.tail' hvu hadj)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Relation.ReflTransGen.tail hw hadj

/-- Every finite DAG admits a topological ordering `V ≃ Fin (Fintype.card V)`. -/
theorem exists_topologicalOrder {V : Type*} [Fintype V] {G : Digraph V} (hDAG : IsDAG G) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v, G.Adj u v → e u < e v := by
  classical
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → ℕ × ℕ := fun v ↦ (ancestorCount G v, (e₀ v).val)
  have hkey_inj : Function.Injective key := by
    intro a b h
    have h2 : (e₀ a).val = (e₀ b).val := congrArg Prod.snd h
    exact e₀.injective (Fin.ext h2)
  let rank : V → ℕ := fun v ↦
    (Finset.univ.filter fun w ↦
      ancestorCount G w < ancestorCount G v ∨
        (ancestorCount G w = ancestorCount G v ∧ (e₀ w).val < (e₀ v).val)).card
  have hlt_iff : ∀ u v : V,
      (ancestorCount G u < ancestorCount G v ∨
        (ancestorCount G u = ancestorCount G v ∧ (e₀ u).val < (e₀ v).val)) →
      rank u < rank v := by
    intro u v huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩, by simp⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with h1 | ⟨h1, h2⟩ <;> rcases huv with h3 | ⟨h3, h4⟩
      · left; omega
      · left; omega
      · left; omega
      · right; exact ⟨by omega, by omega⟩
  have hrank_lt : ∀ v : V, rank v < Fintype.card V := by
    intro v
    have hss : (Finset.univ.filter fun w ↦
        ancestorCount G w < ancestorCount G v ∨
          (ancestorCount G w = ancestorCount G v ∧ (e₀ w).val < (e₀ v).val)) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨v, Finset.mem_univ v, by simp⟩
    exact Finset.card_lt_card hss
  let f : V → Fin (Fintype.card V) := fun v ↦ ⟨rank v, hrank_lt v⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne_key : key a ≠ key b := fun h ↦ hne (hkey_inj h)
    have hcmp :
        (ancestorCount G a < ancestorCount G b ∨
          (ancestorCount G a = ancestorCount G b ∧ (e₀ a).val < (e₀ b).val)) ∨
        (ancestorCount G b < ancestorCount G a ∨
          (ancestorCount G b = ancestorCount G a ∧ (e₀ b).val < (e₀ a).val)) := by
      dsimp only [key] at hne_key
      rcases lt_trichotomy (ancestorCount G a) (ancestorCount G b) with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_trichotomy (e₀ a).val (e₀ b).val with h2 | h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact absurd (Prod.ext h1 h2) hne_key
        · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
      · exact Or.inr (Or.inl h1)
    have hr : rank a = rank b := congrArg Fin.val hab
    rcases hcmp with h | h
    · exact Nat.ne_of_lt (hlt_iff a b h) hr
    · exact Nat.ne_of_gt (hlt_iff b a h) hr
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun u v hadj ↦ ?_⟩
  change rank u < rank v
  exact hlt_iff u v (Or.inl (ancestorCount_lt_of_adj hDAG hadj))

/-! ### Edge Subdivisions -/

/-- A single edge subdivision step: replace one edge `e = (u₀, v₀)` of `G` by a fresh
vertex `w` and edges `(u₀, w), (w, v₀)`, embedding `V` into `V'` via `ι`. -/
def IsSingleSubdivision {V V' : Type*} (G : Digraph V) (G' : Digraph V') (ι : V ↪ V') : Prop :=
  ∃ (u₀ v₀ : V) (w : V'),
    G.Adj u₀ v₀ ∧
    (∀ x : V, ι x ≠ w) ∧
    (∀ y : V', y = w ∨ ∃ x : V, ι x = y) ∧
    ∀ a b : V',
      G'.Adj a b ↔
        (∃ x y : V, ι x = a ∧ ι y = b ∧ G.Adj x y ∧ ¬(x = u₀ ∧ y = v₀)) ∨
        (a = ι u₀ ∧ b = w) ∨
        (a = w ∧ b = ι v₀)

/-- A digraph `G'` is a subdivision of `G` preserving original vertex labels via `ι : V ↪ V'`
if `G'` is obtained from `G` by `0` or more single-edge subdivisions (up to vertex relabeling). -/
inductive IsSubdivision : ∀ {V V' : Type u}, Digraph V → Digraph V' → (V ↪ V') → Prop
  | refl {V : Type u} (G : Digraph V) : IsSubdivision G G (Function.Embedding.refl V)
  | step {V V₁ V₂ : Type u} {G : Digraph V} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
      {ι₁ : V ↪ V₁} {ι₂ : V₁ ↪ V₂}
      (h₁ : IsSubdivision G G₁ ι₁) (h₂ : IsSingleSubdivision G₁ G₂ ι₂) :
      IsSubdivision G G₂ (ι₁.trans ι₂)
  | iso {V V₁ V₂ : Type u} {G : Digraph V} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
      {ι₁ : V ↪ V₁} (h₁ : IsSubdivision G G₁ ι₁) (e : V₁ ≃ V₂)
      (hadj : ∀ a b : V₁, G₁.Adj a b ↔ G₂.Adj (e a) (e b)) :
      IsSubdivision G G₂ (ι₁.trans e.toEmbedding)

private theorem transGen_map {A B : Type u} {GA : Digraph A} {GB : Digraph B}
    (f : A → B) (hf : ∀ a b, GA.Adj a b → Relation.TransGen GB.Adj (f a) (f b))
    {x y : A} (hp : Relation.TransGen GA.Adj x y) :
    Relation.TransGen GB.Adj (f x) (f y) := by
  induction hp with
  | single h => exact hf _ _ h
  | tail _ h ih => exact Relation.TransGen.trans ih (hf _ _ h)

private theorem isSingleSubdivision_transGen_lift {V₁ V₂ : Type u}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {ι : V₁ ↪ V₂}
    (h₂ : IsSingleSubdivision G₁ G₂ ι) {x y : V₁} (hp : Relation.TransGen G₁.Adj x y) :
    Relation.TransGen G₂.Adj (ι x) (ι y) := by
  obtain ⟨u₀, v₀, w, _, _, _, hadj⟩ := h₂
  refine transGen_map ι (fun a b hab ↦ ?_) hp
  by_cases heq : a = u₀ ∧ b = v₀
  · rcases heq with ⟨rfl, rfl⟩
    exact Relation.TransGen.tail
      (Relation.TransGen.single ((hadj _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      ((hadj _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact Relation.TransGen.single ((hadj _ _).mpr (Or.inl ⟨a, b, rfl, rfl, hab, heq⟩))

/-- Every edge of `G` lifts to a directed path of length `≥ 1` in any subdivision `G'`. -/
theorem IsSubdivision.transGen_lift {V V' : Type u} {G : Digraph V} {G' : Digraph V'}
    {ι : V ↪ V'} (hsub : IsSubdivision G G' ι) :
    ∀ {u v : V}, G.Adj u v → Relation.TransGen G'.Adj (ι u) (ι v) := by
  induction hsub with
  | refl _ =>
    intro u v huv
    exact Relation.TransGen.single huv
  | step _ h₂ ih =>
    intro u v huv
    exact isSingleSubdivision_transGen_lift h₂ (ih huv)
  | iso _ e hadj ih =>
    intro u v huv
    exact transGen_map e (fun a b h ↦ Relation.TransGen.single ((hadj a b).mp h)) (ih huv)

/-- Helper: adding a single vertex `Option V` to subdivide edge `(u₀, v₀)` yields an
`IsSingleSubdivision` step. -/
private def subdivideOneDigraph {V : Type u} (G : Digraph V) (u₀ v₀ : V) :
    Digraph (Option V) where
  Adj a b :=
    (∃ x y : V, some x = a ∧ some y = b ∧ G.Adj x y ∧ ¬(x = u₀ ∧ y = v₀)) ∨
    (a = some u₀ ∧ b = none) ∨
    (a = none ∧ b = some v₀)

private theorem isSingleSubdivision_subdivideOne {V : Type u} (G : Digraph V) {u₀ v₀ : V}
    (h : G.Adj u₀ v₀) :
    IsSingleSubdivision G (subdivideOneDigraph G u₀ v₀) ⟨Option.some, Option.some_injective V⟩ :=
  ⟨u₀, v₀, none, h, fun _ ↦ Option.some_ne_none _,
    fun y ↦ match y with | none => Or.inl rfl | some x => Or.inr ⟨x, rfl⟩,
    fun _ _ ↦ Iff.rfl⟩

/-! ### Explicit Edge-Subdivision Graph and Proof of `IsSubdivision` -/

/-- Vertex type obtained by replacing each edge `e = (u, v)` of `G` with a directed chain of
`len u v` fresh internal vertices (labeled `1, ..., len u v` in reverse order toward `v`). -/
inductive MultiSubVertex {V : Type u} (G : Digraph V) (len : V → V → ℕ) : Type u
  | orig (v : V)
  | sub (u v : V) (h : G.Adj u v) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ len u v)

/-- The digraph obtained by subdividing each edge `(u, v)` of `G` exactly `len u v` times. -/
@[expose] def multiSubDigraph {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
    Digraph (MultiSubVertex G len) where
  Adj a b :=
    match a, b with
    | .orig u, .orig v => G.Adj u v ∧ len u v = 0
    | .orig u, .sub u' v' _ k _ _ => u = u' ∧ k = len u' v'
    | .sub u v _ k _ _, .sub u' v' _ k' _ _ => u = u' ∧ v = v' ∧ k = k' + 1
    | .sub _ v _ k _ _, .orig v' => v = v' ∧ k = 1

/-- Embedding of original vertices into `MultiSubVertex G len`. -/
def multiSubEmbed {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
    V ↪ MultiSubVertex G len :=
  ⟨MultiSubVertex.orig, fun _ _ h ↦ by cases h; rfl⟩

/-- Incrementing `len u₀ v₀` by `1` on an edge `(u₀, v₀)` corresponds to one single-edge
subdivision step (subdividing the last edge entering `orig v₀`). -/
private theorem isSubdivision_multiSub_step {V : Type u} [DecidableEq V]
    (G : Digraph V) (len : V → V → ℕ) (u₀ v₀ : V) (h₀ : G.Adj u₀ v₀)
    (hsub : IsSubdivision G (multiSubDigraph G len) (multiSubEmbed G len)) :
    let len' : V → V → ℕ := fun u v ↦ if u = u₀ ∧ v = v₀ then len u v + 1 else len u v
    IsSubdivision G (multiSubDigraph G len') (multiSubEmbed G len') := by
  intro len'
  let src : MultiSubVertex G len :=
    if hlen : 0 < len u₀ v₀ then .sub u₀ v₀ h₀ 1 (by omega) hlen else .orig u₀
  have hsrc_adj : (multiSubDigraph G len).Adj src (.orig v₀) := by
    dsimp only [src]
    split_ifs with hlen
    · exact ⟨rfl, rfl⟩
    · exact ⟨h₀, by omega⟩
  have h1 : IsSubdivision G (subdivideOneDigraph (multiSubDigraph G len) src (.orig v₀))
      ((multiSubEmbed G len).trans ⟨Option.some, Option.some_injective _⟩) :=
    IsSubdivision.step hsub (isSingleSubdivision_subdivideOne _ hsrc_adj)
  have hlen'_eq : len' u₀ v₀ = len u₀ v₀ + 1 := by simp [len']
  have hlen'_ne : ∀ u v, ¬(u = u₀ ∧ v = v₀) → len' u v = len u v := fun u v h ↦ by
    simp [len', h]
  let toFun : Option (MultiSubVertex G len) → MultiSubVertex G len'
    | none => .sub u₀ v₀ h₀ 1 (le_refl 1) (by rw [hlen'_eq]; omega)
    | some (.orig v) => .orig v
    | some (.sub u v h k hk1 hk2) =>
      if huv : u = u₀ ∧ v = v₀ then
        .sub u v h (k + 1) (by omega)
          (by rw [show len' u v = len u v + 1 by simp [len', huv]]; omega)
      else
        .sub u v h k hk1 (by rw [hlen'_ne u v huv]; exact hk2)
  let invFun : MultiSubVertex G len' → Option (MultiSubVertex G len)
    | .orig v => some (.orig v)
    | .sub u v h k hk1 hk2 =>
      if huv : u = u₀ ∧ v = v₀ then
        if hk : k = 1 then none
        else some (.sub u v h (k - 1) (by omega)
          (by rw [show len' u v = len u v + 1 by simp [len', huv]] at hk2; omega))
      else
        some (.sub u v h k hk1 (by rw [hlen'_ne u v huv] at hk2; exact hk2))
  let e : Option (MultiSubVertex G len) ≃ MultiSubVertex G len' :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        cases x with
        | none => simp [toFun, invFun]
        | some y =>
          cases y with
          | orig v => rfl
          | sub u v h k hk1 hk2 =>
            dsimp only [toFun]
            split_ifs with huv
            · rcases huv with ⟨rfl, rfl⟩
              have hk0 : ¬ k + 1 = 1 := by omega
              simp only [invFun, and_self, ↓reduceDIte, hk0, Nat.add_sub_cancel]
            · simp [invFun, huv]
      right_inv := fun y ↦ by
        cases y with
        | orig v => rfl
        | sub u v h k hk1 hk2 =>
          dsimp only [invFun]
          split_ifs with huv hk
          · rcases huv with ⟨rfl, rfl⟩
            subst hk
            rfl
          · rcases huv with ⟨rfl, rfl⟩
            simp only [toFun, and_self, ↓reduceDIte]
            have hk_eq : k - 1 + 1 = k := by omega
            congr 1
          · simp only [toFun, huv, ↓reduceDIte] }
  have hcomp : ((multiSubEmbed G len).trans ⟨Option.some, Option.some_injective _⟩).trans
      e.toEmbedding = multiSubEmbed G len' := by
    ext v
    rfl
  rw [← hcomp]
  refine IsSubdivision.iso h1 e fun a b ↦ ?_
  constructor
  · intro hab
    rcases hab with ⟨x, y, rfl, rfl, hxy, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases x with
      | orig u =>
        cases y with
        | orig v =>
          rcases hxy with ⟨hadj, hlen0⟩
          have hne_uv : ¬(u = u₀ ∧ v = v₀) := by
            intro huv
            rcases huv with ⟨rfl, rfl⟩
            apply hne
            refine ⟨?_, rfl⟩
            simp [src, hlen0]
          exact ⟨hadj, by rw [hlen'_ne u v hne_uv]; exact hlen0⟩
        | sub u' v' h' k' hk1' hk2' =>
          rcases hxy with ⟨rfl, rfl⟩
          dsimp only [e, Equiv.coe_fn_mk, toFun]
          split_ifs with huv
          · exact ⟨rfl, by simp [len', huv]⟩
          · exact ⟨rfl, (hlen'_ne u v' huv).symm⟩
      | sub u v h k hk1 hk2 =>
        cases y with
        | orig v' =>
          rcases hxy with ⟨rfl, rfl⟩
          have hne_uv : ¬(u = u₀ ∧ v = v₀) := by
            intro huv
            rcases huv with ⟨rfl, rfl⟩
            apply hne
            refine ⟨?_, rfl⟩
            simp [src, show 0 < len u v by omega]
          dsimp only [e, Equiv.coe_fn_mk, toFun]
          rw [dite_eq_right hne_uv]
          exact ⟨rfl, rfl⟩
        | sub u' v' h' k' hk1' hk2' =>
          rcases hxy with ⟨rfl, rfl, rfl⟩
          dsimp only [e, Equiv.coe_fn_mk, toFun]
          split_ifs with huv
          · exact ⟨rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl⟩
    · by_cases hlen : 0 < len u₀ v₀
      · simp [src, hlen, e, toFun, multiSubDigraph]
      · have h0 : len u₀ v₀ = 0 := by omega
        simp [src, e, toFun, multiSubDigraph, len', h0]
    · exact ⟨rfl, rfl⟩
  · intro hab
    cases a with
    | none =>
      cases b with
      | none => simp [e, toFun, multiSubDigraph] at hab
      | some y =>
        cases y with
        | orig v' =>
          simp only [e, Equiv.coe_fn_mk, toFun, multiSubDigraph] at hab
          exact Or.inr (Or.inr
            ⟨rfl, congrArg Option.some (congrArg MultiSubVertex.orig hab.1.symm)⟩)
        | sub u' v' h' k' hk1' hk2' =>
          dsimp only [e, Equiv.coe_fn_mk, toFun] at hab
          split_ifs at hab with huv
          · simp only [multiSubDigraph] at hab; omega
          · simp only [multiSubDigraph] at hab; exact absurd ⟨hab.1.symm, hab.2.1.symm⟩ huv
    | some x =>
      cases b with
      | none =>
        cases x with
        | orig u =>
          simp only [e, Equiv.coe_fn_mk, toFun, multiSubDigraph] at hab
          rcases hab with ⟨rfl, hlen1⟩
          rw [hlen'_eq] at hlen1
          have h0 : len u v₀ = 0 := by omega
          exact Or.inr (Or.inl ⟨by simp [src, h0], rfl⟩)
        | sub u v h k hk1 hk2 =>
          dsimp only [e, Equiv.coe_fn_mk, toFun] at hab
          split_ifs at hab with huv
          · rcases huv with ⟨rfl, rfl⟩
            simp only [multiSubDigraph] at hab
            have hk1_eq : k = 1 := by omega
            subst hk1_eq
            exact Or.inr (Or.inl ⟨by simp [src, show 0 < len u v by omega], rfl⟩)
          · simp only [multiSubDigraph] at hab
            exact absurd ⟨hab.1, hab.2.1⟩ huv
      | some y =>
        cases x with
        | orig u =>
          cases y with
          | orig v =>
            simp only [e, Equiv.coe_fn_mk, toFun, multiSubDigraph] at hab
            rcases hab with ⟨hadj, hlen0⟩
            have hne_uv : ¬(u = u₀ ∧ v = v₀) := by
              rintro ⟨rfl, rfl⟩; rw [hlen'_eq] at hlen0; omega
            rw [hlen'_ne u v hne_uv] at hlen0
            refine Or.inl ⟨.orig u, .orig v, rfl, rfl, ⟨hadj, hlen0⟩, ?_⟩
            rintro ⟨hsrc, hv⟩
            have hv' : v = v₀ := by cases hv; rfl
            subst hv'
            by_cases hp : 0 < len u₀ v
            · simp [src, hp] at hsrc
            · simp only [src, hp, ↓reduceDIte, MultiSubVertex.orig.injEq] at hsrc
              exact hne_uv ⟨hsrc, rfl⟩
          | sub u' v' h' k' hk1' hk2' =>
            dsimp only [e, Equiv.coe_fn_mk, toFun] at hab
            split_ifs at hab with huv
            · rcases huv with ⟨rfl, rfl⟩
              simp only [multiSubDigraph] at hab
              rcases hab with ⟨rfl, hk⟩
              have hk' : k' = len u v' := by simp only [len', and_self, ↓reduceIte] at hk; omega
              refine Or.inl ⟨.orig u, .sub u v' h' k' hk1' hk2', rfl, rfl, ⟨rfl, hk'⟩, ?_⟩
              rintro ⟨_, h⟩; cases h
            · simp only [multiSubDigraph] at hab
              rcases hab with ⟨rfl, hk⟩
              rw [hlen'_ne u v' huv] at hk
              refine Or.inl ⟨.orig u, .sub u v' h' k' hk1' hk2', rfl, rfl, ⟨rfl, hk⟩, ?_⟩
              rintro ⟨_, h⟩; cases h
        | sub u v h k hk1 hk2 =>
          cases y with
          | orig v' =>
            dsimp only [e, Equiv.coe_fn_mk, toFun] at hab
            split_ifs at hab with huv
            · simp only [multiSubDigraph] at hab; omega
            · simp only [multiSubDigraph] at hab
              rcases hab with ⟨rfl, rfl⟩
              refine Or.inl ⟨.sub u v h 1 hk1 hk2, .orig v, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
              rintro ⟨hsrc, hv⟩
              have hv' : v = v₀ := by cases hv; rfl
              subst hv'
              by_cases hp : 0 < len u₀ v
              · simp only [src, hp, ↓reduceDIte, MultiSubVertex.sub.injEq] at hsrc
                exact huv ⟨hsrc.1, rfl⟩
              · simp [src, hp] at hsrc
          | sub u' v' h' k' hk1' hk2' =>
            dsimp only [e, Equiv.coe_fn_mk, toFun] at hab
            by_cases huv : u = u₀ ∧ v = v₀
            · by_cases huv' : u' = u₀ ∧ v' = v₀
              · rcases huv with ⟨rfl, rfl⟩; rcases huv' with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceDIte, multiSubDigraph] at hab
                refine Or.inl ⟨.sub _ _ h k hk1 hk2, .sub _ _ h' k' hk1' hk2', rfl, rfl,
                  ⟨rfl, rfl, by omega⟩, ?_⟩
                rintro ⟨_, hcon⟩; cases hcon
              · rcases huv with ⟨rfl, rfl⟩
                simp only [and_self, huv', ↓reduceDIte, multiSubDigraph] at hab
                exact absurd ⟨hab.1.symm, hab.2.1.symm⟩ huv'
            · by_cases huv' : u' = u₀ ∧ v' = v₀
              · rcases huv' with ⟨rfl, rfl⟩
                simp only [huv, and_self, ↓reduceDIte, multiSubDigraph] at hab
                exact absurd ⟨hab.1, hab.2.1⟩ huv
              · simp only [huv, huv', ↓reduceDIte, multiSubDigraph] at hab
                rcases hab with ⟨rfl, rfl, hk⟩
                refine Or.inl ⟨.sub u v h k hk1 hk2, .sub u v h' k' hk1' hk2', rfl, rfl,
                  ⟨rfl, rfl, hk⟩, ?_⟩
                rintro ⟨_, hcon⟩; cases hcon

/-- For any finite digraph `G` and nonnegative edge-subdivision counts `len : V → V → ℕ`,
`multiSubDigraph G len` is a subdivision of `G` in the inductive multi-step sense. -/
theorem isSubdivision_multiSubDigraph {V : Type u} [Finite V]
    (G : Digraph V) (len : V → V → ℕ)
    (hzero : ∀ u v, ¬ G.Adj u v → len u v = 0) :
    IsSubdivision G (multiSubDigraph G len) (multiSubEmbed G len) := by
  classical
  let := Fintype.ofFinite V
  suffices h : ∀ N : ℕ, ∀ (f : V → V → ℕ),
      (∀ u v, ¬ G.Adj u v → f u v = 0) →
      (∑ u : V, ∑ v : V, f u v) = N →
      IsSubdivision G (multiSubDigraph G f) (multiSubEmbed G f) from
    h _ len hzero rfl
  intro N
  induction N with
  | zero =>
    intro f _ hsum
    have hf0 : ∀ u v, f u v = 0 := by
      intro u v
      have h1 : ∑ v' : V, f u v' = 0 :=
        Finset.sum_eq_zero_iff.mp hsum u (Finset.mem_univ u)
      exact Finset.sum_eq_zero_iff.mp h1 v (Finset.mem_univ v)
    let e : V ≃ MultiSubVertex G f :=
      { toFun := MultiSubVertex.orig
        invFun := fun x ↦ match x with
          | .orig v => v
          | .sub u v _ k hk1 hk2 => absurd (hf0 u v ▸ hk2) (by omega)
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ match x with
          | .orig _ => rfl
          | .sub u v _ k hk1 hk2 => absurd (hf0 u v ▸ hk2) (by omega) }
    have hcomp : (Function.Embedding.refl V).trans e.toEmbedding = multiSubEmbed G f := by
      ext v; rfl
    rw [← hcomp]
    refine IsSubdivision.iso (IsSubdivision.refl G) e fun a b ↦ ?_
    simp [e, multiSubDigraph, hf0]
  | succ N ih =>
    intro f hfzero hsum
    have hpos : ∃ u₀ v₀, 0 < f u₀ v₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ u : V, ∑ v : V, f u v = 0 :=
        Finset.sum_eq_zero fun u _ ↦
          Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (hall u v)
      omega
    obtain ⟨u₀, v₀, hpos0⟩ := hpos
    have hadj0 : G.Adj u₀ v₀ := by
      by_contra hna
      have := hfzero u₀ v₀ hna
      omega
    let f' : V → V → ℕ := fun u v ↦ if u = u₀ ∧ v = v₀ then f u v - 1 else f u v
    have hf'zero : ∀ u v, ¬ G.Adj u v → f' u v = 0 := by
      intro u v hna
      dsimp only [f']
      split_ifs <;> simp [hfzero u v hna]
    have hsum' : ∑ u : V, ∑ v : V, f' u v = N := by
      have hdiff : ∑ u : V, ∑ v : V, f u v = (∑ u : V, ∑ v : V, f' u v) + 1 := by
        have hinner : ∀ u : V, ∑ v : V, f u v =
            (∑ v : V, f' u v) + if u = u₀ then 1 else 0 := by
          intro u
          by_cases hu : u = u₀
          · subst hu
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
            have hrest : ∑ x ∈ Finset.univ.erase v₀, f u x =
                ∑ x ∈ Finset.univ.erase v₀, f' u x :=
              Finset.sum_congr rfl fun x hx ↦ by
                have hne : x ≠ v₀ := (Finset.mem_erase.mp hx).1
                simp [f', hne]
            rw [hrest]
            have hf'0 : f' u v₀ = f u v₀ - 1 := by simp [f']
            omega
          · simp only [hu, ↓reduceIte, Nat.add_zero]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [f', hu]
        simp_rw [hinner, Finset.sum_add_distrib]
        simp
      omega
    have hstep := isSubdivision_multiSub_step G f' u₀ v₀ hadj0 (ih f' hf'zero hsum')
    have hfeq : (fun u v ↦ if u = u₀ ∧ v = v₀ then f' u v + 1 else f' u v) = f := by
      funext u v
      dsimp only [f']
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; omega
      · rfl
    rwa [hfeq] at hstep


/-! ### Cable Subdivision and Partition Construction -/

/-- For `v < s` and `0 < b₀`, the block index `v / b₀` is strictly less than `⌈s / b₀⌉`. -/
theorem div_lt_ceilDiv {v s b₀ : ℕ} (hv : v < s) (hb₀ : 0 < b₀) :
    v / b₀ < (s + b₀ - 1) / b₀ := by
  have hq : s ≤ (s + b₀ - 1) / b₀ * b₀ := by
    have hmod := Nat.div_add_mod (s + b₀ - 1) b₀
    have hlt_mod := Nat.mod_lt (s + b₀ - 1) hb₀
    have hmul : (s + b₀ - 1) / b₀ * b₀ = b₀ * ((s + b₀ - 1) / b₀) := Nat.mul_comm _ _
    omega
  have h1 : v / b₀ * b₀ ≤ v := Nat.div_mul_le_self v b₀
  have h2 : v / b₀ * b₀ < (s + b₀ - 1) / b₀ * b₀ := lt_of_le_of_lt h1 (lt_of_lt_of_le hv hq)
  exact (Nat.mul_lt_mul_right hb₀).mp h2

section CableConstruction

variable {s : ℕ} (G : Digraph (Fin s))

/-- Incoming-edge rank of `u` among incoming neighbors of `v` in `G`. -/
@[expose] noncomputable def inEdgeRank (u v : Fin s) : ℕ :=
  ((inNeighbors G v).filter fun w ↦ w < u).card

theorem inEdgeRank_lt_inDegree {u v : Fin s} (h : G.Adj u v) :
    inEdgeRank G u v < inDegree G v := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨u, mem_inNeighbors.mpr h, by simp⟩

theorem inEdgeRank_injective {v : Fin s} {u₁ u₂ : Fin s} (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v)
    (heq : inEdgeRank G u₁ v = inEdgeRank G u₂ v) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exfalso
    have hlt_card : inEdgeRank G u₁ v < inEdgeRank G u₂ v := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨u₁, Finset.mem_filter.mpr ⟨mem_inNeighbors.mpr h₁, hlt⟩, by simp⟩
      · intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hw.2.trans hlt⟩
    omega
  · rfl
  · exfalso
    have hlt_card : inEdgeRank G u₂ v < inEdgeRank G u₁ v := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨u₂, Finset.mem_filter.mpr ⟨mem_inNeighbors.mpr h₂, hgt⟩, by simp⟩
      · intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hw.2.trans hgt⟩
    omega

/-- Edge subdivision length in the cable construction: an edge `(u, v)` with `u ∈ B_i`
and `v ∈ B_j` (`i < j`) is subdivided `j - i - 1` times (0 times if `j ≤ i + 1`). -/
@[expose] noncomputable def cableLen (b₀ : ℕ) (u v : Fin s) : ℕ := by
  classical
  exact if G.Adj u v then v.val / b₀ - u.val / b₀ - 1 else 0

/-- The subdivided graph `G'`. -/
noncomputable abbrev cableSubdivision (b₀ : ℕ) :
    Digraph (MultiSubVertex G (cableLen G b₀)) :=
  multiSubDigraph G (cableLen G b₀)

/-- `cableSubdivision G b₀` is an `IsSubdivision` of `G`. -/
theorem isSubdivision_cableSubdivision (b₀ : ℕ) :
    IsSubdivision G (cableSubdivision G b₀) (multiSubEmbed G (cableLen G b₀)) := by
  apply isSubdivision_multiSubDigraph
  intro u v hna
  classical
  simp [cableLen, hna]

/-- `Fintype` instance on `MultiSubVertex G len` for finite `G`. -/
noncomputable instance instFintypeMultiSubVertex (len : Fin s → Fin s → ℕ) :
    Fintype (MultiSubVertex G len) := by
  classical
  let toSum : MultiSubVertex G len → Fin s ⊕ Σ p : Fin s × Fin s, Fin (len p.1 p.2)
    | .orig v => .inl v
    | .sub u v _ k hk1 hk2 => .inr ⟨(u, v), ⟨k - 1, by dsimp only; omega⟩⟩
  refine Fintype.ofInjective toSum fun a b hab ↦ ?_
  cases a with
  | orig v₁ =>
    cases b with
    | orig v₂ => rw [Sum.inl.inj hab]
    | sub _ _ _ _ _ _ => cases hab
  | sub u₁ v₁ h₁ k₁ hk1₁ hk2₁ =>
    cases b with
    | orig _ => cases hab
    | sub u₂ v₂ h₂ k₂ hk1₂ hk2₂ =>
      have hpair := Sum.inr.inj hab
      have hp : (u₁, v₁) = (u₂, v₂) := congrArg Sigma.fst hpair
      have hu : u₁ = u₂ := congrArg Prod.fst hp
      have hv : v₁ = v₂ := congrArg Prod.snd hp
      subst hu; subst hv
      have hk' : k₁ - 1 = k₂ - 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hpair).2)
      obtain rfl : k₁ = k₂ := by omega
      rfl

/-- Block identifiers of the partition `P`: initial blocks `B_j` (`init j`) and
cable blocks `B_{j, k}^ℓ` (`cable j k ℓ` with `1 ≤ k < j`, `0 ≤ ℓ < d' - 1`). -/
inductive CableBlock (numLayers d' : ℕ) where
  /-- Initial block `B_j` at layer `j`. -/
  | init (j : Fin numLayers)
  /-- Cable block `B_{j, k}^ℓ` at layer `j - k`. -/
  | cable (j k : Fin numLayers) (ℓ : Fin (d' - 1))
  deriving DecidableEq

noncomputable instance instFintypeCableBlock (numLayers d' : ℕ) :
    Fintype (CableBlock numLayers d') :=
  Fintype.ofEquiv (Fin numLayers ⊕ Fin numLayers × Fin numLayers × Fin (d' - 1))
    { toFun := fun | .inl j => .init j | .inr (j, k, ℓ) => .cable j k ℓ
      invFun := fun | .init j => .inl j | .cable j k ℓ => .inr (j, k, ℓ)
      left_inv := fun x ↦ by rcases x with j | ⟨j, k, ℓ⟩ <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }

/-- Initial block size `b₀ = ⌊(d' - 1) * b / d⌋`. -/
@[expose] def initBlockSize (d d' b : ℕ) : ℕ := (d' - 1) * b / d

/-- Layer count `⌈s / b₀⌉` of the cable construction. -/
@[expose] def cableNumLayers (s d d' b : ℕ) : ℕ :=
  let b₀ := initBlockSize d d' b
  (s + b₀ - 1) / b₀

/-- Layer index of a `CableBlock`: `layer (B_j) = j` and `layer (B_{j, k}^ℓ) = j - k`. -/
@[expose] def cableBlockLayer {numLayers d' : ℕ} : CableBlock numLayers d' → ℕ
  | .init j => j.val
  | .cable j k _ => j.val - k.val

/-- The partition map `P` assigning every vertex of `G'` to its initial or cable
block. -/
@[expose] noncomputable def cablePartition (d d' b : ℕ) (hd : 0 < d)
    (hdeg : ∀ v, inDegree G v ≤ d)
    (_hd' : 2 ≤ d') (hb : d ≤ (d' - 1) * b) :
    MultiSubVertex G (cableLen G (initBlockSize d d' b)) →
      CableBlock (cableNumLayers s d d' b) d' :=
  let b₀ := initBlockSize d d' b
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hdiv_lt : ∀ v : Fin s, v.val / b₀ < cableNumLayers s d d' b :=
    fun v ↦ div_lt_ceilDiv v.isLt hb₀_pos
  fun x ↦
    match x with
    | .orig v => .init ⟨v.val / b₀, hdiv_lt v⟩
    | .sub u v h k hk1 hk2 =>
      have hk_lt : k < cableNumLayers s d d' b := by
        have hle : k ≤ v.val / b₀ - u.val / b₀ - 1 := by
          classical
          simpa [cableLen, h, b₀] using hk2
        have hvlt := hdiv_lt v
        have hle2 : k ≤ v.val / b₀ := le_trans hle (le_trans (Nat.sub_le _ 1) (Nat.sub_le _ _))
        exact lt_of_le_of_lt hle2 hvlt
      have hrank : inEdgeRank G u v < d :=
        lt_of_lt_of_le (inEdgeRank_lt_inDegree G h) (hdeg v)
      have hr_lt : (d * (v.val % b₀) + inEdgeRank G u v) / b < d' - 1 := by
        have hb_pos : 0 < b := by
          rcases Nat.eq_zero_or_pos b with rfl | hp
          · simp at hb; omega
          · exact hp
        rw [Nat.div_lt_iff_lt_mul hb_pos]
        have hmod : v.val % b₀ < b₀ := Nat.mod_lt v.val hb₀_pos
        have hmul : d * b₀ ≤ (d' - 1) * b := by
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self ((d' - 1) * b) d
        have h1 : d * (v.val % b₀) + inEdgeRank G u v < d * b₀ := by
          have : d * (v.val % b₀) + d ≤ d * b₀ := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left d hmod
          omega
        omega
      .cable ⟨v.val / b₀, hdiv_lt v⟩ ⟨k, hk_lt⟩
        ⟨(d * (v.val % b₀) + inEdgeRank G u v) / b, hr_lt⟩

/-- Size bound: every part of `cablePartition` has cardinality at most `b`. -/
theorem card_cablePartition_fiber_le {d d' b : ℕ} (hd : 0 < d)
    (hdeg : ∀ v, inDegree G v ≤ d)
    (hd' : 2 ≤ d') (hd'_le : d' ≤ d + 1) (hb : d ≤ (d' - 1) * b)
    (B : CableBlock (cableNumLayers s d d' b) d') :
    (Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hd' hb x = B).card ≤ b := by
  classical
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hb₀_le : b₀ ≤ b := by
    rw [hb₀_def, initBlockSize, Nat.div_le_iff_le_mul_add_pred hd]
    have : d' - 1 ≤ d := by omega
    nlinarith
  cases B with
  | init j =>
    let S := Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hd' hb x = .init j
    have hinj : Set.InjOn (fun x : MultiSubVertex G (cableLen G b₀) ↦
        match x with | .orig v => v.val % b₀ | .sub _ _ _ _ _ _ => 0) (S : Set _) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      cases x with
      | sub _ _ _ _ _ _ => simp [cablePartition] at hx'
      | orig v₁ =>
        cases y with
        | sub _ _ _ _ _ _ => simp [cablePartition] at hy'
        | orig v₂ =>
          simp only [cablePartition, CableBlock.init.injEq] at hx' hy'
          have hd1 : v₁.val / b₀ = j.val := congrArg Fin.val hx'
          have hd2 : v₂.val / b₀ = j.val := congrArg Fin.val hy'
          dsimp only at hxy
          congr 1
          apply Fin.ext
          have h1 := Nat.div_add_mod v₁.val b₀
          have h2 := Nat.div_add_mod v₂.val b₀
          rw [hd1] at h1
          rw [hd2] at h2
          omega
    have hmaps : Set.MapsTo (fun x : MultiSubVertex G (cableLen G b₀) ↦
        match x with | .orig v => v.val % b₀ | .sub _ _ _ _ _ _ => 0)
        (S : Set _) (Finset.range b₀ : Set ℕ) := by
      intro x hx
      cases x with
      | orig v => exact Finset.mem_range.mpr (Nat.mod_lt v.val hb₀_pos)
      | sub _ _ _ _ _ _ =>
        have hx' := (Finset.mem_filter.mp hx).2
        simp [cablePartition] at hx'
    calc S.card ≤ (Finset.range b₀).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = b₀ := Finset.card_range b₀
      _ ≤ b := hb₀_le
  | cable j k ℓ =>
    let S := Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hd' hb x = .cable j k ℓ
    have hb_pos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hp
      · simp at hb; omega
      · exact hp
    let slot : MultiSubVertex G (cableLen G b₀) → ℕ := fun x ↦
      match x with
      | .orig _ => 0
      | .sub u v _ _ _ _ => (d * (v.val % b₀) + inEdgeRank G u v) % b
    have hinj : Set.InjOn slot (S : Set _) := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      cases x with
      | orig _ => simp [cablePartition] at hx'
      | sub u₁ v₁ h₁ k₁ hk1₁ hk2₁ =>
        cases y with
        | orig _ => simp [cablePartition] at hy'
        | sub u₂ v₂ h₂ k₂ hk1₂ hk2₂ =>
          simp only [cablePartition, CableBlock.cable.injEq] at hx' hy'
          obtain ⟨hv₁, hk₁, hℓ₁⟩ := hx'
          obtain ⟨hv₂, hk₂, hℓ₂⟩ := hy'
          have hdv1 : v₁.val / b₀ = j.val := congrArg Fin.val hv₁
          have hdv2 : v₂.val / b₀ = j.val := congrArg Fin.val hv₂
          have hk1v : k₁ = k.val := congrArg Fin.val hk₁
          have hk2v : k₂ = k.val := congrArg Fin.val hk₂
          have hℓ1v : (d * (v₁.val % b₀) + inEdgeRank G u₁ v₁) / b = ℓ.val := congrArg Fin.val hℓ₁
          have hℓ2v : (d * (v₂.val % b₀) + inEdgeRank G u₂ v₂) / b = ℓ.val := congrArg Fin.val hℓ₂
          have hkeq : k₁ = k₂ := by omega
          subst hkeq
          have hr₁ := Nat.div_add_mod (d * (v₁.val % b₀) + inEdgeRank G u₁ v₁) b
          have hr₂ := Nat.div_add_mod (d * (v₂.val % b₀) + inEdgeRank G u₂ v₂) b
          rw [hℓ1v] at hr₁
          rw [hℓ2v] at hr₂
          dsimp only [slot] at hxy
          have hreq : d * (v₁.val % b₀) + inEdgeRank G u₁ v₁ =
              d * (v₂.val % b₀) + inEdgeRank G u₂ v₂ := by omega
          have hrank₁ : inEdgeRank G u₁ v₁ < d :=
            lt_of_lt_of_le (inEdgeRank_lt_inDegree G h₁) (hdeg v₁)
          have hrank₂ : inEdgeRank G u₂ v₂ < d :=
            lt_of_lt_of_le (inEdgeRank_lt_inDegree G h₂) (hdeg v₂)
          have hmod_v : v₁.val % b₀ = v₂.val % b₀ := by
            have hq1 : (d * (v₁.val % b₀) + inEdgeRank G u₁ v₁) / d = v₁.val % b₀ := by
              rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hrank₁, Nat.add_zero]
            have hq2 : (d * (v₂.val % b₀) + inEdgeRank G u₂ v₂) / d = v₂.val % b₀ := by
              rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hrank₂, Nat.add_zero]
            rw [← hq1, ← hq2, hreq]
          have hveq : v₁ = v₂ := by
            apply Fin.ext
            have h1 := Nat.div_add_mod v₁.val b₀
            have h2 := Nat.div_add_mod v₂.val b₀
            rw [hdv1] at h1
            rw [hdv2] at h2
            omega
          subst hveq
          have hrank_eq : inEdgeRank G u₁ v₁ = inEdgeRank G u₂ v₁ := by omega
          have hueq : u₁ = u₂ := inEdgeRank_injective G h₁ h₂ hrank_eq
          subst hueq
          rfl
    have hmaps : Set.MapsTo slot (S : Set _) (Finset.range b : Set ℕ) := by
      intro x _
      cases x with
      | orig _ => exact Finset.mem_range.mpr hb_pos
      | sub _ _ _ _ _ _ => exact Finset.mem_range.mpr (Nat.mod_lt _ hb_pos)
    calc S.card ≤ (Finset.range b).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = b := Finset.card_range b

private theorem nat_sub_sub_eq {a b : ℕ} (h : 1 ≤ a - b - 1) :
    a - (a - b - 1) = b + 1 ∧ 2 ≤ a := by omega

/-- Incoming-block characterization:
every edge in the quotient graph `G' / P` enters either `B_j` from `{B_{j-1}} ∪ {B_{j,1}^ℓ}` or
`B_{j,k}^ℓ` from `{B_{j-k-1}, B_{j,k+1}^ℓ}`, and strictly increases `cableBlockLayer` by `1`. -/
theorem cableQuotient_adj_cases {d d' b : ℕ} (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, inDegree G v ≤ d)
    (hd' : 2 ≤ d') (hb : d ≤ (d' - 1) * b)
    {A B : CableBlock (cableNumLayers s d d' b) d'}
    (hadj : (quotientDigraph (cableSubdivision G (initBlockSize d d' b))
      (cablePartition G d d' b hd hdeg hd' hb)).Adj A B) :
    cableBlockLayer B = cableBlockLayer A + 1 ∧
      match B with
      | .init j =>
        (∃ hj : j.val - 1 < cableNumLayers s d d' b, A = .init ⟨j.val - 1, hj⟩) ∨
        (∃ (h1 : 1 < cableNumLayers s d d' b) (ℓ : Fin (d' - 1)), A = .cable j ⟨1, h1⟩ ℓ)
      | .cable j k ℓ =>
        (∃ hsub : j.val - k.val - 1 < cableNumLayers s d d' b,
          A = .init ⟨j.val - k.val - 1, hsub⟩) ∨
        (∃ hk1 : k.val + 1 < cableNumLayers s d d' b, A = .cable j ⟨k.val + 1, hk1⟩ ℓ) := by
  classical
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  rcases hadj with ⟨hne, x, y, rfl, rfl, hxy⟩
  cases x with
  | orig u =>
    cases y with
    | orig v =>
      rcases hxy with ⟨huv, hlen0⟩
      set xu := u.val / b₀ with hxu
      set xv := v.val / b₀ with hxv
      have hdiv_le : xu ≤ xv := Nat.div_le_div_right (htop u v huv).le
      have hlen0' : xv - xu - 1 = 0 := by simpa [cableLen, huv, ← hb₀_def, ← hxu, ← hxv] using hlen0
      have hne_div : xu ≠ xv := by
        intro heq
        apply hne
        simp only [cablePartition, ← hb₀_def]
        congr 1; exact Fin.ext heq
      have hsucc : xv = xu + 1 := by omega
      have hu_lt : xu < cableNumLayers s d d' b := div_lt_ceilDiv u.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def, ← hxu, ← hxv] using hsucc, ?_⟩
      simp only [cablePartition, ← hb₀_def]
      left
      refine ⟨by change xv - 1 < _; rw [hsucc, Nat.add_sub_cancel]; exact hu_lt, ?_⟩
      congr 1; apply Fin.ext; change xu = xv - 1; rw [hsucc, Nat.add_sub_cancel]
    | sub u' v' hv' k hk1 hk2 =>
      rcases hxy with ⟨rfl, rfl⟩
      rw [← hb₀_def] at hk1 hk2
      set xu := u.val / b₀ with hxu
      set xv := v'.val / b₀ with hxv
      have hk_eq : cableLen G b₀ u v' = xv - xu - 1 := by simp [cableLen, hv', hxu, hxv]
      have hdiv_le : xu ≤ xv := Nat.div_le_div_right (htop u v' hv').le
      have hk_pos : 1 ≤ xv - xu - 1 := by rw [← hk_eq]; exact hk1
      have hlayer : xv - cableLen G b₀ u v' = xu + 1 := by
        rw [hk_eq]
        exact (nat_sub_sub_eq hk_pos).1
      have hu_lt : xu < cableNumLayers s d d' b := div_lt_ceilDiv u.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def, ← hxu, ← hxv] using hlayer, ?_⟩
      simp only [cablePartition, ← hb₀_def]
      left
      refine ⟨by
        change xv - cableLen G b₀ u v' - 1 < _
        rw [hlayer, Nat.add_sub_cancel]; exact hu_lt, ?_⟩
      congr 1; apply Fin.ext
      change xu = xv - cableLen G b₀ u v' - 1; rw [hlayer, Nat.add_sub_cancel]
  | sub u v hv k hk1 hk2 =>
    cases y with
    | orig v' =>
      rcases hxy with ⟨rfl, rfl⟩
      rw [← hb₀_def] at hk2
      set xu := u.val / b₀ with hxu
      set xv := v.val / b₀ with hxv
      have hlen_eq : cableLen G b₀ u v = xv - xu - 1 := by simp [cableLen, hv, hxu, hxv]
      have hlen_ge : 1 ≤ xv - xu - 1 := by rw [← hlen_eq]; exact hk2
      have hxv_ge : 2 ≤ xv := (nat_sub_sub_eq hlen_ge).2
      have hlayer : xv = (xv - 1) + 1 := by omega
      have hv_lt : xv < cableNumLayers s d d' b := div_lt_ceilDiv v.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def, ← hxv] using hlayer, ?_⟩
      simp only [cablePartition, ← hb₀_def]
      right
      exact ⟨by omega, _, rfl⟩
    | sub u' v' hv' k' hk1' hk2' =>
      rcases hxy with ⟨rfl, rfl, rfl⟩
      rw [← hb₀_def] at hk2 hk2'
      set xu := u.val / b₀ with hxu
      set xv := v.val / b₀ with hxv
      have hdiv_le : xu ≤ xv := Nat.div_le_div_right (htop u v hv).le
      have hlen_eq : cableLen G b₀ u v = xv - xu - 1 := by simp [cableLen, hv, hxu, hxv]
      have hle_diff : k' + 1 ≤ xv - xu - 1 := by rw [← hlen_eq]; exact hk2
      have hxv_ge : k' + 1 ≤ xv := by
        have h1 : xv - xu - 1 ≤ xv := le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
        omega
      have hlayer : xv - k' = (xv - (k' + 1)) + 1 := by omega
      have hv_lt : xv < cableNumLayers s d d' b := div_lt_ceilDiv v.isLt hb₀_pos
      refine ⟨by simpa [cablePartition, cableBlockLayer, ← hb₀_def, ← hxv] using hlayer, ?_⟩
      simp only [cablePartition, ← hb₀_def]
      right
      exact ⟨by omega, trivial⟩

/-- The quotient graph `G' / P` is a strict `Cslib.LayeredDigraph` with layers in
`0, ..., ⌈s / b₀⌉ - 1`. -/
noncomputable def cableLayeredDigraph {d d' b : ℕ} (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, inDegree G v ≤ d)
    (hd' : 2 ≤ d') (hb : d ≤ (d' - 1) * b) :
    Cslib.LayeredDigraph (CableBlock (cableNumLayers s d d' b) d') where
  toDigraph := quotientDigraph (cableSubdivision G (initBlockSize d d' b))
    (cablePartition G d d' b hd hdeg hd' hb)
  layer := cableBlockLayer
  layer_adj h := (cableQuotient_adj_cases G hd htop hdeg hd' hb h).1

theorem cableBlockLayer_lt {numLayers d' : ℕ} (B : CableBlock numLayers d') :
    cableBlockLayer B < numLayers := by
  cases B with
  | init j => exact j.isLt
  | cable j k _ => exact lt_of_le_of_lt (Nat.sub_le j.val k.val) j.isLt

/-- In-degree bound: every block in `G' / P` has in-degree `≤ d'`. -/
theorem inDegree_cableQuotient_le {d d' b : ℕ} (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, inDegree G v ≤ d)
    (hd' : 2 ≤ d') (hb : d ≤ (d' - 1) * b)
    (B : CableBlock (cableNumLayers s d d' b) d') :
    inDegree (quotientDigraph (cableSubdivision G (initBlockSize d d' b))
      (cablePartition G d d' b hd hdeg hd' hb)) B ≤ d' := by
  classical
  let Q := quotientDigraph (cableSubdivision G (initBlockSize d d' b))
    (cablePartition G d d' b hd hdeg hd' hb)
  cases B with
  | init j =>
    let S₁ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : j.val - 1 < cableNumLayers s d d' b then {.init ⟨j.val - 1, h⟩} else ∅
    let S₂ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : 1 < cableNumLayers s d d' b then
        Finset.univ.image fun ℓ : Fin (d' - 1) ↦ CableBlock.cable j ⟨1, h⟩ ℓ
      else ∅
    have hsub : inNeighbors Q (.init j) ⊆ S₁ ∪ S₂ := by
      intro A hA
      have hcases := (cableQuotient_adj_cases G hd htop hdeg hd' hb (mem_inNeighbors.mp hA)).2
      rcases hcases with ⟨hj, rfl⟩ | ⟨h1, ℓ, rfl⟩
      · exact Finset.mem_union_left _ (by simp [S₁, hj])
      · exact Finset.mem_union_right _ (by simp [S₂, h1])
    have hc1 : S₁.card ≤ 1 := by dsimp only [S₁]; split_ifs <;> simp
    have hc2 : S₂.card ≤ d' - 1 := by
      dsimp only [S₂]
      split_ifs
      · exact (Finset.card_image_le).trans (by simp)
      · simp
    calc (inNeighbors Q (.init j)).card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ 1 + (d' - 1) := Nat.add_le_add hc1 hc2
      _ = d' := by omega
  | cable j k ℓ =>
    let S₁ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : j.val - k.val - 1 < cableNumLayers s d d' b then
        {.init ⟨j.val - k.val - 1, h⟩}
      else ∅
    let S₂ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : k.val + 1 < cableNumLayers s d d' b then
        {.cable j ⟨k.val + 1, h⟩ ℓ}
      else ∅
    have hsub : inNeighbors Q (.cable j k ℓ) ⊆ S₁ ∪ S₂ := by
      intro A hA
      have hcases := (cableQuotient_adj_cases G hd htop hdeg hd' hb (mem_inNeighbors.mp hA)).2
      rcases hcases with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · exact Finset.mem_union_left _ (by simp [S₁, h1])
      · exact Finset.mem_union_right _ (by simp [S₂, h2])
    have hc1 : S₁.card ≤ 1 := by dsimp only [S₁]; split_ifs <;> simp
    have hc2 : S₂.card ≤ 1 := by dsimp only [S₂]; split_ifs <;> simp
    calc (inNeighbors Q (.cable j k ℓ)).card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ 1 + 1 := Nat.add_le_add hc1 hc2
      _ ≤ d' := hd'

end CableConstruction

/-! ### Arithmetic Bounds on Layer Count and Path Length -/

/-- Exact layer-count arithmetic: when `d ∣ (d' - 1) * b`, every path of length `< ⌈s / b₀⌉` has
rational length strictly less than `(d / (d' - 1)) * (s / b)`, and when also `b₀ ∣ s`, the layer
count equals `(d / (d' - 1)) * (s / b)`. -/
theorem cableNumLayers_bounds {s d d' b : ℕ} (hd : 0 < d) (hd' : 2 ≤ d') (hb : d ≤ (d' - 1) * b) :
    let b₀ := initBlockSize d d' b
    0 < b₀ ∧
    cableNumLayers s d d' b ≤ 2 * d * s / ((d' - 1) * b) + 1 ∧
    (d ∣ (d' - 1) * b →
      ((cableNumLayers s d d' b - 1 : ℕ) : ℚ) < ((d : ℚ) / (d' - 1 : ℚ)) * ((s : ℚ) / (b : ℚ)) ∨
        s = 0) ∧
    (d ∣ (d' - 1) * b → b₀ ∣ s →
      (cableNumLayers s d d' b : ℚ) = ((d : ℚ) / (d' - 1 : ℚ)) * ((s : ℚ) / (b : ℚ))) := by
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hp
    · simp at hb; omega
    · exact hp
  have hd'1_pos : (0 : ℚ) < (d' - 1 : ℚ) := by
    have : (1 : ℕ) < d' := by omega
    have hq : (1 : ℚ) < (d' : ℚ) := Nat.one_lt_cast.mpr this
    linarith
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  refine ⟨hb₀_pos, ?_, ?_, ?_⟩
  · have h2b₀ : (d' - 1) * b < 2 * d * b₀ := by
      have hdiv := Nat.div_add_mod ((d' - 1) * b) d
      have hmod := Nat.mod_lt ((d' - 1) * b) hd
      have h1 : d * b₀ + d > (d' - 1) * b := by
        rw [hb₀_def, initBlockSize]; omega
      nlinarith
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · change (0 + b₀ - 1) / b₀ ≤ _
      rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
      exact Nat.zero_le _
    · have hceil : cableNumLayers s d d' b ≤ (s - 1) / b₀ + 1 := by
        change (s + b₀ - 1) / b₀ ≤ _
        rw [show s + b₀ - 1 = (s - 1) + b₀ by omega, Nat.add_div_right _ hb₀_pos]
      have hdiv : (s - 1) / b₀ ≤ 2 * d * s / ((d' - 1) * b) := by
        rw [Nat.le_div_iff_mul_le (by nlinarith)]
        have h1 : (s - 1) / b₀ * b₀ ≤ s - 1 := Nat.div_mul_le_self (s - 1) b₀
        have h2 : (s - 1) / b₀ * ((d' - 1) * b) ≤ (s - 1) / b₀ * (2 * d * b₀) :=
          Nat.mul_le_mul_left _ h2b₀.le
        have h3 : (s - 1) / b₀ * (2 * d * b₀) = 2 * d * ((s - 1) / b₀ * b₀) := by ring
        have h4 : 2 * d * ((s - 1) / b₀ * b₀) ≤ 2 * d * s :=
          Nat.mul_le_mul_left (2 * d) (by omega)
        exact h2.trans (h3.symm ▸ h4)
      omega
  · intro hdvd
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · right; rfl
    · left
      have hb₀_mul : d * b₀ = (d' - 1) * b := Nat.mul_div_cancel' hdvd
      have hceil_sub : cableNumLayers s d d' b - 1 = (s - 1) / b₀ := by
        change (s + b₀ - 1) / b₀ - 1 = (s - 1) / b₀
        rw [show s + b₀ - 1 = (s - 1) + b₀ by omega, Nat.add_div_right _ hb₀_pos,
          Nat.add_sub_cancel]
      rw [hceil_sub]
      have hmul_lt : ((s - 1) / b₀) * b₀ < s := by
        have h1 := Nat.div_mul_le_self (s - 1) b₀
        omega
      have hmul_d : ((s - 1) / b₀) * ((d' - 1) * b) < d * s := by
        calc ((s - 1) / b₀) * ((d' - 1) * b)
            = ((s - 1) / b₀) * (d * b₀) := by rw [hb₀_mul]
          _ = d * (((s - 1) / b₀) * b₀) := by ring
          _ < d * s := Nat.mul_lt_mul_of_pos_left hmul_lt hd
      have hmul_q : (((s - 1) / b₀ : ℕ) : ℚ) * ((d' - 1 : ℚ) * (b : ℚ)) < (d : ℚ) * (s : ℚ) := by
        have hsub : ((d' - 1 : ℕ) : ℚ) = (d' : ℚ) - 1 := Nat.cast_sub (by omega)
        have hq : ((((s - 1) / b₀) * ((d' - 1) * b) : ℕ) : ℚ) < ((d * s : ℕ) : ℚ) :=
          Nat.cast_lt.mpr hmul_d
        push_cast [hsub] at hq
        exact hq
      have hpos_prod : (0 : ℚ) < (d' - 1 : ℚ) * (b : ℚ) := mul_pos hd'1_pos hb_q
      rw [div_mul_div_comm, lt_div_iff₀ hpos_prod]
      exact hmul_q
  · intro hdvd hsb₀
    have hb₀_mul : d * b₀ = (d' - 1) * b := Nat.mul_div_cancel' hdvd
    have hceil_eq : cableNumLayers s d d' b = s / b₀ := by
      obtain ⟨q, rfl⟩ := hsb₀
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · change (b₀ * 0 + b₀ - 1) / b₀ = (b₀ * 0) / b₀
        rw [Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt (by omega), Nat.zero_div]
      · change (b₀ * q + b₀ - 1) / b₀ = (b₀ * q) / b₀
        rw [show b₀ * q + b₀ - 1 = (b₀ - 1) + b₀ * q by omega,
          Nat.add_mul_div_left _ _ hb₀_pos,
          Nat.div_eq_of_lt (by omega : b₀ - 1 < b₀), Nat.zero_add,
          Nat.mul_div_right _ hb₀_pos]
    rw [hceil_eq]
    have hq1 : ((s / b₀ : ℕ) : ℚ) * (b₀ : ℚ) = (s : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hsb₀
    have hq2 : (d : ℚ) * (b₀ : ℚ) = (d' - 1 : ℚ) * (b : ℚ) := by
      have hsub : ((d' - 1 : ℕ) : ℚ) = (d' : ℚ) - 1 := Nat.cast_sub (by omega)
      have hcast := congrArg (Nat.cast (R := ℚ)) hb₀_mul
      push_cast [hsub] at hcast
      exact hcast
    field_simp [hd'1_pos.ne', hb_q.ne']
    nlinarith

/-! ### Main Combinatorial Theorems -/

/-- **Low-degree layered DAG partition**:
For any finite DAG `G` on `V` of size `s = Fintype.card V ≥ 1` with maximum in-degree `≤ d`
(`1 < d`), and any integers `d' ∈ [2, d + 1]` and `b` with `d ≤ (d' - 1) * b`, there exists a
subdivision `G'` of `G` (preserving labels via `ι : V ↪ V'`), a partition `P : V' → Q`, and a
strict layering `L : Cslib.LayeredDigraph Q` on `quotientDigraph G' P` such that:
1. Every part of `P` has size at most `b`.
2. Every vertex of `G' / P` has in-degree at most `d'`.
3. Every layer of `L` is strictly less than `⌈s / b₀⌉`, where `b₀ = ⌊(d' - 1) * b / d⌋`. -/
theorem exists_lowDegree_dag_partition {V : Type} [Fintype V]
    (G : Digraph V) (hDAG : IsDAG G) {d d' b : ℕ}
    (_hs : 1 ≤ Fintype.card V) (hd : 1 < d) (hdeg : ∀ v, inDegree G v ≤ d)
    (hd' : 2 ≤ d') (hd'_le : d' ≤ d + 1) (hb : d ≤ (d' - 1) * b) :
    ∃ (V' Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (ι : V ↪ V') (P : V' → Q) (L : Cslib.LayeredDigraph Q),
      IsSubdivision G G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ b) ∧
      (∀ q : Q, inDegree (quotientDigraph G' P) q ≤ d') ∧
      (∀ q : Q, L.layer q < cableNumLayers (Fintype.card V) d d' b) := by
  classical
  have hd_pos : 0 < d := by omega
  obtain ⟨e, he⟩ := exists_topologicalOrder hDAG
  let s := Fintype.card V
  let Gs : Digraph (Fin s) := ⟨fun u v ↦ G.Adj (e.symm u) (e.symm v)⟩
  have htop : ∀ u v : Fin s, Gs.Adj u v → u < v := by
    intro u v huv
    have hlt := he (e.symm u) (e.symm v) huv
    simpa using hlt
  have hdeg_s : ∀ v : Fin s, inDegree Gs v ≤ d := by
    intro v
    have hcard : inDegree Gs v = inDegree G (e.symm v) := by
      unfold inDegree inNeighbors
      refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ h
        exact e.symm.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨e w, by simp [Gs, hw], e.symm_apply_apply w⟩
    rw [hcard]
    exact hdeg (e.symm v)
  let b₀ := initBlockSize d d' b
  let G' := cableSubdivision Gs b₀
  let P := cablePartition Gs d d' b hd_pos hdeg_s hd' hb
  let L := cableLayeredDigraph Gs hd_pos htop hdeg_s hd' hb
  have hsub_s : IsSubdivision Gs G' (multiSubEmbed Gs (cableLen Gs b₀)) :=
    isSubdivision_cableSubdivision Gs b₀
  have hiso : IsSubdivision G Gs e.toEmbedding := by
    have hcomp : (Function.Embedding.refl V).trans e.toEmbedding = e.toEmbedding := by ext; rfl
    rw [← hcomp]
    refine IsSubdivision.iso (IsSubdivision.refl G) e fun a b ↦ ?_
    simp [Gs]
  have hcomp_sub : ∀ {A B C : Type} {DA : Digraph A} {DB : Digraph B} {DC : Digraph C}
      {f : A ↪ B} {g : B ↪ C},
      IsSubdivision DA DB f → IsSubdivision DB DC g → IsSubdivision DA DC (f.trans g) := by
    intro A B C DA DB DC f g h1 h2
    induction h2 with
    | refl _ => simpa using h1
    | step _ hstep ih =>
      rw [← Function.Embedding.trans_assoc]
      exact IsSubdivision.step (ih h1) hstep
    | iso _ eq hadj ih =>
      rw [← Function.Embedding.trans_assoc]
      exact IsSubdivision.iso (ih h1) eq hadj
  refine ⟨MultiSubVertex Gs (cableLen Gs b₀), CableBlock (cableNumLayers s d d' b) d',
    inferInstance, inferInstance, inferInstance, G',
    e.toEmbedding.trans (multiSubEmbed Gs (cableLen Gs b₀)), P, L,
    hcomp_sub hiso hsub_s, rfl,
    card_cablePartition_fiber_le Gs hd_pos hdeg_s hd' hd'_le hb,
    inDegree_cableQuotient_le Gs hd_pos htop hdeg_s hd' hb,
    fun q ↦ cableBlockLayer_lt q⟩

/-- **Low-degree layered DAG partition (`d' = 2` case)**:
Specializing to `d' = 2` and `b ≥ d` gives a subdivision `G'` and partition `P` with
part size `≤ b`, quotient in-degree `≤ 2`, and every directed path of length `< ⌈s / ⌊b / d⌋⌉`. -/
theorem exists_lowDegree_dag_partition_two {V : Type} [Fintype V]
    (G : Digraph V) (hDAG : IsDAG G) {d b : ℕ}
    (hs : 1 ≤ Fintype.card V) (hd : 1 < d) (hdeg : ∀ v, inDegree G v ≤ d) (hb : d ≤ b) :
    ∃ (V' Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (ι : V ↪ V') (P : V' → Q) (L : Cslib.LayeredDigraph Q),
      IsSubdivision G G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ b) ∧
      (∀ q : Q, inDegree (quotientDigraph G' P) q ≤ 2) ∧
      (∀ (a c : Q) (p : L.Path a c), p.length < cableNumLayers (Fintype.card V) d 2 b) := by
  obtain ⟨V', Q, hFV', hFQ, hDecQ, G', ι, P, L, hsub, hL, hcard, hindeg, hlayer⟩ :=
    exists_lowDegree_dag_partition G hDAG hs hd hdeg (d' := 2) (le_refl 2) (by omega) (by simpa)
  refine ⟨V', Q, hFV', hFQ, hDecQ, G', ι, P, L, hsub, hL, hcard, hindeg, fun a c p ↦ ?_⟩
  have hend := p.layer_end
  have hc := hlayer c
  omega

/-! ### Naive Interval Partition -/

/-- Naive interval partition of a topologically sorted `s`-vertex DAG into `⌈s / b⌉` consecutive
blocks of size at most `b`. -/
@[expose] def naiveBlockPartition (s b : ℕ) (hb : 0 < b) :
    Fin s → Fin ((s + b - 1) / b) :=
  fun v ↦ ⟨v.val / b, div_lt_ceilDiv v.isLt hb⟩

/-- Every block of the naive interval partition has size at most `b`. -/
theorem card_naiveBlockPartition_le {s b : ℕ} (hb : 0 < b) (q : Fin ((s + b - 1) / b)) :
    (Finset.univ.filter fun v : Fin s ↦ naiveBlockPartition s b hb v = q).card ≤ b := by
  let S := Finset.univ.filter fun v : Fin s ↦ naiveBlockPartition s b hb v = q
  have hinj : Set.InjOn (fun v : Fin s ↦ v.val % b) (S : Set _) := by
    intro u hu v hv hmod
    have hu' : u.val / b = q.val := congrArg Fin.val (Finset.mem_filter.mp hu).2
    have hv' : v.val / b = q.val := congrArg Fin.val (Finset.mem_filter.mp hv).2
    dsimp only at hmod
    apply Fin.ext
    have h1 := Nat.div_add_mod u.val b
    have h2 := Nat.div_add_mod v.val b
    rw [hu'] at h1
    rw [hv'] at h2
    omega
  have hmaps : Set.MapsTo (fun v : Fin s ↦ v.val % b) (S : Set _) (Finset.range b : Set ℕ) :=
    fun v _ ↦ Finset.mem_range.mpr (Nat.mod_lt v.val hb)
  calc S.card ≤ (Finset.range b).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = b := Finset.card_range b

/-- The naive quotient graph is a DAG (topologically ordered) and every block has in-degree at
most `d * b` (in particular, `≤ 2 * b` for binary circuits). -/
theorem naiveQuotient_dag_and_inDegree_le {s d b : ℕ} (hb : 0 < b)
    (G : Digraph (Fin s)) (htop : ∀ u v, G.Adj u v → u < v) (hdeg : ∀ v, inDegree G v ≤ d) :
    (∀ p q, (quotientDigraph G (naiveBlockPartition s b hb)).Adj p q → p < q) ∧
    ∀ q, inDegree (quotientDigraph G (naiveBlockPartition s b hb)) q ≤ d * b := by
  classical
  constructor
  · intro p q ⟨hne, u, v, hp, hq, huv⟩
    have hlt : u.val < v.val := htop u v huv
    have hle : u.val / b ≤ v.val / b := Nat.div_le_div_right hlt.le
    have hpv : p.val = u.val / b := (congrArg Fin.val hp).symm
    have hqv : q.val = v.val / b := (congrArg Fin.val hq).symm
    have hne' : u.val / b ≠ v.val / b := fun h ↦ hne (Fin.ext (hpv.trans (h.trans hqv.symm)))
    exact Fin.lt_def.mpr (by omega)
  · intro q
    let Q := quotientDigraph G (naiveBlockPartition s b hb)
    let Bq := Finset.univ.filter fun v : Fin s ↦ naiveBlockPartition s b hb v = q
    let E := Bq.biUnion fun v ↦ inNeighbors G v
    have hsub : inNeighbors Q q ⊆ E.image (naiveBlockPartition s b hb) := by
      intro p hp
      obtain ⟨_, u, v, rfl, hvq, huv⟩ := mem_inNeighbors.mp hp
      refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
      exact Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvq⟩, mem_inNeighbors.mpr huv⟩
    calc (inNeighbors Q q).card
        ≤ (E.image (naiveBlockPartition s b hb)).card := Finset.card_le_card hsub
      _ ≤ E.card := Finset.card_image_le
      _ ≤ ∑ v ∈ Bq, (inNeighbors G v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Bq, d := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = Bq.card * d := by simp [Finset.sum_const]
      _ ≤ b * d := Nat.mul_le_mul_right d (card_naiveBlockPartition_le hb q)
      _ = d * b := Nat.mul_comm b d


end Cslib.Digraph
