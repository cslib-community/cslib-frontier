/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Digraph.Finite
public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import CslibFrontier.Foundations.Relation.Acyclic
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
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Degree Layered DAG Partitioning via Edge-Subdivision Cables

This module formalizes the **combinatorial clauses** of Shalunov's low-degree DAG partition lemma
([Shalunov2026], §3, Lemma 15, and its `d' = 2` specialization in §1, Lemma 5), together with the
motivating naive consecutive-interval partition from §1.

Given a finite acyclic digraph `G` (`Relation.Acyclic G.Adj`) on `s = Fintype.card V` vertices of
maximum in-degree at most `d > 0`, target quotient in-degree `d' ≤ d + 1`, and block size `b` with
`d ≤ (d' - 1) * b` (which automatically forces `2 ≤ d'` and `1 ≤ b`), partitioning a topological
order into initial intervals of width `b₀ = ⌊(d' - 1) * b / d⌋` and subdividing long inter-block
edges into `d' - 1` parallel cable chains of bandwidth `b` yields a multi-step edge subdivision
`G'` and partition `P` such that:

* every block has cardinality at most `b`;
* every vertex of the quotient digraph `G' / P` has in-degree at most `d'`;
* `G' / P` is a strictly layered `Cslib.LayeredDigraph` with layers strictly below
  `cableNumLayers s d d' b = ⌈s / b₀⌉`.

## Scope and provenance

Relative to the statement of [Shalunov2026], §3, Lemma 15, this purely combinatorial module has
two explicit boundaries:

1. **Integer-rounded layer count.** The main theorems state the exact rounded layer count
   `cableNumLayers s d d' b = ⌈s / ⌊(d' - 1) * b / d⌋⌉` produced by the §3.1 construction rather
   than the unrounded `(d / (d' - 1)) * (s / b)` written in the paper's statement.
   `Cslib.Digraph.cableNumLayers_bounds` proves the unconditional bound
   `cableNumLayers s d d' b ≤ 2 * d * s / ((d' - 1) * b) + 1` as well as exact equality
   `(d / (d' - 1)) * (s / b)` when `d ∣ (d' - 1) * b` and `b₀ ∣ s`.
2. **No logspace computability clause.** Lemma 15's fourth clause—that `G'` and `P` can be
   computed in `O(log s)` space from a topologically sorted input—is outside this graph-theoretic
   module and left open.

Shalunov's separate companion Lean repository
(`Yakov-Shalunov/space-complexity-circuiteval-formalization`) likewise formalizes only the
combinatorial clauses with the rounded layer count `⌈s / b₀⌉`, using a custom predecessor-finset
DAG representation assumed topologically sorted and direct subdivision maps. The development here
is an independent formalization built on Mathlib's `Digraph`, `Cslib.LayeredDigraph`,
`Digraph.inNeighbors`/`Digraph.inDegree`, and `Relation.Acyclic`, proving `exists_topologicalOrder`
and showing that `multiSubDigraph` realizes the inductive single-edge subdivision predicate
`IsSubdivision`.

## Main definitions

* `Cslib.Digraph.quotientDigraph`: quotient digraph `G / P` with self-loops removed.
* `Cslib.Digraph.IsSingleSubdivision`, `Cslib.Digraph.IsSubdivision`,
  `Cslib.Digraph.MultiSubVertex`, `Cslib.Digraph.multiSubDigraph`, `Cslib.Digraph.multiSubEmbed`:
  single-step and multi-step edge subdivisions preserving original vertex labels via `ι : V ↪ V'`.
* `Cslib.Digraph.cableSubdivision`, `Cslib.Digraph.cablePartition`,
  `Cslib.Digraph.cableLayeredDigraph`: cable subdivision and strictly layered quotient.
* `Cslib.Digraph.naiveBlockPartition`: consecutive-interval partition of a topologically sorted DAG.

## Main results

* `Cslib.Digraph.exists_topologicalOrder`: every finite acyclic digraph admits a topological order.
* `Cslib.Digraph.isSubdivision_multiSubDigraph`: `multiSubDigraph` is an inductive edge subdivision.
* `Cslib.Digraph.cableNumLayers_bounds`: general upper bound and divisibility-case exact formula
  for `cableNumLayers`.
* `Cslib.Digraph.exists_lowDegree_dag_partition`: combinatorial clauses of [Shalunov2026], §3,
  Lemma 15 with rounded layer count `⌈s / ⌊(d' - 1) * b / d⌋⌉`.
* `Cslib.Digraph.exists_lowDegree_dag_partition_two`: `d' = 2` specialization corresponding to the
  combinatorial clauses of [Shalunov2026], §1, Lemma 5, with directed path-length bound.
* `Cslib.Digraph.naiveQuotient_dag_and_inDegree_le`: topological ordering and `d * b` in-degree
  bound for the naive interval quotient from [Shalunov2026], §1.

## References

* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*][Shalunov2026],
  §1 (Lemma 5) and §3 (Lemma 15)
-/

public section

namespace Cslib.Digraph

universe u

/-! ### Quotients and Topological Sort -/

/-- The quotient digraph `G / P` with respect to a partition map `P : V → Q`: parts
`q₁ ≠ q₂` are connected iff some `u, v` with `P u = q₁`, `P v = q₂` satisfy `G.Adj u v`.
Duplicate edges are collapsed and self-loops are discarded. -/
@[expose] def quotientDigraph {V Q : Type*} (G : Digraph V) (P : V → Q) : Digraph Q where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ u v, P u = q₁ ∧ P v = q₂ ∧ G.Adj u v

instance instDecidableRelQuotientDigraph {V Q : Type*} [Fintype V] [DecidableEq Q]
    (G : Digraph V) [DecidableRel G.Adj] (P : V → Q) :
    DecidableRel (quotientDigraph G P).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ ∃ _ _, _))

/-- Every finite acyclic digraph admits a topological ordering `V ≃ Fin (Fintype.card V)`. -/
theorem exists_topologicalOrder {V : Type*} [Fintype V] {G : Digraph V}
    (hDAG : Relation.Acyclic G.Adj) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v, G.Adj u v → e u < e v := by
  classical
  obtain ⟨rk, -, hrk⟩ :=
    hDAG.exists_rank Finset.univ fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let e₀ := Fintype.equivFin V
  let n := Fintype.card V
  let key : V → ℕ := fun v ↦ rk v * n + (e₀ v).val
  have hkey_inj : Function.Injective key := by
    intro a b h
    have hmod : (e₀ a).val = (e₀ b).val := by
      have h1 := congrArg (· % n) h
      simp only [key, Nat.mul_add_mod_self_right] at h1
      rwa [Nat.mod_eq_of_lt (e₀ a).isLt, Nat.mod_eq_of_lt (e₀ b).isLt] at h1
    exact e₀.injective (Fin.ext hmod)
  have hkey_lt : ∀ u v, G.Adj u v → key u < key v := by
    intro u v huv
    have hlt := hrk u v huv
    have hu := (e₀ u).isLt
    dsimp only [key]
    nlinarith
  let img := Finset.univ.image key
  have himg_card : img.card = n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let ord : Fin n ≃o img := img.orderIsoOfFin himg_card
  let toImg : V ≃ img :=
    Equiv.ofBijective (fun v ↦ ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩)
      ⟨fun _ _ h ↦ hkey_inj (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨v, rfl⟩⟩
  refine ⟨toImg.trans ord.toEquiv.symm, fun u v huv ↦ ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, ← ord.lt_iff_lt]
  change ord (ord.symm (toImg u)) < ord (ord.symm (toImg v))
  rw [ord.apply_symm_apply, ord.apply_symm_apply]
  exact hkey_lt u v huv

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

/-- Edge subdivision is transitive along embedding composition. -/
theorem IsSubdivision.trans {A B C : Type u} {DA : Digraph A} {DB : Digraph B} {DC : Digraph C}
    {f : A ↪ B} {g : B ↪ C}
    (h₁ : IsSubdivision DA DB f) (h₂ : IsSubdivision DB DC g) :
    IsSubdivision DA DC (f.trans g) := by
  induction h₂ with
  | refl _ => simpa using h₁
  | step _ hstep ih =>
    rw [← Function.Embedding.trans_assoc]
    exact IsSubdivision.step (ih h₁) hstep
  | iso _ eq hadj ih =>
    rw [← Function.Embedding.trans_assoc]
    exact IsSubdivision.iso (ih h₁) eq hadj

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

/-- Equivalence between `MultiSubVertex G len` and the disjoint union of original vertices and
subdivision positions along arcs of `G`. -/
@[expose] def multiSubVertexEquiv {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
    MultiSubVertex G len ≃ V ⊕ Σ e : {p : V × V // G.Adj p.1 p.2}, Fin (len e.val.1 e.val.2) where
  toFun
    | .orig v => .inl v
    | .sub u v h k hk1 hk2 => .inr ⟨⟨(u, v), h⟩, ⟨k - 1, by dsimp only; omega⟩⟩
  invFun
    | .inl v => .orig v
    | .inr ⟨⟨(u, v), h⟩, ⟨k, hk⟩⟩ =>
      .sub u v h (k + 1) (Nat.succ_pos k) (by dsimp only at hk; omega)
  left_inv x := by
    cases x with
    | orig _ => rfl
    | sub u v h k hk1 hk2 =>
      dsimp only
      have hk : k - 1 + 1 = k := by omega
      congr 1
  right_inv x := by
    rcases x with v | ⟨⟨⟨u, v⟩, h⟩, ⟨k, hk⟩⟩
    · rfl
    · simp

instance instDecidableEqMultiSubVertex {V : Type u} [DecidableEq V]
    (G : Digraph V) (len : V → V → ℕ) : DecidableEq (MultiSubVertex G len) :=
  (multiSubVertexEquiv G len).decidableEq

instance instFintypeMultiSubVertex {V : Type u} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (len : V → V → ℕ) :
    Fintype (MultiSubVertex G len) :=
  Fintype.ofEquiv _ (multiSubVertexEquiv G len).symm

/-- The digraph obtained by subdividing each edge `(u, v)` of `G` exactly `len u v` times. -/
@[expose] def multiSubDigraph {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
    Digraph (MultiSubVertex G len) where
  Adj a b :=
    match a, b with
    | .orig u, .orig v => G.Adj u v ∧ len u v = 0
    | .orig u, .sub u' v' _ k _ _ => u = u' ∧ k = len u' v'
    | .sub u v _ k _ _, .sub u' v' _ k' _ _ => u = u' ∧ v = v' ∧ k = k' + 1
    | .sub _ v _ k _ _, .orig v' => v = v' ∧ k = 1

instance instDecidableRelMultiSubDigraph {V : Type u} [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (len : V → V → ℕ) :
    DecidableRel (multiSubDigraph G len).Adj
  | .orig u, .orig v => inferInstanceAs (Decidable (G.Adj u v ∧ len u v = 0))
  | .orig u, .sub u' v' _ k _ _ => inferInstanceAs (Decidable (u = u' ∧ k = len u' v'))
  | .sub u v _ k _ _, .sub u' v' _ k' _ _ =>
    inferInstanceAs (Decidable (u = u' ∧ v = v' ∧ k = k' + 1))
  | .sub _ v _ k _ _, .orig v' => inferInstanceAs (Decidable (v = v' ∧ k = 1))

/-- Embedding of original vertices into `MultiSubVertex G len`. -/
@[expose] def multiSubEmbed {V : Type u} (G : Digraph V) (len : V → V → ℕ) :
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

private theorem div_lt_ceilDiv {v s b₀ : ℕ} (hv : v < s) (hb₀ : 0 < b₀) :
    v / b₀ < (s + b₀ - 1) / b₀ := by
  have hq : s ≤ (s + b₀ - 1) / b₀ * b₀ := by
    have hmod := Nat.div_add_mod (s + b₀ - 1) b₀
    have hlt_mod := Nat.mod_lt (s + b₀ - 1) hb₀
    have hmul : (s + b₀ - 1) / b₀ * b₀ = b₀ * ((s + b₀ - 1) / b₀) := Nat.mul_comm _ _
    omega
  exact (Nat.div_lt_iff_lt_mul hb₀).mpr (lt_of_lt_of_le hv hq)

private theorem card_filter_div_eq_le {s b : ℕ} (hb : 0 < b) (j : ℕ) :
    (Finset.univ.filter fun v : Fin s ↦ v.val / b = j).card ≤ b := by
  let S := Finset.univ.filter fun v : Fin s ↦ v.val / b = j
  have hinj : Set.InjOn (fun v : Fin s ↦ v.val % b) (S : Set _) := by
    intro u hu v hv hmod
    have hu' : u.val / b = j := (Finset.mem_filter.mp hu).2
    have hv' : v.val / b = j := (Finset.mem_filter.mp hv).2
    apply Fin.ext
    have h1 := Nat.div_add_mod u.val b
    have h2 := Nat.div_add_mod v.val b
    rw [hu'] at h1
    rw [hv'] at h2
    dsimp only at hmod
    omega
  have hmaps : Set.MapsTo (fun v : Fin s ↦ v.val % b) (S : Set _) (Finset.range b : Set ℕ) :=
    fun v _ ↦ Finset.mem_range.mpr (Nat.mod_lt v.val hb)
  calc S.card ≤ (Finset.range b).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = b := Finset.card_range b

private theorem pos_of_le_sub_one_mul {d d' b : ℕ} (hd : 0 < d) (hb : d ≤ (d' - 1) * b) :
    2 ≤ d' ∧ 0 < b := by
  constructor
  · by_contra h
    have : d' - 1 = 0 := by omega
    rw [this, Nat.zero_mul] at hb
    omega
  · by_contra h
    have : b = 0 := by omega
    rw [this, Nat.mul_zero] at hb
    omega

section CableConstruction

variable {s : ℕ} (G : Digraph (Fin s)) [DecidableRel G.Adj]

/-- Incoming-edge rank of `u` among incoming neighbors of `v` in `G`. -/
@[expose] def inEdgeRank (u v : Fin s) : ℕ :=
  ((G.inNeighbors v).filter fun w ↦ w < u).card

private theorem inEdgeRank_lt_of_lt {u₁ u₂ v : Fin s} (h₁ : G.Adj u₁ v) (hlt : u₁ < u₂) :
    inEdgeRank G u₁ v < inEdgeRank G u₂ v := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u₁, Finset.mem_filter.mpr ⟨_root_.Digraph.mem_inNeighbors.mpr h₁, hlt⟩, by simp⟩
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hlt⟩

theorem inEdgeRank_lt_inDegree {u v : Fin s} (h : G.Adj u v) :
    inEdgeRank G u v < G.inDegree v := by
  rw [← _root_.Digraph.card_inNeighbors]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨u, _root_.Digraph.mem_inNeighbors.mpr h, by simp⟩

theorem inEdgeRank_injective {v u₁ u₂ : Fin s} (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v)
    (heq : inEdgeRank G u₁ v = inEdgeRank G u₂ v) : u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact absurd heq (Nat.ne_of_lt (inEdgeRank_lt_of_lt G h₁ hlt))
  · rfl
  · exact absurd heq (Nat.ne_of_gt (inEdgeRank_lt_of_lt G h₂ hgt))

/-- Edge subdivision length in the cable construction: an edge `(u, v)` with `u ∈ B_i`
and `v ∈ B_j` (`i < j`) is subdivided `j - i - 1` times (0 times if `j ≤ i + 1`). -/
@[expose] def cableLen (b₀ : ℕ) (u v : Fin s) : ℕ :=
  if G.Adj u v then v.val / b₀ - u.val / b₀ - 1 else 0

/-- The subdivided graph `G'`. -/
abbrev cableSubdivision (b₀ : ℕ) :
    Digraph (MultiSubVertex G (cableLen G b₀)) :=
  multiSubDigraph G (cableLen G b₀)

/-- `cableSubdivision G b₀` is an `IsSubdivision` of `G`. -/
theorem isSubdivision_cableSubdivision (b₀ : ℕ) :
    IsSubdivision G (cableSubdivision G b₀) (multiSubEmbed G (cableLen G b₀)) := by
  apply isSubdivision_multiSubDigraph
  intro u v hna
  simp [cableLen, hna]

/-- Block identifiers of the partition `P`: initial blocks `B_j` (`init j`) and
cable blocks `B_{j, k}^ℓ` (`cable j k ℓ` with `1 ≤ k < j`, `0 ≤ ℓ < d' - 1`). -/
inductive CableBlock (numLayers d' : ℕ) where
  /-- Initial block `B_j` at layer `j`. -/
  | init (j : Fin numLayers)
  /-- Cable block `B_{j, k}^ℓ` at layer `j - k`. -/
  | cable (j k : Fin numLayers) (ℓ : Fin (d' - 1))
  deriving DecidableEq

instance instFintypeCableBlock (numLayers d' : ℕ) :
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
@[expose] def cablePartition (d d' b : ℕ) (hd : 0 < d)
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b) :
    MultiSubVertex G (cableLen G (initBlockSize d d' b)) →
      CableBlock (cableNumLayers s d d' b) d' :=
  let b₀ := initBlockSize d d' b
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hdiv_lt : ∀ v : Fin s, v.val / b₀ < cableNumLayers s d d' b := fun v ↦ by
    have hq : s ≤ (s + b₀ - 1) / b₀ * b₀ := by
      have hmod := Nat.div_add_mod (s + b₀ - 1) b₀
      have hlt_mod := Nat.mod_lt (s + b₀ - 1) hb₀_pos
      have hmul : (s + b₀ - 1) / b₀ * b₀ = b₀ * ((s + b₀ - 1) / b₀) := Nat.mul_comm _ _
      omega
    exact (Nat.div_lt_iff_lt_mul hb₀_pos).mpr (lt_of_lt_of_le v.isLt hq)
  fun x ↦
    match x with
    | .orig v => .init ⟨v.val / b₀, hdiv_lt v⟩
    | .sub u v h k hk1 hk2 =>
      have hk_lt : k < cableNumLayers s d d' b := by
        have hle : k ≤ v.val / b₀ - u.val / b₀ - 1 := by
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
    (hdeg : ∀ v, G.inDegree v ≤ d)
    (hd'_le : d' ≤ d + 1) (hb : d ≤ (d' - 1) * b)
    (B : CableBlock (cableNumLayers s d d' b) d') :
    (Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hb x = B).card ≤ b := by
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  have hb₀_le : b₀ ≤ b := by
    rw [hb₀_def, initBlockSize, Nat.div_le_iff_le_mul_add_pred hd]
    have : d' - 1 ≤ d := by omega
    nlinarith
  cases B with
  | init j =>
    let S := Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hb x = .init j
    let T := Finset.univ.filter fun v : Fin s ↦ v.val / b₀ = j.val
    have hcard_eq : S.card = T.card := by
      refine Finset.card_bij
        (fun x hx ↦ match x with
          | .orig v => v
          | .sub _ _ _ _ _ _ => absurd (Finset.mem_filter.mp hx).2 (by simp [cablePartition]))
        ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        cases x with
        | orig v =>
          simp only [cablePartition, CableBlock.init.injEq] at hx'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hx'⟩
        | sub _ _ _ _ _ _ => simp [cablePartition] at hx'
      · intro x hx y hy hxy
        cases x with
        | sub _ _ _ _ _ _ => exact absurd (Finset.mem_filter.mp hx).2 (by simp [cablePartition])
        | orig v₁ =>
          cases y with
          | sub _ _ _ _ _ _ => exact absurd (Finset.mem_filter.mp hy).2 (by simp [cablePartition])
          | orig v₂ => exact congrArg MultiSubVertex.orig hxy
      · intro v hv
        have hv' : v.val / b₀ = j.val := (Finset.mem_filter.mp hv).2
        refine ⟨.orig v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [cablePartition, CableBlock.init.injEq]
        exact Fin.ext hv'
    exact hcard_eq.le.trans ((card_filter_div_eq_le hb₀_pos j.val).trans hb₀_le)
  | cable j k ℓ =>
    let S := Finset.univ.filter fun x ↦ cablePartition G d d' b hd hdeg hb x = .cable j k ℓ
    have hb_pos : 0 < b := (pos_of_le_sub_one_mul hd hb).2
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
          have hℓ1v : (d * (v₁.val % b₀) + inEdgeRank G u₁ v₁) / b = ℓ.val :=
            congrArg Fin.val hℓ₁
          have hℓ2v : (d * (v₂.val % b₀) + inEdgeRank G u₂ v₂) / b = ℓ.val :=
            congrArg Fin.val hℓ₂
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
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b)
    {A B : CableBlock (cableNumLayers s d d' b) d'}
    (hadj : (quotientDigraph (cableSubdivision G (initBlockSize d d' b))
      (cablePartition G d d' b hd hdeg hb)).Adj A B) :
    cableBlockLayer B = cableBlockLayer A + 1 ∧
      match B with
      | .init j =>
        (∃ hj : j.val - 1 < cableNumLayers s d d' b, A = .init ⟨j.val - 1, hj⟩) ∨
        (∃ (h1 : 1 < cableNumLayers s d d' b) (ℓ : Fin (d' - 1)), A = .cable j ⟨1, h1⟩ ℓ)
      | .cable j k ℓ =>
        (∃ hsub : j.val - k.val - 1 < cableNumLayers s d d' b,
          A = .init ⟨j.val - k.val - 1, hsub⟩) ∨
        (∃ hk1 : k.val + 1 < cableNumLayers s d d' b, A = .cable j ⟨k.val + 1, hk1⟩ ℓ) := by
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
      have hlen0' : xv - xu - 1 = 0 := by
        simpa [cableLen, huv, ← hb₀_def, ← hxu, ← hxv] using hlen0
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
@[expose] def cableLayeredDigraph (d d' b : ℕ) (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b) :
    Cslib.LayeredDigraph (CableBlock (cableNumLayers s d d' b) d') where
  toDigraph := quotientDigraph (cableSubdivision G (initBlockSize d d' b))
    (cablePartition G d d' b hd hdeg hb)
  layer := cableBlockLayer
  layer_adj h := (cableQuotient_adj_cases G hd htop hdeg hb h).1

theorem cableBlockLayer_lt {numLayers d' : ℕ} (B : CableBlock numLayers d') :
    cableBlockLayer B < numLayers := by
  cases B with
  | init j => exact j.isLt
  | cable j k _ => exact lt_of_le_of_lt (Nat.sub_le j.val k.val) j.isLt

/-- In-degree bound: every block in `G' / P` has in-degree `≤ d'`. -/
theorem inDegree_cableQuotient_le {d d' b : ℕ} (hd : 0 < d)
    (htop : ∀ u v : Fin s, G.Adj u v → u < v)
    (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ (d' - 1) * b)
    (B : CableBlock (cableNumLayers s d d' b) d') :
    (quotientDigraph (cableSubdivision G (initBlockSize d d' b))
      (cablePartition G d d' b hd hdeg hb)).inDegree B ≤ d' := by
  have hd' : 2 ≤ d' := (pos_of_le_sub_one_mul hd hb).1
  let Q := quotientDigraph (cableSubdivision G (initBlockSize d d' b))
    (cablePartition G d d' b hd hdeg hb)
  rw [← _root_.Digraph.card_inNeighbors]
  cases B with
  | init j =>
    let S₁ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : j.val - 1 < cableNumLayers s d d' b then {.init ⟨j.val - 1, h⟩} else ∅
    let S₂ : Finset (CableBlock (cableNumLayers s d d' b) d') :=
      if h : 1 < cableNumLayers s d d' b then
        Finset.univ.image fun ℓ : Fin (d' - 1) ↦ CableBlock.cable j ⟨1, h⟩ ℓ
      else ∅
    have hsub : Q.inNeighbors (.init j) ⊆ S₁ ∪ S₂ := by
      intro A hA
      have hcases :=
        (cableQuotient_adj_cases G hd htop hdeg hb (_root_.Digraph.mem_inNeighbors.mp hA)).2
      rcases hcases with ⟨hj, rfl⟩ | ⟨h1, ℓ, rfl⟩
      · exact Finset.mem_union_left _ (by simp [S₁, hj])
      · exact Finset.mem_union_right _ (by simp [S₂, h1])
    have hc1 : S₁.card ≤ 1 := by dsimp only [S₁]; split_ifs <;> simp
    have hc2 : S₂.card ≤ d' - 1 := by
      dsimp only [S₂]
      split_ifs
      · exact (Finset.card_image_le).trans (by simp)
      · simp
    calc (Q.inNeighbors (.init j)).card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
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
    have hsub : Q.inNeighbors (.cable j k ℓ) ⊆ S₁ ∪ S₂ := by
      intro A hA
      have hcases :=
        (cableQuotient_adj_cases G hd htop hdeg hb (_root_.Digraph.mem_inNeighbors.mp hA)).2
      rcases hcases with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · exact Finset.mem_union_left _ (by simp [S₁, h1])
      · exact Finset.mem_union_right _ (by simp [S₂, h2])
    have hc1 : S₁.card ≤ 1 := by dsimp only [S₁]; split_ifs <;> simp
    have hc2 : S₂.card ≤ 1 := by dsimp only [S₂]; split_ifs <;> simp
    calc (Q.inNeighbors (.cable j k ℓ)).card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ 1 + 1 := Nat.add_le_add hc1 hc2
      _ ≤ d' := hd'

end CableConstruction

/-! ### Arithmetic Bounds on Layer Count and Path Length -/

/-- Layer-count arithmetic bridging the exact rounded count `cableNumLayers s d d' b = ⌈s / b₀⌉`
to the unrounded expression `(d / (d' - 1)) * (s / b)` in [Shalunov2026], §3, Lemma 15:
1. Unconditionally, `cableNumLayers s d d' b ≤ 2 * d * s / ((d' - 1) * b) + 1`.
2. When `d ∣ (d' - 1) * b` and `s > 0`, `cableNumLayers s d d' b - 1 < (d / (d' - 1)) * (s / b)`.
3. When also `b₀ ∣ s`, `cableNumLayers s d d' b = (d / (d' - 1)) * (s / b)`. -/
theorem cableNumLayers_bounds {s d d' b : ℕ} (hd : 0 < d) (hb : d ≤ (d' - 1) * b) :
    let b₀ := initBlockSize d d' b
    cableNumLayers s d d' b ≤ 2 * d * s / ((d' - 1) * b) + 1 ∧
    (d ∣ (d' - 1) * b →
      ((cableNumLayers s d d' b - 1 : ℕ) : ℚ) < ((d : ℚ) / (d' - 1 : ℚ)) * ((s : ℚ) / (b : ℚ)) ∨
        s = 0) ∧
    (d ∣ (d' - 1) * b → b₀ ∣ s →
      (cableNumLayers s d d' b : ℚ) = ((d : ℚ) / (d' - 1 : ℚ)) * ((s : ℚ) / (b : ℚ))) := by
  set b₀ := initBlockSize d d' b with hb₀_def
  have hb₀_pos : 0 < b₀ := Nat.div_pos hb hd
  obtain ⟨hd', hb_pos⟩ := pos_of_le_sub_one_mul hd hb
  have hd'1_pos : (0 : ℚ) < (d' - 1 : ℚ) := by
    have : (1 : ℕ) < d' := by omega
    have hq : (1 : ℚ) < (d' : ℚ) := Nat.one_lt_cast.mpr this
    linarith
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
  refine ⟨?_, ?_, ?_⟩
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

/-- **Combinatorial clauses of the low-degree layered DAG partition** ([Shalunov2026], §3,
Lemma 15): for any finite acyclic digraph `G` on `V` of size `s = Fintype.card V` with maximum
in-degree `≤ d` (`0 < d`), target in-degree `d' ≤ d + 1`, and block size `b` with
`d ≤ (d' - 1) * b` (automatically implying `2 ≤ d'` and `1 ≤ b`), there exists a subdivision `G'`
of `G` (preserving labels via `ι : V ↪ V'`), a partition `P : V' → Q`, and a strict layering
`L : Cslib.LayeredDigraph Q` on `quotientDigraph G' P` such that:
1. Every part of `P` has size at most `b`.
2. Every vertex of `G' / P` has in-degree at most `d'`.
3. Every layer of `L` is strictly less than `⌈s / b₀⌉`, where `b₀ = ⌊(d' - 1) * b / d⌋`.

This statement proves the combinatorial clauses with the rounded layer count `⌈s / b₀⌉`
(see `cableNumLayers_bounds` for the relation to `(d / (d' - 1)) * (s / b)`) and makes no claim
about the `O(log s)`-space computability clause of [Shalunov2026], Lemma 15. -/
theorem exists_lowDegree_dag_partition {V : Type} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (hDAG : Relation.Acyclic G.Adj) {d d' b : ℕ}
    (hd : 0 < d) (hdeg : ∀ v, G.inDegree v ≤ d)
    (hd'_le : d' ≤ d + 1) (hb : d ≤ (d' - 1) * b) :
    ∃ (V' Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (_ : DecidableRel G'.Adj) (ι : V ↪ V') (P : V' → Q)
      (L : Cslib.LayeredDigraph Q),
      IsSubdivision G G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ b) ∧
      (∀ q : Q, (quotientDigraph G' P).inDegree q ≤ d') ∧
      (∀ q : Q, L.layer q < cableNumLayers (Fintype.card V) d d' b) := by
  obtain ⟨e, he⟩ := exists_topologicalOrder hDAG
  let s := Fintype.card V
  let Gs : Digraph (Fin s) := ⟨fun u v ↦ G.Adj (e.symm u) (e.symm v)⟩
  let _ : DecidableRel Gs.Adj := fun u v ↦ inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v)))
  have htop : ∀ u v : Fin s, Gs.Adj u v → u < v := by
    intro u v huv
    have hlt := he (e.symm u) (e.symm v) huv
    simpa using hlt
  have hdeg_s : ∀ v : Fin s, Gs.inDegree v ≤ d := by
    intro v
    have hcard : Gs.inDegree v = G.inDegree (e.symm v) := by
      rw [← _root_.Digraph.card_inNeighbors, ← _root_.Digraph.card_inNeighbors]
      refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
      · intro u hu
        exact _root_.Digraph.mem_inNeighbors.mpr ((_root_.Digraph.mem_inNeighbors (G := Gs)).mp hu)
      · intro u₁ _ u₂ _ h
        exact e.symm.injective h
      · intro w hw
        exact ⟨e w, _root_.Digraph.mem_inNeighbors.mpr (by
            simpa [Gs] using _root_.Digraph.mem_inNeighbors.mp hw), e.symm_apply_apply w⟩
    rw [hcard]
    exact hdeg (e.symm v)
  let b₀ := initBlockSize d d' b
  let G' := cableSubdivision Gs b₀
  let P := cablePartition Gs d d' b hd hdeg_s hb
  let L := cableLayeredDigraph Gs d d' b hd htop hdeg_s hb
  have hsub_s : IsSubdivision Gs G' (multiSubEmbed Gs (cableLen Gs b₀)) :=
    isSubdivision_cableSubdivision Gs b₀
  have hiso : IsSubdivision G Gs e.toEmbedding := by
    have hcomp : (Function.Embedding.refl V).trans e.toEmbedding = e.toEmbedding := by ext; rfl
    rw [← hcomp]
    refine IsSubdivision.iso (IsSubdivision.refl G) e fun a b ↦ ?_
    simp [Gs]
  refine ⟨MultiSubVertex Gs (cableLen Gs b₀), CableBlock (cableNumLayers s d d' b) d',
    inferInstance, inferInstance, inferInstance, G', inferInstance,
    e.toEmbedding.trans (multiSubEmbed Gs (cableLen Gs b₀)), P, L,
    hiso.trans hsub_s, rfl,
    card_cablePartition_fiber_le Gs hd hdeg_s hd'_le hb,
    inDegree_cableQuotient_le Gs hd htop hdeg_s hb,
    fun q ↦ cableBlockLayer_lt q⟩

/-- **Combinatorial `d' = 2` specialization** corresponding to [Shalunov2026], §1, Lemma 5:
setting `d' = 2` and `b ≥ d` gives a subdivision `G'` and partition `P` with part size `≤ b`,
quotient in-degree `≤ 2`, and every directed path of length `< ⌈s / ⌊b / d⌋⌉`. -/
theorem exists_lowDegree_dag_partition_two {V : Type} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (hDAG : Relation.Acyclic G.Adj) {d b : ℕ}
    (hd : 0 < d) (hdeg : ∀ v, G.inDegree v ≤ d) (hb : d ≤ b) :
    ∃ (V' Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (_ : DecidableRel G'.Adj) (ι : V ↪ V') (P : V' → Q)
      (L : Cslib.LayeredDigraph Q),
      IsSubdivision G G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ b) ∧
      (∀ q : Q, (quotientDigraph G' P).inDegree q ≤ 2) ∧
      (∀ (a c : Q) (p : L.Path a c), p.length < cableNumLayers (Fintype.card V) d 2 b) := by
  obtain ⟨V', Q, hFV', hFQ, hDecQ, G', hDecG', ι, P, L, hsub, hL, hcard, hindeg, hlayer⟩ :=
    exists_lowDegree_dag_partition G hDAG hd hdeg (d' := 2) (by omega) (by simpa)
  refine ⟨V', Q, hFV', hFQ, hDecQ, G', hDecG', ι, P, L, hsub, hL, hcard, hindeg, fun a c p ↦ ?_⟩
  have hend := p.layer_end
  have hc := hlayer c
  omega

/-! ### Naive Interval Partition -/

/-- Naive interval partition of a topologically sorted `s`-vertex DAG into `⌈s / b⌉` consecutive
blocks of size at most `b` ([Shalunov2026], §1). -/
@[expose] def naiveBlockPartition (s b : ℕ) (hb : 0 < b) :
    Fin s → Fin ((s + b - 1) / b) :=
  fun v ↦ ⟨v.val / b, by
    have hq : s ≤ (s + b - 1) / b * b := by
      have hmod := Nat.div_add_mod (s + b - 1) b
      have hlt_mod := Nat.mod_lt (s + b - 1) hb
      have hmul : (s + b - 1) / b * b = b * ((s + b - 1) / b) := Nat.mul_comm _ _
      omega
    exact (Nat.div_lt_iff_lt_mul hb).mpr (lt_of_lt_of_le v.isLt hq)⟩

/-- Every block of the naive interval partition has size at most `b`. -/
theorem card_naiveBlockPartition_le {s b : ℕ} (hb : 0 < b) (q : Fin ((s + b - 1) / b)) :
    (Finset.univ.filter fun v : Fin s ↦ naiveBlockPartition s b hb v = q).card ≤ b := by
  have heq : (Finset.univ.filter fun v : Fin s ↦ naiveBlockPartition s b hb v = q) =
      Finset.univ.filter fun v : Fin s ↦ v.val / b = q.val := by
    ext v
    simp [naiveBlockPartition, Fin.ext_iff]
  rw [heq]
  exact card_filter_div_eq_le hb q.val

/-- The naive quotient graph from [Shalunov2026], §1 is topologically ordered and every block has
in-degree at most `d * b` (in particular, `≤ 2 * b` for binary circuits). -/
theorem naiveQuotient_dag_and_inDegree_le {s d b : ℕ} (hb : 0 < b)
    (G : Digraph (Fin s)) [DecidableRel G.Adj]
    (htop : ∀ u v, G.Adj u v → u < v) (hdeg : ∀ v, G.inDegree v ≤ d) :
    (∀ p q, (quotientDigraph G (naiveBlockPartition s b hb)).Adj p q → p < q) ∧
    ∀ q, (quotientDigraph G (naiveBlockPartition s b hb)).inDegree q ≤ d * b := by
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
    let E := Bq.biUnion fun v ↦ G.inNeighbors v
    have hsub : Q.inNeighbors q ⊆ E.image (naiveBlockPartition s b hb) := by
      intro p hp
      obtain ⟨_, u, v, rfl, hvq, huv⟩ := _root_.Digraph.mem_inNeighbors.mp hp
      refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
      exact Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvq⟩, _root_.Digraph.mem_inNeighbors.mpr huv⟩
    rw [← _root_.Digraph.card_inNeighbors]
    calc (Q.inNeighbors q).card
        ≤ (E.image (naiveBlockPartition s b hb)).card := Finset.card_le_card hsub
      _ ≤ E.card := Finset.card_image_le
      _ ≤ ∑ v ∈ Bq, (G.inNeighbors v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Bq, d := Finset.sum_le_sum fun v _ ↦ by
            simpa only [_root_.Digraph.card_inNeighbors] using hdeg v
      _ = Bq.card * d := by simp [Finset.sum_const]
      _ ≤ b * d := Nat.mul_le_mul_right d (card_naiveBlockPartition_le hb q)
      _ = d * b := Nat.mul_comm b d

end Cslib.Digraph
