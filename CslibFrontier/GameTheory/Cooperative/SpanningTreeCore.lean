/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.GameTheory.Cooperative.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Minimum spanning tree cost-sharing games and Bird's core rule

Given a set of agents `V`, a root `none : Option V`, and symmetric real edge costs
`w : Sym2 (Option V) → ℝ` on the complete graph `⊤` over `Option V`, the **minimum spanning tree
cost-sharing game** (`spanningTreeGame w : CostSharingGame V`) assigns to every finite coalition
`S : Finset V` the minimum total edge weight `coalitionMstCost w S` of a spanning tree on the
induced complete graph over `S⁺ = Option S` (`none` together with the agents in `S`;
[TardosVazirani2007], Exercise 1.8, p. 28).

Given any minimum spanning tree `T` of `(⊤ : SimpleGraph (Option V))` rooted at `none`, **Bird's
cost-sharing rule** (`birdShare hT w`) charges each agent `i : V` the weight of the first edge on
the unique path from `some i` to `none` in `T`, namely `w s(some i, hT.parent none (some i))`.
Because every edge of `T` joins a unique non-root vertex to its parent, the shares are
budget-balanced (`sum_birdShare_eq_edgeWeightSum`). Deleting the Bird edges of a coalition `S` from
`T` and inserting any spanning tree `T_S` on `S⁺` yields another spanning tree `T'` of `Option V`,
so optimality of `T` yields `∑ i ∈ S, birdShare hT w i ≤ edgeWeightSum T_S (coalitionWeight w S)`
(`sum_birdShare_le_of_isTree`). Consequently, `birdShare hT w` lies in the exact core of
`spanningTreeGame w` (`birdShare_inCore`), and every minimum spanning tree game has a nonempty core
(`spanningTreeGame_nonemptyCore`).

Note that [TardosVazirani2007], Exercise 1.8 (p. 28) states the exercise for positive integer edge
costs satisfying the triangle inequality; the core theorem proved here holds for arbitrary real
edge weights `w : Sym2 (Option V) → ℝ` without requiring integrality, nonnegativity, or the
triangle inequality.

## Main definitions

* `Cslib.GameTheory.coalitionEmbed`: canonical vertex embedding `Option S ↪ Option V`.
* `Cslib.GameTheory.coalitionWeight`: induced edge weight on `Option S`.
* `Cslib.GameTheory.coalitionMstCost`: minimum spanning tree cost on the complete graph over
  `Option S`.
* `Cslib.GameTheory.spanningTreeGame`: the minimum spanning tree `CostSharingGame V`.
* `Cslib.GameTheory.birdShare`: Bird's rooted-tree cost allocation
  `i ↦ w s(some i, hT.parent none (some i))`.

## Main results

* `Cslib.GameTheory.coalitionMstCost_eq_of_isMST`,
  `Cslib.GameTheory.coalitionMstCost_le_of_isTree`,
  `Cslib.GameTheory.coalitionMstCost_empty`,
  `Cslib.GameTheory.coalitionMstCost_univ_eq_of_isMST`: characterization of coalition MST costs.
* `Cslib.GameTheory.spanningTreeGame_isSubadditive`: the minimum spanning tree game is subadditive.
* `Cslib.GameTheory.sum_birdShare_eq_edgeWeightSum`: budget balance of `birdShare` for any tree `T`.
* `Cslib.GameTheory.sum_birdShare_le_of_isTree`,
  `Cslib.GameTheory.birdShare_isCoreFeasible`,
  `Cslib.GameTheory.birdShare_inCore`,
  `Cslib.GameTheory.spanningTreeGame_nonemptyCore`: Bird's cost-sharing allocation on any MST lies
  in the core of `spanningTreeGame w` ([TardosVazirani2007], Exercise 1.8, p. 28).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational Issues*, Chapter 1 of
  *Algorithmic Game Theory*][TardosVazirani2007], Exercise 1.8, p. 28.
-/

public section

namespace Cslib.GameTheory

open Finset SimpleGraph

section CoalitionMST

variable {V : Type*}

/-- Canonical embedding of the rooted coalition vertex set `S⁺ = Option S` (`none` for the root,
`some ⟨i, hi⟩` for `i ∈ S`) into `Option V`. -/
@[expose] def coalitionEmbed (S : Finset V) : Option S ↪ Option V :=
  ⟨Option.map Subtype.val, Option.map_injective Subtype.val_injective⟩

@[simp]
theorem coalitionEmbed_none (S : Finset V) : coalitionEmbed S none = none := rfl

@[simp]
theorem coalitionEmbed_some (S : Finset V) (i : S) :
    coalitionEmbed S (some i) = some i.val := rfl

/-- Induced edge weight function on `Option S` obtained by pulling back `w` along
`coalitionEmbed S`. -/
@[expose] def coalitionWeight (w : Sym2 (Option V) → ℝ) (S : Finset V) :
    Sym2 (Option S) → ℝ :=
  fun e => w (e.map (coalitionEmbed S))

private theorem exists_isMST_coalition (w : Sym2 (Option V) → ℝ) (S : Finset V) :
    ∃ T : SimpleGraph (Option S), IsMST (⊤ : SimpleGraph (Option S)) (coalitionWeight w S) T :=
  SimpleGraph.exists_isMST SimpleGraph.connected_top (coalitionWeight w S)

/-- Minimum spanning tree cost `c(S)` of the complete graph induced on `S⁺ = Option S`
([TardosVazirani2007], Exercise 1.8, p. 28). -/
noncomputable def coalitionMstCost (w : Sym2 (Option V) → ℝ) (S : Finset V) : ℝ :=
  edgeWeightSum (exists_isMST_coalition w S).choose (coalitionWeight w S)

theorem coalitionMstCost_eq_of_isMST {w : Sym2 (Option V) → ℝ} {S : Finset V}
    {T : SimpleGraph (Option S)} (hT : IsMST (⊤ : SimpleGraph (Option S)) (coalitionWeight w S) T) :
    coalitionMstCost w S = edgeWeightSum T (coalitionWeight w S) := by
  have hspec := (exists_isMST_coalition w S).choose_spec
  exact le_antisymm (hspec.2 T hT.1) (hT.2 _ hspec.1)

theorem coalitionMstCost_le_of_isTree (w : Sym2 (Option V) → ℝ) (S : Finset V)
    {T : SimpleGraph (Option S)} (hT : T.IsTree) :
    coalitionMstCost w S ≤ edgeWeightSum T (coalitionWeight w S) :=
  (exists_isMST_coalition w S).choose_spec.2 T ⟨le_top, hT⟩

theorem coalitionMstCost_empty (w : Sym2 (Option V) → ℝ) :
    coalitionMstCost w (∅ : Finset V) = 0 := by
  classical
  have hT := (exists_isMST_coalition w ∅).choose_spec.1.2
  have hcard : (exists_isMST_coalition w ∅).choose.edgeFinset.card = 0 := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_option, Fintype.card_coe, Finset.card_empty] at h
    omega
  rw [coalitionMstCost, edgeWeightSum_eq_sum_edgeFinset, Finset.card_eq_zero.mp hcard,
    Finset.sum_empty]

theorem coalitionMstCost_nonneg {w : Sym2 (Option V) → ℝ} (hw : ∀ e, 0 ≤ w e) (S : Finset V) :
    0 ≤ coalitionMstCost w S := by
  classical
  rw [coalitionMstCost, edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun e _ => hw _

/-- The **minimum spanning tree cost-sharing game** on agent set `V` with root `none` and symmetric
edge costs `w : Sym2 (Option V) → ℝ` ([TardosVazirani2007], Exercise 1.8, p. 28). -/
noncomputable def spanningTreeGame (w : Sym2 (Option V) → ℝ) : CostSharingGame V where
  cost := coalitionMstCost w
  cost_empty := coalitionMstCost_empty w

@[simp]
theorem spanningTreeGame_cost (w : Sym2 (Option V) → ℝ) (S : Finset V) :
    (spanningTreeGame w).cost S = coalitionMstCost w S := by
  rw [spanningTreeGame]

private theorem edgeFinset_map_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α ↪ β) (G : SimpleGraph α) [DecidableRel G.Adj] [DecidableRel (G.map f).Adj] :
    (G.map f).edgeFinset = G.edgeFinset.image (Sym2.map f) := by
  ext e
  simp only [mem_edgeFinset, Finset.mem_image]
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨s(a, b), G.mem_edgeSet.mpr hab, rfl⟩
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [G.mem_edgeSet] at he'
        change s(f a, f b) = s(x, y) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, he', rfl, rfl⟩
        · exact ⟨b, a, he'.symm, rfl, rfl⟩

private theorem edgeWeightSum_map {α β : Type*} [Finite α] [Finite β]
    (f : α ↪ β) (G : SimpleGraph α) (w : Sym2 β → ℝ) :
    edgeWeightSum (G.map f) w = edgeWeightSum G (fun e => w (e.map f)) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, edgeFinset_map_eq,
    Finset.sum_image]
  intro e₁ _ e₂ _ h
  exact Sym2.map.injective f.injective h

private theorem reachable_map {α β : Type*} (f : α ↪ β) {G : SimpleGraph α} {a b : α}
    (h : G.Reachable a b) : (G.map f).Reachable (f a) (f b) := by
  obtain ⟨p⟩ := h
  exact ⟨p.map (SimpleGraph.Embedding.map f G).toHom⟩

private theorem isTree_of_connected_card_edgeFinset {α : Type*} [Fintype α]
    {G : SimpleGraph α} [Fintype G.edgeSet]
    (hconn : G.Connected) (hcard : G.edgeFinset.card + 1 = Fintype.card α) : G.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  exact ⟨hconn, hcard⟩

theorem coalitionMstCost_univ_eq_of_isMST [Fintype V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T) :
    coalitionMstCost w Finset.univ = edgeWeightSum T w := by
  let eEquiv : Option (Finset.univ : Finset V) ≃ Option V :=
    Equiv.optionCongr (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have he_eq : (eEquiv : Option (Finset.univ : Finset V) → Option V) =
      coalitionEmbed Finset.univ := funext fun x => by cases x <;> rfl
  have hle : coalitionMstCost w Finset.univ ≤ edgeWeightSum T w := by
    have hwt : edgeWeightSum (T.map eEquiv.symm.toEmbedding) (coalitionWeight w Finset.univ) =
        edgeWeightSum T w := by
      rw [edgeWeightSum_map]
      refine congrArg (edgeWeightSum T) (funext fun e => ?_)
      simp only [coalitionWeight, ← he_eq, Sym2.map_map, Function.comp_def, Equiv.coe_toEmbedding,
        Equiv.apply_symm_apply, Sym2.map_id', id_eq]
    exact hwt ▸ coalitionMstCost_le_of_isTree w Finset.univ
      ((SimpleGraph.Iso.map eEquiv.symm T).isTree_iff.mp hMST.1.2)
  have hge : edgeWeightSum T w ≤ coalitionMstCost w Finset.univ := by
    let T_opt := (exists_isMST_coalition w Finset.univ).choose
    have hlift_tree : (T_opt.map (coalitionEmbed Finset.univ)).IsTree := by
      rw [← he_eq]
      exact (SimpleGraph.Iso.map eEquiv T_opt).isTree_iff.mp
        (exists_isMST_coalition w Finset.univ).choose_spec.1.2
    have hwt : edgeWeightSum (T_opt.map (coalitionEmbed Finset.univ)) w =
        coalitionMstCost w Finset.univ := by
      rw [edgeWeightSum_map]
      rfl
    exact hwt ▸ hMST.2 _ ⟨le_top, hlift_tree⟩
  exact le_antisymm hle hge

/-- The minimum spanning tree cost-sharing game is subadditive: for disjoint coalitions `S₁, S₂`,
combining their MSTs at the shared root `none` produces a spanning tree on `(S₁ ∪ S₂)⁺`. -/
theorem spanningTreeGame_isSubadditive [DecidableEq V] (w : Sym2 (Option V) → ℝ) :
    (spanningTreeGame w).IsSubadditive := by
  classical
  intro S₁ S₂ hdisj
  let T₁ := (exists_isMST_coalition w S₁).choose
  let T₂ := (exists_isMST_coalition w S₂).choose
  have hT₁ := (exists_isMST_coalition w S₁).choose_spec.1.2
  have hT₂ := (exists_isMST_coalition w S₂).choose_spec.1.2
  let f₁ : Option S₁ ↪ Option (S₁ ∪ S₂ : Finset V) :=
    ⟨Option.map fun i => ⟨i.val, Finset.mem_union_left S₂ i.property⟩,
      Option.map_injective fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let f₂ : Option S₂ ↪ Option (S₁ ∪ S₂ : Finset V) :=
    ⟨Option.map fun i => ⟨i.val, Finset.mem_union_right S₁ i.property⟩,
      Option.map_injective fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let L₁ := T₁.map f₁
  let L₂ := T₂.map f₂
  let T_u := L₁ ⊔ L₂
  have hdisj_edges : Disjoint L₁.edgeFinset L₂.edgeFinset := by
    have hne_both : ∀ {u₁ : Option S₁} {u₂ : Option S₂}, f₁ u₁ = f₂ u₂ → u₁ = none := by
      rintro (_ | i₁) (_ | i₂) h
      · rfl
      · rfl
      · exact nomatch h
      · have hi : i₁.val = i₂.val := by simpa [f₁, f₂] using h
        exact absurd (hi ▸ i₂.property) (Finset.disjoint_left.mp hdisj i₁.property)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, SimpleGraph.map_adj] at he₁ he₂
      obtain ⟨a₁, b₁, hab₁, hx₁, hy₁⟩ := he₁
      obtain ⟨a₂, b₂, _, hx₂, hy₂⟩ := he₂
      exact hab₁.ne
        ((hne_both (hx₁.trans hx₂.symm)).trans (hne_both (hy₁.trans hy₂.symm)).symm)
  have hreach_none : ∀ x : Option (S₁ ∪ S₂ : Finset V), T_u.Reachable x none := by
    rintro (_ | ⟨v, hv⟩)
    · exact SimpleGraph.Reachable.rfl
    · rcases Finset.mem_union.mp hv with hv₁ | hv₂
      · exact (reachable_map f₁ (hT₁.connected (some ⟨v, hv₁⟩) none)).mono le_sup_left
      · exact (reachable_map f₂ (hT₂.connected (some ⟨v, hv₂⟩) none)).mono le_sup_right
  have hedge_union : T_u.edgeFinset = L₁.edgeFinset ∪ L₂.edgeFinset := by
    ext e
    simp [T_u, mem_edgeFinset]
  have hTu_tree : T_u.IsTree := isTree_of_connected_card_edgeFinset
    ⟨fun x y => (hreach_none x).trans (hreach_none y).symm⟩ <| by
    rw [hedge_union, Finset.card_union_of_disjoint hdisj_edges,
      edgeFinset_map_eq, edgeFinset_map_eq,
      Finset.card_image_of_injective _ (Sym2.map.injective f₁.injective),
      Finset.card_image_of_injective _ (Sym2.map.injective f₂.injective)]
    have hc₁ : T₁.edgeFinset.card + 1 = S₁.card + 1 := by
      simpa only [Fintype.card_option, Fintype.card_coe] using hT₁.card_edgeFinset
    have hc₂ : T₂.edgeFinset.card + 1 = S₂.card + 1 := by
      simpa only [Fintype.card_option, Fintype.card_coe] using hT₂.card_edgeFinset
    simp only [Fintype.card_option, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    omega
  have hwt : edgeWeightSum T_u (coalitionWeight w (S₁ ∪ S₂)) =
      coalitionMstCost w S₁ + coalitionMstCost w S₂ := by
    rw [edgeWeightSum_eq_sum_edgeFinset, hedge_union, Finset.sum_union hdisj_edges,
      ← edgeWeightSum_eq_sum_edgeFinset, ← edgeWeightSum_eq_sum_edgeFinset,
      edgeWeightSum_map, edgeWeightSum_map]
    have hcomp : ∀ {S : Finset V} (f : Option S ↪ Option (S₁ ∪ S₂ : Finset V)),
        (∀ x, coalitionEmbed (S₁ ∪ S₂) (f x) = coalitionEmbed S x) →
        (fun e : Sym2 (Option S) => coalitionWeight w (S₁ ∪ S₂) (e.map f)) =
          coalitionWeight w S := fun f hf => funext fun e => by
      simp only [coalitionWeight, Sym2.map_map]
      congr 2
      exact funext hf
    rw [hcomp f₁ (fun x => by cases x <;> rfl), hcomp f₂ (fun x => by cases x <;> rfl)]
    rfl
  simpa only [spanningTreeGame_cost, ← hwt] using
    coalitionMstCost_le_of_isTree w (S₁ ∪ S₂) hTu_tree

end CoalitionMST

section BirdRule

variable {V : Type*}

/-- The first edge `s(some i, hT.parent none (some i))` on the unique path from `some i` to the
root `none` in a tree `T` on `Option V`. -/
private noncomputable def birdEdge {T : SimpleGraph (Option V)} (hT : T.IsTree) (i : V) :
    Sym2 (Option V) :=
  s(some i, hT.parent none (some i))

private theorem birdEdge_mem_edgeSet {T : SimpleGraph (Option V)} (hT : T.IsTree) (i : V) :
    birdEdge hT i ∈ T.edgeSet :=
  T.mem_edgeSet.mpr (hT.adj_parent none (Option.some_ne_none i))

private theorem birdEdge_injective {T : SimpleGraph (Option V)} (hT : T.IsTree) :
    Function.Injective (birdEdge hT) := by
  intro i j h
  rw [birdEdge, birdEdge, Sym2.eq_iff] at h
  rcases h with ⟨hij, _⟩ | ⟨hi, hj⟩
  · exact Option.some.inj hij
  · have h₁ := hT.length_pathTo_parent none (Option.some_ne_none i)
    have h₂ := hT.length_pathTo_parent none (Option.some_ne_none j)
    rw [hj] at h₁
    rw [← hi] at h₂
    omega

/-- **Bird's cost-sharing allocation** on a tree `T` over `Option V` rooted at `none`
([TardosVazirani2007], Exercise 1.8, p. 28): agent `i : V` pays the cost of the first edge on the
unique path from `some i` to the root `none` in `T`. -/
noncomputable def birdShare {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (w : Sym2 (Option V) → ℝ) (i : V) : ℝ :=
  w s(some i, hT.parent none (some i))

theorem birdShare_eq {T : SimpleGraph (Option V)} (hT : T.IsTree) (w : Sym2 (Option V) → ℝ)
    (i : V) : birdShare hT w i = w s(some i, hT.parent none (some i)) := by
  rw [birdShare]

theorem birdShare_nonneg {T : SimpleGraph (Option V)} (hT : T.IsTree) {w : Sym2 (Option V) → ℝ}
    (hw : ∀ e, 0 ≤ w e) (i : V) : 0 ≤ birdShare hT w i :=
  hw _

/-- **Budget balance of Bird's cost-sharing rule** ([TardosVazirani2007], Exercise 1.8, p. 28):
for any spanning tree `T` on `Option V`, the sum of agents' shares equals the total edge weight of
`T`. -/
theorem sum_birdShare_eq_edgeWeightSum [Fintype V] {T : SimpleGraph (Option V)} (hT : T.IsTree)
    (w : Sym2 (Option V) → ℝ) :
    ∑ i : V, birdShare hT w i = edgeWeightSum T w := by
  classical
  rw [edgeWeightSum_eq_sum_edgeFinset]
  refine Finset.sum_bij (fun i _ => birdEdge hT i)
    (fun i _ => mem_edgeFinset.mpr (birdEdge_mem_edgeSet hT i))
    (fun i _ j _ h => birdEdge_injective hT h)
    (fun e he => ?_)
    (fun _ _ => rfl)
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he
    rcases (hT.adj_iff_parent none).mp he with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · cases x with
      | none => exact absurd rfl hx
      | some i => exact ⟨i, Finset.mem_univ i, rfl⟩
    · cases y with
      | none => exact absurd rfl hy
      | some j => exact ⟨j, Finset.mem_univ j, by simp [birdEdge, Sym2.eq_swap]⟩

/-- **Core inequality against any coalition tree** ([TardosVazirani2007], Exercise 1.8, p. 28):
if `T` is a minimum spanning tree of `(⊤ : SimpleGraph (Option V))` under `w`, then for every
coalition `S : Finset V` and every spanning tree `T_S` on `Option S`, the total Bird cost charged
to `S` is at most the edge weight of `T_S`. -/
theorem sum_birdShare_le_of_isTree [Finite V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T)
    (S : Finset V) {T_S : SimpleGraph (Option S)} (hTS : T_S.IsTree) :
    ∑ i ∈ S, birdShare hMST.left.right w i ≤ edgeWeightSum T_S (coalitionWeight w S) := by
  have := Fintype.ofFinite V
  classical
  have hT : T.IsTree := hMST.1.2
  let E_S_fin : Finset (Sym2 (Option V)) := S.image (birdEdge hT)
  let F : SimpleGraph (Option V) := T.deleteEdges (E_S_fin : Set (Sym2 (Option V)))
  let L : SimpleGraph (Option V) := T_S.map (coalitionEmbed S)
  let T' : SimpleGraph (Option V) := F ⊔ L
  have hF_reach : ∀ x : Option V, ∃ a : Option S, F.Reachable x (coalitionEmbed S a) := by
    intro x
    induction hlen : (hT.pathTo none x).length using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      rcases x with _ | j
      · exact ⟨none, SimpleGraph.Reachable.rfl⟩
      · by_cases hj : j ∈ S
        · exact ⟨some ⟨j, hj⟩, SimpleGraph.Reachable.rfl⟩
        · have hFadj : F.Adj (some j) (hT.parent none (some j)) := by
            rw [deleteEdges_adj]
            refine ⟨hT.adj_parent none (Option.some_ne_none j), ?_⟩
            simp only [E_S_fin, Finset.mem_coe, Finset.mem_image, not_exists, not_and]
            exact fun i hi heq => hj (birdEdge_injective hT heq ▸ hi)
          have hlt : (hT.pathTo none (hT.parent none (some j))).length < k := by
            have := hT.length_pathTo_parent none (Option.some_ne_none j)
            omega
          obtain ⟨a, ha⟩ := ih _ hlt _ rfl
          exact ⟨a, hFadj.reachable.trans ha⟩
  have hT'_conn : T'.Connected := ⟨fun x y => by
    obtain ⟨a, ha⟩ := hF_reach x
    obtain ⟨b, hb⟩ := hF_reach y
    have hab := reachable_map (coalitionEmbed S) (hTS.connected a b)
    exact (ha.mono le_sup_left).trans ((hab.mono le_sup_right).trans (hb.mono le_sup_left).symm)⟩
  have hdisj_FL : Disjoint F.edgeFinset L.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heF heL
    rw [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff] at heF
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, SimpleGraph.map_adj] at heL
      obtain ⟨a, b, _, rfl, rfl⟩ := heL
      have hbird : ∀ {u v : Option S}, coalitionEmbed S u ≠ none →
          hT.parent none (coalitionEmbed S u) = coalitionEmbed S v →
          s(coalitionEmbed S u, coalitionEmbed S v) ∈ E_S_fin := by
        rintro (_ | i) v hu hpar
        · exact absurd rfl hu
        · simp only [coalitionEmbed_some] at hpar ⊢
          exact Finset.mem_image.mpr ⟨i.val, i.property, by simp [birdEdge, hpar]⟩
      rcases (hT.adj_iff_parent none).mp (T.mem_edgeSet.mp heF.1) with ⟨ha, hpar⟩ | ⟨hb, hpar⟩
      · exact heF.2 (hbird ha hpar)
      · exact heF.2 (Sym2.eq_swap ▸ hbird hb hpar)
  have hE_sub : E_S_fin ⊆ T.edgeFinset := fun e he => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (birdEdge_mem_edgeSet hT i)
  have hF_edges : F.edgeFinset = T.edgeFinset \ E_S_fin := by
    ext e
    simp [F, mem_edgeFinset]
  have hT'_edges : T'.edgeFinset = F.edgeFinset ∪ L.edgeFinset := by
    ext e
    simp [T', mem_edgeFinset]
  have hL_card : L.edgeFinset.card = S.card := by
    rw [edgeFinset_map_eq,
      Finset.card_image_of_injective _ (Sym2.map.injective (coalitionEmbed S).injective)]
    have hc := hTS.card_edgeFinset
    simp only [Fintype.card_option, Fintype.card_coe] at hc
    omega
  have hT'_tree : T'.IsTree := isTree_of_connected_card_edgeFinset hT'_conn <| by
    rw [hT'_edges, Finset.card_union_of_disjoint hdisj_FL, hL_card,
      ← Finset.card_image_of_injective S (birdEdge_injective hT), hF_edges,
      Finset.card_sdiff_add_card_eq_card hE_sub]
    exact hT.card_edgeFinset
  have hsum_F : edgeWeightSum F w + ∑ i ∈ S, birdShare hT w i = edgeWeightSum T w := by
    rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, hF_edges,
      show ∑ i ∈ S, birdShare hT w i = ∑ e ∈ E_S_fin, w e from
        (Finset.sum_image (fun i _ j _ h => birdEdge_injective hT h)).symm,
      Finset.sum_sdiff hE_sub]
  have hsum_T' : edgeWeightSum T' w =
      edgeWeightSum F w + edgeWeightSum T_S (coalitionWeight w S) := by
    rw [edgeWeightSum_eq_sum_edgeFinset, hT'_edges, Finset.sum_union hdisj_FL,
      ← edgeWeightSum_eq_sum_edgeFinset, ← edgeWeightSum_eq_sum_edgeFinset,
      edgeWeightSum_map (coalitionEmbed S) T_S w]
    rfl
  linarith [hMST.2 T' ⟨le_top, hT'_tree⟩]

/-- Bird's cost-sharing allocation on any minimum spanning tree satisfies every core inequality. -/
theorem birdShare_isCoreFeasible [Finite V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T) :
    (spanningTreeGame w).IsCoreFeasible (birdShare hMST.left.right w) := by
  intro S
  exact sum_birdShare_le_of_isTree hMST S (exists_isMST_coalition w S).choose_spec.left.right

/-- **Bird's theorem (NRTV Exercise 1.8)** ([TardosVazirani2007], Exercise 1.8, p. 28):
for any minimum spanning tree `T` of the complete graph on `Option V` with edge costs `w`, charging
each agent `i : V` the cost of the first edge on the unique path from `some i` to the root `none`
in `T` is a budget-balanced allocation in the core of `spanningTreeGame w`. -/
theorem birdShare_inCore [Fintype V] {w : Sym2 (Option V) → ℝ}
    {T : SimpleGraph (Option V)} (hMST : IsMST (⊤ : SimpleGraph (Option V)) w T) :
    (spanningTreeGame w).InCore (birdShare hMST.left.right w) :=
  ⟨(sum_birdShare_eq_edgeWeightSum hMST.left.right w).trans
      (coalitionMstCost_univ_eq_of_isMST hMST).symm,
    birdShare_isCoreFeasible hMST⟩

/-- Every finite minimum spanning tree cost-sharing game has a nonempty core
([TardosVazirani2007], Exercise 1.8, p. 28). -/
theorem spanningTreeGame_nonemptyCore [Fintype V] (w : Sym2 (Option V) → ℝ) :
    (spanningTreeGame w).NonemptyCore := by
  obtain ⟨T, hMST⟩ := SimpleGraph.exists_isMST (SimpleGraph.connected_top :
    (⊤ : SimpleGraph (Option V)).Connected) w
  exact ⟨birdShare hMST.1.2 w, birdShare_inCore hMST⟩

end BirdRule

end Cslib.GameTheory
