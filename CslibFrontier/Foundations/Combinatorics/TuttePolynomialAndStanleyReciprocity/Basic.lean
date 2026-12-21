/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite edge-indexed multigraphs, rank–nullity, and deletion–contraction

Defines finite edge-indexed multigraphs (`EdgeGraph`) with ordered endpoints permitting self-loops
and parallel edges, together with undirected connectivity (`EdgeAdj`, `WalkSteps`, `EdgeConn`),
connected components (`compCount`), graphic matroid rank (`edgeRank`) and nullity (`edgeNullity`),
edge classification (`IsLoop`, `IsBridge`, `IsOrdinary`), and the multigraph operations
`deleteEdge`, `contractEdge`, `edgeDisjointUnion`, and `flipOrient`.

Establishes the rank–nullity deletion and contraction identities used by the Tutte polynomial,
Crapo spanning-forest activity, Whitney NBC, Tutte flows, and Stanley reciprocity modules.

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.EdgeGraph`: finite edge-indexed multigraph with ordered
  endpoints `ends : E → V × V`.
* `Cslib.Combinatorics.TuttePolynomial.EdgeAdj`, `WalkSteps`, `EdgeConn`, `connSetoid`:
  undirected adjacency, fixed-length walks, connectivity, and component setoid induced by an edge
  subset `A : Finset E`.
* `Cslib.Combinatorics.TuttePolynomial.compCount`, `edgeRank`, `edgeNullity`: connected component
  count, graphic matroid rank `|V| - compCount G A`, and nullity `|A| - edgeRank G A`.
* `Cslib.Combinatorics.TuttePolynomial.IsLoop`, `IsBridge`, `IsOrdinary`: loop, bridge, and
  ordinary edge predicates.
* `Cslib.Combinatorics.TuttePolynomial.deleteEdge`, `contractEdge`, `edgeDisjointUnion`,
  `flipOrient`: deletion `G \ e`, contraction `G / e`, disjoint union `G₁ ⊔ G₂`, and orientation
  reversal.
* `Cslib.Combinatorics.TuttePolynomial.liftDelSet`: embedding of edge subsets of `G \ e` into `G`.

## Main results

* `Cslib.Combinatorics.TuttePolynomial.edgeConn_insert_iff`: connectivity characterization under
  inserting a single edge.
* `Cslib.Combinatorics.TuttePolynomial.edgeRank_insert`,
  `Cslib.Combinatorics.TuttePolynomial.edgeRank_mono`: single-edge rank updates and monotonicity.
* `Cslib.Combinatorics.TuttePolynomial.edgeRank_deleteEdge`,
  `Cslib.Combinatorics.TuttePolynomial.edgeRank_contractEdge`: graphic matroid rank under edge
  deletion and contraction.
* `Cslib.Combinatorics.TuttePolynomial.edgeConn_singleton_iff`: connectivity induced by a single
  edge `{e}`.

## Implementation notes

* All connectivity and rank–nullity definitions carry computable `Decidable` instances, with
  `instDecidableEdgeConn` proved by bounding shortest walk length below `Fintype.card V` via the
  pigeonhole principle (`edgeConn_iff_exists_walkSteps_lt_card`).
* Edge contraction `contractEdge G e` identifies the endpoints of `e` in
  `Quotient (connSetoid G {e})`, keeping vertex and edge types in the same universe `u` so
  deletion–contraction induction works uniformly without universe lifts.
* No `Real` or `Complex` imports are used (`assert_not_exists Real`).

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

/-- Finite edge-indexed multigraph on vertex type `V` and edge type `E`, with ordered endpoints
`ends e` (allowing self-loops `(ends e).fst = (ends e).snd` and parallel edges). -/
structure EdgeGraph (V : Type u) (E : Type u) where
  /-- Ordered endpoint pair `(tail, head)` of each edge. -/
  ends : E → V × V

variable {V V₁ V₂ E E₁ E₂ : Type u}

/-- Undirected adjacency induced by an edge subset `A : Finset E`. -/
@[expose] def EdgeAdj (G : EdgeGraph V E) (A : Finset E) (u v : V) : Prop :=
  ∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)

instance instDecidableEdgeAdj [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) : Decidable (EdgeAdj G A u v) :=
  inferInstanceAs (Decidable (∃ e ∈ A, G.ends e = (u, v) ∨ G.ends e = (v, u)))

/-- Existence of an undirected walk of exact length `k` using edges in `A`. -/
@[expose] def WalkSteps (G : EdgeGraph V E) (A : Finset E) :
    ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, WalkSteps G A k u w ∧ EdgeAdj G A w v

instance instDecidableWalkSteps [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ∀ k u v, Decidable (WalkSteps G A k u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | k + 1, _, _ =>
    letI := instDecidableWalkSteps G A k
    Fintype.decidableExistsFintype

/-- Undirected connectivity relation induced by edge subset `A`. -/
@[expose] def EdgeConn (G : EdgeGraph V E) (A : Finset E) (u v : V) : Prop :=
  Relation.EqvGen (EdgeAdj G A) u v

section WalkDecidability

private theorem walkSteps_trans {G : EdgeGraph V E} {A : Finset E} {k₁ k₂ : ℕ} {a b c : V}
    (h₁ : WalkSteps G A k₁ a b) (h₂ : WalkSteps G A k₂ b c) :
    WalkSteps G A (k₁ + k₂) a c := by
  induction k₂ generalizing c with
  | zero =>
    change b = c at h₂
    subst h₂
    exact h₁
  | succ k₂ ih =>
    rcases h₂ with ⟨z, hz, hzc⟩
    exact ⟨z, ih hz, hzc⟩

private theorem walkSteps_symm {G : EdgeGraph V E} {A : Finset E} {k : ℕ} {a b : V}
    (hw : WalkSteps G A k a b) : WalkSteps G A k b a := by
  induction k generalizing b with
  | zero => exact hw.symm
  | succ k ih =>
    rcases hw with ⟨w, hw, e, he, hwb⟩
    have h1 : WalkSteps G A 1 b w := ⟨b, rfl, e, he, hwb.symm⟩
    simpa only [Nat.add_comm] using walkSteps_trans h1 (ih hw)

private theorem walkSteps_to_fin_path {G : EdgeGraph V E} {A : Finset E} {k : ℕ} {a b : V}
    (hw : WalkSteps G A k a b) :
    ∃ f : Fin (k + 1) → V, f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, EdgeAdj G A (f i.castSucc) (f i.succ) := by
  induction k generalizing b with
  | zero =>
    change a = b at hw
    subst hw
    exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
  | succ k ih =>
    rcases hw with ⟨w, hw, hwb⟩
    obtain ⟨f, h0, hlast, hstep⟩ := ih hw
    refine ⟨Fin.snoc f b, by simp [Fin.snoc, h0], by simp [Fin.snoc], fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [Fin.snoc, hlast] using hwb
    | cast j =>
      rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      exact hstep j

private theorem walkSteps_of_fin_path {G : EdgeGraph V E} {A : Finset E} {k : ℕ}
    (f : Fin (k + 1) → V)
    (hstep : ∀ i : Fin k, EdgeAdj G A (f i.castSucc) (f i.succ)) :
    WalkSteps G A k (f 0) (f (Fin.last k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact ⟨f (Fin.last k).castSucc,
      ih (fun i => f i.castSucc) (fun i => hstep i.castSucc),
      hstep (Fin.last k)⟩

/-- Two vertices are connected in `(V, A)` iff they are joined by a walk of length `< |V|`. -/
private theorem edgeConn_iff_exists_walkSteps_lt_card [Fintype V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) :
    EdgeConn G A u v ↔ ∃ k ∈ range (Fintype.card V), WalkSteps G A k u v := by
  constructor
  · intro h
    -- Convert `EqvGen` derivation into an arbitrary-length walk.
    have hex : ∃ k, WalkSteps G A k u v := by
      induction h with
      | rel a b hab => exact ⟨1, a, rfl, hab⟩
      | refl a => exact ⟨0, rfl⟩
      | symm _ _ _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k, walkSteps_symm hk⟩
      | trans _ _ _ _ _ ih1 ih2 =>
        obtain ⟨k₁, h₁⟩ := ih1
        obtain ⟨k₂, h₂⟩ := ih2
        exact ⟨k₁ + k₂, walkSteps_trans h₁ h₂⟩
    -- Shorten any walk of length `≥ |V|` by cutting out a repeated vertex.
    obtain ⟨k, hk⟩ := hex
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hlt : k < Fintype.card V
      · exact ⟨k, mem_range.mpr hlt, hk⟩
      · obtain ⟨f, h0, hlast, hstep⟩ := walkSteps_to_fin_path hk
        have hcard : Fintype.card V < Fintype.card (Fin (k + 1)) := by
          rw [Fintype.card_fin]
          omega
        obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        wlog hij : i < j generalizing i j
        · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
        have hij_lt : i.val < j.val := hij
        have hj_lt : j.val < k + 1 := j.isLt
        have hw1 : WalkSteps G A i.val u (f i) := by
          let f1 : Fin (i.val + 1) → V := fun t => f ⟨t.val, by omega⟩
          simpa [f1, h0] using walkSteps_of_fin_path f1 fun t => hstep ⟨t.val, by omega⟩
        have hw2 : WalkSteps G A (k - j.val) (f j) v := by
          let f2 : Fin (k - j.val + 1) → V := fun t => f ⟨j.val + t.val, by omega⟩
          have hs2 := walkSteps_of_fin_path f2 fun t => by
            have hst := hstep ⟨j.val + t.val, by omega⟩
            simpa [f2, Nat.add_assoc] using hst
          have hf2_last : f2 (Fin.last (k - j.val)) = v := by
            have heq : (⟨j.val + (k - j.val), by omega⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            simpa [f2, heq] using hlast
          simpa [f2, hf2_last] using hs2
        rw [← hfij] at hw2
        exact ih (i.val + (k - j.val)) (by omega) (walkSteps_trans hw1 hw2)
  · rintro ⟨k, _, hk⟩
    clear ‹k ∈ range (Fintype.card V)›
    induction k generalizing v with
    | zero =>
      change u = v at hk
      subst hk
      exact Relation.EqvGen.refl u
    | succ k ih =>
      rcases hk with ⟨w, hw, hwv⟩
      exact Relation.EqvGen.trans _ _ _ (ih w hw) (Relation.EqvGen.rel _ _ hwv)

end WalkDecidability

instance instDecidableEdgeConn [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) (u v : V) : Decidable (EdgeConn G A u v) :=
  decidable_of_iff (∃ k ∈ range (Fintype.card V), WalkSteps G A k u v)
    (by exact (edgeConn_iff_exists_walkSteps_lt_card G A u v).symm)

/-- Connected-component equivalence relation on `V` induced by `A`. -/
@[expose] def connSetoid (G : EdgeGraph V E) (A : Finset E) : Setoid V where
  r := EdgeConn G A
  iseqv := Relation.EqvGen.equivalence _

instance instDecidableRelConnSetoid [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : DecidableRel (connSetoid G A).r :=
  instDecidableEdgeConn G A

/-- Number of connected components of `(V, A)`. -/
@[expose] def compCount [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  Fintype.card (Quotient (connSetoid G A))

/-- Graphic matroid rank `|V| - compCount G A` of an edge subset `A`. -/
@[expose] def edgeRank [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  Fintype.card V - compCount G A

/-- Nullity `|A| - edgeRank G A` of an edge subset `A`. -/
@[expose] def edgeNullity [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : ℕ :=
  A.card - edgeRank G A

/-- An edge `e` is a self-loop when its two endpoints coincide. -/
@[expose] def IsLoop (G : EdgeGraph V E) (e : E) : Prop :=
  (G.ends e).fst = (G.ends e).snd

/-- An edge `e` is a bridge (isthmus / coloop) when deleting `e` disconnects its endpoints. -/
@[expose] def IsBridge [Fintype E] [DecidableEq E] (G : EdgeGraph V E) (e : E) : Prop :=
  ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd

/-- An edge `e` is ordinary when it is neither a loop nor a bridge. -/
structure IsOrdinary [Fintype E] [DecidableEq E] (G : EdgeGraph V E) (e : E) : Prop where
  /-- The edge is not a self-loop. -/
  not_loop : ¬ IsLoop G e
  /-- The edge is not a bridge. -/
  not_bridge : ¬ IsBridge G e

/-- Edge deletion `G \ e`, keeping vertices `V` and restricting to edges `{e' : E // e' ≠ e}`. -/
@[expose] def deleteEdge (G : EdgeGraph V E) (e : E) : EdgeGraph V {e' : E // e' ≠ e} where
  ends e' := G.ends e'.val

/-- Edge contraction `G / e`, identifying the endpoints of `e` in `Quotient (connSetoid G {e})`. -/
@[expose] def contractEdge (G : EdgeGraph V E) (e : E) :
    EdgeGraph (Quotient (connSetoid G {e})) {e' : E // e' ≠ e} where
  ends e' := (Quotient.mk _ (G.ends e'.val).fst, Quotient.mk _ (G.ends e'.val).snd)

/-- Disjoint union `G₁ ⊔ G₂` of two edge-indexed multigraphs. -/
@[expose] def edgeDisjointUnion (G₁ : EdgeGraph V₁ E₁) (G₂ : EdgeGraph V₂ E₂) :
    EdgeGraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  ends
    | Sum.inl e₁ => (Sum.inl (G₁.ends e₁).fst, Sum.inl (G₁.ends e₁).snd)
    | Sum.inr e₂ => (Sum.inr (G₂.ends e₂).fst, Sum.inr (G₂.ends e₂).snd)

/-- Reverse the orientation of edges selected by `s : E → Bool`. -/
@[expose] def flipOrient (G : EdgeGraph V E) (s : E → Bool) : EdgeGraph V E where
  ends e := if s e then ((G.ends e).snd, (G.ends e).fst) else G.ends e

/-! ### Core Rank–Nullity, Deletion, and Contraction Infrastructure -/

section RankNullity

/-- Connectivity is monotone in the edge subset. -/
theorem edgeConn_mono {G : EdgeGraph V E} {A B : Finset E} (hAB : A ⊆ B)
    {u v : V} (h : EdgeConn G A u v) : EdgeConn G B u v :=
  Relation.EqvGen.mono (fun _ _ ⟨e, he, hends⟩ => ⟨e, hAB he, hends⟩) _ _ h

/-- In the empty edge set, two vertices are connected iff they are equal. -/
theorem edgeConn_empty_iff (G : EdgeGraph V E) (u v : V) :
    EdgeConn G ∅ u v ↔ u = v := by
  constructor
  · exact Relation.eqvGen_le (r := EdgeAdj G ∅) (r' := Eq)
      (fun _ _ ⟨e, he, _⟩ => absurd he (notMem_empty e)) u v
  · rintro rfl
    exact Relation.EqvGen.refl u

/-- The empty edge set has `Fintype.card V` connected components. -/
theorem compCount_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    compCount G ∅ = Fintype.card V := by
  classical
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift id fun a b h => (edgeConn_empty_iff G a b).mp h
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }

/-- Removing one element `e` from a finite type `E` decreases its cardinality by `1`. -/
theorem card_subtype_ne [Fintype E] [DecidableEq E] (e : E) :
    Fintype.card {e' : E // e' ≠ e} + 1 = Fintype.card E := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  omega

/-- The empty edge set has graphic matroid rank `0`. -/
theorem edgeRank_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    edgeRank G ∅ = 0 := by
  classical
  rw [edgeRank, compCount_empty, Nat.sub_self]

/-- Inserting an edge `e` merges the connected components of its two endpoints. -/
theorem edgeConn_insert_iff [DecidableEq E] (G : EdgeGraph V E) (A : Finset E) (e : E)
    (a b : V) :
    EdgeConn G (insert e A) a b ↔
      EdgeConn G A a b ∨
      (EdgeConn G A a (G.ends e).fst ∧ EdgeConn G A (G.ends e).snd b) ∨
      (EdgeConn G A a (G.ends e).snd ∧ EdgeConn G A (G.ends e).fst b) := by
  let u := (G.ends e).fst
  let v := (G.ends e).snd
  let R : V → V → Prop := fun x y =>
    EdgeConn G A x y ∨
    (EdgeConn G A x u ∧ EdgeConn G A v y) ∨
    (EdgeConn G A x v ∧ EdgeConn G A u y)
  have hR_refl : ∀ x, R x x := fun x => Or.inl (Relation.EqvGen.refl x)
  have hR_symm : ∀ x y, R x y → R y x := by
    intro x y h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Relation.EqvGen.symm _ _ h)
    · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
    · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
  have hR_trans : ∀ x y z, R x y → R y z → R x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
    · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
    · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
    · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
    · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
    · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
    · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨f, hf, hends⟩
      rcases mem_insert.mp hf with rfl | hfA
      · rcases hends with h1 | h2
        · have hx : x = u := (Prod.ext_iff.mp h1).left.symm
          have hy : y = v := (Prod.ext_iff.mp h1).right.symm
          exact Or.inr (Or.inl ⟨hx ▸ Relation.EqvGen.refl u, hy ▸ Relation.EqvGen.refl v⟩)
        · have hx : x = v := (Prod.ext_iff.mp h2).right.symm
          have hy : y = u := (Prod.ext_iff.mp h2).left.symm
          exact Or.inr (Or.inr ⟨hx ▸ Relation.EqvGen.refl v, hy ▸ Relation.EqvGen.refl u⟩)
      · exact Or.inl (Relation.EqvGen.rel x y ⟨f, hfA, hends⟩)
    | refl x => exact hR_refl x
    | symm _ _ _ ih => exact hR_symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact hR_trans _ _ _ ih1 ih2
  · intro h
    have huv : EdgeConn G (insert e A) u v :=
      Relation.EqvGen.rel u v ⟨e, mem_insert_self e A, Or.inl Prod.mk.eta.symm⟩
    have hvu : EdgeConn G (insert e A) v u := Relation.EqvGen.symm _ _ huv
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact edgeConn_mono (subset_insert e A) h
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (edgeConn_mono (subset_insert e A) h1) huv)
        (edgeConn_mono (subset_insert e A) h2)
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (edgeConn_mono (subset_insert e A) h1) hvu)
        (edgeConn_mono (subset_insert e A) h2)

/-- Inserting an edge whose endpoints are already connected preserves `compCount`. -/
theorem compCount_insert_of_conn [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E)
    (hconn : EdgeConn G A (G.ends e).fst (G.ends e).snd) :
    compCount G (insert e A) = compCount G A := by
  have heq : ∀ a b, EdgeConn G (insert e A) a b ↔ EdgeConn G A a b := fun a b => by
    rw [edgeConn_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hconn) h2
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hconn)) h2
    · exact Or.inl
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift (Quotient.mk (connSetoid G A)) fun a b h =>
        Quotient.sound ((heq a b).mp h)
      invFun := Quotient.lift (Quotient.mk (connSetoid G (insert e A))) fun a b h =>
        Quotient.sound ((heq a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- Inserting an edge between distinct components decreases `compCount` by `1`. -/
private theorem compCount_insert_of_not_conn [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E)
    (hnot : ¬ EdgeConn G A (G.ends e).fst (G.ends e).snd) :
    compCount G (insert e A) + 1 = compCount G A := by
  let Q := Quotient (connSetoid G A)
  let qu : Q := Quotient.mk (connSetoid G A) (G.ends e).fst
  let qv : Q := Quotient.mk (connSetoid G A) (G.ends e).snd
  have hne : qu ≠ qv := fun h => hnot (Quotient.exact h)
  let toSub : Quotient (connSetoid G (insert e A)) → {q : Q // q ≠ qv} :=
    Quotient.lift
      (fun a =>
        if h : Quotient.mk (connSetoid G A) a = qv then ⟨qu, hne⟩
        else ⟨Quotient.mk (connSetoid G A) a, h⟩)
      fun a b hab => by
        have hab' := (edgeConn_insert_iff G A e a b).mp hab
        rcases hab' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hq : Quotient.mk (connSetoid G A) a = Quotient.mk (connSetoid G A) b :=
            Quotient.sound h
          simp only [hq]
        · have ha : Quotient.mk (connSetoid G A) a = qu := Quotient.sound h1
          have hb : Quotient.mk (connSetoid G A) b = qv := (Quotient.sound h2).symm
          simp only [ha, hb, hne, ↓reduceDIte]
        · have ha : Quotient.mk (connSetoid G A) a = qv := Quotient.sound h1
          have hb : Quotient.mk (connSetoid G A) b = qu := (Quotient.sound h2).symm
          simp only [ha, hb, hne, ↓reduceDIte]
  let ofSub : {q : Q // q ≠ qv} → Quotient (connSetoid G (insert e A)) :=
    fun s => Quotient.lift (Quotient.mk (connSetoid G (insert e A)))
      (fun a b h => Quotient.sound (edgeConn_mono (subset_insert e A) h)) s.val
  have hequiv : Quotient (connSetoid G (insert e A)) ≃ {q : Q // q ≠ qv} :=
    { toFun := toSub
      invFun := ofSub
      left_inv := fun x => Quotient.inductionOn x fun a => by
        simp only [toSub, ofSub, Quotient.lift_mk]
        split_ifs with ha
        · apply Quotient.sound
          change EdgeConn G (insert e A) (G.ends e).fst a
          rw [edgeConn_insert_iff]
          exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _,
            Relation.EqvGen.symm _ _ (Quotient.exact ha)⟩)
        · rfl
      right_inv := fun ⟨q, hq⟩ => Quotient.inductionOn q (fun a ha => by
        simp only [toSub, ofSub, Quotient.lift_mk, ha, ↓reduceDIte]) hq }
  unfold compCount
  rw [Fintype.card_congr hequiv]
  exact card_subtype_ne qv

/-- Every edge subset has at most `Fintype.card V` connected components. -/
theorem compCount_le_card [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : compCount G A ≤ Fintype.card V := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (compCount_empty G).le
  | insert e A _ ih =>
    by_cases hc : EdgeConn G A (G.ends e).fst (G.ends e).snd
    · rw [compCount_insert_of_conn G A e hc]
      exact ih
    · have := compCount_insert_of_not_conn G A e hc
      omega

/-- Rank update when inserting a single edge `e`. -/
theorem edgeRank_insert [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) (e : E) :
    edgeRank G (insert e A) =
      if EdgeConn G A (G.ends e).fst (G.ends e).snd then edgeRank G A else edgeRank G A + 1 := by
  unfold edgeRank
  split_ifs with hc
  · rw [compCount_insert_of_conn G A e hc]
  · have h1 := compCount_insert_of_not_conn G A e hc
    have h2 := compCount_le_card G A
    omega

/-- Graphic matroid rank of `A` is bounded above by `A.card`. -/
theorem edgeRank_le_card [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : edgeRank G A ≤ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [edgeRank_empty]
    exact Nat.zero_le _
  | insert e A he ih =>
    rw [edgeRank_insert, card_insert_of_notMem he]
    split_ifs <;> omega

/-- Graphic matroid rank is monotone with respect to subset inclusion. -/
theorem edgeRank_mono [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) {A B : Finset E} (hAB : A ⊆ B) : edgeRank G A ≤ edgeRank G B := by
  classical
  have hB : B = A ∪ (B \ A) := (union_sdiff_of_subset hAB).symm
  rw [hB]
  generalize B \ A = D
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    rw [union_insert, edgeRank_insert]
    split_ifs <;> omega

/-- Embedding of edge subsets `Finset {e' : E // e' ≠ e}` of `G \ e` into `Finset E`. -/
@[expose] def liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) : Finset E :=
  B.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `liftDelSet`. -/
theorem mem_liftDelSet_iff {e : E} {B : Finset {e' : E // e' ≠ e}} {y : E} :
    y ∈ liftDelSet B ↔ ∃ x ∈ B, x.val = y := by
  simp only [liftDelSet, mem_map, Function.Embedding.coeFn_mk]

/-- The deleted edge `e` never belongs to `liftDelSet B`. -/
theorem not_mem_liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) :
    e ∉ liftDelSet B := by
  simp only [liftDelSet, mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨⟨e', he'⟩, _, h⟩
  exact he' h

/-- `liftDelSet` preserves cardinality. -/
theorem card_liftDelSet {e : E} (B : Finset {e' : E // e' ≠ e}) :
    (liftDelSet B).card = B.card :=
  card_map _

/-- `liftDelSet` maps `univ` of `{e' : E // e' ≠ e}` to `univ.erase e`. -/
theorem liftDelSet_univ [Fintype E] [DecidableEq E] (e : E) :
    liftDelSet (univ : Finset {e' : E // e' ≠ e}) = univ.erase e := by
  ext x
  simp only [liftDelSet, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_erase,
    and_true]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Adjacency in `deleteEdge G e` matches adjacency in `G` on `liftDelSet B`. -/
private theorem edgeAdj_deleteEdge_iff (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeAdj (deleteEdge G e) B a b ↔ EdgeAdj G (liftDelSet B) a b := by
  simp only [EdgeAdj, deleteEdge, liftDelSet, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, hends⟩
    exact ⟨f.val, ⟨f, hf, rfl⟩, hends⟩
  · rintro ⟨f, ⟨f', hf', rfl⟩, hends⟩
    exact ⟨f', hf', hends⟩

/-- Connectivity in `deleteEdge G e` matches connectivity in `G` on `liftDelSet B`. -/
theorem edgeConn_deleteEdge_iff (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeConn (deleteEdge G e) B a b ↔ EdgeConn G (liftDelSet B) a b :=
  ⟨Relation.EqvGen.mono (fun x y h => (edgeAdj_deleteEdge_iff G e B x y).mp h) a b,
   Relation.EqvGen.mono (fun x y h => (edgeAdj_deleteEdge_iff G e B x y).mpr h) a b⟩

/-- Component count in `deleteEdge G e` equals component count in `G` on `liftDelSet B`. -/
private theorem compCount_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    compCount (deleteEdge G e) B = compCount G (liftDelSet B) := by
  classical
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift (Quotient.mk (connSetoid G (liftDelSet B))) fun a b h =>
        Quotient.sound ((edgeConn_deleteEdge_iff G e B a b).mp h)
      invFun := Quotient.lift (Quotient.mk (connSetoid (deleteEdge G e) B)) fun a b h =>
        Quotient.sound ((edgeConn_deleteEdge_iff G e B a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- Rank in `deleteEdge G e` equals rank in `G` on `liftDelSet B`. -/
theorem edgeRank_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    edgeRank (deleteEdge G e) B = edgeRank G (liftDelSet B) := by
  classical
  rw [edgeRank, edgeRank, compCount_deleteEdge]

/-- Connectivity in `contractEdge G e` matches connectivity in `G` on `insert e (liftDelSet B)`. -/
private theorem edgeConn_contractEdge_iff [DecidableEq E] (G : EdgeGraph V E) (e : E)
    (B : Finset {e' : E // e' ≠ e}) (a b : V) :
    EdgeConn (contractEdge G e) B (Quotient.mk (connSetoid G {e}) a)
        (Quotient.mk (connSetoid G {e}) b) ↔
      EdgeConn G (insert e (liftDelSet B)) a b := by
  constructor
  · intro h
    suffices ∀ x y : Quotient (connSetoid G {e}),
        EdgeConn (contractEdge G e) B x y →
        ∀ a b : V, Quotient.mk (connSetoid G {e}) a = x →
          Quotient.mk (connSetoid G {e}) b = y →
          EdgeConn G (insert e (liftDelSet B)) a b from
      this _ _ h a b rfl rfl
    intro x y hxy
    induction hxy with
    | rel x y hrel =>
      intro a b ha hb
      have hbridge : ∀ {u v : V},
          Quotient.mk (connSetoid G {e}) a = Quotient.mk (connSetoid G {e}) u →
          Quotient.mk (connSetoid G {e}) v = Quotient.mk (connSetoid G {e}) b →
          EdgeAdj G (insert e (liftDelSet B)) u v →
          EdgeConn G (insert e (liftDelSet B)) a b := fun hau hvb hadj =>
        Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _
            (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) (Quotient.exact hau))
            (Relation.EqvGen.rel _ _ hadj))
          (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) (Quotient.exact hvb))
      rcases hrel with ⟨f, hf, h1 | h2⟩
      · exact hbridge (ha.trans (Prod.ext_iff.mp h1).left.symm)
          ((Prod.ext_iff.mp h1).right.trans hb.symm)
          ⟨f.val, mem_insert_of_mem (mem_map.mpr ⟨f, hf, rfl⟩), Or.inl Prod.mk.eta.symm⟩
      · exact hbridge (ha.trans (Prod.ext_iff.mp h2).right.symm)
          ((Prod.ext_iff.mp h2).left.trans hb.symm)
          ⟨f.val, mem_insert_of_mem (mem_map.mpr ⟨f, hf, rfl⟩), Or.inr Prod.mk.eta.symm⟩
    | refl x =>
      intro a b ha hb
      exact edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _))
        (Quotient.exact (ha.trans hb.symm))
    | symm _ _ _ ih =>
      intro a b ha hb
      exact Relation.EqvGen.symm _ _ (ih b a hb ha)
    | trans _ y _ _ _ ih1 ih2 =>
      intro a b ha hb
      obtain ⟨c, rfl⟩ := Quotient.exists_rep y
      exact Relation.EqvGen.trans _ _ _ (ih1 a c ha rfl) (ih2 c b rfl hb)
  · let r' : V → V → Prop := fun x y =>
      EdgeConn (contractEdge G e) B (Quotient.mk (connSetoid G {e}) x)
        (Quotient.mk (connSetoid G {e}) y)
    have : IsEquiv V r' :=
      { refl := fun _ => Relation.EqvGen.refl _
        symm := fun _ _ h => Relation.EqvGen.symm _ _ h
        trans := fun _ _ _ h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2 }
    refine Relation.eqvGen_le (r := EdgeAdj G (insert e (liftDelSet B))) (r' := r') ?_ a b
    rintro x y ⟨f, hf, hends⟩
    rcases mem_insert.mp hf with hfe | hfB
    · rw [hfe] at hends
      have hq : Quotient.mk (connSetoid G {e}) x = Quotient.mk (connSetoid G {e}) y :=
        Quotient.sound (Relation.EqvGen.rel x y ⟨e, mem_singleton_self e, hends⟩)
      change EdgeConn (contractEdge G e) B _ _
      rw [hq]
      exact Relation.EqvGen.refl _
    · rcases mem_map.mp hfB with ⟨f', hf', rfl⟩
      rcases hends with h1 | h2
      · have hx : (G.ends f'.val).fst = x := (Prod.ext_iff.mp h1).left
        have hy : (G.ends f'.val).snd = y := (Prod.ext_iff.mp h1).right
        exact Relation.EqvGen.rel _ _ ⟨f', hf', Or.inl (by simp [contractEdge, hx, hy])⟩
      · have hx : (G.ends f'.val).fst = y := (Prod.ext_iff.mp h2).left
        have hy : (G.ends f'.val).snd = x := (Prod.ext_iff.mp h2).right
        exact Relation.EqvGen.rel _ _ ⟨f', hf', Or.inr (by simp [contractEdge, hx, hy])⟩

/-- Component count in `contractEdge G e` equals component count in `G` on
`insert e (liftDelSet B)`. -/
private theorem compCount_contractEdge [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    compCount (contractEdge G e) B = compCount G (insert e (liftDelSet B)) := by
  unfold compCount
  refine Fintype.card_congr
    { toFun := Quotient.lift
        (Quotient.lift (Quotient.mk (connSetoid G (insert e (liftDelSet B))))
          fun a b h => Quotient.sound
            (edgeConn_mono (singleton_subset_iff.mpr (mem_insert_self _ _)) h))
        fun x y h => Quotient.inductionOn₂ x y (fun a b hab =>
          Quotient.sound ((edgeConn_contractEdge_iff G e B a b).mp hab)) h
      invFun := Quotient.lift
        (fun a => Quotient.mk (connSetoid (contractEdge G e) B) (Quotient.mk (connSetoid G {e}) a))
        fun a b h => Quotient.sound ((edgeConn_contractEdge_iff G e B a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun x => Quotient.inductionOn x fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- Contracting a non-loop edge reduces the vertex count by `1`. -/
theorem card_contractEdge_vertices [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    Fintype.card (Quotient (connSetoid G {e})) + 1 = Fintype.card V := by
  classical
  have hnot : ¬ EdgeConn G ∅ (G.ends e).fst (G.ends e).snd := by
    rw [edgeConn_empty_iff]
    exact hnl
  have h1 := compCount_insert_of_not_conn G ∅ e hnot
  rw [insert_empty_eq, compCount_empty] at h1
  exact h1

/-- Rank in `contractEdge G e` is `1` less than rank in `G` on `insert e (liftDelSet B)`. -/
theorem edgeRank_contractEdge [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) (B : Finset {e' : E // e' ≠ e}) :
    edgeRank (contractEdge G e) B + 1 = edgeRank G (insert e (liftDelSet B)) := by
  have hv := card_contractEdge_vertices G hnl
  have hc := compCount_contractEdge G e B
  have hle1 : compCount (contractEdge G e) B ≤ Fintype.card (Quotient (connSetoid G {e})) :=
    compCount_le_card (contractEdge G e) B
  unfold edgeRank
  omega

/-- Endpoints of a self-loop are connected in every edge subset. -/
theorem edgeConn_of_isLoop {G : EdgeGraph V E} {A : Finset E} {e : E} (h : IsLoop G e) :
    EdgeConn G A (G.ends e).fst (G.ends e).snd :=
  h ▸ Relation.EqvGen.refl _

/-- Connectivity in a singleton edge set `{e}` identifies only the endpoints of `e`. -/
theorem edgeConn_singleton_iff (G : EdgeGraph V E) (e : E) (a b : V) :
    EdgeConn G {e} a b ↔
      a = b ∨ (a = (G.ends e).fst ∧ b = (G.ends e).snd) ∨
        (a = (G.ends e).snd ∧ b = (G.ends e).fst) := by
  classical
  have h := edgeConn_insert_iff G ∅ e a b
  simp only [insert_empty_eq, edgeConn_empty_iff] at h
  rw [h]
  exact ⟨fun hx => by rcases hx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto,
    fun hx => by rcases hx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩

/-- `liftDelSet` is injective. -/
theorem liftDelSet_injective {e : E} :
    Function.Injective (liftDelSet (e := e)) := fun B₁ B₂ h => by
  ext ⟨x, hx⟩
  have := Finset.ext_iff.mp h x
  simpa [liftDelSet, hx] using this

/-- `fun B => insert e (liftDelSet B)` is injective. -/
theorem insert_liftDelSet_injective [DecidableEq E] {e : E} :
    Function.Injective (fun B : Finset {e' : E // e' ≠ e} => insert e (liftDelSet B)) :=
  fun B₁ B₂ h => by
    ext ⟨x, hx⟩
    have := Finset.ext_iff.mp h x
    simp only [mem_insert, liftDelSet, mem_map, Function.Embedding.coeFn_mk] at this
    simpa [hx] using this

/-- Filtering `A` into `{e' : E // e' ≠ e}` recovers `A` via `liftDelSet` when `e ∉ A`. -/
theorem liftDelSet_filter_of_notMem [Fintype E] [DecidableEq E]
    {e : E} {A : Finset E} (heA : e ∉ A) :
    liftDelSet (univ.filter fun y : {e' : E // e' ≠ e} => y.val ∈ A) = A := by
  ext x
  simp only [mem_liftDelSet_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, fun hxe => heA (hxe ▸ hx)⟩, hx, rfl⟩⟩

/-- Filtering `A` into `{e' : E // e' ≠ e}` recovers `A` via `insert e ∘ liftDelSet` when
`e ∈ A`. -/
theorem insert_liftDelSet_filter_of_mem [Fintype E] [DecidableEq E]
    {e : E} {A : Finset E} (heA : e ∈ A) :
    insert e (liftDelSet (univ.filter fun y : {e' : E // e' ≠ e} => y.val ∈ A)) = A := by
  ext x
  simp only [mem_insert, mem_liftDelSet_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.elim (fun h => h ▸ heA) (fun ⟨_, hy, hxy⟩ => hxy ▸ hy),
    fun hx => if hxe : x = e then Or.inl hxe else Or.inr ⟨⟨x, hxe⟩, hx, rfl⟩⟩

/-- Deleting a non-bridge preserves full graphic rank. -/
theorem edgeRank_deleteEdge_univ_of_edgeConn [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E}
    (hc : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd) :
    edgeRank (deleteEdge G e) univ = edgeRank G univ := by
  rw [edgeRank_deleteEdge, liftDelSet_univ]
  conv_rhs => rw [← insert_erase (mem_univ e), edgeRank_insert]
  simp [hc]

/-- Deleting a bridge decreases full rank by `1`. -/
theorem edgeRank_deleteEdge_univ_of_isBridge [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) :
    edgeRank G univ = edgeRank (deleteEdge G e) univ + 1 := by
  rw [edgeRank_deleteEdge, liftDelSet_univ]
  conv_lhs => rw [← insert_erase (mem_univ e), edgeRank_insert]
  have hnot : ¬ EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := hbr
  simp [hnot]

/-- If `e` is a bridge, no subset of `G \ e` connects its endpoints. -/
theorem not_edgeConn_liftDelSet_of_isBridge [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) (B : Finset {e' : E // e' ≠ e}) :
    ¬ EdgeConn G (liftDelSet B) (G.ends e).fst (G.ends e).snd := by
  have hsub : liftDelSet B ⊆ univ.erase e := by
    rw [← liftDelSet_univ e]
    exact map_subset_map.mpr (subset_univ B)
  exact fun hc => hbr (edgeConn_mono hsub hc)

/-- Contracting a non-loop edge decreases full rank by `1`. -/
theorem edgeRank_contractEdge_univ [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    edgeRank (contractEdge G e) univ + 1 = edgeRank G univ := by
  have h1 := edgeRank_contractEdge G hnl (univ : Finset {e' : E // e' ≠ e})
  rwa [liftDelSet_univ, insert_erase (mem_univ e)] at h1

end RankNullity

end Cslib.Combinatorics.TuttePolynomial
