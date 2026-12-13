/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Sum.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Partial matchings and matching decision trees on simple graphs

This module develops the combinatorial foundation for the Pitassi–Beame–Impagliazzo /
Krajíček–Pudlák–Woods / Fu–Urquhart `k`-evaluation method on an arbitrary finite linearly ordered
simple graph `G : SimpleGraph V`, together with its complete bipartite specialization `K_{m,n}`
for the pigeonhole principle `PHP^m_n`:

1. **Partial matchings (`PartialMatching G`)**: symmetric partial maps `V → Option V` whose matched
   pairs are edges of `G`, with free vertices (`free`), free neighbors (`freeNeighbors`), oriented
   matched and free edge sets (`edges`, `freeEdges` with `p.1 < p.2`), edge count (`size`),
   single-edge insertion and erasure (`insertEdge`, `eraseEdge`), extension order (`Extends`),
   pairwise consistency (`Consistent`), least-upper-bound union (`union`), and relative difference
   (`diff`).
2. **Extension counting (`extensionsOfSize`, `extensions`)**: double-counting single-edge
   insertions and deletions yields the exact one-step identity
   `#(extensionsOfSize ρ (k + 1)) * (k + 1 - ρ.size) = ∑ τ ∈ extensionsOfSize ρ k, τ.freeEdges.card`
   (`PartialMatching.card_extensionsOfSize_succ_mul`) and the `s`-step ratio bound
   (`PartialMatching.card_extensionsOfSize_add_mul_pow_le`), plus capacity-`N` extensions
   `extensions ρ N ℓ` filtered by `σ.size + ℓ = N` (avoiding truncated `ℕ` subtraction when
   `ℓ > N`).
3. **Matching decision trees (`MatchingTree V`)**: two-constructor vertex-querying decision trees
   (`leaf` and `queryVertex`) with height (`height`), leaf negation (`neg`), leaf enumeration above
   a partial matching (`leaves`), monotonicity under restriction, determinism below any leaf,
   nonemptiness when every free vertex below capacity has a free neighbor, and validity (`IsValid`).
4. **Complete bipartite instantiation (`bipartiteGraph m n`)**: `K_{m,n}` on the lexicographically
   ordered sum `Fin m ⊕ₗ Fin n` (so every oriented edge `u < v` runs from left/pigeon to
   right/hole without orphan `LinearOrder` instances), with `freeLeft`, `freeRight`, free-neighbor
   and free-edge cardinalities, extension nonemptiness, and the exact one-step recurrence
   `PartialMatching.card_extensions_sub_one_mul`.

## Main definitions

* `Cslib.Logic.PL.PHP.PartialMatching`: partial matchings in a simple graph `G : SimpleGraph V`.
* `Cslib.Logic.PL.PHP.PartialMatching.extensionsOfSize`,
  `Cslib.Logic.PL.PHP.PartialMatching.extensions`: extensions of a partial matching of exact edge
  count `k`, or leaving `ℓ` edges below capacity `N`.
* `Cslib.Logic.PL.PHP.MatchingTree`: vertex-querying matching decision trees on `V`.
* `Cslib.Logic.PL.PHP.MatchingTree.leaves`, `Cslib.Logic.PL.PHP.MatchingTree.IsValid`: leaves of a
  matching decision tree above a partial matching and all-`true` validity.
* `Cslib.Logic.PL.PHP.bipartiteGraph`: the complete bipartite graph `K_{m,n}` on `Fin m ⊕ₗ Fin n`.

## Main results

* `Cslib.Logic.PL.PHP.PartialMatching.card_free_add_two_mul_size`:
  `ρ.free.card + 2 * ρ.size = Fintype.card V`.
* `Cslib.Logic.PL.PHP.PartialMatching.consistent_iff_exists_extends`,
  `Cslib.Logic.PL.PHP.PartialMatching.union_extends_iff`: consistency equals existence of a common
  extension, with `union` as least upper bound.
* `Cslib.Logic.PL.PHP.PartialMatching.card_extensionsOfSize_succ_mul`,
  `Cslib.Logic.PL.PHP.PartialMatching.card_extensionsOfSize_add_mul_pow_le`,
  `Cslib.Logic.PL.PHP.PartialMatching.card_extensions_sub_one_mul`: exact one-step extension
  double-counting, generic `s`-step ratio bound, and the `K_{m,n}` recurrence.
* `Cslib.Logic.PL.PHP.MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends`: leaves above an
  extension refine leaves above the base matching.
* `Cslib.Logic.PL.PHP.MatchingTree.leaves_of_extends_mem_leaves`: determinism of matching trees
  below any leaf.
* `Cslib.Logic.PL.PHP.MatchingTree.exists_mem_leaves_of_height_le`: nonemptiness of leaves below
  a matching capacity where every free vertex admits a free neighbor.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

open Finset

/-! ### Partial matchings on a simple graph -/

/-- A partial matching in a simple graph `G`: a symmetric partial map assigning each matched vertex
to an adjacent partner. -/
@[ext]
structure PartialMatching {V : Type*} (G : SimpleGraph V) where
  /-- Optional matched partner of each vertex. -/
  toFun : V → Option V
  /-- Every matched pair forms an edge of `G`. -/
  adj : ∀ {u v}, toFun u = some v → G.Adj u v
  /-- Matching is symmetric. -/
  symm : ∀ {u v}, toFun u = some v → toFun v = some u

namespace PartialMatching

section Basic

variable {V : Type*} {G : SimpleGraph V}

instance [Fintype V] [DecidableEq V] : DecidableEq (PartialMatching G) :=
  fun ρ σ => decidable_of_iff (ρ.toFun = σ.toFun) ⟨fun h => PartialMatching.ext h, congrArg toFun⟩

instance [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Fintype (PartialMatching G) :=
  Fintype.ofEquiv
    {f : V → Option V //
      (∀ u v, f u = some v → G.Adj u v) ∧ (∀ u v, f u = some v → f v = some u)}
    { toFun := fun ⟨f, hadj, hsymm⟩ => ⟨f, fun h => hadj _ _ h, fun h => hsymm _ _ h⟩
      invFun := fun ρ => ⟨ρ.toFun, ⟨fun _ _ h => ρ.adj h, fun _ _ h => ρ.symm h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Distinct vertices cannot share the same matched partner. -/
theorem inj (ρ : PartialMatching G) {u₁ u₂ v : V}
    (h₁ : ρ.toFun u₁ = some v) (h₂ : ρ.toFun u₂ = some v) : u₁ = u₂ :=
  Option.some.inj ((ρ.symm h₁).symm.trans (ρ.symm h₂))

/-- The empty partial matching. -/
@[expose] def empty : PartialMatching G where
  toFun := fun _ => none
  adj := fun h => by cases h
  symm := fun h => by cases h

@[simp] theorem empty_toFun (u : V) : (empty : PartialMatching G).toFun u = none := rfl

/-- Unmatched (free) vertices of `ρ`. -/
def free [Fintype V] (ρ : PartialMatching G) : Finset V :=
  Finset.univ.filter fun u => (ρ.toFun u).isNone

theorem mem_free_iff [Fintype V] {ρ : PartialMatching G} {u : V} :
    u ∈ ρ.free ↔ ρ.toFun u = none := by
  simp [free, Option.isNone_iff_eq_none]

@[simp] theorem free_empty [Fintype V] : (empty : PartialMatching G).free = Finset.univ := by
  ext u
  simp [mem_free_iff]

/-- Unmatched neighbors of vertex `v` in `G` under `ρ`. -/
def freeNeighbors [Fintype V] [DecidableRel G.Adj] (ρ : PartialMatching G) (v : V) : Finset V :=
  ρ.free.filter fun u => G.Adj v u

theorem mem_freeNeighbors_iff [Fintype V] [DecidableRel G.Adj]
    {ρ : PartialMatching G} {v u : V} :
    u ∈ ρ.freeNeighbors v ↔ G.Adj v u ∧ ρ.toFun u = none := by
  simp only [freeNeighbors, mem_filter, mem_free_iff, and_comm]

/-- Insert an edge between two adjacent unmatched vertices `u` and `v`. -/
@[expose] def insertEdge [DecidableEq V] (ρ : PartialMatching G) (u v : V) (hadj : G.Adj u v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) : PartialMatching G where
  toFun := fun w => if w = u then some v else if w = v then some u else ρ.toFun w
  adj := fun h => by
    have := hadj.symm
    grind [ρ.adj]
  symm := fun {a b} h => by
    have hne := hadj.ne'
    have hs := @ρ.symm
    grind

@[simp] theorem insertEdge_toFun_left [DecidableEq V] (ρ : PartialMatching G) {u v : V}
    (hadj : G.Adj u v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v hadj hu hv).toFun u = some v := by
  simp [insertEdge]

@[simp] theorem insertEdge_toFun_right [DecidableEq V] (ρ : PartialMatching G) {u v : V}
    (hadj : G.Adj u v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v hadj hu hv).toFun v = some u := by
  simp [insertEdge, hadj.ne']

theorem insertEdge_toFun_ne [DecidableEq V] (ρ : PartialMatching G) {u v w : V}
    (hadj : G.Adj u v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    (ρ.insertEdge u v hadj hu hv).toFun w = ρ.toFun w := by
  simp [insertEdge, hwu, hwv]

/-- Erase the edge incident to vertex `u`, if any. -/
def eraseEdge [DecidableEq V] (ρ : PartialMatching G) (u : V) : PartialMatching G where
  toFun := fun w =>
    match ρ.toFun u with
    | none => ρ.toFun w
    | some v => if w = u ∨ w = v then none else ρ.toFun w
  adj := fun h => by
    have ha := @ρ.adj
    grind
  symm := fun h => by
    have hs := @ρ.symm
    grind

@[simp] theorem eraseEdge_toFun_self [DecidableEq V] (ρ : PartialMatching G) (u : V) :
    (ρ.eraseEdge u).toFun u = none := by
  grind [eraseEdge]

private theorem eraseEdge_toFun_partner [DecidableEq V] (ρ : PartialMatching G) {u v : V}
    (h : ρ.toFun u = some v) : (ρ.eraseEdge u).toFun v = none := by
  simp [eraseEdge, h]

theorem eraseEdge_toFun_eq_none [DecidableEq V] (ρ : PartialMatching G) (u : V) {w : V}
    (hw : ρ.toFun w = none) : (ρ.eraseEdge u).toFun w = none := by
  grind [eraseEdge]

theorem eraseEdge_insertEdge [DecidableEq V] (ρ : PartialMatching G) {u v : V}
    (hadj : G.Adj u v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v hadj hu hv).eraseEdge u = ρ := by
  ext w
  simp only [eraseEdge, insertEdge, ↓reduceIte]
  grind

private theorem insertEdge_eraseEdge [DecidableEq V] (ρ : PartialMatching G) {u v : V}
    (h : ρ.toFun u = some v) :
    (ρ.eraseEdge u).insertEdge u v (ρ.adj h) (eraseEdge_toFun_self ρ u)
      (eraseEdge_toFun_partner ρ h) = ρ := by
  ext w
  have hs := ρ.symm h
  grind [eraseEdge, insertEdge]

/-! ### Extension order, consistency, union, and difference -/

/-- `σ` extends `ρ` when every edge matched by `ρ` is matched identically by `σ`. -/
@[expose] def Extends (σ ρ : PartialMatching G) : Prop :=
  ∀ u v, ρ.toFun u = some v → σ.toFun u = some v

instance [Fintype V] [DecidableEq V] (σ ρ : PartialMatching G) : Decidable (σ.Extends ρ) :=
  inferInstanceAs (Decidable (∀ u v, ρ.toFun u = some v → σ.toFun u = some v))

theorem Extends.refl (ρ : PartialMatching G) : ρ.Extends ρ :=
  fun _ _ h => h

theorem Extends.trans {τ σ ρ : PartialMatching G} (h₁ : τ.Extends σ) (h₂ : σ.Extends ρ) :
    τ.Extends ρ :=
  fun u v h => h₁ u v (h₂ u v h)

theorem extends_empty (ρ : PartialMatching G) : ρ.Extends empty :=
  fun _ _ h => by cases h

theorem Extends.toFun_eq_none {σ ρ : PartialMatching G} (h : σ.Extends ρ) {u : V}
    (hu : σ.toFun u = none) : ρ.toFun u = none := by
  cases hρ : ρ.toFun u with
  | none => rfl
  | some v =>
    have hσ := h u v hρ
    rw [hu] at hσ
    cases hσ

theorem Extends.toFun_eq_none_of_ne {σ ρ : PartialMatching G} (h : σ.Extends ρ) {u v : V}
    (hσ : σ.toFun u = some v) (hρ : ρ.toFun u ≠ some v) : ρ.toFun u = none := by
  cases hw : ρ.toFun u with
  | none => rfl
  | some w => exact absurd (Option.some.inj ((h u w hw).symm.trans hσ) ▸ hw) hρ

theorem Extends.free_subset [Fintype V] {σ ρ : PartialMatching G} (h : σ.Extends ρ) :
    σ.free ⊆ ρ.free :=
  fun _ hu => mem_free_iff.mpr (h.toFun_eq_none (mem_free_iff.mp hu))

theorem Extends.freeNeighbors_subset [Fintype V] [DecidableRel G.Adj]
    {σ ρ : PartialMatching G} (h : σ.Extends ρ) (v : V) :
    σ.freeNeighbors v ⊆ ρ.freeNeighbors v := fun _ hu => by
  obtain ⟨hadj, hnone⟩ := mem_freeNeighbors_iff.mp hu
  exact mem_freeNeighbors_iff.mpr ⟨hadj, h.toFun_eq_none hnone⟩

theorem extends_insertEdge [DecidableEq V] {ρ : PartialMatching G} {u v : V}
    (hadj : G.Adj u v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v hadj hu hv).Extends ρ := by
  intro w z hw
  grind [insertEdge]

/-- If `σ` extends `ρ` and matches `u` to `v`, then `σ` extends `ρ.insertEdge u v`. -/
theorem Extends.of_insertEdge_eq [DecidableEq V] {σ ρ : PartialMatching G} (h : σ.Extends ρ)
    {u v : V} (hadj : G.Adj u v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none)
    (hσ : σ.toFun u = some v) :
    σ.Extends (ρ.insertEdge u v hadj hu hv) := by
  intro w z hw
  have hs := σ.symm hσ
  grind [insertEdge, Extends]

private theorem Extends.insertEdge_mono [DecidableEq V] {σ ρ : PartialMatching G}
    (h : σ.Extends ρ) {u v : V} (hadj : G.Adj u v)
    (huσ : σ.toFun u = none) (hvσ : σ.toFun v = none)
    (huρ : ρ.toFun u = none) (hvρ : ρ.toFun v = none) :
    (σ.insertEdge u v hadj huσ hvσ).Extends (ρ.insertEdge u v hadj huρ hvρ) :=
  ((extends_insertEdge hadj huσ hvσ).trans h).of_insertEdge_eq hadj huρ hvρ
    (insertEdge_toFun_left σ hadj huσ hvσ)

theorem Extends.eraseEdge_of_none [DecidableEq V] {σ ρ : PartialMatching G} (h : σ.Extends ρ)
    {u : V} (hu : ρ.toFun u = none) : (σ.eraseEdge u).Extends ρ := by
  intro w z hw
  have hρs := ρ.symm hw
  have hσs := @σ.symm
  grind [eraseEdge, Extends]

private theorem extends_eraseEdge [DecidableEq V] (ρ : PartialMatching G) (u : V) :
    ρ.Extends (ρ.eraseEdge u) := by
  intro w z hw
  grind [eraseEdge]

/-- Two partial matchings are *consistent* when no vertex is assigned two distinct partners. -/
@[expose] def Consistent (ρ σ : PartialMatching G) : Prop :=
  ∀ u v w, ρ.toFun u = some v → σ.toFun u = some w → v = w

instance [Fintype V] [DecidableEq V] (ρ σ : PartialMatching G) : Decidable (ρ.Consistent σ) :=
  inferInstanceAs (Decidable (∀ u v w, ρ.toFun u = some v → σ.toFun u = some w → v = w))

theorem Consistent.symm {ρ σ : PartialMatching G} (h : ρ.Consistent σ) : σ.Consistent ρ :=
  fun u v w hσ hρ => (h u w v hρ hσ).symm

theorem Consistent.of_extends {τ ρ σ : PartialMatching G} (h₁ : τ.Extends ρ) (h₂ : τ.Extends σ) :
    ρ.Consistent σ :=
  fun u v w hρ hσ => Option.some.inj ((h₁ u v hρ).symm.trans (h₂ u w hσ))

theorem Consistent.mono_left {ρ' ρ σ : PartialMatching G} (h : ρ'.Consistent σ)
    (hext : ρ'.Extends ρ) : ρ.Consistent σ :=
  fun u v w hρ hσ => h u v w (hext u v hρ) hσ

theorem Consistent.toFun_partner_none {ρ σ : PartialMatching G} (h : ρ.Consistent σ)
    {u v : V} (hσ : σ.toFun u = some v) (hu : ρ.toFun u = none) : ρ.toFun v = none := by
  cases hv : ρ.toFun v with
  | none => rfl
  | some w =>
    have hs := ρ.symm (h v w u hv (σ.symm hσ) ▸ hv)
    rw [hu] at hs
    cases hs

/-- Union (least upper bound) of two consistent partial matchings. -/
def union (ρ σ : PartialMatching G) (h : ρ.Consistent σ) : PartialMatching G where
  toFun := fun u => (ρ.toFun u).orElse fun _ => σ.toFun u
  adj := fun {u v} huv => by
    cases hρ : ρ.toFun u with
    | none =>
      simp only [hρ, Option.orElse_none] at huv
      exact σ.adj huv
    | some w =>
      simp only [hρ, Option.orElse_some, Option.some.injEq] at huv
      exact ρ.adj (huv ▸ hρ)
  symm := fun {u v} huv => by
    cases hρ : ρ.toFun u with
    | none =>
      simp only [hρ, Option.orElse_none] at huv
      simp [h.toFun_partner_none huv hρ, σ.symm huv]
    | some w =>
      simp only [hρ, Option.orElse_some, Option.some.injEq] at huv
      simp [ρ.symm (huv ▸ hρ)]

theorem union_toFun_eq_none {ρ σ : PartialMatching G} (h : ρ.Consistent σ) {u : V}
    (hρ : ρ.toFun u = none) (hσ : σ.toFun u = none) : (ρ.union σ h).toFun u = none := by
  simp [union, hρ, hσ]

theorem extends_union_left (ρ σ : PartialMatching G) (h : ρ.Consistent σ) :
    (ρ.union σ h).Extends ρ := by
  intro u v huv
  simp [union, huv]

theorem extends_union_right (ρ σ : PartialMatching G) (h : ρ.Consistent σ) :
    (ρ.union σ h).Extends σ := by
  intro u v huv
  cases hρ : ρ.toFun u with
  | none => simp [union, hρ, huv]
  | some w => simp [union, hρ, h u w v hρ huv]

theorem union_extends_iff {τ ρ σ : PartialMatching G} (h : ρ.Consistent σ) :
    τ.Extends (ρ.union σ h) ↔ τ.Extends ρ ∧ τ.Extends σ := by
  refine ⟨fun ht => ⟨ht.trans (extends_union_left ρ σ h), ht.trans (extends_union_right ρ σ h)⟩,
    fun ⟨h₁, h₂⟩ u v huv => ?_⟩
  cases hρ : ρ.toFun u with
  | none =>
    simp only [union, hρ, Option.orElse_none] at huv
    exact h₂ u v huv
  | some w =>
    simp only [union, hρ, Option.orElse_some, Option.some.injEq] at huv
    exact h₁ u v (huv ▸ hρ)

theorem consistent_iff_exists_extends (ρ σ : PartialMatching G) :
    ρ.Consistent σ ↔ ∃ τ : PartialMatching G, τ.Extends ρ ∧ τ.Extends σ :=
  ⟨fun h => ⟨ρ.union σ h, extends_union_left ρ σ h, extends_union_right ρ σ h⟩,
    fun ⟨_, h₁, h₂⟩ => Consistent.of_extends h₁ h₂⟩

/-- Relative matching `π \ ρ`: retains edges of `π` whose endpoints are both unmatched in `ρ`. -/
def diff (π ρ : PartialMatching G) : PartialMatching G where
  toFun := fun u =>
    match π.toFun u with
    | some v => if (ρ.toFun u).isNone ∧ (ρ.toFun v).isNone then some v else none
    | none => none
  adj := fun h => by
    have ha := @π.adj
    grind
  symm := fun h => by
    have hs := @π.symm
    grind

theorem diff_toFun_eq_some_iff {π ρ : PartialMatching G} {u v : V} :
    (π.diff ρ).toFun u = some v ↔
      π.toFun u = some v ∧ ρ.toFun u = none ∧ ρ.toFun v = none := by
  simp only [diff, Option.isNone_iff_eq_none]
  grind

theorem extends_of_extends_diff {σ π ρ : PartialMatching G}
    (hσρ : σ.Extends ρ) (hπρ : π.Extends ρ) (hδ : σ.Extends (π.diff ρ)) :
    σ.Extends π := by
  intro u v hπ
  cases hρu : ρ.toFun u with
  | some w => exact hσρ u v (Option.some.inj ((hπρ u w hρu).symm.trans hπ) ▸ hρu)
  | none =>
    exact hδ u v (diff_toFun_eq_some_iff.mpr
      ⟨hπ, hρu, (Consistent.of_extends hπρ (.refl π)).toFun_partner_none hπ hρu⟩)

theorem extends_diff_of_extends {σ π ρ : PartialMatching G} (hσπ : σ.Extends π) :
    σ.Extends (π.diff ρ) :=
  fun _ _ hδ => hσπ _ _ (diff_toFun_eq_some_iff.mp hδ).1

end Basic

/-! ### Oriented edge sets, size, and extension counting -/

section Ordered

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-- Matched edges of `ρ`, canonically oriented with `p.1 < p.2`. -/
def edges (ρ : PartialMatching G) : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ρ.toFun p.1 = some p.2

theorem mem_edges_iff {ρ : PartialMatching G} {p : V × V} :
    p ∈ ρ.edges ↔ p.1 < p.2 ∧ ρ.toFun p.1 = some p.2 := by
  simp [edges]

@[simp] theorem edges_empty : (empty : PartialMatching G).edges = ∅ := by
  ext p
  simp [mem_edges_iff]

/-- Number of matched edges in `ρ`. -/
@[expose] def size (ρ : PartialMatching G) : ℕ :=
  ρ.edges.card

@[simp] theorem size_empty : (empty : PartialMatching G).size = 0 := by
  simp [size]

/-- Distinct oriented edges of a partial matching are vertex-disjoint. -/
theorem endpoints_disjoint_of_mem_edges {ρ : PartialMatching G} {e₁ e₂ : V × V}
    (h₁ : e₁ ∈ ρ.edges) (h₂ : e₂ ∈ ρ.edges) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  obtain ⟨hlt₁, hf₁⟩ := mem_edges_iff.mp h₁
  obtain ⟨hlt₂, hf₂⟩ := mem_edges_iff.mp h₂
  have hs₁ := ρ.symm hf₁
  have hs₂ := ρ.symm hf₂
  grind

/-- Every matched edge covers two distinct vertices, so `ρ.free.card + 2 * ρ.size = |V|`. -/
theorem card_free_add_two_mul_size (ρ : PartialMatching G) :
    ρ.free.card + 2 * ρ.size = Fintype.card V := by
  set matched : Finset V := Finset.univ.filter fun u => ¬ (ρ.toFun u).isNone
  have hunion : matched = ρ.edges.biUnion fun e => {e.1, e.2} := by
    ext u
    simp only [matched, mem_filter, mem_univ, true_and, Option.isNone_iff_eq_none,
      ← ne_eq, Option.ne_none_iff_exists', mem_biUnion, mem_edges_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨v, huv⟩
      rcases lt_or_gt_of_ne (ρ.adj huv).ne with hlt | hgt
      · exact ⟨(u, v), ⟨hlt, huv⟩, Or.inl rfl⟩
      · exact ⟨(v, u), ⟨hgt, ρ.symm huv⟩, Or.inr rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨-, hab⟩, rfl | rfl⟩
      · exact ⟨b, hab⟩
      · exact ⟨a, ρ.symm hab⟩
  have hdisj : Set.PairwiseDisjoint (ρ.edges : Set (V × V)) fun e => ({e.1, e.2} : Finset V) := by
    intro e₁ he₁ e₂ he₂ hne
    have hd := endpoints_disjoint_of_mem_edges he₁ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    grind
  have hcard : matched.card = 2 * ρ.size := by
    rw [hunion, Finset.card_biUnion hdisj]
    have hpair : ∑ e ∈ ρ.edges, ({e.1, e.2} : Finset V).card = ∑ _e ∈ ρ.edges, 2 :=
      Finset.sum_congr rfl fun e he => Finset.card_pair (mem_edges_iff.mp he).1.ne
    rw [hpair, Finset.sum_const_nat (fun _ _ => rfl), mul_comm, size]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun u => (ρ.toFun u).isNone)
  rw [Finset.card_univ] at htot
  rw [← hcard]
  exact htot

private theorem edges_insertEdge (ρ : PartialMatching G) {u v : V} (hadj : G.Adj u v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v hadj hu hv).edges =
      insert (if u < v then (u, v) else (v, u)) ρ.edges := by
  ext ⟨a, b⟩
  have hne := hadj.ne
  simp only [mem_edges_iff, mem_insert, insertEdge]
  grind

theorem size_insertEdge (ρ : PartialMatching G) {u v : V} (hadj : G.Adj u v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v hadj hu hv).size = ρ.size + 1 := by
  have hnot : (if u < v then (u, v) else (v, u)) ∉ ρ.edges := by
    split_ifs <;> simp [mem_edges_iff, hu, hv]
  rw [size, edges_insertEdge, Finset.card_insert_of_notMem hnot, size]

private theorem size_eraseEdge_add_one (ρ : PartialMatching G) {u v : V} (h : ρ.toFun u = some v) :
    (ρ.eraseEdge u).size + 1 = ρ.size := by
  conv_rhs => rw [← insertEdge_eraseEdge ρ h]
  exact (size_insertEdge (ρ.eraseEdge u) (ρ.adj h) (eraseEdge_toFun_self ρ u)
    (eraseEdge_toFun_partner ρ h)).symm

private theorem Extends.edges_subset {σ ρ : PartialMatching G} (h : σ.Extends ρ) :
    ρ.edges ⊆ σ.edges := fun _ he => by
  obtain ⟨hlt, hf⟩ := mem_edges_iff.mp he
  exact mem_edges_iff.mpr ⟨hlt, h _ _ hf⟩

theorem Extends.size_le {σ ρ : PartialMatching G} (h : σ.Extends ρ) : ρ.size ≤ σ.size :=
  Finset.card_le_card h.edges_subset

theorem size_diff {π ρ : PartialMatching G} (hExt : π.Extends ρ) :
    (π.diff ρ).size = π.size - ρ.size := by
  have hedg : (π.diff ρ).edges = π.edges \ ρ.edges := by
    ext ⟨u, v⟩
    simp only [mem_edges_iff, mem_sdiff, diff_toFun_eq_some_iff]
    constructor
    · rintro ⟨hlt, hπ, hu, -⟩
      exact ⟨⟨hlt, hπ⟩, fun ⟨_, hρ⟩ => by
        rw [hu] at hρ
        cases hρ⟩
    · rintro ⟨⟨hlt, hπ⟩, hnot⟩
      have hu : ρ.toFun u = none := hExt.toFun_eq_none_of_ne hπ fun hρ => hnot ⟨hlt, hρ⟩
      exact ⟨hlt, hπ, hu, (Consistent.of_extends hExt (.refl π)).toFun_partner_none hπ hu⟩
  rw [size, hedg, Finset.card_sdiff_of_subset hExt.edges_subset, size, size]

variable [DecidableRel G.Adj]

/-- Oriented edges of `G` (`p.1 < p.2`) whose endpoints are both unmatched in `ρ`. -/
def freeEdges (ρ : PartialMatching G) : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ρ.toFun p.1 = none ∧ ρ.toFun p.2 = none

theorem mem_freeEdges_iff {ρ : PartialMatching G} {p : V × V} :
    p ∈ ρ.freeEdges ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ρ.toFun p.1 = none ∧ ρ.toFun p.2 = none := by
  simp [freeEdges]

theorem Extends.freeEdges_subset {σ ρ : PartialMatching G} (h : σ.Extends ρ) :
    σ.freeEdges ⊆ ρ.freeEdges := fun _ hp => by
  obtain ⟨hlt, hadj, hu, hv⟩ := mem_freeEdges_iff.mp hp
  exact mem_freeEdges_iff.mpr ⟨hlt, hadj, h.toFun_eq_none hu, h.toFun_eq_none hv⟩

/-- Extensions of `ρ` having exact edge count `k`. -/
def extensionsOfSize (ρ : PartialMatching G) (k : ℕ) : Finset (PartialMatching G) :=
  Finset.univ.filter fun σ => σ.Extends ρ ∧ σ.size = k

theorem mem_extensionsOfSize_iff {ρ σ : PartialMatching G} {k : ℕ} :
    σ ∈ ρ.extensionsOfSize k ↔ σ.Extends ρ ∧ σ.size = k := by
  simp [extensionsOfSize]

/-- Extensions of `ρ` leaving `ℓ` edges below capacity `N`, i.e. satisfying `σ.size + ℓ = N`
(so `ℓ > N` yields `∅` rather than truncating `N - ℓ` to `0`). -/
def extensions (ρ : PartialMatching G) (N ℓ : ℕ) : Finset (PartialMatching G) :=
  Finset.univ.filter fun σ => σ.Extends ρ ∧ σ.size + ℓ = N

theorem mem_extensions_iff {ρ σ : PartialMatching G} {N ℓ : ℕ} :
    σ ∈ ρ.extensions N ℓ ↔ σ.Extends ρ ∧ σ.size + ℓ = N := by
  simp [extensions]

theorem extensions_eq_extensionsOfSize (ρ : PartialMatching G) {N ℓ : ℕ} (hℓ : ℓ ≤ N) :
    ρ.extensions N ℓ = ρ.extensionsOfSize (N - ℓ) := by
  ext σ
  simp only [mem_extensions_iff, mem_extensionsOfSize_iff]
  exact and_congr_right fun _ => ⟨fun h => by omega, fun h => by omega⟩

theorem extensions_eq_empty_of_lt {ρ : PartialMatching G} {N ℓ : ℕ} (h : N < ρ.size + ℓ) :
    ρ.extensions N ℓ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨hExt, hsz⟩ := mem_extensions_iff.mp hσ
  have := hExt.size_le
  omega

/-- If every matching of size `< k` admits a free edge, then any `ρ` with `ρ.size ≤ k` extends to
a matching of size `k`. -/
theorem extensionsOfSize_nonempty {ρ : PartialMatching G} {k : ℕ} (hρ : ρ.size ≤ k)
    (hstep : ∀ τ : PartialMatching G, τ.size < k →
      ∃ u v, G.Adj u v ∧ τ.toFun u = none ∧ τ.toFun v = none) :
    (ρ.extensionsOfSize k).Nonempty := by
  induction hd : k - ρ.size generalizing ρ with
  | zero => exact ⟨ρ, mem_extensionsOfSize_iff.mpr ⟨.refl ρ, by omega⟩⟩
  | succ d ih =>
    obtain ⟨u, v, hadj, hu, hv⟩ := hstep ρ (by omega)
    have hsz : (ρ.insertEdge u v hadj hu hv).size = ρ.size + 1 := size_insertEdge ρ hadj hu hv
    obtain ⟨σ, hσ⟩ := ih (ρ := ρ.insertEdge u v hadj hu hv) (by omega) (by omega)
    obtain ⟨hExt, hσsz⟩ := mem_extensionsOfSize_iff.mp hσ
    exact ⟨σ, mem_extensionsOfSize_iff.mpr
      ⟨hExt.trans (extends_insertEdge hadj hu hv), hσsz⟩⟩

private theorem card_extensionsOfSize_sigma_eq (ρ : PartialMatching G) (k : ℕ) :
    ((ρ.extensionsOfSize k).sigma fun τ => τ.freeEdges).card =
      ((ρ.extensionsOfSize (k + 1)).sigma fun τ' => τ'.edges \ ρ.edges).card := by
  refine Finset.card_bij
    (fun x hx =>
      let he := mem_freeEdges_iff.mp (mem_sigma.mp hx).right
      ⟨x.fst.insertEdge x.snd.fst x.snd.snd he.right.left he.right.right.left he.right.right.right,
        x.snd⟩)
    ?_ ?_ ?_
  · rintro ⟨τ, u, v⟩ hx
    obtain ⟨hτ, he⟩ := mem_sigma.mp hx
    obtain ⟨hExt, hsz⟩ := mem_extensionsOfSize_iff.mp hτ
    obtain ⟨hlt, hadj, hu, hv⟩ := mem_freeEdges_iff.mp he
    refine mem_sigma.mpr ⟨mem_extensionsOfSize_iff.mpr
      ⟨(extends_insertEdge hadj hu hv).trans hExt, by rw [size_insertEdge, hsz]⟩,
      mem_sdiff.mpr ⟨mem_edges_iff.mpr ⟨hlt, insertEdge_toFun_left τ hadj hu hv⟩, ?_⟩⟩
    intro hρe
    have hτu := hExt u v (mem_edges_iff.mp hρe).2
    rw [hu] at hτu
    cases hτu
  · rintro ⟨τ₁, u₁, v₁⟩ hx₁ ⟨τ₂, u₂, v₂⟩ hx₂ hEq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hEq
    obtain ⟨hτEq, heEq⟩ := hEq
    cases heEq
    have hEr := congrArg (fun σ : PartialMatching G => σ.eraseEdge u₁) hτEq
    rw [eraseEdge_insertEdge, eraseEdge_insertEdge] at hEr
    subst hEr
    rfl
  · rintro ⟨τ', u, v⟩ hy
    obtain ⟨hτ', he⟩ := mem_sigma.mp hy
    obtain ⟨hExt, hsz⟩ := mem_extensionsOfSize_iff.mp hτ'
    obtain ⟨heτ', heρ⟩ := mem_sdiff.mp he
    obtain ⟨hlt, hf⟩ := mem_edges_iff.mp heτ'
    dsimp only at hlt hf hsz
    have hρu : ρ.toFun u = none :=
      hExt.toFun_eq_none_of_ne hf fun h => heρ (mem_edges_iff.mpr ⟨hlt, h⟩)
    have hszE : (τ'.eraseEdge u).size = k := by
      have := size_eraseEdge_add_one τ' hf
      omega
    refine ⟨⟨τ'.eraseEdge u, (u, v)⟩, mem_sigma.mpr
      ⟨mem_extensionsOfSize_iff.mpr ⟨hExt.eraseEdge_of_none hρu, hszE⟩,
        mem_freeEdges_iff.mpr ⟨hlt, τ'.adj hf, eraseEdge_toFun_self τ' u,
          eraseEdge_toFun_partner τ' hf⟩⟩, ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    exact insertEdge_eraseEdge τ' hf

/-- **Exact one-step extension counting identity**: double-counting single-edge insertions from
`extensionsOfSize ρ k` and single-edge deletions from `extensionsOfSize ρ (k + 1)`. -/
theorem card_extensionsOfSize_succ_mul (ρ : PartialMatching G) (k : ℕ) :
    (ρ.extensionsOfSize (k + 1)).card * (k + 1 - ρ.size) =
      ∑ τ ∈ ρ.extensionsOfSize k, τ.freeEdges.card := by
  have hlhs : ((ρ.extensionsOfSize (k + 1)).sigma fun τ' => τ'.edges \ ρ.edges).card =
      (ρ.extensionsOfSize (k + 1)).card * (k + 1 - ρ.size) := by
    rw [Finset.card_sigma]
    refine Finset.sum_const_nat fun τ' hτ' => ?_
    obtain ⟨hExt, hsz⟩ := mem_extensionsOfSize_iff.mp hτ'
    rw [Finset.card_sdiff_of_subset hExt.edges_subset]
    change τ'.size - ρ.size = k + 1 - ρ.size
    rw [hsz]
  rw [← hlhs, ← card_extensionsOfSize_sigma_eq, Finset.card_sigma]

private theorem exists_sub_mem_extensionsOfSize {ρ τ : PartialMatching G} {k s : ℕ}
    (hk : ρ.size ≤ k) (hτ : τ ∈ ρ.extensionsOfSize (k + s)) :
    ∃ τ₀ ∈ ρ.extensionsOfSize k, τ.Extends τ₀ := by
  induction s generalizing τ with
  | zero => exact ⟨τ, hτ, .refl τ⟩
  | succ s ih =>
    obtain ⟨hExt, hsz⟩ := mem_extensionsOfSize_iff.mp hτ
    have hpos : 0 < (τ.edges \ ρ.edges).card := by
      rw [Finset.card_sdiff_of_subset hExt.edges_subset]
      change 0 < τ.size - ρ.size
      omega
    obtain ⟨⟨u, v⟩, he⟩ := Finset.card_pos.mp hpos
    obtain ⟨heτ, heρ⟩ := mem_sdiff.mp he
    obtain ⟨hlt, hf⟩ := mem_edges_iff.mp heτ
    dsimp only at hlt hf
    have hρu : ρ.toFun u = none :=
      hExt.toFun_eq_none_of_ne hf fun h => heρ (mem_edges_iff.mpr ⟨hlt, h⟩)
    have hszE : (τ.eraseEdge u).size = k + s := by
      have := size_eraseEdge_add_one τ hf
      omega
    obtain ⟨τ₀, hτ₀, hExt₀⟩ :=
      ih (mem_extensionsOfSize_iff.mpr ⟨hExt.eraseEdge_of_none hρu, hszE⟩)
    exact ⟨τ₀, hτ₀, (extends_eraseEdge τ u).trans hExt₀⟩

/-- **Generic `s`-step extension ratio bound**: if every size-`k` extension of `ρ` has at most `M`
free edges, then adding `s` matched edges multiplies the extension count by at most
`(M / (k - ρ.size + 1)) ^ s`. -/
theorem card_extensionsOfSize_add_mul_pow_le {ρ : PartialMatching G} {k s M : ℕ}
    (hk : ρ.size ≤ k) (hM : ∀ τ ∈ ρ.extensionsOfSize k, τ.freeEdges.card ≤ M) :
    (ρ.extensionsOfSize (k + s)).card * (k - ρ.size + 1) ^ s ≤
      (ρ.extensionsOfSize k).card * M ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : (ρ.extensionsOfSize (k + s + 1)).card * (k + s + 1 - ρ.size) ≤
        (ρ.extensionsOfSize (k + s)).card * M := by
      rw [card_extensionsOfSize_succ_mul]
      calc ∑ τ ∈ ρ.extensionsOfSize (k + s), τ.freeEdges.card
          ≤ ∑ _τ ∈ ρ.extensionsOfSize (k + s), M := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            obtain ⟨τ₀, hτ₀, hExt⟩ := exists_sub_mem_extensionsOfSize hk hτ
            exact (Finset.card_le_card hExt.freeEdges_subset).trans (hM τ₀ hτ₀)
        _ = (ρ.extensionsOfSize (k + s)).card * M := by simp
    have hle : k - ρ.size + 1 ≤ k + s + 1 - ρ.size := by omega
    calc (ρ.extensionsOfSize (k + (s + 1))).card * (k - ρ.size + 1) ^ (s + 1)
        = (ρ.extensionsOfSize (k + s + 1)).card * (k - ρ.size + 1) *
            (k - ρ.size + 1) ^ s := by
          rw [← Nat.add_assoc, pow_succ']
          ring
      _ ≤ (ρ.extensionsOfSize (k + s + 1)).card * (k + s + 1 - ρ.size) *
            (k - ρ.size + 1) ^ s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ ≤ (ρ.extensionsOfSize (k + s)).card * M * (k - ρ.size + 1) ^ s :=
          Nat.mul_le_mul_right _ hstep
      _ = (ρ.extensionsOfSize (k + s)).card * (k - ρ.size + 1) ^ s * M := by ring
      _ ≤ (ρ.extensionsOfSize k).card * M ^ s * M := Nat.mul_le_mul_right M ih
      _ = (ρ.extensionsOfSize k).card * M ^ (s + 1) := by
          rw [pow_succ, mul_assoc]

end Ordered

end PartialMatching

/-! ### Matching decision trees -/

/-- A vertex-querying matching decision tree on vertex type `V`. Internal nodes query the matched
partner of a vertex `v`, branching over all candidate partners `u : V`. -/
inductive MatchingTree (V : Type*) where
  /-- Leaf carrying a Boolean truth value. -/
  | leaf (b : Bool)
  /-- Query vertex `v`, branching on all candidate partners `u : V`. -/
  | queryVertex (v : V) (branch : V → MatchingTree V)

namespace MatchingTree

variable {V : Type*}

/-- Height (maximum query depth) of a matching decision tree. -/
@[expose] def height [Fintype V] : MatchingTree V → ℕ
  | .leaf _ => 0
  | .queryVertex _ f => 1 + Finset.univ.sup fun u => (f u).height

@[simp] theorem height_leaf [Fintype V] (b : Bool) : (leaf b : MatchingTree V).height = 0 := rfl

@[simp] theorem height_queryVertex [Fintype V] (v : V) (f : V → MatchingTree V) :
    (queryVertex v f).height = 1 + Finset.univ.sup fun u => (f u).height := rfl

private theorem height_branch_le [Fintype V] {v : V} {f : V → MatchingTree V} (u : V) :
    1 + (f u).height ≤ (queryVertex v f).height :=
  Nat.add_le_add_left (Finset.le_sup (f := fun k => (f k).height) (mem_univ u)) 1

/-- Negate every leaf value of a matching decision tree. -/
@[expose] def neg : MatchingTree V → MatchingTree V
  | .leaf b => .leaf (!b)
  | .queryVertex v f => .queryVertex v fun u => (f u).neg

@[simp] theorem height_neg [Fintype V] (T : MatchingTree V) : T.neg.height = T.height := by
  induction T with
  | leaf _ => rfl
  | queryVertex _ f ih =>
    simp only [neg, height_queryVertex]
    congr 1
    exact Finset.sup_congr rfl fun u _ => ih u

@[simp] theorem neg_neg (T : MatchingTree V) : T.neg.neg = T := by
  induction T with
  | leaf b => simp [neg]
  | queryVertex v f ih => simp [neg, funext ih]

section Leaves

variable [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All leaves `(π, b)` reached by evaluating `T` starting from a partial matching `ρ` along valid
free-neighbor extensions in `G`. -/
def leaves (ρ : PartialMatching G) : MatchingTree V → List (PartialMatching G × Bool)
  | .leaf b => [(ρ, b)]
  | .queryVertex v f =>
    match hv : ρ.toFun v with
    | some u => leaves ρ (f u)
    | none =>
      ((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun u =>
        if h : G.Adj v u ∧ ρ.toFun u = none then
          leaves (ρ.insertEdge v u h.1 hv h.2) (f u)
        else []

@[simp] theorem leaves_leaf (ρ : PartialMatching G) (b : Bool) :
    leaves ρ (.leaf b) = [(ρ, b)] := by
  rw [leaves]

theorem leaves_queryVertex_matched {ρ : PartialMatching G} {v u : V}
    {f : V → MatchingTree V} (h : ρ.toFun v = some u) :
    leaves ρ (.queryVertex v f) = leaves ρ (f u) := by
  conv_lhs => rw [leaves]
  split
  · rename_i u' hu'
    rw [h] at hu'
    cases hu'
    rfl
  · rename_i hnone
    rw [h] at hnone
    cases hnone

private theorem leaves_queryVertex_free {ρ : PartialMatching G} {v : V}
    {f : V → MatchingTree V} (hv : ρ.toFun v = none) :
    leaves ρ (.queryVertex v f) =
      ((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun u =>
        if h : G.Adj v u ∧ ρ.toFun u = none then
          leaves (ρ.insertEdge v u h.1 hv h.2) (f u)
        else [] := by
  conv_lhs => rw [leaves]
  split
  · rename_i u hu
    rw [hv] at hu
    cases hu
  · rfl

theorem mem_leaves_queryVertex_free_iff {ρ π : PartialMatching G} {v : V}
    {f : V → MatchingTree V} {b : Bool} (hv : ρ.toFun v = none) :
    (π, b) ∈ leaves ρ (.queryVertex v f) ↔
      ∃ u, ∃ h : G.Adj v u ∧ ρ.toFun u = none,
        (π, b) ∈ leaves (ρ.insertEdge v u h.1 hv h.2) (f u) := by
  rw [leaves_queryVertex_free hv, List.mem_flatMap]
  constructor
  · rintro ⟨u, -, hu⟩
    split_ifs at hu with h
    · exact ⟨u, h, hu⟩
    · cases hu
  · rintro ⟨u, h, hu⟩
    exact ⟨u, (Finset.mem_sort _).mpr (mem_univ u), by simp [h, hu]⟩

theorem leaves_neg (ρ : PartialMatching G) (T : MatchingTree V) :
    leaves ρ T.neg = (leaves ρ T).map fun p => (p.1, !p.2) := by
  induction T generalizing ρ with
  | leaf _ => rfl
  | queryVertex v f ih =>
    cases hv : ρ.toFun v with
    | some u => rw [neg, leaves_queryVertex_matched hv, leaves_queryVertex_matched hv, ih u]
    | none =>
      rw [neg, leaves_queryVertex_free hv, leaves_queryVertex_free hv, List.map_flatMap]
      refine List.flatMap_congr fun u _ => ?_
      split_ifs with h
      · exact ih u _
      · rfl

/-- Every leaf `(π, b)` of `T` above `ρ` extends `ρ` by at most `T.height` matched edges. -/
theorem extends_and_size_le_of_mem_leaves {ρ π : PartialMatching G} {T : MatchingTree V}
    {b : Bool} (hmem : (π, b) ∈ leaves ρ T) :
    π.Extends ρ ∧ π.size ≤ ρ.size + T.height := by
  induction T generalizing ρ with
  | leaf _ =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, -⟩ := hmem
    exact ⟨.refl π, Nat.le_add_right _ _⟩
  | queryVertex v f ih =>
    cases hv : ρ.toFun v with
    | some u =>
      obtain ⟨hext, hsz⟩ := ih u (leaves_queryVertex_matched hv ▸ hmem)
      have hfu := height_branch_le (v := v) (f := f) u
      exact ⟨hext, by omega⟩
    | none =>
      obtain ⟨u, ⟨hadj, hu⟩, humem⟩ := (mem_leaves_queryVertex_free_iff hv).mp hmem
      obtain ⟨hext, hsz⟩ := ih u humem
      have hfu := height_branch_le (v := v) (f := f) u
      rw [PartialMatching.size_insertEdge ρ hadj hv hu] at hsz
      exact ⟨hext.trans (PartialMatching.extends_insertEdge hadj hv hu), by omega⟩

/-- **Monotonicity of leaves under restriction**: every leaf of `T` above an extension `σ ⊇ ρ`
extends some leaf of `T` above `ρ` with the same Boolean label. -/
theorem exists_mem_leaves_of_mem_leaves_of_extends {ρ σ π : PartialMatching G}
    {T : MatchingTree V} {b : Bool} (hσρ : σ.Extends ρ) (hmem : (π, b) ∈ leaves σ T) :
    ∃ π₀, (π₀, b) ∈ leaves ρ T ∧ π.Extends π₀ := by
  induction T generalizing ρ σ with
  | leaf _ =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem ⊢
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨ρ, ⟨rfl, rfl⟩, hσρ⟩
  | queryVertex v f ih =>
    cases hρv : ρ.toFun v with
    | some u =>
      rw [leaves_queryVertex_matched (hσρ v u hρv)] at hmem
      rw [leaves_queryVertex_matched hρv]
      exact ih u hσρ hmem
    | none =>
      cases hσv : σ.toFun v with
      | some u =>
        rw [leaves_queryVertex_matched hσv] at hmem
        have hadj : G.Adj v u := σ.adj hσv
        have hρu : ρ.toFun u = none :=
          (PartialMatching.Consistent.of_extends hσρ (.refl σ)).toFun_partner_none hσv hρv
        obtain ⟨π₀, hπ₀, hext⟩ := ih u (hσρ.of_insertEdge_eq hadj hρv hρu hσv) hmem
        exact ⟨π₀, (mem_leaves_queryVertex_free_iff hρv).mpr ⟨u, ⟨hadj, hρu⟩, hπ₀⟩, hext⟩
      | none =>
        obtain ⟨u, ⟨hadj, hσu⟩, humem⟩ := (mem_leaves_queryVertex_free_iff hσv).mp hmem
        have hρu : ρ.toFun u = none := hσρ.toFun_eq_none hσu
        obtain ⟨π₀, hπ₀, hext⟩ := ih u (hσρ.insertEdge_mono hadj hσv hσu hρv hρu) humem
        exact ⟨π₀, (mem_leaves_queryVertex_free_iff hρv).mpr ⟨u, ⟨hadj, hρu⟩, hπ₀⟩, hext⟩

/-- **Determinism below a leaf**: if `(π, b)` is a leaf of `T` above `ρ` and `τ` extends `π`, then
evaluating `T` at `τ` deterministically produces `[(τ, b)]`. -/
theorem leaves_of_extends_mem_leaves {ρ π τ : PartialMatching G} {T : MatchingTree V}
    {b : Bool} (hmem : (π, b) ∈ leaves ρ T) (hτπ : τ.Extends π) :
    leaves τ T = [(τ, b)] := by
  induction T generalizing ρ with
  | leaf _ =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem ⊢
    exact congrArg (fun x => [(τ, x)]) hmem.2.symm
  | queryVertex v f ih =>
    cases hρv : ρ.toFun v with
    | some u =>
      rw [leaves_queryVertex_matched hρv] at hmem
      have hπρ := (extends_and_size_le_of_mem_leaves hmem).1
      rw [leaves_queryVertex_matched (hτπ v u (hπρ v u hρv))]
      exact ih u hmem
    | none =>
      obtain ⟨u, ⟨hadj, hu⟩, humem⟩ := (mem_leaves_queryVertex_free_iff hρv).mp hmem
      have hπext := (extends_and_size_le_of_mem_leaves humem).1
      have hτv : τ.toFun v = some u :=
        hτπ v u (hπext v u (PartialMatching.insertEdge_toFun_left ρ hadj hρv hu))
      rw [leaves_queryVertex_matched hτv]
      exact ih u humem

/-- **Nonemptiness of leaves**: if every free vertex in any matching of size `< N` has a free
neighbor in `G`, then whenever `ρ.size + T.height ≤ N`, evaluating `T` from `ρ` reaches at least
one valid leaf `(π, b)`. -/
theorem exists_mem_leaves_of_height_le {N : ℕ} {ρ : PartialMatching G} {T : MatchingTree V}
    (hh : ρ.size + T.height ≤ N)
    (hstep : ∀ τ : PartialMatching G, τ.size < N → ∀ v, τ.toFun v = none →
      ∃ u, G.Adj v u ∧ τ.toFun u = none) :
    ∃ π b, (π, b) ∈ leaves ρ T := by
  induction T generalizing ρ with
  | leaf b => exact ⟨ρ, b, by simp⟩
  | queryVertex v f ih =>
    cases hv : ρ.toFun v with
    | some u =>
      rw [leaves_queryVertex_matched hv]
      have hfu := height_branch_le (v := v) (f := f) u
      exact ih u (by omega)
    | none =>
      have hlt : ρ.size < N := by
        rw [height_queryVertex] at hh
        omega
      obtain ⟨u, hadj, hu⟩ := hstep ρ hlt v hv
      have hfu : (ρ.insertEdge v u hadj hv hu).size + (f u).height ≤ N := by
        rw [PartialMatching.size_insertEdge]
        have := height_branch_le (v := v) (f := f) u
        omega
      obtain ⟨π, b, hmem⟩ := ih u hfu
      exact ⟨π, b, (mem_leaves_queryVertex_free_iff hv).mpr ⟨u, ⟨hadj, hu⟩, hmem⟩⟩

/-- A matching decision tree `T` is *valid* above `ρ` when every leaf reached from `ρ` evaluates to
`true`. -/
@[expose] def IsValid (ρ : PartialMatching G) (T : MatchingTree V) : Prop :=
  ∀ π b, (π, b) ∈ leaves ρ T → b = true

theorem IsValid.mono {ρ σ : PartialMatching G} {T : MatchingTree V}
    (h : T.IsValid ρ) (hσρ : σ.Extends ρ) : T.IsValid σ := by
  intro π b hmem
  obtain ⟨π₀, hπ₀, -⟩ := exists_mem_leaves_of_mem_leaves_of_extends hσρ hmem
  exact h π₀ b hπ₀

theorem not_isValid_leaf_false (ρ : PartialMatching G) :
    ¬ (leaf false : MatchingTree V).IsValid ρ := fun h => by
  have := h ρ false (by simp)
  cases this

end Leaves

end MatchingTree

/-! ### Complete bipartite instantiation `K_{m,n}` on `Fin m ⊕ₗ Fin n` -/

/-- The complete bipartite graph `K_{m,n}` on the lexicographically ordered sum `Fin m ⊕ₗ Fin n`.
Every oriented edge `u < v` runs from a left vertex `toLex (Sum.inl i)` to a right vertex
`toLex (Sum.inr j)`. -/
@[expose] def bipartiteGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ₗ Fin n) where
  Adj u v := (completeBipartiteGraph (Fin m) (Fin n)).Adj (ofLex u) (ofLex v)
  symm := ⟨fun _ _ h => (completeBipartiteGraph (Fin m) (Fin n)).adj_symm h⟩
  loopless := ⟨fun u => (completeBipartiteGraph (Fin m) (Fin n)).irrefl (v := ofLex u)⟩

instance (m n : ℕ) : DecidableRel (bipartiteGraph m n).Adj := fun u v =>
  inferInstanceAs (Decidable ((ofLex u).isLeft ∧ (ofLex v).isRight ∨
    (ofLex u).isRight ∧ (ofLex v).isLeft))

theorem bipartiteGraph_adj_inl_inr {m n : ℕ} (i : Fin m) (j : Fin n) :
    (bipartiteGraph m n).Adj (toLex (Sum.inl i)) (toLex (Sum.inr j)) := by
  simp [bipartiteGraph]

theorem bipartiteGraph_adj_inl_iff {m n : ℕ} {i : Fin m} {v : Fin m ⊕ₗ Fin n} :
    (bipartiteGraph m n).Adj (toLex (Sum.inl i)) v ↔ ∃ j : Fin n, v = toLex (Sum.inr j) := by
  obtain ⟨_ | _, rfl⟩ := toLex.surjective v <;> simp [bipartiteGraph]

theorem bipartiteGraph_adj_inr_iff {m n : ℕ} {j : Fin n} {u : Fin m ⊕ₗ Fin n} :
    (bipartiteGraph m n).Adj (toLex (Sum.inr j)) u ↔ ∃ i : Fin m, u = toLex (Sum.inl i) := by
  obtain ⟨_ | _, rfl⟩ := toLex.surjective u <;> simp [bipartiteGraph]

theorem bipartiteGraph_lt_and_adj_iff {m n : ℕ} {u v : Fin m ⊕ₗ Fin n} :
    u < v ∧ (bipartiteGraph m n).Adj u v ↔
      ∃ (i : Fin m) (j : Fin n), u = toLex (Sum.inl i) ∧ v = toLex (Sum.inr j) := by
  obtain ⟨_ | _, rfl⟩ := toLex.surjective u <;> obtain ⟨_ | _, rfl⟩ := toLex.surjective v <;>
    simp [bipartiteGraph]

namespace PartialMatching

variable {m n : ℕ}

/-- Unmatched left vertices (pigeons) of a partial matching in `bipartiteGraph m n`. -/
def freeLeft (ρ : PartialMatching (bipartiteGraph m n)) : Finset (Fin m) :=
  Finset.univ.filter fun i => (ρ.toFun (toLex (Sum.inl i))).isNone

/-- Unmatched right vertices (holes) of a partial matching in `bipartiteGraph m n`. -/
def freeRight (ρ : PartialMatching (bipartiteGraph m n)) : Finset (Fin n) :=
  Finset.univ.filter fun j => (ρ.toFun (toLex (Sum.inr j))).isNone

theorem mem_freeLeft_iff {ρ : PartialMatching (bipartiteGraph m n)} {i : Fin m} :
    i ∈ ρ.freeLeft ↔ ρ.toFun (toLex (Sum.inl i)) = none := by
  simp [freeLeft, Option.isNone_iff_eq_none]

theorem mem_freeRight_iff {ρ : PartialMatching (bipartiteGraph m n)} {j : Fin n} :
    j ∈ ρ.freeRight ↔ ρ.toFun (toLex (Sum.inr j)) = none := by
  simp [freeRight, Option.isNone_iff_eq_none]

@[simp] theorem freeRight_empty :
    (empty : PartialMatching (bipartiteGraph m n)).freeRight = Finset.univ := by
  ext j
  simp [mem_freeRight_iff]

theorem card_freeLeft_add_size (ρ : PartialMatching (bipartiteGraph m n)) :
    ρ.freeLeft.card + ρ.size = m := by
  have hmatched :
      (Finset.univ.filter fun i : Fin m =>
        ¬ (ρ.toFun (toLex (Sum.inl i))).isNone).card = ρ.size := by
    have hisSome (i : Fin m)
        (hi : i ∈ Finset.univ.filter fun i : Fin m => ¬ (ρ.toFun (toLex (Sum.inl i))).isNone) :
        (ρ.toFun (toLex (Sum.inl i))).isSome :=
      Option.isSome_iff_ne_none.mpr (by simpa using (mem_filter.mp hi).2)
    refine Finset.card_bij
      (fun i hi => (toLex (Sum.inl i), (ρ.toFun (toLex (Sum.inl i))).get (hisSome i hi)))
      ?_ ?_ ?_
    · intro i hi
      have hsome : ρ.toFun (toLex (Sum.inl i)) =
          some ((ρ.toFun (toLex (Sum.inl i))).get (hisSome i hi)) :=
        (Option.some_get _).symm
      obtain ⟨j, hj⟩ := bipartiteGraph_adj_inl_iff.mp (ρ.adj hsome)
      exact mem_edges_iff.mpr ⟨hj ▸ Sum.Lex.inl_lt_inr i j, hsome⟩
    · intro i₁ _ i₂ _ hEq
      exact Sum.inl.inj (toLex.injective (congrArg Prod.fst hEq))
    · rintro ⟨u, v⟩ he
      obtain ⟨hlt, hf⟩ := mem_edges_iff.mp he
      obtain ⟨i, j, rfl, rfl⟩ := bipartiteGraph_lt_and_adj_iff.mp ⟨hlt, ρ.adj hf⟩
      refine ⟨i, mem_filter.mpr ⟨mem_univ i, by simp [hf]⟩, ?_⟩
      simp [hf]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i => (ρ.toFun (toLex (Sum.inl i))).isNone)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  rw [← hmatched]
  exact htot

theorem card_freeRight_add_size (ρ : PartialMatching (bipartiteGraph m n)) :
    ρ.freeRight.card + ρ.size = n := by
  have hsplit : ρ.free = ρ.freeLeft.image (toLex ∘ Sum.inl) ∪
      ρ.freeRight.image (toLex ∘ Sum.inr) := by
    ext v
    obtain ⟨_ | _, rfl⟩ := toLex.surjective v <;>
      simp [mem_free_iff, mem_freeLeft_iff, mem_freeRight_iff]
  have hfree : ρ.free.card = ρ.freeLeft.card + ρ.freeRight.card := by
    rw [hsplit, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (toLex.injective.comp Sum.inl_injective),
      Finset.card_image_of_injective _ (toLex.injective.comp Sum.inr_injective)]
    simp [Finset.disjoint_left]
  have htot := ρ.card_free_add_two_mul_size
  have hcard : Fintype.card (Fin m ⊕ₗ Fin n) = m + n := by
    rw [Fintype.card_congr (ofLex : Fin m ⊕ₗ Fin n ≃ Fin m ⊕ Fin n), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hl := ρ.card_freeLeft_add_size
  omega

theorem card_freeNeighbors_inl (ρ : PartialMatching (bipartiteGraph m n)) (i : Fin m) :
    (ρ.freeNeighbors (toLex (Sum.inl i))).card = ρ.freeRight.card := by
  have h : ρ.freeNeighbors (toLex (Sum.inl i)) = ρ.freeRight.image (toLex ∘ Sum.inr) := by
    ext v
    rw [mem_freeNeighbors_iff]
    obtain ⟨_ | _, rfl⟩ := toLex.surjective v <;> simp [mem_freeRight_iff, bipartiteGraph]
  rw [h, Finset.card_image_of_injective _ (toLex.injective.comp Sum.inr_injective)]

theorem card_freeNeighbors_inr (ρ : PartialMatching (bipartiteGraph m n)) (j : Fin n) :
    (ρ.freeNeighbors (toLex (Sum.inr j))).card = ρ.freeLeft.card := by
  have h : ρ.freeNeighbors (toLex (Sum.inr j)) = ρ.freeLeft.image (toLex ∘ Sum.inl) := by
    ext u
    rw [mem_freeNeighbors_iff]
    obtain ⟨_ | _, rfl⟩ := toLex.surjective u <;> simp [mem_freeLeft_iff, bipartiteGraph]
  rw [h, Finset.card_image_of_injective _ (toLex.injective.comp Sum.inl_injective)]

theorem card_freeEdges_bipartite (ρ : PartialMatching (bipartiteGraph m n)) :
    ρ.freeEdges.card = ρ.freeLeft.card * ρ.freeRight.card := by
  have h : ρ.freeEdges = (ρ.freeLeft ×ˢ ρ.freeRight).image
      fun p => (toLex (Sum.inl p.1), toLex (Sum.inr p.2)) := by
    ext ⟨u, v⟩
    rw [mem_freeEdges_iff, ← and_assoc, bipartiteGraph_lt_and_adj_iff]
    simp only [mem_image, mem_product, mem_freeLeft_iff, mem_freeRight_iff, Prod.exists,
      Prod.mk.injEq]
    grind
  rw [h, Finset.card_image_of_injective, Finset.card_product]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  exact Prod.ext (Sum.inl.inj (toLex.injective (congrArg Prod.fst hEq)))
    (Sum.inr.inj (toLex.injective (congrArg Prod.snd hEq)))

/-- When `n ≤ m` and `ρ.size < n`, every vertex of `K_{m,n}` has an unmatched neighbor. -/
theorem exists_free_adj_bipartite (hm : n ≤ m) {ρ : PartialMatching (bipartiteGraph m n)}
    (hsz : ρ.size < n) (v : Fin m ⊕ₗ Fin n) :
    ∃ u, (bipartiteGraph m n).Adj v u ∧ ρ.toFun u = none := by
  obtain ⟨i | j, rfl⟩ := toLex.surjective v
  · have hr := ρ.card_freeRight_add_size
    obtain ⟨j, hj⟩ := (Finset.card_pos (s := ρ.freeRight)).mp (by omega)
    exact ⟨toLex (Sum.inr j), bipartiteGraph_adj_inl_inr i j, mem_freeRight_iff.mp hj⟩
  · have hl := ρ.card_freeLeft_add_size
    obtain ⟨i, hi⟩ := (Finset.card_pos (s := ρ.freeLeft)).mp (by omega)
    exact ⟨toLex (Sum.inl i), (bipartiteGraph_adj_inl_inr i j).symm, mem_freeLeft_iff.mp hi⟩

/-- Every partial matching in `K_{m,n}` (`n ≤ m`) extends to one leaving `ℓ ≤ ρ.freeRight.card`
right vertices unmatched. -/
theorem bipartite_extensions_nonempty (hm : n ≤ m) (ρ : PartialMatching (bipartiteGraph m n))
    {ℓ : ℕ} (hℓ : ℓ ≤ ρ.freeRight.card) : (ρ.extensions n ℓ).Nonempty := by
  have hρr := ρ.card_freeRight_add_size
  rw [extensions_eq_extensionsOfSize ρ (by omega)]
  refine extensionsOfSize_nonempty (by omega) fun τ hτ => ?_
  have hl : 0 < τ.freeLeft.card := by
    have := τ.card_freeLeft_add_size
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hl
  obtain ⟨u, hadj, hu⟩ := exists_free_adj_bipartite hm (ρ := τ) (by omega) (toLex (Sum.inl i))
  exact ⟨toLex (Sum.inl i), u, hadj, mem_freeLeft_iff.mp hi, hu⟩

/-- **Exact one-step extension counting identity for `K_{m,n}`**. -/
theorem card_extensions_sub_one_mul (hm : n ≤ m) {ρ : PartialMatching (bipartiteGraph m n)}
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ ρ.freeRight.card) :
    (ρ.extensions n (ℓ - 1)).card * (ρ.freeRight.card - ℓ + 1) =
      (ρ.extensions n ℓ).card * ((m - n + ℓ) * ℓ) := by
  have hρr := ρ.card_freeRight_add_size
  rw [extensions_eq_extensionsOfSize ρ (by omega), extensions_eq_extensionsOfSize ρ (by omega),
    show n - (ℓ - 1) = n - ℓ + 1 by omega, show ρ.freeRight.card - ℓ + 1 = n - ℓ + 1 - ρ.size by
      omega, card_extensionsOfSize_succ_mul]
  refine Finset.sum_const_nat fun τ hτ => ?_
  have hsz := (mem_extensionsOfSize_iff.mp hτ).2
  have htl := τ.card_freeLeft_add_size
  have htr := τ.card_freeRight_add_size
  rw [card_freeEdges_bipartite, show τ.freeLeft.card = m - n + ℓ by omega,
    show τ.freeRight.card = ℓ by omega]

end PartialMatching

end Cslib.Logic.PL.PHP
