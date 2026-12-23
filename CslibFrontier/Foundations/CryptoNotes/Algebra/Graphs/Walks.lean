/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Finset

/-! # Walks, components and distance

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

namespace SimpleGraph
open _root_.SimpleGraph Cslib.CryptoNotes.SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {u v : V}

theorem Walk.support_eq_map_getVert (p : G.Walk u v) :
    p.support = (List.range (p.length + 1)).map p.getVert :=
  List.ext_getElem (by simp) fun i h _ => by
    rw [p.support_getElem_eq_getVert h, List.getElem_map, List.getElem_range]

/-- Every walk contains a path with the same ends. -/
theorem Walk.exists_isPath (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.length ≤ p.length ∧ q.support ⊆ p.support := by
  classical
  exact ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length, p.support_bypass_subset_support⟩

theorem Walk.cons_isCycle_iff_two_le_length (p : G.Walk v u) (h : G.Adj u v) :
    (Walk.cons h p).IsCycle ↔ p.IsPath ∧ 2 ≤ p.length := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp

/-- A sequence of vertices, each adjacent to the next, is a walk. -/
theorem exists_walk_of_seq (f : ℕ → V) (n : ℕ) (h : ∀ i < n, G.Adj (f i) (f (i + 1))) :
    ∃ p : G.Walk (f 0) (f n), p.length = n ∧ p.support = (List.range (n + 1)).map f := by
  induction n generalizing f with
  | zero => exact ⟨.nil, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, hl, hs⟩ := ih (fun i => f (i + 1)) fun i hi => h _ (by omega)
    exact ⟨.cons (h 0 (by omega)) p, by simp [hl], by rw [List.range_succ_eq_map]; simp [hs]⟩

/-! ## Reachability -/

/-- A property that passes along every edge passes along every walk. -/
theorem Reachable.imp {P : V → Prop} (r : G.Reachable u v) (h : ∀ ⦃a b⦄,
    G.Adj a b → P a → P b) (hu : P u) : P v := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact hu
  | cons a _ ih => exact ih (h a hu)

/-- A function that agrees at the two ends of every edge is constant on each component. -/
theorem Reachable.apply_eq {f : V → W} (r : G.Reachable u v) (h : ∀ ⦃a b⦄,
    G.Adj a b → f a = f b) : f u = f v :=
  Reachable.imp r (P := (f u = f ·)) (fun _ _ a e => e.trans (h a)) rfl

/-- A walk that leaves a set uses an edge that leaves it. -/
theorem Reachable.exists_boundary_edge (r : G.Reachable u v) {S : Set V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  by_contra h
  exact hv (Reachable.imp r (P := (· ∈ S)) (fun a b e ha =>
      by_contra fun hb => h ⟨a, ha, b, hb, e⟩) hu)

/-- A graph is connected exactly when an edge leaves every nonempty proper set of vertices. -/
theorem preconnected_iff_forall_cut : G.Preconnected ↔ ∀ S : Set V, ∀ u ∈ S, ∀ v ∉ S, ∃ a ∈ S,
    ∃ b ∉ S, G.Adj a b := by
  refine ⟨fun h S u hu v hv =>
      Reachable.exists_boundary_edge (h u v) hu hv, fun h u v => by_contra fun hv => ?_⟩
  obtain ⟨a, ha, b, hb, e⟩ := h {w | G.Reachable u w} u .rfl v hv
  exact hb (Reachable.trans ha e.reachable)

theorem connectedComponentMk_surjective : Function.Surjective G.connectedComponentMk :=
    Quot.ind fun v => ⟨v, rfl⟩

theorem connected_iff_card_connectedComponent : G.Connected ↔ Nat.card G.ConnectedComponent = 1 :=
    by
  rw [Nat.card_eq_one_iff_exists, connected_iff_exists_forall_reachable]
  simp [connectedComponentMk_surjective.exists, connectedComponentMk_surjective.forall,
      reachable_comm]

/-- The functions that agree at the two ends of every edge are the functions on the components. -/
def edgeConstantEquiv (G : SimpleGraph V) (W : Type*) :
    {f : V → W // ∀ ⦃a b⦄, G.Adj a b → f a = f b} ≃ (G.ConnectedComponent → W) where
  toFun f := Quot.lift f.val fun _ _ r => Reachable.apply_eq r f.property
  invFun g := ⟨fun v =>
      g (G.connectedComponentMk v), fun _ _ a => congrArg g (ConnectedComponent.eq.2 a.reachable)⟩
  left_inv _ := rfl
  right_inv _ := funext <| Quot.ind fun _ => rfl

/-! ## Distance -/

theorem edist_le_iff {n : ℕ} : G.edist u v ≤ n ↔ ∃ p : G.Walk u v, p.length ≤ n := by
  refine ⟨fun h => ?_, fun ⟨p, h⟩ => (edist_le p).trans (by exact_mod_cast h)⟩
  obtain ⟨p, hp⟩ :=
      (edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (by simp) h)).exists_walk_length_eq_edist
  exact ⟨p, by exact_mod_cast hp.trans_le h⟩

theorem Adj.edist_le_one (h : G.Adj u v) : G.edist u v ≤ 1 := edist_le_one_iff_adj_or_eq.2 (.inl h)

end SimpleGraph

end Cslib.CryptoNotes
