/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integral flows with indexed arcs

Parallel arcs have independent capacities and flow amounts. Summing over each ordered endpoint
fiber gives an endpoint-indexed network. Conversely, any feasible aggregate flow lifts by choosing
the prescribed number of capacity units in each fiber.

## Main definitions

* `IndexedNetwork` assigns endpoints and capacities to arc identifiers.
* `IndexedNetwork.Flow` is a feasible integral assignment to the identifiers.
* `IndexedNetwork.aggregate` sums the capacities of parallel arcs.

## Main results

* `IndexedNetwork.Flow.project_value` preserves signed source value under projection.
* `IndexedNetwork.exists_project_eq` lifts any feasible aggregate flow exactly.
* `IndexedNetwork.exists_maxFlow_eq_minCut` gives an optimal indexed flow and cut of equal value.

## References

This is an independent indexed-arc formulation of the classical max-flow/min-cut result of
[FordFulkerson1956] and [FordFulkerson1962]. The proof uses the endpoint-indexed theorem in
`MaxFlow.Basic`.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Algorithms.Lean.MaxFlow

/-- An integral network with vertex type `V` and arc identifier type `E`. -/
structure IndexedNetwork (V E : Type*) where
  /-- Tail of each arc. -/
  tail : E → V
  /-- Head of each arc. -/
  head : E → V
  /-- Capacity of each arc. -/
  cap : E → ℕ
  /-- Source vertex. -/
  s : V
  /-- Sink vertex. -/
  t : V

namespace IndexedNetwork

variable {V E : Type*} (N : IndexedNetwork V E)

/-- A cut contains the source and excludes the sink. -/
@[expose] def IsCut (S : Finset V) : Prop := N.s ∈ S ∧ N.t ∉ S

variable [Fintype E] [DecidableEq V]

/-- The arc identifiers with ordered endpoints `(u, v)`. -/
@[expose] def arcsBetween (u v : V) : Finset E :=
  univ.filter fun e => N.tail e = u ∧ N.head e = v

/-- The endpoint-indexed network obtained by summing each fiber's capacities. -/
@[expose] def aggregate : Network V where
  cap u v := ∑ e ∈ N.arcsBetween u v, N.cap e
  s := N.s
  t := N.t

/-- The total capacity of arcs leaving the vertex set `S`. -/
@[expose] def cutCapacity (S : Finset V) : ℕ :=
  ∑ e ∈ univ with N.tail e ∈ S ∧ N.head e ∉ S, N.cap e

/-- A capacity-bounded integral flow conserved at every intermediate vertex. -/
structure Flow where
  /-- Flow amount on each indexed arc. -/
  toFun : E → ℕ
  /-- Capacity bound on each arc. -/
  le_cap : ∀ e, toFun e ≤ N.cap e
  /-- Incoming and outgoing indexed sums agree away from the terminals. -/
  conserve : ∀ v, v ≠ N.s → v ≠ N.t →
    (∑ e ∈ univ with N.head e = v, toFun e) = ∑ e ∈ univ with N.tail e = v, toFun e

variable {N}

/-- Signed net flow out of the source. -/
@[expose] def Flow.value (f : N.Flow) : ℤ :=
  (∑ e ∈ univ with N.tail e = N.s, (f.toFun e : ℤ)) -
    ∑ e ∈ univ with N.head e = N.s, (f.toFun e : ℤ)

private theorem sum_arcsBetween (a : E → ℕ) (S T : Finset V) :
    (∑ u ∈ S, ∑ v ∈ T, ∑ e ∈ N.arcsBetween u v, a e) =
      ∑ e ∈ univ with N.tail e ∈ S ∧ N.head e ∈ T, a e := by
  unfold arcsBetween
  calc
    _ = ∑ u ∈ S, ∑ e ∈ univ.filter (fun e => N.head e ∈ T) with N.tail e = u, a e := by
      apply sum_congr rfl
      intro u _
      simpa only [filter_filter, and_comm] using
        sum_fiberwise_eq_sum_filter (univ.filter fun e => N.tail e = u) T N.head a
    _ = _ := by
      rw [sum_fiberwise_eq_sum_filter, filter_filter]
      simp only [and_comm]

variable [Fintype V]

private theorem sum_arcsBetween_in (a : E → ℕ) (v : V) :
    (∑ u, ∑ e ∈ N.arcsBetween u v, a e) = ∑ e ∈ univ with N.head e = v, a e := by
  simpa only [sum_singleton, mem_singleton, mem_univ, true_and]
    using sum_arcsBetween (N := N) a univ {v}

private theorem sum_arcsBetween_out (a : E → ℕ) (v : V) :
    (∑ w, ∑ e ∈ N.arcsBetween v w, a e) = ∑ e ∈ univ with N.tail e = v, a e := by
  simpa only [sum_singleton, mem_singleton, mem_univ, and_true]
    using sum_arcsBetween (N := N) a {v} univ

/-- Project a feasible indexed flow by summing its amounts over each ordered endpoint pair. -/
def Flow.project (f : N.Flow) : N.aggregate.Flow where
  toFun u v := ∑ e ∈ N.arcsBetween u v, f.toFun e
  le_cap u v := sum_le_sum fun e _ => f.le_cap e
  conserve v hs ht := by
    rw [sum_arcsBetween_in, sum_arcsBetween_out]
    exact f.conserve v hs ht

/-- The amount on an aggregate arc is the sum of the original amounts in its fiber. -/
theorem Flow.project_apply (f : N.Flow) (u v : V) :
    f.project u v = ∑ e ∈ N.arcsBetween u v, f.toFun e := by
  unfold Flow.project
  rfl

/-- Projection preserves signed source value. -/
theorem Flow.project_value (f : N.Flow) : f.project.value = f.value := by
  simp only [Network.Flow.value, Network.Flow.netOut, Flow.value, aggregate, project_apply,
    ← Nat.cast_sum, sum_arcsBetween_in, sum_arcsBetween_out]

private theorem aggregate_cutCapacity (S : Finset V) :
    N.aggregate.cutCapacity S = N.cutCapacity S := by
  simpa only [Network.cutCapacity, aggregate, cutCapacity, mem_sdiff, mem_univ, true_and]
    using sum_arcsBetween (N := N) N.cap S (univ \ S)

omit [Fintype E] in
private theorem exists_bounded_amounts (A : Finset E) (c : E → ℕ) {n : ℕ}
    (hn : n ≤ ∑ e ∈ A, c e) :
    ∃ g : E → ℕ, (∀ e, g e ≤ c e) ∧ (∑ e ∈ A, g e) = n := by
  classical
  let units := A.sigma fun e => range (c e)
  have hcard : units.card = ∑ e ∈ A, c e := by simp [units, card_sigma]
  obtain ⟨B, hB, hBn⟩ := exists_subset_card_eq (hcard ▸ hn)
  refine ⟨fun e => (B.filter fun p => p.1 = e).card, fun e => ?_, ?_⟩
  · have hsub : B.filter (fun p => p.1 = e) ⊆ ({e} : Finset E).sigma (fun i => range (c i)) := by
      intro p hp
      obtain ⟨hpB, he⟩ := mem_filter.mp hp
      exact mem_sigma.mpr ⟨mem_singleton.mpr he, (mem_sigma.mp (hB hpB)).2⟩
    simpa only [card_sigma, sum_singleton, card_range] using card_le_card hsub
  · rw [← hBn]
    exact (card_eq_sum_card_fiberwise fun _ hp => (mem_sigma.mp (hB hp)).1).symm

/-- Every feasible aggregate flow lifts to a feasible indexed flow with the same amount on
each ordered endpoint pair after projection. -/
theorem exists_project_eq (g : N.aggregate.Flow) : ∃ f : N.Flow, f.project = g := by
  classical
  have hsplit (u v : V) := exists_bounded_amounts (N.arcsBetween u v) N.cap (g.le_cap u v)
  choose a hcap hsum using hsplit
  let f (e : E) := a (N.tail e) (N.head e) e
  have hf (u v : V) : (∑ e ∈ N.arcsBetween u v, f e) = g u v := by
    rw [← hsum u v]
    apply sum_congr rfl
    intro e he
    obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
    simp only [f, hu, hv]
  refine ⟨⟨f, fun e => hcap _ _ e, ?_⟩, ?_⟩
  · intro v hs ht
    rw [← sum_arcsBetween_in (N := N) f v, ← sum_arcsBetween_out (N := N) f v]
    simpa only [hf] using g.conserve v hs ht
  · ext u v
    exact hf u v

omit [Fintype V] in
/-- For distinct terminals, an integral indexed flow and a cut attain the same value.
The flow is maximal among all feasible indexed flows and the cut has minimum forward capacity
among all cuts. -/
theorem exists_maxFlow_eq_minCut [Finite V] (hst : N.s ≠ N.t) :
    ∃ (f : N.Flow) (S : Finset V), N.IsCut S ∧
      (∀ g : N.Flow, g.value ≤ f.value) ∧
      (∀ T, N.IsCut T → N.cutCapacity S ≤ N.cutCapacity T) ∧
      f.value = (N.cutCapacity S : ℤ) := by
  let := Fintype.ofFinite V
  obtain ⟨g, S, hg, hS, hval⟩ := N.aggregate.exists_maxFlow_eq_minCut hst
  obtain ⟨f, hf⟩ := exists_project_eq g
  refine ⟨f, S, hS.1, fun k => ?_, fun T hT => ?_, ?_⟩
  · rw [← k.project_value, ← f.project_value, hf]
    exact hg k.project
  · rw [← aggregate_cutCapacity, ← aggregate_cutCapacity]
    exact hS.2 T hT
  · rwa [← f.project_value, hf, ← aggregate_cutCapacity]

-- Arcs 0 and 1 are parallel, arc 2 points back, and arc 3 is a source loop.
private def parallelNetwork : IndexedNetwork Bool (Fin 4) where
  tail e := e == 2
  head e := e < 2
  cap e := e.val + 1
  s := false
  t := true

private example :
    ∃ f : parallelNetwork.Flow, f.value = 3 ∧ ∀ g : parallelNetwork.Flow, g.value ≤ f.value := by
  obtain ⟨f, S, hS, hmax, _, hval⟩ := parallelNetwork.exists_maxFlow_eq_minCut (by decide)
  have hcut : S = {false} := by
    ext v
    cases v
    · simpa [parallelNetwork] using hS.1
    · simpa [parallelNetwork] using hS.2
  refine ⟨f, ?_, hmax⟩
  rw [hval, hcut]
  decide

-- Sending three units backwards and four around the loop has signed value -3.
private example : ∃ f : parallelNetwork.Flow, f.value = -3 := by
  let f : parallelNetwork.Flow :=
    { toFun := fun e => if 2 ≤ e then parallelNetwork.cap e else 0
      le_cap := fun e => by split <;> omega
      conserve := by
        intro v hs ht
        cases v
        · exact (hs rfl).elim
        · exact (ht rfl).elim }
  exact ⟨f, by decide⟩

private def zeroNetwork (E : Type*) : IndexedNetwork Bool E where
  tail _ := false
  head _ := true
  cap _ := 0
  s := false
  t := true

private example :
    (∃ f : (zeroNetwork PEmpty.{1}).Flow, f.value = 0) ∧
      (∃ f : (zeroNetwork Unit).Flow, f.value = 0) := by
  have hzero (A : Type) [Fintype A] : ∃ f : (zeroNetwork A).Flow, f.value = 0 := by
    have hst : (zeroNetwork A).s ≠ (zeroNetwork A).t := by
      change false ≠ true
      decide
    obtain ⟨f, S, _, _, _, hval⟩ := (zeroNetwork A).exists_maxFlow_eq_minCut hst
    refine ⟨f, ?_⟩
    rw [hval, cutCapacity]
    simp [zeroNetwork]
  exact ⟨hzero PEmpty, hzero Unit⟩

private example (S : Finset Bool) : ¬ ({ zeroNetwork Unit with t := false }).IsCut S :=
  fun h => h.2 h.1

end IndexedNetwork
end Cslib.Algorithms.Lean.MaxFlow
