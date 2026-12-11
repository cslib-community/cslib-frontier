/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Simple Stochastic Games: Core Definitions, Fixed Points, and Stopping Uniqueness

This module defines finite Simple Stochastic Games (SSGs), positional strategies, non-absorbing
traps (`SimpleStochasticGame.IsTrap`), the stopping condition (`SimpleStochasticGame.IsStopping`),
the Bellman optimality operator (`SimpleStochasticGame.bellmanOp`), and proves uniqueness of the
Bellman fixed point on stopping SSGs (`SimpleStochasticGame.stopping_unique_value`). It also
provides reusable finite inflationary fixed-point lemmas on `Finset` used by the Markov-chain
reachability and attractor constructions in sibling modules.

## Implementation notes

* `SimpleStochasticGame.IsTrap` is modeled as a `Prop`-valued structure with named fields
  (`nonempty`, `sink_free`, `closed`) to avoid positional conjunction projections.
* The inflationary fixed-point lemma `iterate_fixed_of_card` avoids inline `show` index rewrites
  by expressing the stabilization index directly via `Nat.add_sub_of_le`.
* `SimpleStochasticGame.randomVertex` indexes `.avg` vertices in canonical ascending `Fin G.n`
  order (`List.finRange G.n` filtered by `vtype u == .avg`).

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators

/-! ## Finite inflationary fixed points on `Finset` -/

section FinsetFixedPoint

variable {α : Type*} {f : Finset α → Finset α}

/-- Every iterate of an inflationary `Finset` endomorphism contains the starting set. -/
theorem iterate_mono_subset (hinc : ∀ S, S ⊆ f S) (S : Finset α) :
    ∀ k, S ⊆ f^[k] S
  | 0 => Finset.Subset.refl S
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_mono_subset hinc S k).trans (hinc _)

private theorem iterate_step_subset (hinc : ∀ S, S ⊆ f S) (S : Finset α) (k : ℕ) :
    f^[k] S ⊆ f^[k + 1] S := by
  rw [Function.iterate_succ_apply']
  exact hinc _

/-- Monotonicity of iterating an inflationary `Finset` endomorphism. -/
theorem iterate_le_subset (hinc : ∀ S, S ⊆ f S) (S : Finset α) {a b : ℕ} (hab : a ≤ b) :
    f^[a] S ⊆ f^[b] S := by
  induction hab with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (iterate_step_subset hinc S _)

/-- Iterating an inflationary endomorphism on `Finset α` for `Fintype.card α` steps reaches a
fixed point. -/
theorem iterate_fixed_of_card [Fintype α] (hinc : ∀ S, S ⊆ f S) (S : Finset α) :
    f (f^[Fintype.card α] S) = f^[Fintype.card α] S := by
  by_contra hne
  -- If step `card α` is not yet fixed, every earlier iterate strictly increases cardinality.
  have hstrict : ∀ k ≤ Fintype.card α, (f^[k] S).card < (f^[k + 1] S).card := by
    intro k hk
    have hsub := iterate_step_subset hinc S k
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hne ?_⟩)
    have hstay : ∀ m, f^[k + m] S = f^[k] S := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using heq.symm
    have h1 : f^[Fintype.card α] S = f^[k] S := by
      simpa [Nat.add_sub_of_le hk] using hstay (Fintype.card α - k)
    have h2 : f (f^[Fintype.card α] S) = f^[k] S := by
      have hsucc := hstay (Fintype.card α - k + 1)
      rw [← Nat.add_assoc, Nat.add_sub_of_le hk, Function.iterate_succ_apply'] at hsucc
      exact hsucc
    rw [h2, h1]
  -- By induction, the `(card α + 1)`-th iterate would have cardinality at least `card α + 1`.
  have hgrow : ∀ k ≤ Fintype.card α + 1, k ≤ (f^[k] S).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_le := ih (by omega)
      have hk_lt := hstrict k (by omega)
      omega
  have hcard_le : (f^[Fintype.card α + 1] S).card ≤ Fintype.card α := Finset.card_le_univ _
  have hcard_ge := hgrow (Fintype.card α + 1) le_rfl
  omega

end FinsetFixedPoint

/-! ## Simple Stochastic Games and vertex roles -/

/-- Role of each vertex in a Simple Stochastic Game. -/
inductive SSGVertexType where
  /-- Absorbing sink with payoff `0`. -/
  | sink0
  /-- Absorbing sink with payoff `1`. -/
  | sink1
  /-- Player MAX vertex (maximizes successor value). -/
  | max
  /-- Player MIN vertex (minimizes successor value). -/
  | min
  /-- Fair `1/2`–`1/2` random (average) vertex. -/
  | avg
  deriving DecidableEq, Repr

/-- Numeric tag of an `SSGVertexType` used in word-list encodings. -/
@[expose] def SSGVertexType.tag : SSGVertexType → ℕ
  | .sink0 => 0
  | .sink1 => 1
  | .max => 2
  | .min => 3
  | .avg => 4

/-- Decode a numeric tag back into an `SSGVertexType` (defaulting to `.sink0`). -/
@[expose] def SSGVertexType.ofTag : ℕ → SSGVertexType
  | 0 => .sink0
  | 1 => .sink1
  | 2 => .max
  | 3 => .min
  | 4 => .avg
  | _ => .sink0

/-- Round-trip identity decoding `SSGVertexType.tag`. -/
theorem SSGVertexType.ofTag_tag (t : SSGVertexType) :
    SSGVertexType.ofTag t.tag = t := by
  cases t <;> rfl

/-- Every vertex type tag lies in `{0, 1, 2, 3, 4}`. -/
theorem SSGVertexType.tag_le_four (t : SSGVertexType) : t.tag ≤ 4 := by
  cases t <;> decide

/-- A finite Simple Stochastic Game on `Fin n` with `sink0`, `sink1`, `max`, `min`, and binary
fair `avg` vertices. -/
structure SimpleStochasticGame where
  /-- Number of vertices. -/
  n : ℕ
  /-- Vertex role assignment. -/
  vtype : Fin n → SSGVertexType
  /-- Outgoing adjacency list of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Left equiprobable successor for `avg` vertices. -/
  avgLeft : Fin n → Fin n
  /-- Right equiprobable successor for `avg` vertices. -/
  avgRight : Fin n → Fin n
  /-- Every vertex has at least one outgoing edge. -/
  adj_ne_nil : ∀ u, adj u ≠ []
  /-- Every `avg` vertex has adjacency list `[avgLeft u, avgRight u]`. -/
  avg_adj : ∀ u, vtype u = .avg → adj u = [avgLeft u, avgRight u]

namespace SimpleStochasticGame

/-- Total number of directed edges in `G`. -/
@[expose] def m (G : SimpleStochasticGame) : ℕ :=
  ∑ u : Fin G.n, (G.adj u).length

/-- Canonical ascending list of all random (`avg`) vertices of `G`. -/
@[expose] def randomVertices (G : SimpleStochasticGame) : List (Fin G.n) :=
  (List.finRange G.n).filter fun u => G.vtype u == .avg

/-- Number of random (`avg`) vertices in `G`. -/
@[expose] def r (G : SimpleStochasticGame) : ℕ :=
  G.randomVertices.length

/-- The `i`-th random vertex of `G` in canonical order. -/
@[expose] def randomVertex (G : SimpleStochasticGame) (i : Fin G.r) : Fin G.n :=
  G.randomVertices[i.val]'i.isLt

private theorem randomVertices_nodup (G : SimpleStochasticGame) : G.randomVertices.Nodup :=
  (List.nodup_finRange G.n).filter _

private theorem mem_randomVertices_iff (G : SimpleStochasticGame) (u : Fin G.n) :
    u ∈ G.randomVertices ↔ G.vtype u = .avg := by
  simp [randomVertices]

/-- Every indexed random vertex has vertex type `.avg`. -/
theorem vtype_randomVertex (G : SimpleStochasticGame) (i : Fin G.r) :
    G.vtype (G.randomVertex i) = .avg :=
  (G.mem_randomVertices_iff _).mp (List.getElem_mem i.isLt)

/-- Canonical indexing of random vertices is injective. -/
theorem randomVertex_injective (G : SimpleStochasticGame) : Function.Injective G.randomVertex := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff G.randomVertices_nodup).mp hij)

/-- The number of random vertices `G.r` is at most the total vertex count `G.n`. -/
theorem r_le_n (G : SimpleStochasticGame) : G.r ≤ G.n := by
  calc G.r = G.randomVertices.length := rfl
    _ ≤ (List.finRange G.n).length := List.length_filter_le _ _
    _ = G.n := List.length_finRange

/-- Every `.avg` vertex appears in the canonical indexing `G.randomVertex`. -/
theorem exists_randomVertex_eq (G : SimpleStochasticGame) {u : Fin G.n} (hu : G.vtype u = .avg) :
    ∃ i : Fin G.r, G.randomVertex i = u := by
  have hmem : u ∈ G.randomVertices := (G.mem_randomVertices_iff u).mpr hu
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  exact ⟨⟨k, hk⟩, hget⟩

/-- Every vertex's outgoing adjacency finset is nonempty. -/
theorem adj_toFinset_nonempty (G : SimpleStochasticGame) (u : Fin G.n) :
    (G.adj u).toFinset.Nonempty :=
  ⟨(G.adj u).head (G.adj_ne_nil u), List.mem_toFinset.mpr (List.head_mem (G.adj_ne_nil u))⟩

/-- A positional MAX strategy chooses a valid successor at every `max` vertex. -/
@[expose] def IsMaxStrategy (G : SimpleStochasticGame) (σ : Fin G.n → Fin G.n) : Prop :=
  ∀ u, G.vtype u = .max → σ u ∈ G.adj u

/-- A positional MIN strategy chooses a valid successor at every `min` vertex. -/
@[expose] def IsMinStrategy (G : SimpleStochasticGame) (ρ : Fin G.n → Fin G.n) : Prop :=
  ∀ u, G.vtype u = .min → ρ u ∈ G.adj u

/-- A nonempty sink-free subset `S` closed under strategy pair `(σ, ρ)` (a non-absorbing trap). -/
structure IsTrap (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) : Prop where
  /-- The trap contains at least one vertex. -/
  nonempty : S.Nonempty
  /-- No vertex in the trap is `sink0` or `sink1`. -/
  sink_free : ∀ u ∈ S, G.vtype u ≠ .sink0 ∧ G.vtype u ≠ .sink1
  /-- Every vertex in `S` stays inside `S` under `(σ, ρ)`. -/
  closed : ∀ u ∈ S, match G.vtype u with
    | .sink0 | .sink1 => False
    | .max => σ u ∈ S
    | .min => ρ u ∈ S
    | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S

/-- An SSG is **stopping** if no positional strategy pair `(σ, ρ)` admits a sink-free trap
(equivalently, every vertex reaches `{sink0, sink1}` with probability `1` under every `(σ, ρ)`). -/
@[expose] def IsStopping (G : SimpleStochasticGame) : Prop :=
  ∀ σ ρ, G.IsMaxStrategy σ → G.IsMinStrategy ρ → ∀ S : Finset (Fin G.n), ¬G.IsTrap σ ρ S

/-- The Bellman optimality operator on `Fin G.n → K` over any linearly ordered field `K`. -/
@[expose] def bellmanOp {K : Type*} [Field K] [LinearOrder K]
    (G : SimpleStochasticGame) (v : Fin G.n → K) (u : Fin G.n) : K :=
  match G.vtype u with
  | .sink0 => 0
  | .sink1 => 1
  | .max => (G.adj u).toFinset.sup' (G.adj_toFinset_nonempty u) v
  | .min => (G.adj u).toFinset.inf' (G.adj_toFinset_nonempty u) v
  | .avg => (v (G.avgLeft u) + v (G.avgRight u)) / 2

/-! ## Uniqueness of the Bellman fixed point on stopping SSGs -/

section StoppingUniqueness

variable {K : Type*} [LinearOrder K]

private theorem exists_mem_adj_eq_sup' (G : SimpleStochasticGame) (v : Fin G.n → K) (u : Fin G.n) :
    ∃ w ∈ G.adj u, v w = (G.adj u).toFinset.sup' (G.adj_toFinset_nonempty u) v := by
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_sup' (G.adj_toFinset_nonempty u) v
  exact ⟨w, List.mem_toFinset.mp hw, heq.symm⟩

private theorem exists_mem_adj_eq_inf' (G : SimpleStochasticGame) (v : Fin G.n → K) (u : Fin G.n) :
    ∃ w ∈ G.adj u, v w = (G.adj u).toFinset.inf' (G.adj_toFinset_nonempty u) v := by
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' (G.adj_toFinset_nonempty u) v
  exact ⟨w, List.mem_toFinset.mp hw, heq.symm⟩

variable [Field K] [IsStrictOrderedRing K]

private theorem bellmanOp_le_of_stopping
    {G : SimpleStochasticGame} (hstop : G.IsStopping)
    {v w : Fin G.n → K} (hv : G.bellmanOp v = v) (hw : G.bellmanOp w = w) :
    ∀ u, v u ≤ w u := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  -- Phase 1: isolate the nonempty maximizer set `S = argmax (v - w)` with positive gap `M > 0`.
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  let M : K := Finset.univ.sup' hne fun u => v u - w u
  have hleM : ∀ u, v u - w u ≤ M := fun u =>
    Finset.le_sup' (fun x => v x - w x) (Finset.mem_univ u)
  have hMpos : 0 < M := by
    have hle := hleM u₀
    linarith
  let S : Finset (Fin G.n) := Finset.univ.filter fun u => v u - w u = M
  have hSne : S.Nonempty := by
    obtain ⟨u₁, _, hu₁⟩ := Finset.exists_mem_eq_sup' hne fun u => v u - w u
    exact ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁.symm⟩⟩
  -- Phase 2: build MAX-optimal `σ` for `v` and MIN-optimal `ρ` for `w`, which trap `S`.
  let σ : Fin G.n → Fin G.n := fun u =>
    Classical.choose (exists_mem_adj_eq_sup' G v u)
  let ρ : Fin G.n → Fin G.n := fun u =>
    Classical.choose (exists_mem_adj_eq_inf' G w u)
  have hσ : G.IsMaxStrategy σ := fun u _ =>
    (Classical.choose_spec (exists_mem_adj_eq_sup' G v u)).1
  have hρ : G.IsMinStrategy ρ := fun u _ =>
    (Classical.choose_spec (exists_mem_adj_eq_inf' G w u)).1
  refine hstop σ ρ hσ hρ S { nonempty := hSne, sink_free := ?_, closed := ?_ }
  · intro u hu
    have hdiff : v u - w u = M := (Finset.mem_filter.mp hu).2
    have hvu := congrFun hv u
    have hwu := congrFun hw u
    constructor
    · intro ht
      simp only [bellmanOp, ht] at hvu hwu
      linarith
    · intro ht
      simp only [bellmanOp, ht] at hvu hwu
      linarith
  · intro u hu
    have hdiff : v u - w u = M := (Finset.mem_filter.mp hu).2
    have hvu := congrFun hv u
    have hwu := congrFun hw u
    cases ht : G.vtype u with
    | sink0 =>
      simp only [bellmanOp, ht] at hvu hwu
      linarith
    | sink1 =>
      simp only [bellmanOp, ht] at hvu hwu
      linarith
    | max =>
      have hσ_mem : σ u ∈ G.adj u :=
        (Classical.choose_spec (exists_mem_adj_eq_sup' G v u)).1
      have hσ_val : v (σ u) = v u := by
        have hspec := (Classical.choose_spec (exists_mem_adj_eq_sup' G v u)).2
        have hvu' : (G.adj u).toFinset.sup' (G.adj_toFinset_nonempty u) v = v u := by
          simpa [bellmanOp, ht] using hvu
        exact hspec.trans hvu'
      have hw_ge : w (σ u) ≤ w u := by
        rw [← hwu]
        simp only [bellmanOp, ht]
        exact Finset.le_sup' w (List.mem_toFinset.mpr hσ_mem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hleM (σ u)) (by linarith)⟩
    | min =>
      have hρ_mem : ρ u ∈ G.adj u :=
        (Classical.choose_spec (exists_mem_adj_eq_inf' G w u)).1
      have hρ_val : w (ρ u) = w u := by
        have hspec := (Classical.choose_spec (exists_mem_adj_eq_inf' G w u)).2
        have hwu' : (G.adj u).toFinset.inf' (G.adj_toFinset_nonempty u) w = w u := by
          simpa [bellmanOp, ht] using hwu
        exact hspec.trans hwu'
      have hv_le : v u ≤ v (ρ u) := by
        rw [← hvu]
        simp only [bellmanOp, ht]
        exact Finset.inf'_le v (List.mem_toFinset.mpr hρ_mem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hleM (ρ u)) (by linarith)⟩
    | avg =>
      simp only [bellmanOp, ht] at hvu hwu
      have hl : v (G.avgLeft u) - w (G.avgLeft u) ≤ M := hleM (G.avgLeft u)
      have hr : v (G.avgRight u) - w (G.avgRight u) ≤ M := hleM (G.avgRight u)
      have hsum : (v (G.avgLeft u) - w (G.avgLeft u)) + (v (G.avgRight u) - w (G.avgRight u)) =
          2 * M := by linarith
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩

/-- **Uniqueness of the Bellman fixed point on stopping SSGs**: over any linearly ordered field
(including `ℚ` and `ℝ`), a stopping SSG has at most one Bellman fixed point. -/
theorem stopping_unique_value
    {G : SimpleStochasticGame} (hstop : G.IsStopping)
    {v w : Fin G.n → K} (hv : G.bellmanOp v = v) (hw : G.bellmanOp w = w) :
    v = w :=
  funext fun u =>
    le_antisymm (bellmanOp_le_of_stopping hstop hv hw u) (bellmanOp_le_of_stopping hstop hw hv u)

end StoppingUniqueness

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
