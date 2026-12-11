/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Metric.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Closed graph balls around vertex sets and set extended distances

This module defines the closed radius-`ℓ` ball `SimpleGraph.graphBall G S ℓ` around a finite
vertex set `S : Finset V` in a finite simple graph `G : SimpleGraph V`, together with the extended
graph distance `SimpleGraph.setEdist G X Y : ℕ∞` between two finite vertex sets `X, Y : Finset V`.

## Main definitions

* `SimpleGraph.graphBall`: the closed `ℓ`-ball `{v | ∃ u ∈ S, G.edist u v ≤ ℓ}` around a vertex
  set `S` in a finite simple graph.
* `SimpleGraph.setEdist`: the infimum of `G.edist u v` over `u ∈ X` and `v ∈ Y`.

## Main results

* `SimpleGraph.mem_graphBall_iff`, `SimpleGraph.subset_graphBall`, `SimpleGraph.graphBall_zero`,
  `SimpleGraph.graphBall_mono`, `SimpleGraph.graphBall_graphBall_subset`: basic membership,
  monotonicity, and radius-addition properties of `graphBall`.
* `SimpleGraph.le_setEdist_iff`, `SimpleGraph.lt_setEdist_iff`, `SimpleGraph.setEdist_comm`,
  `SimpleGraph.setEdist_le_of_mem`: characterizations and symmetry of `setEdist`.
* `SimpleGraph.le_setEdist_of_not_subset_graphBall`: sets of diameter at most `r` escaping
  `G.graphBall X ℓ` lie at distance at least `ℓ + 1 - r` from `X`.
* `SimpleGraph.disjoint_graphBall_of_lt_setEdist`: balls of radii `a` and `b` around sets at
  distance strictly exceeding `a + b` are disjoint.
* `SimpleGraph.card_graphBall_le`: in a graph of maximum degree at most `Δ`,
  `(G.graphBall S ℓ).card ≤ S.card * (Δ + 1) ^ ℓ`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- The closed graph ball of radius `ℓ` around a vertex set `S` in `G`: all vertices at extended
graph distance at most `ℓ` from some vertex in `S`. -/
@[expose] noncomputable def graphBall [Fintype V] (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) :
    Finset V :=
  open Classical in Finset.univ.filter fun v => ∃ u ∈ S, G.edist u v ≤ ℓ

/-- The extended graph distance between two vertex sets `X, Y : Finset V`, defined as the infimum
of `G.edist u v` over `u ∈ X` and `v ∈ Y` (equal to `⊤` if either set is empty or no pair is
connected). -/
@[expose] noncomputable def setEdist (G : SimpleGraph V) (X Y : Finset V) : ℕ∞ :=
  (X ×ˢ Y).inf fun p => G.edist p.fst p.snd

theorem mem_graphBall_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) (v : V) :
    v ∈ G.graphBall S ℓ ↔ ∃ u ∈ S, G.edist u v ≤ ℓ := by
  classical
  simp only [graphBall, Finset.mem_filter, Finset.mem_univ, true_and]

theorem subset_graphBall [Fintype V] (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) :
    S ⊆ G.graphBall S ℓ := by
  intro v hv
  rw [mem_graphBall_iff]
  exact ⟨v, hv, by rw [G.edist_self]; exact bot_le⟩

theorem graphBall_zero [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.graphBall S 0 = S := by
  ext v
  rw [mem_graphBall_iff]
  constructor
  · rintro ⟨u, hu, hle⟩
    have h0 : G.edist u v = 0 := le_antisymm (by simpa only [Nat.cast_zero] using hle) bot_le
    rw [G.edist_eq_zero_iff.mp h0] at hu
    exact hu
  · intro hv
    exact ⟨v, hv, by rw [G.edist_self]; exact bot_le⟩

theorem graphBall_mono [Fintype V] (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T)
    {a b : ℕ} (hab : a ≤ b) :
    G.graphBall S a ⊆ G.graphBall T b := by
  intro v hv
  rw [mem_graphBall_iff] at hv ⊢
  obtain ⟨u, hu, hle⟩ := hv
  exact ⟨u, hST hu, hle.trans (Nat.cast_le.mpr hab)⟩

theorem graphBall_graphBall_subset [Fintype V] (G : SimpleGraph V) (S : Finset V) (a b : ℕ) :
    G.graphBall (G.graphBall S a) b ⊆ G.graphBall S (a + b) := by
  intro v hv
  rw [mem_graphBall_iff] at hv ⊢
  obtain ⟨w, hw, hwv⟩ := hv
  rw [mem_graphBall_iff] at hw
  obtain ⟨u, hu, huw⟩ := hw
  refine ⟨u, hu, ?_⟩
  calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
    _ ≤ (a : ℕ∞) + (b : ℕ∞) := add_le_add huw hwv
    _ = ((a + b : ℕ) : ℕ∞) := by rw [Nat.cast_add]

theorem le_setEdist_iff (G : SimpleGraph V) (X Y : Finset V) (d : ℕ∞) :
    d ≤ G.setEdist X Y ↔ ∀ u ∈ X, ∀ v ∈ Y, d ≤ G.edist u v := by
  simp only [setEdist, Finset.le_inf_iff, Finset.mem_product, Prod.forall]
  exact ⟨fun h u hu v hv => h u v ⟨hu, hv⟩, fun h u v ⟨hu, hv⟩ => h u hu v hv⟩

theorem lt_setEdist_iff (G : SimpleGraph V) (X Y : Finset V) (d : ℕ) :
    (d : ℕ∞) < G.setEdist X Y ↔ ∀ u ∈ X, ∀ v ∈ Y, (d : ℕ∞) < G.edist u v := by
  rw [setEdist, Finset.lt_inf_iff (ENat.natCast_lt_top d)]
  simp only [Finset.mem_product, Prod.forall]
  exact ⟨fun h u hu v hv => h u v ⟨hu, hv⟩, fun h u v ⟨hu, hv⟩ => h u hu v hv⟩

theorem setEdist_comm (G : SimpleGraph V) (X Y : Finset V) :
    G.setEdist X Y = G.setEdist Y X := by
  refine le_antisymm ?_ ?_
  · rw [le_setEdist_iff]
    intro v hv u hu
    rw [G.edist_comm]
    exact (le_setEdist_iff G X Y (G.setEdist X Y)).mp le_rfl u hu v hv
  · rw [le_setEdist_iff]
    intro u hu v hv
    rw [G.edist_comm]
    exact (le_setEdist_iff G Y X (G.setEdist Y X)).mp le_rfl v hv u hu

theorem setEdist_le_of_mem (G : SimpleGraph V) {X Y : Finset V} {u v : V}
    (hu : u ∈ X) (hv : v ∈ Y) :
    G.setEdist X Y ≤ G.edist u v :=
  (le_setEdist_iff G X Y (G.setEdist X Y)).mp le_rfl u hu v hv

/-- If a vertex set `Y` of diameter at most `r` is not contained in the closed `ℓ`-ball around `X`,
then every point of `Y` is at extended graph distance at least `ℓ + 1 - r` from `X`. -/
theorem le_setEdist_of_not_subset_graphBall [Fintype V] (G : SimpleGraph V) {X Y : Finset V}
    {ℓ r : ℕ} (hnot : ¬ Y ⊆ G.graphBall X ℓ) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, G.edist u v ≤ r) :
    ((ℓ + 1 - r : ℕ) : ℕ∞) ≤ G.setEdist X Y := by
  obtain ⟨v_out, hv_mem, hv_notB⟩ := Finset.not_subset.mp hnot
  refine (le_setEdist_iff G X Y _).mpr fun x hx w hw => ?_
  rcases le_or_gt (ℓ + 1) r with hrℓ | _
  · simp [Nat.sub_eq_zero_of_le hrℓ]
  · have hgt : (ℓ : ℕ∞) < G.edist x v_out := lt_of_not_ge fun hle =>
      hv_notB ((mem_graphBall_iff G X ℓ v_out).mpr ⟨x, hx, hle⟩)
    have hlt' := hgt.trans_le <|
      G.edist_triangle.trans (add_le_add le_rfl (hdiam w hw v_out hv_mem))
    cases hxw : G.edist x w with
    | top => exact le_top
    | coe m =>
      rw [hxw] at hlt'
      have hm : ℓ < m + r := by exact_mod_cast hlt'
      exact_mod_cast (by omega : ℓ + 1 - r ≤ m)

theorem setEdist_eq_zero_of_not_disjoint (G : SimpleGraph V) {X Y : Finset V}
    (h : ¬ Disjoint X Y) :
    G.setEdist X Y = 0 := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨u, huX, huY⟩ := h
  refine le_antisymm ?_ bot_le
  calc G.setEdist X Y ≤ G.edist u u := setEdist_le_of_mem G huX huY
    _ = 0 := G.edist_self

theorem disjoint_of_zero_lt_setEdist (G : SimpleGraph V) {X Y : Finset V}
    (h : 0 < G.setEdist X Y) :
    Disjoint X Y := by
  by_contra hnd
  rw [setEdist_eq_zero_of_not_disjoint G hnd] at h
  exact lt_irrefl _ h

/-- If the graph distance between `X` and `Y` strictly exceeds `a + b`, then the closed `a`-ball
around `X` and closed `b`-ball around `Y` are disjoint. -/
theorem disjoint_graphBall_of_lt_setEdist [Fintype V] (G : SimpleGraph V) {X Y : Finset V}
    {a b : ℕ} (h : ((a + b : ℕ) : ℕ∞) < G.setEdist X Y) :
    Disjoint (G.graphBall X a) (G.graphBall Y b) := by
  rw [Finset.disjoint_left]
  intro w hwX hwY
  rw [mem_graphBall_iff] at hwX hwY
  obtain ⟨u, hu, huw⟩ := hwX
  obtain ⟨v, hv, hvw⟩ := hwY
  have hlt : ((a + b : ℕ) : ℕ∞) < G.edist u v := (lt_setEdist_iff G X Y (a + b)).mp h u hu v hv
  have hle : G.edist u v ≤ ((a + b : ℕ) : ℕ∞) := by
    calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
      _ = G.edist u w + G.edist v w := by rw [G.edist_comm (u := w) (v := v)]
      _ ≤ (a : ℕ∞) + (b : ℕ∞) := add_le_add huw hvw
      _ = ((a + b : ℕ) : ℕ∞) := by rw [Nat.cast_add]
  exact not_lt_of_ge hle hlt

/-- In a graph of maximum degree at most `Δ`, the closed `ℓ`-ball around `S` has at most
`|S| * (Δ + 1) ^ ℓ` vertices. -/
theorem card_graphBall_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (S : Finset V) (ℓ : ℕ) :
    (G.graphBall S ℓ).card ≤ S.card * (Δ + 1) ^ ℓ := by
  classical
  have hsub : G.graphBall S ℓ ⊆
      S.biUnion (fun u => Finset.univ.filter (fun v => G.edist u v ≤ ℓ)) := by
    intro v hv
    rw [mem_graphBall_iff] at hv
    obtain ⟨u, hu, hle⟩ := hv
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩⟩
  calc (G.graphBall S ℓ).card
      ≤ (S.biUnion (fun u => Finset.univ.filter (fun v => G.edist u v ≤ ℓ))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, (Finset.univ.filter (fun v => G.edist u v ≤ ℓ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, (Δ + 1) ^ ℓ :=
        Finset.sum_le_sum fun u _ => G.card_edist_le_le hΔ u ℓ
    _ = S.card * (Δ + 1) ^ ℓ := by rw [Finset.sum_const, smul_eq_mul]

end SimpleGraph
