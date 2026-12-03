/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Metric.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Spheres and balls in graphs of bounded degree

The extended distance `SimpleGraph.edist` changes by at most one along an edge
(`SimpleGraph.Adj.edist_le_edist_add_one`), and a vertex at distance `k + 1` from `u` has a
neighbour at distance `k`, the penultimate vertex of a shortest walk
(`SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`).

In a finite graph of maximum degree `D`, a vertex at positive distance `d + 1` from `u` therefore
has at most `D - 1` neighbours at distance `d + 2`, so the sphere of radius `d + 1` around `u` has
at most `D (D - 1) ^ d` vertices (`SimpleGraph.card_edist_eq_add_one_le`), and the closed ball of
radius `r` at most `(D + 1) ^ r` (`SimpleGraph.card_edist_le_le`). The closed ball
`{v | G.edist u v ≤ r}` is the open ball `G.ball u (r + 1)` of Mathlib.

## Main results

* `SimpleGraph.IsUniversal.dist_le_two`: any two vertices are at distance at most two if the
  graph has a universal vertex.
* `SimpleGraph.Adj.edist_le_edist_add_one`: distances change by at most one along an edge.
* `SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`: a vertex at distance `k + 1` has a
  neighbour at distance `k`.
* `SimpleGraph.exists_edist_le_of_edist_le_add`: a shortest walk of length at most `a + b` passes
  through a vertex at distance at most `a` from its start and `b` from its end.
* `SimpleGraph.card_edist_eq_add_one_le`: the sphere bound `D (D - 1) ^ d`.
* `SimpleGraph.card_edist_le_le`: the ball bound `(D + 1) ^ r`.
* `SimpleGraph.card_not_disjoint_closedBall_le_of_fiber`: intersecting balls with a bounded number
  of indices per center.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-- The closed ball of radius `r` around `v` in a simple graph, for the extended distance. -/
@[expose] def closedBall {V : Type*} (H : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {z | H.edist v z ≤ r}

/-- Enlarging the radius preserves every vertex of the closed ball. -/
theorem closedBall_mono {V : Type*} {H : SimpleGraph V} {v : V} {r s : ℕ} (h : r ≤ s) :
    closedBall H v r ⊆ closedBall H v s :=
  fun _ (hz : H.edist v _ ≤ r) => hz.trans (show (r : ℕ∞) ≤ s by exact_mod_cast h)

/-- Adjacent vertices have extended distances to any vertex differing by at most one. -/
theorem Adj.edist_le_edist_add_one (h : G.Adj u v) (w : V) : G.edist u w ≤ G.edist v w + 1 :=
  calc G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
    _ = G.edist v w + 1 := by rw [edist_eq_one_iff_adj.2 h, add_comm]

/-- A vertex at extended distance `k + 1` from `u` has a neighbour at distance `k` from `u`: the
penultimate vertex of a shortest walk. -/
theorem exists_adj_edist_eq_of_edist_eq_add_one {k : ℕ} (h : G.edist u w = k + 1) :
    ∃ v, G.Adj v w ∧ G.edist u v = k := by
  have h' : G.edist w u = ((k + 1 : ℕ) : ℕ∞) := by
    rw [edist_comm, h, Nat.cast_add, Nat.cast_one]
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h'
  cases p with
  | nil => simp at hp
  | @cons _ v _ hadj p =>
    simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hp
    have hle : G.edist u v ≤ k := edist_comm.trans_le (hp ▸ edist_le p)
    refine ⟨v, hadj.symm, le_antisymm hle ?_⟩
    obtain ⟨n, hn, -⟩ := ENat.le_natCast_iff.mp hle
    have htri : G.edist u w ≤ G.edist u v + 1 := by
      simpa only [edist_comm (u := u)] using hadj.edist_le_edist_add_one u
    rw [h, hn] at htri
    rw [hn]
    exact_mod_cast Nat.succ_le_succ_iff.mp (by exact_mod_cast htri)

/-- If `u` and `v` are at extended distance at most `a + b`, some vertex is at distance at most `a`
from `u` and at most `b` from `v`: the vertex at position `a` of a shortest walk. -/
theorem exists_edist_le_of_edist_le_add {a b : ℕ} (h : G.edist u v ≤ (a + b : ℕ)) :
    ∃ w, G.edist u w ≤ a ∧ G.edist w v ≤ b := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
  rw [← hp, Nat.cast_le] at h
  refine ⟨p.getVert a, (edist_le (p.take a)).trans ?_, (edist_le (p.drop a)).trans ?_⟩
  · rw [Walk.take_length]
    exact_mod_cast min_le_left _ _
  · rw [Walk.drop_length]
    exact_mod_cast (by omega : p.length - a ≤ b)

/-- In a graph with a universal vertex, any two vertices are at distance at most two. -/
theorem IsUniversal.dist_le_two {r : V} (hr : G.IsUniversal r) (u v : V) : G.dist u v ≤ 2 := by
  have h (w : V) : G.edist r w ≤ 1 :=
    edist_le_one_iff_adj_or_eq.mpr ((eq_or_ne r w).elim Or.inr (fun hn => Or.inl (hr hn)))
  have htri : G.edist u v ≤ G.edist u r + G.edist r v := G.edist_triangle
  rw [edist_comm (u := u) (v := r)] at htri
  exact_mod_cast (natCast_dist_le_edist.trans (htri.trans (add_le_add (h u) (h v))))

variable [Fintype V] [DecidableRel G.Adj] {D : ℕ}

/-- A vertex at positive distance `d + 1` from `u` has a neighbour at distance `d`, which leaves at
most `D - 1` neighbours at distance `d + 2`. -/
private theorem card_filter_neighborFinset_le (hD : ∀ v, G.degree v ≤ D) {d : ℕ}
    (hw : G.edist u w = d + 1) :
    #{v ∈ G.neighborFinset w | G.edist u v = d + 1 + 1} ≤ D - 1 := by
  classical
  obtain ⟨p, hpw, hp⟩ := exists_adj_edist_eq_of_edist_eq_add_one hw
  have hsub : {v ∈ G.neighborFinset w | G.edist u v = d + 1 + 1} ⊆
      (G.neighborFinset w).erase p := by
    intro v hv
    rw [mem_filter] at hv
    refine mem_erase.mpr ⟨?_, hv.1⟩
    rintro rfl
    have : ((d + 1 + 1 : ℕ) : ℕ∞) = d := by
      rw [← hp, hv.2]
      push_cast
      rfl
    exact absurd (Nat.cast_injective this) (by omega)
  calc _ ≤ #((G.neighborFinset w).erase p) := card_le_card hsub
    _ = G.degree w - 1 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset w p).mpr hpw.symm),
        G.card_neighborFinset_eq_degree]
    _ ≤ D - 1 := Nat.sub_le_sub_right (hD w) 1

/-- Every vertex at distance `d + 1` from `u` is a neighbour of a vertex at distance `d`. -/
private theorem card_edist_eq_add_one_le_sum (u : V) (d : ℕ) :
    #{v | G.edist u v = d + 1} ≤
      ∑ w with G.edist u w = d, #{v ∈ G.neighborFinset w | G.edist u v = d + 1} := by
  classical
  refine (card_le_card fun v hv => ?_).trans card_biUnion_le
  obtain ⟨w, hwv, hw⟩ := exists_adj_edist_eq_of_edist_eq_add_one (mem_filter.mp hv).2
  exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩,
    mem_filter.mpr ⟨(G.mem_neighborFinset w v).mpr hwv, (mem_filter.mp hv).2⟩⟩

/-- In a graph of maximum degree `D`, the sphere of radius `d + 1` around a vertex has at most
`D (D - 1) ^ d` vertices. -/
theorem card_edist_eq_add_one_le (hD : ∀ v, G.degree v ≤ D) (u : V) (d : ℕ) :
    #{v | G.edist u v = d + 1} ≤ D * (D - 1) ^ d := by
  induction d with
  | zero =>
    refine (card_edist_eq_add_one_le_sum u 0).trans ?_
    have h0 : ({w | G.edist u w = ((0 : ℕ) : ℕ∞)} : Finset V) = {u} := by
      ext w
      simpa [edist_eq_zero_iff] using eq_comm
    rw [h0, sum_singleton, pow_zero, mul_one]
    exact (card_filter_le _ _).trans ((G.card_neighborFinset_eq_degree u).trans_le (hD u))
  | succ d ih =>
    refine (card_edist_eq_add_one_le_sum u (d + 1)).trans ?_
    calc _ ≤ ∑ w with G.edist u w = ((d + 1 : ℕ) : ℕ∞), (D - 1) :=
          sum_le_sum fun w hw => by
            simpa only [Nat.cast_add, Nat.cast_one] using card_filter_neighborFinset_le hD
              (by simpa only [Nat.cast_add, Nat.cast_one] using (mem_filter.mp hw).2)
      _ = (D - 1) * #{w | G.edist u w = d + 1} := by
          rw [sum_const, smul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]
      _ ≤ (D - 1) * (D * (D - 1) ^ d) := Nat.mul_le_mul_left _ ih
      _ = D * (D - 1) ^ (d + 1) := by ring

/-- In a graph of maximum degree `D`, the closed ball of radius `r` around a vertex has at most
`(D + 1) ^ r` vertices. -/
theorem card_edist_le_le (hD : ∀ v, G.degree v ≤ D) (u : V) (r : ℕ) :
    #{v | G.edist u v ≤ r} ≤ (D + 1) ^ r := by
  induction r with
  | zero =>
    have h0 : ({v | G.edist u v ≤ ((0 : ℕ) : ℕ∞)} : Finset V) = {u} := by
      ext v
      simpa [edist_eq_zero_iff] using eq_comm
    rw [h0, card_singleton, pow_zero]
  | succ r ih =>
    classical
    have hsub : ({v | G.edist u v ≤ ((r + 1 : ℕ) : ℕ∞)} : Finset V) ⊆
        ({v | G.edist u v ≤ r} : Finset V) ∪ ({v | G.edist u v = r + 1} : Finset V) := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_union, mem_filter, mem_filter]
      obtain ⟨n, hn, hle⟩ := ENat.le_natCast_iff.mp hv.2
      rw [hn]
      rcases Nat.lt_or_ge n (r + 1) with h | h
      · exact Or.inl ⟨mem_univ v, by exact_mod_cast (by omega : n ≤ r)⟩
      · exact Or.inr ⟨mem_univ v, by rw [show n = r + 1 by omega]; push_cast; rfl⟩
    have hs := card_edist_eq_add_one_le hD u r
    have hp : D * (D - 1) ^ r ≤ D * (D + 1) ^ r := by gcongr <;> omega
    calc _ ≤ #(({v | G.edist u v ≤ r} : Finset V) ∪ ({v | G.edist u v = r + 1} : Finset V)) :=
          card_le_card hsub
      _ ≤ #({v | G.edist u v ≤ r} : Finset V) + #({v | G.edist u v = r + 1} : Finset V) :=
          card_union_le _ _
      _ ≤ (D + 1) ^ r + D * (D + 1) ^ r := by omega
      _ = (D + 1) ^ (r + 1) := by ring

open Classical in
/-- In a graph of maximum degree `D`, suppose each vertex is the center of at most `k` indexed
balls. At most `k * (D + 1) ^ (2 * r)` balls of radius `r` meet the ball around `v`. -/
theorem card_not_disjoint_closedBall_le_of_fiber {ι : Type*} [Fintype ι] {k : ℕ}
    (hD : ∀ w, G.degree w ≤ D) (center : ι → V) (hmult : ∀ w, (center ⁻¹' {w}).ncard ≤ k)
    (r : ℕ) (v : V) :
    #{i | ¬Disjoint (G.closedBall v r) (G.closedBall (center i) r)} ≤ k * (D + 1) ^ (2 * r) := by
  refine (card_le_mul_card_image_of_maps_to (f := center)
    (t := {w | G.edist v w ≤ ((2 * r : ℕ) : ℕ∞)}) (fun i hi => ?_) k fun w _ => ?_).trans
    (Nat.mul_le_mul_left k (card_edist_le_le hD v (2 * r)))
  · obtain ⟨z, hvz, hwz⟩ := Set.not_disjoint_iff.mp (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    calc G.edist v (center i) ≤ G.edist v z + G.edist z (center i) := G.edist_triangle
      _ ≤ r + r := add_le_add hvz ((G.edist_comm (u := z) (v := center i)).trans_le hwz)
      _ = ((2 * r : ℕ) : ℕ∞) := by push_cast; ring
  · rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (t := center ⁻¹' {w}) ?_).trans (hmult w)
    exact fun i hi => (mem_filter.mp hi).2

end SimpleGraph
