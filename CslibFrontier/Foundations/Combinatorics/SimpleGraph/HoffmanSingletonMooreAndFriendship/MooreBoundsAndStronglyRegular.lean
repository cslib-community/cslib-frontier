/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Moore Bounds, Strongly Regular Graphs, and Bose–Mesner Algebra

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) foundations for diameter-`d` Moore
bounds and strongly regular graphs `SRG(v, k, λ, μ)`.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.mooreBound`: vertex upper bound
  `1 + k * ∑ i ∈ Finset.range d, (k - 1) ^ i` for maximum degree `k` and radius `d`.
* `Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard`: cardinality of common neighbors of
  two vertices.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular`: strongly regular graph predicate
  `SRG(v, k, lam, mu)`.
* `Cslib.Combinatorics.MooreAndFriendship.srgDiscriminant`,
  `Cslib.Combinatorics.MooreAndFriendship.srgTraceOrth`: discriminant and `1^⊥`-restricted trace of
  the shifted adjacency operator `2 A + (μ - λ) I`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.mooreBound_two`,
  `Cslib.Combinatorics.MooreAndFriendship.card_le_mooreBound_of_forall_edist_le`,
  `Cslib.Combinatorics.MooreAndFriendship.card_le_sq_add_one_of_forall_edist_le_two`,
  `Cslib.Combinatorics.MooreAndFriendship.card_cycleGraph_odd_eq_mooreBound`: general and
  diameter-`2` Moore bounds together with sharpness on odd cycles `C_{2d + 1}`.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.degree_mul_eq_and_compl`: rectangular
  double-counting identity, inclusion–exclusion inequalities, and complement `SRG` parameters.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.adjMatrix_sq_eq`: all-`CommRing`
  Bose–Mesner quadratic identity `A² = (k - μ) I + (λ - μ) A + μ J`.

## Implementation notes

* The general Moore bound counts vertices reachable from a root `r` by shortest walks, indexing
  each non-root vertex by the terminal directed dart `(u, v)` of a shortest walk; non-backtracking
  darts at depth `i` have size at most `k * (k - 1) ^ i`.
* Shared `protected` helpers (`commonNeighborCard_eq_card_inter`,
  `IsStronglyRegular.exists_adj_and_nonadj`, `one_le_degree_of_adj`,
  `degree_add_one_lt_card_of_nonadj`, and the rational Bose–Mesner all-ones matrix identities
  `adjMatrix_row_sum`, `adjMatrix_mul_ones`, `ones_mul_adjMatrix`, `ones_mul_ones`) keep downstream
  spectral, Krein, conference, Hoffman–Singleton, and friendship proofs concise and free of
  repeated matrix-entry boilerplate.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3* (1960).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

/-! ### 1. General diameter-`d` and diameter-`2` Moore bounds -/

/-- The Moore vertex-count upper bound `1 + k * ∑_{i < d} (k - 1) ^ i` for graphs of maximum
degree at most `k` and radius at most `d`. -/
@[expose] def mooreBound (k d : ℕ) : ℕ :=
  1 + k * ∑ i ∈ Finset.range d, (k - 1) ^ i

/-- At diameter `d = 2`, the Moore bound equals `k ^ 2 + 1`. -/
@[simp] theorem mooreBound_two (k : ℕ) : mooreBound k 2 = k ^ 2 + 1 := by
  unfold mooreBound
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  cases k with
  | zero => decide
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

private def nonBacktrackDarts {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : ℕ → Finset (V × V)
  | 0 => (G.neighborFinset r).image fun v => (r, v)
  | i + 1 => (nonBacktrackDarts G r i).biUnion fun e =>
      ((G.neighborFinset e.snd).erase e.fst).image fun w => (e.snd, w)

private theorem card_nonBacktrackDarts_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) {k : ℕ} (hdeg : ∀ v : V, G.degree v ≤ k) :
    ∀ i : ℕ, (nonBacktrackDarts G r i).card ≤ k * (k - 1) ^ i
  | 0 => by
    simp only [nonBacktrackDarts, pow_zero, mul_one]
    exact Finset.card_image_le.trans ((G.card_neighborFinset_eq_degree r).trans_le (hdeg r))
  | i + 1 => by
    simp only [nonBacktrackDarts]
    have hstep : ∀ e ∈ nonBacktrackDarts G r i,
        (((G.neighborFinset e.snd).erase e.fst).image fun w => (e.snd, w)).card ≤ k - 1 := by
      intro e he
      have hadj : G.Adj e.fst e.snd := by
        cases i with
        | zero =>
          simp only [nonBacktrackDarts, Finset.mem_image, SimpleGraph.mem_neighborFinset] at he
          obtain ⟨v, hv, rfl⟩ := he
          exact hv
        | succ j =>
          simp only [nonBacktrackDarts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
            SimpleGraph.mem_neighborFinset] at he
          obtain ⟨e', _, w, ⟨_, hw⟩, rfl⟩ := he
          exact hw
      have hmem : e.fst ∈ G.neighborFinset e.snd :=
        (G.mem_neighborFinset e.snd e.fst).mpr hadj.symm
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hdeg e.snd) 1
    calc
      ((nonBacktrackDarts G r i).biUnion _).card
        ≤ ∑ e ∈ nonBacktrackDarts G r i, (k - 1) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum hstep)
      _ = (nonBacktrackDarts G r i).card * (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k * (k - 1) ^ i) * (k - 1) :=
          Nat.mul_le_mul_right (k - 1) (card_nonBacktrackDarts_le G r hdeg i)
      _ = k * (k - 1) ^ (i + 1) := by rw [mul_assoc, ← pow_succ]

private theorem mem_nonBacktrackDarts_of_shortest {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ∀ {m : ℕ} {v u : V} (hadj : G.Adj v u) (q : G.Walk u r),
      q.length = m → ((SimpleGraph.Walk.cons hadj q).length : ℕ∞) = G.edist v r →
      (u, v) ∈ nonBacktrackDarts G r m
  | 0, v, u, hadj, .nil, _, _ => by
    simp only [nonBacktrackDarts, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    exact ⟨v, hadj.symm, rfl⟩
  | m + 1, v, u, hadj, @SimpleGraph.Walk.cons _ _ _ w _ hadj' q', hlen, hshort => by
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hlen
    -- Any suffix of a shortest walk is itself a shortest walk.
    have hshort_u : ((SimpleGraph.Walk.cons hadj' q').length : ℕ∞) = G.edist u r := by
      refine le_antisymm ?_ (SimpleGraph.edist_le _)
      have htri : G.edist v r ≤ G.edist v u + G.edist u r := G.edist_triangle
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj, ← hshort] at htri
      simp only [SimpleGraph.Walk.length_cons, hlen, Nat.cast_add, Nat.cast_one] at htri ⊢
      have htri' : (1 : ℕ∞) + ((m : ℕ∞) + 1) ≤ (1 : ℕ∞) + G.edist u r := by
        rwa [add_comm ((m : ℕ∞) + 1) 1] at htri
      exact WithTop.le_of_add_le_add_left ENat.one_ne_top htri'
    have hwu : (w, u) ∈ nonBacktrackDarts G r m :=
      mem_nonBacktrackDarts_of_shortest G r hadj' q' hlen hshort_u
    -- A shortest walk cannot immediately backtrack from `u` to `w = v`.
    have hvne : v ≠ w := by
      intro hvw
      subst hvw
      have hle : G.edist v r ≤ (q'.length : ℕ∞) := SimpleGraph.edist_le q'
      rw [← hshort] at hle
      simp only [SimpleGraph.Walk.length_cons, hlen] at hle
      exact absurd (Nat.cast_le.mp hle) (by omega)
    simp only [nonBacktrackDarts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    exact ⟨(w, u), hwu, v, ⟨hvne, hadj.symm⟩, rfl⟩

/-- **General diameter-`d` Moore bound:** if every vertex has degree at most `k` and lies within
extended distance `d` of some root `r`, then `Fintype.card V ≤ mooreBound k d`. -/
theorem card_le_mooreBound_of_forall_edist_le {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k d : ℕ} (r : V)
    (hdeg : ∀ v : V, G.degree v ≤ k) (hdist : ∀ v : V, G.edist r v ≤ d) :
    Fintype.card V ≤ mooreBound k d := by
  classical
  -- Cover `Finset.univ` by `{r}` and endpoints of non-backtracking darts of length `< d`.
  have hcov : (Finset.univ : Finset V) ⊆
      insert r ((Finset.range d).biUnion fun i => (nonBacktrackDarts G r i).image Prod.snd) := by
    intro v _
    have hvr : G.edist v r ≤ d := by
      rw [SimpleGraph.edist_comm]
      exact hdist v
    have hne : G.edist v r ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hvr
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ d := Nat.cast_le.mp (hp.trans_le hvr)
    cases p with
    | nil => exact Finset.mem_insert_self r _
    | @cons _ u _ hadj q =>
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q.length, ?_, ?_⟩)
      · simp only [Finset.mem_range]
        simp only [SimpleGraph.Walk.length_cons] at hplen
        omega
      · exact Finset.mem_image.mpr
          ⟨(u, v), mem_nonBacktrackDarts_of_shortest G r hadj q rfl hp, rfl⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (insert r
          ((Finset.range d).biUnion fun i => (nonBacktrackDarts G r i).image Prod.snd)).card :=
        Finset.card_le_card hcov
    _ ≤ 1 + ∑ i ∈ Finset.range d, ((nonBacktrackDarts G r i).image Prod.snd).card := by
        have h1 := Finset.card_insert_le r
          ((Finset.range d).biUnion fun i => (nonBacktrackDarts G r i).image Prod.snd)
        have h2 := Finset.card_biUnion_le (s := Finset.range d)
          (t := fun i => (nonBacktrackDarts G r i).image Prod.snd)
        omega
    _ ≤ 1 + ∑ i ∈ Finset.range d, k * (k - 1) ^ i := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) 1
        exact Finset.card_image_le.trans (card_nonBacktrackDarts_le G r hdeg i)
    _ = mooreBound k d := by rw [mooreBound, Finset.mul_sum]

/-- **Diameter-`2` Moore bound:** if every vertex has degree at most `k`, and every vertex
lies within distance `2` of `r`, then `Fintype.card V ≤ k ^ 2 + 1`. -/
theorem card_le_sq_add_one_of_forall_edist_le_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (r : V)
    (hdeg : ∀ v : V, G.degree v ≤ k) (hdist : ∀ v : V, G.edist r v ≤ 2) :
    Fintype.card V ≤ k ^ 2 + 1 :=
  (card_le_mooreBound_of_forall_edist_le G r hdeg hdist).trans_eq (mooreBound_two k)

section OddCycle

private def ofNatOdd (d m : ℕ) : Fin (2 * d + 1) :=
  ⟨m % (2 * d + 1), Nat.mod_lt m (by omega)⟩

private theorem cycleGraph_edist_ofNatOdd_le {d : ℕ} (hd : 1 ≤ d) (u : Fin (2 * d + 1)) :
    ∀ m : ℕ, (SimpleGraph.cycleGraph (2 * d + 1)).edist u (u + ofNatOdd d m) ≤ m
  | 0 => by
    have h0 : ofNatOdd d 0 = 0 := Fin.ext (Nat.zero_mod _)
    rw [h0, add_zero, SimpleGraph.edist_self, Nat.cast_zero]
  | m + 1 => by
    have hadj : (SimpleGraph.cycleGraph (2 * d + 1)).Adj
        (u + ofNatOdd d m) (u + ofNatOdd d (m + 1)) := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      have hstep : ofNatOdd d (m + 1) = ofNatOdd d m + ⟨1, by omega⟩ := by
        apply Fin.ext
        simp only [ofNatOdd, Fin.val_add]
        rw [Nat.mod_add_mod]
      have hdiff : (u + (ofNatOdd d m + ⟨1, by omega⟩)) - (u + ofNatOdd d m) = ⟨1, by omega⟩ := by
        abel
      rw [hstep, hdiff]
    calc
      (SimpleGraph.cycleGraph (2 * d + 1)).edist u (u + ofNatOdd d (m + 1))
        ≤ (SimpleGraph.cycleGraph (2 * d + 1)).edist u (u + ofNatOdd d m) +
            (SimpleGraph.cycleGraph (2 * d + 1)).edist (u + ofNatOdd d m)
              (u + ofNatOdd d (m + 1)) := SimpleGraph.edist_triangle
      _ ≤ (m : ℕ∞) + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          exact add_le_add_left (cycleGraph_edist_ofNatOdd_le hd u m) 1
      _ = ((m + 1 : ℕ) : ℕ∞) := by
          push_cast
          rfl

/-- Every odd cycle `C_{2d + 1}` (`1 ≤ d`) has diameter at most `d` and attains `mooreBound 2 d`
with equality. -/
theorem card_cycleGraph_odd_eq_mooreBound {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Fin (2 * d + 1)) = mooreBound 2 d ∧
      ∀ u v : Fin (2 * d + 1), (SimpleGraph.cycleGraph (2 * d + 1)).edist u v ≤ d := by
  refine ⟨?_, ?_⟩
  · simp only [Fintype.card_fin, mooreBound, Nat.reduceSub, one_pow, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    omega
  · intro u v
    let δ : Fin (2 * d + 1) := v - u
    by_cases hle : δ.val ≤ d
    · have hv : v = u + ofNatOdd d δ.val := by
        have hδ : ofNatOdd d δ.val = δ := Fin.ext (Nat.mod_eq_of_lt δ.isLt)
        rw [hδ]
        exact (add_sub_cancel u v).symm
      rw [hv]
      exact (cycleGraph_edist_ofNatOdd_le hd u δ.val).trans (Nat.cast_le.mpr hle)
    · let m : ℕ := (2 * d + 1) - δ.val
      have hm_le : m ≤ d := by omega
      have hu : u = v + ofNatOdd d m := by
        have hm0 : δ + ofNatOdd d m = 0 := by
          apply Fin.ext
          simp only [ofNatOdd, Fin.val_add, Fin.val_zero]
          rw [Nat.mod_eq_of_lt (by omega : m < 2 * d + 1)]
          have hsum : δ.val + m = 2 * d + 1 := by omega
          rw [hsum, Nat.mod_self]
        calc
          u = u + (δ + ofNatOdd d m) := by rw [hm0, add_zero]
          _ = (u + δ) + ofNatOdd d m := (add_assoc _ _ _).symm
          _ = v + ofNatOdd d m := by
              dsimp only [δ]
              rw [add_sub_cancel]
      rw [SimpleGraph.edist_comm, hu]
      exact (cycleGraph_edist_ofNatOdd_le hd v m).trans (Nat.cast_le.mpr hm_le)

end OddCycle

/-! ### 2. Strongly regular graphs and Bose–Mesner quadratic equation -/

section StronglyRegular

variable {V : Type u} [Fintype V]

/-- Number of common neighbors `#{w : V | G.Adj u w ∧ G.Adj v w}` of `u` and `v` in `G`. -/
@[expose] def commonNeighborCard (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card

/-- Rewrites `commonNeighborCard G u v` as the cardinality of the intersection of neighbor sets. -/
protected theorem commonNeighborCard_eq_card_inter [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborCard G u v = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  unfold commonNeighborCard
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- `G` is a strongly regular graph `SRG(v, k, lam, mu)`: `#V = v`, `G` is `k`-regular, every two
adjacent vertices have `lam` common neighbors, and every two distinct non-adjacent vertices have
`mu` common neighbors. -/
structure IsStronglyRegular (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ) : Prop where
  /-- Vertex count `#V = v`. -/
  card_eq : Fintype.card V = v
  /-- Regularity of degree `k`. -/
  regular : G.IsRegularOfDegree k
  /-- Adjacent vertices have `lam` common neighbors. -/
  adj_common : ∀ u w : V, G.Adj u w → commonNeighborCard G u w = lam
  /-- Distinct non-adjacent vertices have `mu` common neighbors. -/
  nonadj_common : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = mu

/-- A nontrivial strongly regular graph (`1 ≤ k`, `k + 1 < v`) has both an adjacent pair and a
distinct non-adjacent pair, and satisfies `mu ≤ k`. -/
protected theorem IsStronglyRegular.exists_adj_and_nonadj
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) :
    (∃ u w : V, G.Adj u w) ∧ (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w) ∧ mu ≤ k := by
  classical
  have hcard := hG.card_eq
  have hvpos : 0 < Fintype.card V := by omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hvpos
  have hnu_pos : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree, hG.regular u]
    exact hk
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hnu_pos
  have hiu_card : (insert u (G.neighborFinset u)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      G.card_neighborFinset_eq_degree, hG.regular u]
  have hcompl_pos : 0 < ((insert u (G.neighborFinset u))ᶜ).card := by
    rw [Finset.card_compl, hG.card_eq, hiu_card]
    omega
  obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp hcompl_pos
  rw [Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hw₂
  have hmu_le : mu ≤ k := by
    rw [← hG.nonadj_common u w₂ (Ne.symm hw₂.left) hw₂.right,
      MooreAndFriendship.commonNeighborCard_eq_card_inter]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
      ((G.card_neighborFinset_eq_degree u).trans (hG.regular u))
  exact ⟨⟨u, w₁, (G.mem_neighborFinset u w₁).mp hw₁⟩, ⟨u, w₂, Ne.symm hw₂.left, hw₂.right⟩, hmu_le⟩

private theorem commonNeighborCard_compl_and_bound [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hcard : Fintype.card V = v) (hreg : G.IsRegularOfDegree k)
    {u w : V} (hne : u ≠ w) :
    (G.Adj u w → 1 ≤ k →
      2 * k ≤ v + commonNeighborCard G u w ∧
        commonNeighborCard Gᶜ u w = v + commonNeighborCard G u w - 2 * k) ∧
    (¬ G.Adj u w →
      2 * k + 2 ≤ v + commonNeighborCard G u w ∧
        commonNeighborCard Gᶜ u w = v + commonNeighborCard G u w - 2 * k - 2) := by
  let S : Finset V := ({u, w} : Finset V)ᶜ
  let A : Finset V := G.neighborFinset u \ {w}
  let B : Finset V := G.neighborFinset w \ {u}
  have hS : S.card = v - 2 := by
    rw [Finset.card_compl, hcard, Finset.card_pair hne]
  have hv2 : 2 ≤ v := by
    rw [← hcard, ← Finset.card_univ]
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card (Finset.subset_univ {u, w})
  -- Both `A` and `B` avoid `{u, w}`, so their union lies inside `S`.
  have hAS : A ⊆ S := by
    intro z hz
    simp only [A, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hz
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hz.left.ne', hz.right⟩
  have hBS : B ⊆ S := by
    intro z hz
    simp only [B, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hz
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hz.right, hz.left.ne'⟩
  have hAB_inter : (A ∩ B).card = commonNeighborCard G u w := by
    rw [MooreAndFriendship.commonNeighborCard_eq_card_inter]
    congr 1
    ext z
    simp only [A, B, Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      Finset.mem_singleton]
    exact ⟨fun h => ⟨h.left.left, h.right.left⟩,
      fun h => ⟨⟨h.left, h.right.ne'⟩, ⟨h.right, h.left.ne'⟩⟩⟩
  have hcompl_eq : commonNeighborCard Gᶜ u w = (S \ (A ∪ B)).card := by
    unfold commonNeighborCard
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj]
    simp only [S, A, B, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
    tauto
  have hcard_sdiff : (S \ (A ∪ B)).card + (A ∪ B).card = v - 2 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.union_subset hAS hBS), hS]
  have hcard_ie : (A ∪ B).card + commonNeighborCard G u w = A.card + B.card := by
    rw [← hAB_inter, Finset.card_union_add_card_inter]
  refine ⟨fun hadj hk => ?_, fun hnadj => ?_⟩
  · have hA : A.card = k - 1 := by
      simp only [A, Finset.sdiff_singleton_eq_erase]
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr hadj),
        G.card_neighborFinset_eq_degree, hreg u]
    have hB : B.card = k - 1 := by
      simp only [B, Finset.sdiff_singleton_eq_erase]
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr hadj.symm),
        G.card_neighborFinset_eq_degree, hreg w]
    rw [hcompl_eq]
    omega
  · have hA : A.card = k := by
      simp only [A, Finset.sdiff_singleton_eq_erase]
      rw [Finset.erase_eq_of_notMem (by rwa [SimpleGraph.mem_neighborFinset]),
        G.card_neighborFinset_eq_degree, hreg u]
    have hB : B.card = k := by
      have hw_not : u ∉ G.neighborFinset w := by
        rw [SimpleGraph.mem_neighborFinset]
        exact fun h => hnadj h.symm
      simp only [B, Finset.sdiff_singleton_eq_erase]
      rw [Finset.erase_eq_of_notMem hw_not, G.card_neighborFinset_eq_degree, hreg w]
    rw [hcompl_eq]
    omega

/-- Rectangular double-counting between `N(u₁)` and the non-neighbors `M = ({u₁} ∪ N(u₁))ᶜ` in a
strongly regular graph. -/
private theorem IsStronglyRegular.rect_count_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u₁ : V) :
    k * (k - lam - 1) = (v - k - 1) * mu := by
  classical
  let N : Finset V := G.neighborFinset u₁
  let M : Finset V := (insert u₁ N)ᶜ
  have hN : N.card = k := (G.card_neighborFinset_eq_degree u₁).trans (hG.regular u₁)
  have hM : M.card = v - k - 1 := by
    have hself : u₁ ∉ N := G.notMem_neighborFinset_self u₁
    have hcard := hG.card_eq
    dsimp only [M]
    finset_card
  -- Count edges leaving each `x ∈ N` into `M`: `k - lam - 1` per vertex.
  have hsumL : ∑ x ∈ N, (G.neighborFinset x ∩ M).card = k * (k - lam - 1) := by
    have hterm : ∀ x ∈ N, (G.neighborFinset x ∩ M).card = k - lam - 1 := by
      intro x hx
      have hux : G.Adj u₁ x := (G.mem_neighborFinset u₁ x).mp hx
      have hpart : (G.neighborFinset x ∩ M) ∪ insert u₁ (G.neighborFinset u₁ ∩ G.neighborFinset x)
          = G.neighborFinset x := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset]
        simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        refine ⟨fun h => ?_, fun hzx => ?_⟩
        · rcases h with ⟨hzx, _⟩ | rfl | ⟨_, hzx⟩
          · exact hzx
          · exact hux.symm
          · exact hzx
        · by_cases hzu : z = u₁
          · exact Or.inr (Or.inl hzu)
          · by_cases hzn : G.Adj u₁ z
            · exact Or.inr (Or.inr ⟨hzn, hzx⟩)
            · exact Or.inl ⟨hzx, fun hc => hc.elim hzu hzn⟩
      have hdisj : Disjoint (G.neighborFinset x ∩ M)
          (insert u₁ (G.neighborFinset u₁ ∩ G.neighborFinset x)) := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [M, N, Finset.mem_inter, Finset.mem_compl, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset] at hz₁ hz₂
        rcases hz₂ with rfl | ⟨huz, _⟩
        · exact hz₁.right (Or.inl rfl)
        · exact hz₁.right (Or.inr huz)
      have hc_ins : (insert u₁ (G.neighborFinset u₁ ∩ G.neighborFinset x)).card = lam + 1 := by
        rw [Finset.card_insert_of_notMem, ← MooreAndFriendship.commonNeighborCard_eq_card_inter,
          hG.adj_common u₁ x hux]
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact fun h => G.loopless.irrefl u₁ h.left
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hpart, G.card_neighborFinset_eq_degree, hG.regular x, hc_ins] at htot
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hN, smul_eq_mul]
  -- Count edges entering each `w ∈ M` from `N`: `mu` per vertex.
  have hsumR : ∑ w ∈ M, (N ∩ G.neighborFinset w).card = (v - k - 1) * mu := by
    have hterm : ∀ w ∈ M, (N ∩ G.neighborFinset w).card = mu := by
      intro w hw
      simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
        not_or] at hw
      rw [← MooreAndFriendship.commonNeighborCard_eq_card_inter,
        hG.nonadj_common u₁ w (Ne.symm hw.left) hw.right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM, smul_eq_mul]
  -- Equate both sides by swapping the double sum over edges between `N` and `M`.
  have hswap : ∑ x ∈ N, (G.neighborFinset x ∩ M).card =
      ∑ w ∈ M, (N ∩ G.neighborFinset w).card := by
    simp only [Finset.card_eq_sum_ones]
    calc
      ∑ x ∈ N, ∑ w ∈ G.neighborFinset x ∩ M, 1
        = ∑ x ∈ N, ∑ w ∈ M, if G.Adj x w then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by
            rw [← Finset.sum_filter]
            congr 1
            ext w
            simp [SimpleGraph.mem_neighborFinset, and_comm]
      _ = ∑ w ∈ M, ∑ x ∈ N, if G.Adj x w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ M, ∑ x ∈ N ∩ G.neighborFinset w, 1 :=
          Finset.sum_congr rfl fun w _ => by
            rw [← Finset.sum_filter]
            congr 1
            ext x
            simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  exact hsumL.symm.trans (hswap.trans hsumR)

/-- Rectangular double-counting identity, inclusion–exclusion inequalities, and complement strongly
regular graph parameters for nontrivial `SRG(v, k, lam, mu)` (`1 ≤ k`, `k + 1 < v`). -/
theorem IsStronglyRegular.degree_mul_eq_and_compl [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) :
    lam + 1 ≤ k ∧
      k * (k - lam - 1) = (v - k - 1) * mu ∧
      2 * k + 2 ≤ v + mu ∧
      2 * k ≤ v + lam ∧
      IsStronglyRegular Gᶜ v (v - k - 1) (v + mu - 2 * k - 2) (v + lam - 2 * k) := by
  obtain ⟨⟨u₁, w₁, hadj₁⟩, ⟨u₂, w₂, hne₂, hnadj₂⟩, _⟩ := hG.exists_adj_and_nonadj hk hkv
  have hlam_lt : lam + 1 ≤ k := by
    have hsub : G.neighborFinset u₁ ∩ G.neighborFinset w₁ ⊆ (G.neighborFinset u₁).erase w₁ := by
      intro z hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr ⟨hz.right.ne', (G.mem_neighborFinset u₁ z).mpr hz.left⟩
    have hlam : (G.neighborFinset u₁ ∩ G.neighborFinset w₁).card = lam :=
      (MooreAndFriendship.commonNeighborCard_eq_card_inter G u₁ w₁).symm.trans
        (hG.adj_common u₁ w₁ hadj₁)
    have hw₁_mem : w₁ ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ w₁).mpr hadj₁
    have hdeg : (G.neighborFinset u₁).card = k :=
      (G.card_neighborFinset_eq_degree u₁).trans (hG.regular u₁)
    finset_card
  have hrect : k * (k - lam - 1) = (v - k - 1) * mu := hG.rect_count_eq u₁
  have hb₁ := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hadj₁.ne).left hadj₁ hk
  rw [hG.adj_common u₁ w₁ hadj₁] at hb₁
  have hb₂ := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hne₂).right hnadj₂
  rw [hG.nonadj_common u₂ w₂ hne₂ hnadj₂] at hb₂
  refine ⟨hlam_lt, hrect, hb₂.left, hb₁.left, ⟨hG.card_eq, ?_, ?_, ?_⟩⟩
  · intro u
    have hcompl_nb : Gᶜ.neighborFinset u = (insert u (G.neighborFinset u))ᶜ := by
      ext z
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, eq_comm]
    rw [← Gᶜ.card_neighborFinset_eq_degree, hcompl_nb, Finset.card_compl, hG.card_eq,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      G.card_neighborFinset_eq_degree, hG.regular u]
    omega
  · intro u w hc
    rw [SimpleGraph.compl_adj] at hc
    have hb := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hc.left).right hc.right
    rw [hG.nonadj_common u w hc.left hc.right] at hb
    exact hb.right
  · intro u w hne hnc
    rw [SimpleGraph.compl_adj] at hnc
    have hadj : G.Adj u w := by
      by_contra hnadj
      exact hnc ⟨hne, hnadj⟩
    have hb := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hne).left hadj hk
    rw [hG.adj_common u w hadj] at hb
    exact hb.right

end StronglyRegular

/-- All-`[CommRing R]` Bose–Mesner quadratic equation `A² = (k - μ) I + (λ - μ) A + μ J`. -/
theorem IsStronglyRegular.adjMatrix_sq_eq (R : Type*) [CommRing R]
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) :
    G.adjMatrix R * G.adjMatrix R =
      ((k : R) - (mu : R)) • (1 : Matrix V V R) +
        ((lam : R) - (mu : R)) • G.adjMatrix R +
        (mu : R) • Matrix.of fun _ _ : V => (1 : R) := by
  ext u w
  have hentry : (G.adjMatrix R * G.adjMatrix R) u w = (commonNeighborCard G u w : R) := by
    rw [Matrix.mul_apply]
    simp only [SimpleGraph.adjMatrix_apply, commonNeighborCard, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h1 : G.Adj u z <;> by_cases h2 : G.Adj w z
    · have h2' : G.Adj z w := h2.symm
      simp [h1, h2, h2']
    · have h2' : ¬ G.Adj z w := fun hc => h2 hc.symm
      simp [h1, h2, h2']
    · simp [h1]
    · simp [h1]
  rw [hentry]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases huw : u = w
  · subst huw
    have hdiag : commonNeighborCard G u u = k := by
      rw [MooreAndFriendship.commonNeighborCard_eq_card_inter, Finset.inter_self,
        G.card_neighborFinset_eq_degree, hG.regular u]
    simp only [hdiag, ↓reduceIte, G.loopless.irrefl u]
    ring
  · by_cases hadj : G.Adj u w
    · simp only [huw, ↓reduceIte, hadj, hG.adj_common u w hadj]
      ring
    · simp only [huw, ↓reduceIte, hadj, hG.nonadj_common u w huw hadj]
      ring

section BoseMesnerHelpers

variable {V : Type u} [Fintype V]

/-- Row sum of the rational adjacency matrix of a `k`-regular graph equals `k`. -/
protected theorem adjMatrix_row_sum {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (u : V) :
    ∑ w : V, G.adjMatrix ℚ u w = (k : ℚ) := by
  simpa [Matrix.mulVec, dotProduct] using
    (G.adjMatrix_mulVec_const_apply_of_regular (α := ℚ) (a := 1) hreg (v := u))

/-- Left multiplication of the all-ones matrix `J` by a `k`-regular adjacency matrix gives
`k • J`. -/
protected theorem adjMatrix_mul_ones {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℚ * (Matrix.of fun _ _ : V => (1 : ℚ)) =
      (k : ℚ) • Matrix.of fun _ _ : V => (1 : ℚ) := by
  ext u w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  simpa only [Matrix.of_apply, mul_one] using MooreAndFriendship.adjMatrix_row_sum hreg u

/-- Right multiplication of the all-ones matrix `J` by a `k`-regular adjacency matrix gives
`k • J`. -/
protected theorem ones_mul_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (Matrix.of fun _ _ : V => (1 : ℚ)) * G.adjMatrix ℚ =
      (k : ℚ) • Matrix.of fun _ _ : V => (1 : ℚ) := by
  have hJT : (Matrix.of fun _ _ : V => (1 : ℚ))ᵀ = Matrix.of fun _ _ : V => (1 : ℚ) := rfl
  have ht := congrArg Matrix.transpose (MooreAndFriendship.adjMatrix_mul_ones hreg)
  simpa only [Matrix.transpose_mul, SimpleGraph.transpose_adjMatrix, hJT,
    Matrix.transpose_smul] using ht

/-- The square of the all-ones matrix `J` on a `v`-vertex type equals `v • J`. -/
protected theorem ones_mul_ones {v : ℕ} (hcard : Fintype.card V = v) :
    (Matrix.of fun _ _ : V => (1 : ℚ)) * (Matrix.of fun _ _ : V => (1 : ℚ)) =
      (v : ℚ) • Matrix.of fun _ _ : V => (1 : ℚ) := by
  ext u w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  simp [hcard]

/-- Any vertex incident to an edge has degree at least `1`. -/
protected theorem one_le_degree_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w : V} (hadj : G.Adj u w) : 1 ≤ G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩

/-- If `w ≠ u` is not adjacent to `u`, then `G.degree u + 1 < Fintype.card V`. -/
protected theorem degree_add_one_lt_card_of_nonadj {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w : V} (hne : w ≠ u) (hnadj : ¬ G.Adj u w) : G.degree u + 1 < Fintype.card V := by
  classical
  have hu_not : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
  have hw_not : w ∉ G.neighborFinset u := (G.mem_neighborFinset u w).not.mpr hnadj
  rw [← G.card_neighborFinset_eq_degree]
  finset_card

end BoseMesnerHelpers

/-- Discriminant `Δ = (λ - μ)² + 4(k - μ)` of the restricted operator `2 A + (μ - λ) I` on `1^⊥`. -/
@[expose] def srgDiscriminant (k lam mu : ℕ) : ℤ :=
  ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ))

/-- Trace `(v - 1)(μ - λ) - 2k` of `2 A + (μ - λ) I` restricted to the hyperplane `1^⊥`. -/
@[expose] def srgTraceOrth (v k lam mu : ℕ) : ℤ :=
  ((v : ℤ) - 1) * ((mu : ℤ) - (lam : ℤ)) - 2 * (k : ℤ)

end Cslib.Combinatorics.MooreAndFriendship
