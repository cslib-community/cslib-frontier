/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moore Bounds, Strongly Regular Obstructions, Hoffman–Singleton, and Friendship

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) algebraic and extremal graph theory
on Moore graphs, strongly regular graphs, and friendship graphs.

1. **General diameter-`d` and diameter-`2` Moore bounds:** `mooreBound` sharpens the coarse
   `(D + 1) ^ r` ball bound of `CslibFrontier/Foundations/Combinatorics/SimpleGraph/Metric.lean` to
   `1 + k * ∑_{i < d} (k - 1) ^ i` (`k ^ 2 + 1` at `d = 2`), attained on odd cycles `C_{2d + 1}`.
2. **Three-tier pure-`ℚ`/`ℤ` strongly regular graph obstructions and Paley `SRG`s:**
   * **Tier 1** (after Bose, 1963): orthogonal-hyperplane operator dichotomy
     proving positive discriminant and either conference parameters `(4μ + 1, 2μ, μ - 1, μ)` or
     square discriminant `d ^ 2 = Δ` with positive integer multiplicities `m_+ + m_- = v - 1`
     (ruling out `(22, 7, 0, 3)` and `(9, 4, 0, 3)`).
   * **Tier 2** (after Scott, 1973): both Krein inequalities via a pure-`ℚ`
     Bose–Mesner idempotent cubic sum-of-squares identity (ruling out `(28, 9, 0, 4)` and
     `(28, 18, 12, 10)`, which pass Tier 1).
   * **Tier 3** (after Belevitch, 1950, and van Lint–Seidel, 1966):
     conference graph two-square condition `v = a ^ 2 + b ^ 2` via bordered Seidel orthogonality,
     `4`-sign Bruck–Ryser Lagrange elimination, and Aubry circle reflection (ruling out
     `(21, 10, 4, 5)` and `(33, 16, 7, 8)`), paired with finite-field Paley realizations
     `paleySRGGraph`.
3. **Hoffman–Singleton (1960) Moore graph classification and `C_5`, Petersen, and `HoSi`:**
   classifies girth-`5` Moore graphs to `k ∈ {2, 3, 7, 57}` (`#V ∈ {5, 10, 50, 3250}`) and
   constructs `C_5` (`k = 2`), Kneser `petersenMooreGraph` (`k = 3`), and Robertson's
   pentagon–pentagram `hoffmanSingletonGraph` (`k = 7, #V = 50, #E = 175`) by `ZMod 5` linear
   algebra.
   **Open problem:** whether a girth-`5` Moore graph of degree `k = 57` (`#V = 3250`) exists
   remains open in mathematics.
4. **Erdős–Rényi–Sós (1966) Friendship Theorem:** complete characterization of finite nonempty
   friendship graphs as odd-order windmill graphs, together with canonical `windmillGraph t`.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.mooreBound`: vertex upper bound for max degree `k`,
  radius `d`.
* `Cslib.Combinatorics.MooreAndFriendship.commonNeighborCard`: cardinality of common neighbors.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular`: strongly regular graph predicate
  `SRG(v, k, lam, mu)`.
* `Cslib.Combinatorics.MooreAndFriendship.srgDiscriminant`,
  `Cslib.Combinatorics.MooreAndFriendship.srgTraceOrth`: discriminant and `1^⊥`-restricted trace.
* `Cslib.Combinatorics.MooreAndFriendship.paleySRGGraph`: quadratic-residue Paley graph on `F`.
* `Cslib.Combinatorics.MooreAndFriendship.IsMooreGraphGirthFive`: girth-`5` Moore graph predicate.
* `Cslib.Combinatorics.MooreAndFriendship.PetersenMooreVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.petersenMooreGraph`: Kneser Petersen graph `KG(5, 2)`.
* `Cslib.Combinatorics.MooreAndFriendship.HoffmanSingletonVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonAdj`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonGraph`: `50`-vertex Hoffman–Singleton
  graph.
* `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.IsWindmillGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.windmillGraph`: friendship and windmill graphs.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.mooreBound_two`,
  `Cslib.Combinatorics.MooreAndFriendship.card_le_mooreBound_of_forall_edist_le`,
  `Cslib.Combinatorics.MooreAndFriendship.card_le_sq_add_one_of_forall_edist_le_two`,
  `Cslib.Combinatorics.MooreAndFriendship.card_cycleGraph_odd_eq_mooreBound`: diameter-`d` and
  diameter-`2` Moore bounds and odd-cycle sharpness.
* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.degree_mul_eq_and_compl`,
  `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.adjMatrix_sq_eq`: rectangular counting,
  complement `SRG`, and Bose–Mesner quadratic equation.
* `IsStronglyRegular.rationality_and_multiplicity_integrality`,
  `IsStronglyRegular.scott_krein_bounds`,
  `IsStronglyRegular.conference_exists_sq_add_sq`,
  `Cslib.Combinatorics.MooreAndFriendship.not_exists_isStronglyRegular_obstruction_witnesses`,
  `Cslib.Combinatorics.MooreAndFriendship.isStronglyRegular_paleySRGGraph`: three-tier `SRG`
  obstructions, concrete nonexistence witnesses, and Paley `SRG` realizations.
* `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_iff_isStronglyRegular`,
  `Cslib.Combinatorics.MooreAndFriendship.exists_isMooreGraphGirthFive_iff_local`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffman_singleton_classification`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_cycleGraph_five`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_petersenMooreGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_hoffmanSingletonGraph`:
  characterizations, `k ∈ {2, 3, 7, 57}` classification, and explicit `k = 2, 3, 7` realizations.
* `Cslib.Combinatorics.MooreAndFriendship.erdos_renyi_sos_friendship_iff`,
  `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph.odd_card`,
  `Cslib.Combinatorics.MooreAndFriendship.isFriendshipGraph_windmillGraph`: Friendship Theorem,
  odd-order corollary, and canonical windmill realizations.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3* (1960).
* R. C. Bose, *Strongly regular graphs, partial geometries and partially balanced designs* (1963).
* L. L. Scott Jr., *A condition on Higman's parameters* (1973).
* V. Belevitch, *Theorem of 2n-terminal networks with application to conference telephony* (1950).
* J. H. van Lint and J. J. Seidel, *Equilateral point sets in elliptic geometry* (1966).
* P. Erdős, A. Rényi, and V. T. Sós, *On a problem of graph theory* (1966).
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

/-- At diameter `d = 2` and `1 ≤ k`, the Moore bound equals `k ^ 2 + 1`. -/
@[simp] theorem mooreBound_two {k : ℕ} (hk : 1 ≤ k) : mooreBound k 2 = k ^ 2 + 1 := by
  unfold mooreBound
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  zify [hk]
  ring

private def nonBacktrackDarts {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : ℕ → Finset (V × V)
  | 0 => (G.neighborFinset r).image fun v => (r, v)
  | i + 1 => (nonBacktrackDarts G r i).biUnion fun e =>
      ((G.neighborFinset e.snd).erase e.fst).image fun w => (e.snd, w)

private theorem card_nonBacktrackDarts_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) {k : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ k) :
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
  have hcov : (Finset.univ : Finset V) ⊆
      insert r ((Finset.range d).biUnion fun i => (nonBacktrackDarts G r i).image Prod.snd) := by
    intro v _
    have hvr : G.edist v r ≤ d := by rw [SimpleGraph.edist_comm]; exact hdist v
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

/-- **Diameter-`2` Moore bound:** if `1 ≤ k`, every vertex has degree at most `k`, and every vertex
lies within distance `2` of `r`, then `Fintype.card V ≤ k ^ 2 + 1`. -/
theorem card_le_sq_add_one_of_forall_edist_le_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (r : V)
    (hdeg : ∀ v : V, G.degree v ≤ k) (hdist : ∀ v : V, G.edist r v ≤ 2) :
    Fintype.card V ≤ k ^ 2 + 1 :=
  (card_le_mooreBound_of_forall_edist_le G r hdeg hdist).trans_eq (mooreBound_two hk)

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
      _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl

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
        rw [hδ]; exact (add_sub_cancel u v).symm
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
          _ = v + ofNatOdd d m := by dsimp only [δ]; rw [add_sub_cancel]
      rw [SimpleGraph.edist_comm, hu]
      exact (cycleGraph_edist_ofNatOdd_le hd v m).trans (Nat.cast_le.mpr hm_le)

/-! ### 2. Strongly regular graphs, three-tier zero-`Real` obstructions, & Paley `SRG`s -/

/-- Number of common neighbors `#{w : V | G.Adj u w ∧ G.Adj v w}` of `u` and `v` in `G`. -/
@[expose] def commonNeighborCard {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card

private theorem commonNeighborCard_comm {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborCard G u v = commonNeighborCard G v u := by
  unfold commonNeighborCard
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

private theorem commonNeighborCard_eq_card_inter {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighborCard G u v = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  unfold commonNeighborCard
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset]

/-- `G` is a strongly regular graph `SRG(v, k, lam, mu)`: `#V = v`, `G` is `k`-regular, every two
adjacent vertices have `lam` common neighbors, and every two distinct non-adjacent vertices have
`mu` common neighbors. -/
structure IsStronglyRegular {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ) : Prop where
  /-- Vertex count `#V = v`. -/
  card_eq : Fintype.card V = v
  /-- Regularity of degree `k`. -/
  regular : G.IsRegularOfDegree k
  /-- Adjacent vertices have `lam` common neighbors. -/
  adj_common : ∀ u w : V, G.Adj u w → commonNeighborCard G u w = lam
  /-- Distinct non-adjacent vertices have `mu` common neighbors. -/
  nonadj_common : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = mu

private theorem IsStronglyRegular.exists_adj_and_nonadj {V : Type u} [Fintype V]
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
    rw [← hG.nonadj_common u w₂ (Ne.symm hw₂.left) hw₂.right, commonNeighborCard_eq_card_inter]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
      ((G.card_neighborFinset_eq_degree u).trans (hG.regular u))
  exact ⟨⟨u, w₁, (G.mem_neighborFinset u w₁).mp hw₁⟩, ⟨u, w₂, Ne.symm hw₂.left, hw₂.right⟩, hmu_le⟩

private theorem commonNeighborCard_compl_and_bound {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hcard : Fintype.card V = v) (hreg : G.IsRegularOfDegree k)
    {u w : V} (hne : u ≠ w) :
    let c := commonNeighborCard G u w
    (G.Adj u w → 1 ≤ k → 2 * k ≤ v + c ∧ commonNeighborCard Gᶜ u w = v + c - 2 * k) ∧
    (¬ G.Adj u w → 2 * k + 2 ≤ v + c ∧ commonNeighborCard Gᶜ u w = v + c - 2 * k - 2) := by
  intro c
  let S : Finset V := ({u, w} : Finset V)ᶜ
  have hS : S.card = v - 2 := by
    rw [Finset.card_compl, hcard, Finset.card_pair hne]
  have hv2 : 2 ≤ v := by
    rw [← hcard, ← Finset.card_univ]
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card (Finset.subset_univ {u, w})
  let A : Finset V := G.neighborFinset u \ {w}
  let B : Finset V := G.neighborFinset w \ {u}
  have hAS : A ⊆ S := by
    intro z hz
    simp only [A, S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
      Finset.mem_compl, Finset.mem_insert, not_or] at hz ⊢
    exact ⟨hz.left.ne', hz.right⟩
  have hBS : B ⊆ S := by
    intro z hz
    simp only [B, S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
      Finset.mem_compl, Finset.mem_insert, not_or] at hz ⊢
    exact ⟨hz.right, hz.left.ne'⟩
  have hAB_inter : (A ∩ B).card = c := by
    rw [show c = (G.neighborFinset u ∩ G.neighborFinset w).card from
      commonNeighborCard_eq_card_inter G u w]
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
    simp only [S, A, B, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj,
      Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, SimpleGraph.mem_neighborFinset]
    tauto
  have hAuB_sub : A ∪ B ⊆ S := Finset.union_subset hAS hBS
  have hcard_sdiff : (S \ (A ∪ B)).card + (A ∪ B).card = v - 2 := by
    rw [Finset.card_sdiff_add_card_eq_card hAuB_sub, hS]
  have hcard_ie : (A ∪ B).card + c = A.card + B.card := by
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
      simp only [B, Finset.sdiff_singleton_eq_erase]
      rw [Finset.erase_eq_of_notMem
          (by rw [SimpleGraph.mem_neighborFinset]; exact fun h => hnadj h.symm),
        G.card_neighborFinset_eq_degree, hreg w]
    rw [hcompl_eq]
    omega

/-- Rectangular double-counting identity, inclusion–exclusion inequalities, and complement strongly
regular graph parameters for nontrivial `SRG(v, k, lam, mu)` (`1 ≤ k`, `k + 1 < v`). -/
theorem IsStronglyRegular.degree_mul_eq_and_compl {V : Type u} [Fintype V] [DecidableEq V]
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
    have hle := Finset.card_le_card hsub
    rw [← commonNeighborCard_eq_card_inter, hG.adj_common u₁ w₁ hadj₁,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u₁ w₁).mpr hadj₁),
      G.card_neighborFinset_eq_degree, hG.regular u₁] at hle
    omega
  have hrect : k * (k - lam - 1) = (v - k - 1) * mu := by
    let N : Finset V := G.neighborFinset u₁
    let M : Finset V := (insert u₁ N)ᶜ
    have hN : N.card = k := (G.card_neighborFinset_eq_degree u₁).trans (hG.regular u₁)
    have hM : M.card = v - k - 1 := by
      rw [Finset.card_compl, hG.card_eq,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u₁), hN]
      omega
    have hsumL : ∑ x ∈ N, (G.neighborFinset x ∩ M).card = k * (k - lam - 1) := by
      have hterm : ∀ x ∈ N, (G.neighborFinset x ∩ M).card = k - lam - 1 := by
        intro x hx
        have hux : G.Adj u₁ x := (G.mem_neighborFinset u₁ x).mp hx
        have hpart : (G.neighborFinset x ∩ M) ∪ insert u₁ (G.neighborFinset u₁ ∩ G.neighborFinset x)
            = G.neighborFinset x := by
          ext z
          simp only [M, N, Finset.mem_union, Finset.mem_inter, Finset.mem_compl,
            Finset.mem_insert, SimpleGraph.mem_neighborFinset]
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
          rw [Finset.card_insert_of_notMem, ← commonNeighborCard_eq_card_inter,
            hG.adj_common u₁ x hux]
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          exact fun h => G.loopless.irrefl u₁ h.left
        have htot := Finset.card_union_of_disjoint hdisj
        rw [hpart, G.card_neighborFinset_eq_degree, hG.regular x, hc_ins] at htot
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hN, smul_eq_mul]
    have hsumR : ∑ w ∈ M, (N ∩ G.neighborFinset w).card = (v - k - 1) * mu := by
      have hterm : ∀ w ∈ M, (N ∩ G.neighborFinset w).card = mu := by
        intro w hw
        simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
          not_or] at hw
        rw [← commonNeighborCard_eq_card_inter, hG.nonadj_common u₁ w (Ne.symm hw.left) hw.right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM, smul_eq_mul]
    have hswap : ∑ x ∈ N, (G.neighborFinset x ∩ M).card =
        ∑ w ∈ M, (N ∩ G.neighborFinset w).card := by
      simp only [Finset.card_eq_sum_ones]
      calc
        ∑ x ∈ N, ∑ w ∈ G.neighborFinset x ∩ M, 1
          = ∑ x ∈ N, ∑ w ∈ M, if G.Adj x w then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => by
              rw [← Finset.sum_filter]
              congr 1; ext w
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
                and_comm]
        _ = ∑ w ∈ M, ∑ x ∈ N, if G.Adj x w then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ M, ∑ x ∈ N ∩ G.neighborFinset w, 1 :=
            Finset.sum_congr rfl fun w _ => by
              rw [← Finset.sum_filter]
              congr 1; ext x
              simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                G.adj_comm]
    exact hsumL.symm.trans (hswap.trans hsumR)
  have hb₁ := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hadj₁.ne).left hadj₁ hk
  rw [hG.adj_common u₁ w₁ hadj₁] at hb₁
  have hb₂ := (commonNeighborCard_compl_and_bound hG.card_eq hG.regular hne₂).right hnadj₂
  rw [hG.nonadj_common u₂ w₂ hne₂ hnadj₂] at hb₂
  refine ⟨hlam_lt, hrect, hb₂.left, hb₁.left, ⟨hG.card_eq, ?_, ?_, ?_⟩⟩
  · intro u
    have hcompl_nb : Gᶜ.neighborFinset u = (insert u (G.neighborFinset u))ᶜ := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, Finset.mem_compl,
        Finset.mem_insert, not_or, eq_comm]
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
      simp only [h1, h2, h2', and_self, ↓reduceIte, mul_one]
    · have h2' : ¬ G.Adj z w := fun hc => h2 hc.symm
      simp only [h1, h2, h2', and_false, ↓reduceIte, mul_zero]
    · simp only [h1, false_and, ↓reduceIte, zero_mul]
    · simp only [h1, false_and, ↓reduceIte, zero_mul]
  rw [hentry]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases huw : u = w
  · subst huw
    have hdiag : commonNeighborCard G u u = k := by
      rw [commonNeighborCard_eq_card_inter, Finset.inter_self,
        G.card_neighborFinset_eq_degree, hG.regular u]
    simp only [hdiag, ↓reduceIte, G.loopless.irrefl u]
    ring
  · by_cases hadj : G.Adj u w
    · simp only [huw, ↓reduceIte, hadj, hG.adj_common u w hadj]
      ring
    · simp only [huw, ↓reduceIte, hadj, hG.nonadj_common u w huw hadj]
      ring

/-- Discriminant `Δ = (λ - μ)² + 4(k - μ)` of the restricted operator `2 A + (μ - λ) I` on `1^⊥`. -/
@[expose] def srgDiscriminant (k lam mu : ℕ) : ℤ :=
  ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ))

/-- Trace `(v - 1)(μ - λ) - 2k` of `2 A + (μ - λ) I` restricted to the hyperplane `1^⊥`. -/
@[expose] def srgTraceOrth (v k lam mu : ℕ) : ℤ :=
  ((v : ℤ) - 1) * ((mu : ℤ) - (lam : ℤ)) - 2 * (k : ℤ)

private theorem not_isSquare_rat_of_not_isSquare_int {Δ : ℤ} (hΔ : ¬ IsSquare Δ) :
    ¬ IsSquare (Δ : ℚ) := by
  rintro ⟨q, hq⟩
  have hmul : q.num * q.num = Δ * ((q.den : ℤ) * (q.den : ℤ)) := by
    have hq' : (Δ : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
      simpa only [Rat.num_div_den] using hq
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hclear : (Δ : ℚ) * ((q.den : ℚ) * (q.den : ℚ)) = (q.num : ℚ) * (q.num : ℚ) := by
      field_simp [hden0] at hq' ⊢
      linarith
    exact_mod_cast hclear.symm
  have hd1 : q.den = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_int : (p : ℤ) ∣ q.num * q.num := by
      rw [hmul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpdvd) _) _
    have hp_abs : p ∣ q.num.natAbs * q.num.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hp_int
    have hp_num : p ∣ q.num.natAbs := or_self_iff.mp (hp.dvd_mul.mp hp_abs)
    have hcop : p ∣ 1 := q.reduced ▸ Nat.dvd_gcd hp_num hpdvd
    exact hp.not_dvd_one hcop
  rw [hd1, Nat.cast_one, mul_one, mul_one] at hmul
  exact hΔ ⟨q.num, hmul.symm⟩

private theorem trace_conj_linearEquiv {M N : Type*}
    [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    [AddCommGroup N] [Module ℚ N] [Module.Finite ℚ N]
    (e : M ≃ₗ[ℚ] N) (S : M →ₗ[ℚ] M) :
    LinearMap.trace ℚ M S =
      LinearMap.trace ℚ N (e.toLinearMap ∘ₗ S ∘ₗ e.symm.toLinearMap) := by
  have hc1 := LinearMap.ext_iff.mp (LinearMap.trace_comp_comm ℚ M N) e.symm.toLinearMap
  have hc2 := LinearMap.ext_iff.mp hc1 (e.toLinearMap ∘ₗ S)
  simp only [LinearMap.compr₂_apply, LinearMap.llcomp_apply', LinearMap.flip_apply] at hc2
  rw [← LinearMap.comp_assoc, e.symm_comp, LinearMap.id_comp] at hc2
  exact hc2

private theorem dotProduct_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℚ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i * x i :=
    fun i _ => mul_self_nonneg (x i)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum hnn (Finset.mem_univ i₀))

private theorem symm_involution_trace_zero_of_not_isSquare {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℚ} {Δ : ℚ}
    (hnotSq : ¬ IsSquare Δ)
    (U : Submodule ℚ (Fin n → ℚ))
    (hInv : ∀ u ∈ U, B.mulVec u ∈ U)
    (hSymm : ∀ u ∈ U, ∀ w ∈ U, dotProduct (B.mulVec u) w = dotProduct u (B.mulVec w))
    (hSq : ∀ u ∈ U, B.mulVec (B.mulVec u) = Δ • u) :
    LinearMap.trace ℚ U (LinearMap.restrict B.mulVecLin hInv) = 0 := by
  suffices ∀ m : ℕ, ∀ (U : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ U = m →
      ∀ (hInvU : ∀ u ∈ U, B.mulVec u ∈ U),
      (∀ u ∈ U, ∀ w ∈ U, dotProduct (B.mulVec u) w = dotProduct u (B.mulVec w)) →
      (∀ u ∈ U, B.mulVec (B.mulVec u) = Δ • u) →
      LinearMap.trace ℚ U (LinearMap.restrict B.mulVecLin hInvU) = 0 from
    this (Module.finrank ℚ U) U rfl hInv hSymm hSq
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hm hInvU hSymmU hSqU
    by_cases hU0 : ∀ u : U, u = 0
    · have : Subsingleton U := ⟨fun a b => (hU0 a).trans (hU0 b).symm⟩
      have h0 : LinearMap.restrict B.mulVecLin hInvU = 0 := Subsingleton.elim _ _
      rw [h0, map_zero]
    · push Not at hU0
      obtain ⟨⟨x, hxU⟩, hx_ne⟩ := hU0
      have hx0 : x ≠ 0 := fun h => hx_ne (Subtype.ext h)
      let α : ℚ := dotProduct x x
      have hα_pos : 0 < α := dotProduct_self_pos_of_ne_zero hx0
      have hα0 : α ≠ 0 := hα_pos.ne'
      let c : ℚ := dotProduct x (B.mulVec x) / α
      let y : Fin n → ℚ := B.mulVec x - c • x
      have hyU : y ∈ U := U.sub_mem (hInvU x hxU) (U.smul_mem c hxU)
      have hxy0 : dotProduct x y = 0 := by
        dsimp only [y, c]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        change dotProduct x (B.mulVec x) - (dotProduct x (B.mulVec x) / α) * α = 0
        field_simp [hα0]
        ring
      have hyx0 : dotProduct y x = 0 := by rwa [dotProduct_comm]
      have hBxBx : dotProduct (B.mulVec x) (B.mulVec x) = Δ * α := by
        rw [hSymmU x hxU (B.mulVec x) (hInvU x hxU), hSqU x hxU, dotProduct_smul,
          smul_eq_mul, mul_comm]
      let γ : ℚ := dotProduct y y
      have hγ_eq : γ = (Δ - c ^ 2) * α := by
        have h1 : γ = dotProduct (B.mulVec x - c • x) (B.mulVec x - c • x) := rfl
        rw [h1, dotProduct_sub, sub_dotProduct, sub_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_dotProduct,
          smul_dotProduct, dotProduct_comm (B.mulVec x) x, hBxBx]
        simp only [smul_eq_mul]
        change Δ * α - c * dotProduct x (B.mulVec x) -
          (c * dotProduct x (B.mulVec x) - c * (c * α)) = (Δ - c ^ 2) * α
        dsimp only [c]
        field_simp [hα0]
        ring
      have hΔc : Δ - c ^ 2 ≠ 0 := fun h => hnotSq ⟨c, by linear_combination h⟩
      have hγ0 : γ ≠ 0 := by rw [hγ_eq]; exact mul_ne_zero hΔc hα0
      have hBx : B.mulVec x = c • x + y := by dsimp only [y]; abel
      have hBy : B.mulVec y = (Δ - c ^ 2) • x - c • y := by
        have h1 : B.mulVec y = B.mulVec (B.mulVec x) - c • B.mulVec x := by
          dsimp only [y]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        rw [h1, hSqU x hxU, hBx]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      let U' : Submodule ℚ (Fin n → ℚ) :=
        { carrier := {z | z ∈ U ∧ dotProduct x z = 0 ∧ dotProduct y z = 0}
          add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.left hb.left,
            by rw [dotProduct_add, ha.right.left, hb.right.left, add_zero],
            by rw [dotProduct_add, ha.right.right, hb.right.right, add_zero]⟩
          zero_mem' := ⟨U.zero_mem, dotProduct_zero x, dotProduct_zero y⟩
          smul_mem' := fun r {a} ha => ⟨U.smul_mem r ha.left,
            by rw [dotProduct_smul, ha.right.left, smul_zero],
            by rw [dotProduct_smul, ha.right.right, smul_zero]⟩ }
      have hInvU' : ∀ z ∈ U', B.mulVec z ∈ U' := by
        intro z hz
        refine ⟨hInvU z hz.left, ?_, ?_⟩
        · rw [← hSymmU x hxU z hz.left, hBx, add_dotProduct, smul_dotProduct,
            hz.right.left, hz.right.right, smul_zero, add_zero]
        · rw [← hSymmU y hyU z hz.left, hBy, sub_dotProduct, smul_dotProduct,
            smul_dotProduct, hz.right.left, hz.right.right, smul_zero, smul_zero, sub_zero]
      let pair2 : ℚ → ℚ → (Fin 2 → ℚ) := fun a b i => if i = 0 then a else b
      let toSplit : U →ₗ[ℚ] ((Fin 2 → ℚ) × U') :=
        { toFun := fun u =>
            let a := dotProduct x u.val / α
            let b := dotProduct y u.val / γ
            (pair2 a b, ⟨u.val - a • x - b • y,
              U.sub_mem (U.sub_mem u.property (U.smul_mem a hxU)) (U.smul_mem b hyU),
              by
                dsimp only [a]
                rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hxy0,
                  smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
                change dotProduct x u.val - (dotProduct x u.val / α) * α = 0
                field_simp [hα0]; ring,
              by
                dsimp only [b]
                rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hyx0,
                  smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
                change dotProduct y u.val - (dotProduct y u.val / γ) * γ = 0
                field_simp [hγ0]; ring⟩)
          map_add' := fun u₁ u₂ => by
            refine Prod.ext ?_ ?_
            · ext i
              change pair2 _ _ i = pair2 _ _ i + pair2 _ _ i
              dsimp only [pair2]
              split_ifs <;> rw [Submodule.coe_add, dotProduct_add, add_div]
            · apply Subtype.ext
              change (u₁.val + u₂.val) - (dotProduct x (u₁ + u₂).val / α) • x -
                  (dotProduct y (u₁ + u₂).val / γ) • y =
                (u₁.val - (dotProduct x u₁.val / α) • x - (dotProduct y u₁.val / γ) • y) +
                  (u₂.val - (dotProduct x u₂.val / α) • x - (dotProduct y u₂.val / γ) • y)
              rw [Submodule.coe_add, dotProduct_add, dotProduct_add, add_div, add_div,
                add_smul, add_smul]
              abel
          map_smul' := fun r u => by
            refine Prod.ext ?_ ?_
            · ext i
              change pair2 _ _ i = r * pair2 _ _ i
              dsimp only [pair2]
              split_ifs <;>
                rw [SetLike.val_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc]
            · apply Subtype.ext
              change (r • u).val - (dotProduct x (r • u).val / α) • x -
                  (dotProduct y (r • u).val / γ) • y =
                r • (u.val - (dotProduct x u.val / α) • x - (dotProduct y u.val / γ) • y)
              rw [SetLike.val_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              ext j
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              ring }
      let fromSplit : ((Fin 2 → ℚ) × U') →ₗ[ℚ] U :=
        { toFun := fun p => ⟨p.fst 0 • x + p.fst 1 • y + p.snd.val,
            U.add_mem (U.add_mem (U.smul_mem (p.fst 0) hxU) (U.smul_mem (p.fst 1) hyU))
              p.snd.property.left⟩
          map_add' := fun p₁ p₂ => by
            apply Subtype.ext
            ext j; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]; ring
          map_smul' := fun r p => by
            apply Subtype.ext
            ext j; simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
              Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring }
      let eSplit : U ≃ₗ[ℚ] ((Fin 2 → ℚ) × U') :=
        LinearEquiv.ofLinearMap toSplit fromSplit
          (LinearMap.ext fun p => by
            have hxp : dotProduct x (p.fst 0 • x + p.fst 1 • y + p.snd.val) / α = p.fst 0 := by
              rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hxy0,
                p.snd.property.right.left, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, add_zero]
              change (p.fst 0 * α) / α = p.fst 0
              field_simp [hα0]
            have hyp : dotProduct y (p.fst 0 • x + p.fst 1 • y + p.snd.val) / γ = p.fst 1 := by
              rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hyx0,
                p.snd.property.right.right, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, add_zero]
              change (p.fst 1 * γ) / γ = p.fst 1
              field_simp [hγ0]
            refine Prod.ext ?_ ?_
            · ext i
              dsimp only [LinearMap.comp_apply, toSplit, fromSplit, LinearMap.coe_mk,
                AddHom.coe_mk, LinearMap.id_apply]
              rw [hxp, hyp]
              fin_cases i
              · change pair2 (p.fst 0) (p.fst 1) 0 = p.fst 0
                dsimp only [pair2]
                simp only [↓reduceIte]
              · change pair2 (p.fst 0) (p.fst 1) 1 = p.fst 1
                dsimp only [pair2]
                simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
            · apply Subtype.ext
              dsimp only [LinearMap.comp_apply, toSplit, fromSplit, LinearMap.coe_mk,
                AddHom.coe_mk, LinearMap.id_apply]
              rw [hxp, hyp]
              abel)
          (LinearMap.ext fun u => by
            apply Subtype.ext
            dsimp only [LinearMap.comp_apply, toSplit, fromSplit, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.id_apply, pair2, Fin.isValue]
            simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
            abel)
      have hfin : Module.finrank ℚ U' < m := by
        have hfr := LinearEquiv.finrank_eq eSplit
        rw [hm, Module.finrank_prod, Module.finrank_fin_fun] at hfr
        omega
      let M₂ : Matrix (Fin 2) (Fin 2) ℚ := fun i j =>
        if i = 0 then (if j = 0 then c else Δ - c ^ 2) else (if j = 0 then 1 else -c)
      let T : U →ₗ[ℚ] U := LinearMap.restrict B.mulVecLin hInvU
      let T' : U' →ₗ[ℚ] U' := LinearMap.restrict B.mulVecLin hInvU'
      have hconj : eSplit.toLinearMap ∘ₗ T ∘ₗ eSplit.symm.toLinearMap =
          LinearMap.prodMap M₂.mulVecLin T' := by
        apply LinearMap.ext
        intro p
        have hval : B.mulVec (fromSplit p).val =
            (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) • x +
              (p.fst 0 - c * p.fst 1) • y + B.mulVec p.snd.val := by
          change B.mulVec (p.fst 0 • x + p.fst 1 • y + p.snd.val) = _
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hBx, hBy]
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have heq : T (eSplit.symm p) =
            eSplit.symm (pair2 (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) (p.fst 0 - c * p.fst 1),
              T' p.snd) := by
          apply Subtype.ext
          change B.mulVec (fromSplit p).val = (fromSplit
            (pair2 (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) (p.fst 0 - c * p.fst 1), T' p.snd)).val
          rw [hval]
          dsimp only [fromSplit, LinearMap.coe_mk, AddHom.coe_mk, pair2, Fin.isValue]
          simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
          rfl
        change eSplit (T (eSplit.symm p)) = (M₂.mulVecLin p.fst, T' p.snd)
        rw [heq, eSplit.apply_symm_apply]
        refine Prod.ext ?_ rfl
        ext i
        change pair2 (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) (p.fst 0 - c * p.fst 1) i =
          (M₂.mulVecLin p.fst) i
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        fin_cases i
        · dsimp only [pair2, M₂]
          simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        · dsimp only [pair2, M₂]
          simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
          ring
      rw [trace_conj_linearEquiv eSplit T, hconj, LinearMap.trace_prodMap',
        Matrix.trace_mulVecLin_eq]
      have htrM₂ : M₂.trace = 0 := by
        rw [Matrix.trace, Fin.sum_univ_two]
        change M₂ 0 0 + M₂ 1 1 = 0
        dsimp only [M₂, Fin.isValue]
        simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        ring
      have htrU' : LinearMap.trace ℚ U' T' = 0 :=
        ih (Module.finrank ℚ U') hfin U' rfl hInvU'
          (fun u hu w hw => hSymmU u hu.left w hw.left) (fun u hu => hSqU u hu.left)
      rw [htrM₂, htrU', add_zero]

private theorem trace_and_mult_of_sq_eq_smul {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) {d : ℕ} (hd : 1 ≤ d)
    (hSq : B * B = ((d : ℚ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℚ)) :
    ∃ mp mm : ℕ, mp + mm = n ∧
      (d : ℚ) * ((mp : ℚ) - (mm : ℚ)) = B.trace := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2d0 : (2 * (d : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero hd0
  let P : Matrix (Fin n) (Fin n) ℚ := (2 * (d : ℚ))⁻¹ • ((d : ℚ) • 1 + B)
  let Q : Matrix (Fin n) (Fin n) ℚ := (2 * (d : ℚ))⁻¹ • ((d : ℚ) • 1 - B)
  have hPQ_add : P + Q = 1 := by
    ext i j
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [h2d0]; ring
  have h1B : ((d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) * B = (d : ℚ) • B := by
    rw [smul_mul_assoc, one_mul]
  have hB1 : B * ((d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) = (d : ℚ) • B := by
    rw [mul_smul_comm, mul_one]
  have h11 : ((d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) * ((d : ℚ) • 1) = ((d : ℚ) ^ 2) • 1 := by
    rw [smul_mul_smul_comm, one_mul, sq]
  have hPP : P * P = P := by
    have h1 : ((d : ℚ) • 1 + B) * ((d : ℚ) • 1 + B) = (2 * (d : ℚ)) • ((d : ℚ) • 1 + B) := by
      rw [add_mul, mul_add, mul_add, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [P, smul_mul_smul_comm, h1, smul_smul]
    congr 1; field_simp [h2d0]
  have hQQ : Q * Q = Q := by
    have h1 : ((d : ℚ) • 1 - B) * ((d : ℚ) • 1 - B) = (2 * (d : ℚ)) • ((d : ℚ) • 1 - B) := by
      rw [sub_mul, mul_sub, mul_sub, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [Q, smul_mul_smul_comm, h1, smul_smul]
    congr 1; field_simp [h2d0]
  have hPQ0 : P * Q = 0 := by
    have h1 : ((d : ℚ) • 1 + B) * ((d : ℚ) • 1 - B) = 0 := by
      rw [add_mul, mul_sub, mul_sub, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    simp only [P, Q, smul_mul_smul_comm, h1, smul_zero]
  have hQP0 : Q * P = 0 := by
    have h1 : ((d : ℚ) • 1 - B) * ((d : ℚ) • 1 + B) = 0 := by
      rw [sub_mul, mul_add, mul_add, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    simp only [P, Q, smul_mul_smul_comm, h1, smul_zero]
  have hBP : B * P = (d : ℚ) • P := by
    have h1 : B * ((d : ℚ) • 1 + B) = (d : ℚ) • ((d : ℚ) • 1 + B) := by
      rw [mul_add, hB1, hSq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [P]
    rw [mul_smul_comm, h1, smul_comm]
  have hBQ : B * Q = (-(d : ℚ)) • Q := by
    have h1 : B * ((d : ℚ) • 1 - B) = (-(d : ℚ)) • ((d : ℚ) • 1 - B) := by
      rw [mul_sub, hB1, hSq, smul_sub, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [Q]
    rw [mul_smul_comm, h1, smul_comm]
  let RP := LinearMap.range P.mulVecLin
  let RQ := LinearMap.range Q.mulVecLin
  let toSum : (Fin n → ℚ) →ₗ[ℚ] (RP × RQ) :=
    LinearMap.prod P.mulVecLin.rangeRestrict Q.mulVecLin.rangeRestrict
  let fromSum : (RP × RQ) →ₗ[ℚ] (Fin n → ℚ) :=
    RP.subtype.coprod RQ.subtype
  let e : (Fin n → ℚ) ≃ₗ[ℚ] (RP × RQ) :=
    LinearEquiv.ofLinearMap toSum fromSum
      (LinearMap.ext fun p => by
        obtain ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩ := p
        apply Prod.ext <;> apply Subtype.ext
        · change P.mulVecLin (P.mulVecLin x + Q.mulVecLin y) = P.mulVecLin x
          rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hPP, hPQ0, Matrix.mulVecLin_zero,
            LinearMap.zero_apply, add_zero]
        · change Q.mulVecLin (P.mulVecLin x + Q.mulVecLin y) = Q.mulVecLin y
          rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hQP0, hQQ, Matrix.mulVecLin_zero,
            LinearMap.zero_apply, zero_add])
      (LinearMap.ext fun x => by
        change P.mulVecLin x + Q.mulVecLin x = x
        rw [← LinearMap.add_apply, ← Matrix.mulVecLin_add, hPQ_add, Matrix.mulVecLin_one,
          LinearMap.id_apply])
  refine ⟨Module.finrank ℚ RP, Module.finrank ℚ RQ, ?_, ?_⟩
  · have hfr := LinearEquiv.finrank_eq e
    rw [Module.finrank_fin_fun, Module.finrank_prod] at hfr
    exact hfr.symm
  · have hconj : e.toLinearMap ∘ₗ B.mulVecLin ∘ₗ e.symm.toLinearMap =
        LinearMap.prodMap ((d : ℚ) • LinearMap.id) ((-(d : ℚ)) • LinearMap.id) := by
      apply LinearMap.ext
      rintro ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩
      have hBx : B.mulVecLin (P.mulVecLin x) = (d : ℚ) • P.mulVecLin x := by
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hBP]
        exact Matrix.smul_mulVec (d : ℚ) P x
      have hBy : B.mulVecLin (Q.mulVecLin y) = (-(d : ℚ)) • Q.mulVecLin y := by
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hBQ]
        exact Matrix.smul_mulVec (-(d : ℚ)) Q y
      have htot : B.mulVecLin (P.mulVecLin x + Q.mulVecLin y) =
          e.symm (((d : ℚ) • (⟨P.mulVecLin x, ⟨x, rfl⟩⟩ : RP)),
            ((-(d : ℚ)) • (⟨Q.mulVecLin y, ⟨y, rfl⟩⟩ : RQ))) := by
        rw [map_add, hBx, hBy]
        rfl
      change e (B.mulVecLin (P.mulVecLin x + Q.mulVecLin y)) = _
      rw [htot, e.apply_symm_apply]
      rfl
    rw [← Matrix.trace_mulVecLin_eq, trace_conj_linearEquiv e B.mulVecLin, hconj,
      LinearMap.trace_prodMap', map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id]
    simp only [smul_eq_mul]
    ring

/-- **Tier 1 — Pure-`ℚ`/`ℤ` SRG rationality and eigenvalue-multiplicity integrality theorem:**
every connected non-complete `SRG(v, k, λ, μ)` (`1 ≤ k`, `k + 1 < v`, `1 ≤ μ`) satisfies
`1 ≤ srgDiscriminant k lam mu`, and either has irrational discriminant with conference parameters
`v = 4 * mu + 1`, `k = 2 * mu`, `lam + 1 = mu` (`srgTraceOrth = 0`), or has square discriminant
`d ^ 2` with positive integer multiplicities `mp + mm = v - 1`. -/
theorem IsStronglyRegular.rationality_and_multiplicity_integrality
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) (hmu : 1 ≤ mu) :
    1 ≤ srgDiscriminant k lam mu ∧
      ((¬ IsSquare (srgDiscriminant k lam mu) ∧
          srgTraceOrth v k lam mu = 0 ∧ v = 4 * mu + 1 ∧ k = 2 * mu ∧ lam + 1 = mu) ∨
        ∃ d mp mm : ℕ, 1 ≤ d ∧ 1 ≤ mp ∧ 1 ≤ mm ∧
          (d : ℤ) ^ 2 = srgDiscriminant k lam mu ∧
          mp + mm = v - 1 ∧
          (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth v k lam mu) := by
  classical
  obtain ⟨hlam_lt, hrect, _, _, _⟩ := hG.degree_mul_eq_and_compl hk hkv
  obtain ⟨_, _, hmu_le_k⟩ := hG.exists_adj_and_nonadj hk hkv
  have hΔ_pos : 1 ≤ srgDiscriminant k lam mu := by
    unfold srgDiscriminant
    by_cases hkm : mu = k
    · subst hkm
      have hdiff : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≥ 1 := by nlinarith
      linarith
    · have hkm_lt : mu < k := lt_of_le_of_ne hmu_le_k hkm
      have hsq_nn : 0 ≤ ((lam : ℤ) - (mu : ℤ)) ^ 2 := sq_nonneg _
      omega
  refine ⟨hΔ_pos, ?_⟩
  let eV : V ≃ Fin v := Fintype.equivFinOfCardEq hG.card_eq
  let A : Matrix (Fin v) (Fin v) ℚ := Matrix.reindex eV eV (G.adjMatrix ℚ)
  have hAsymm : Aᵀ = A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hAdiag : ∀ i : Fin v, A i i = 0 := fun i => by
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      G.loopless.irrefl, ↓reduceIte]
  have hArow : ∀ i : Fin v, ∑ j : Fin v, A i j = (k : ℚ) := fun i => by
    have h1 : ∑ j : Fin v, A i j = ∑ w : V, G.adjMatrix ℚ (eV.symm i) w :=
      Equiv.sum_comp eV.symm (fun w => G.adjMatrix ℚ (eV.symm i) w)
    rw [h1]
    simp only [SimpleGraph.adjMatrix_apply, ← Finset.sum_filter,
      ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast (hG.regular (eV.symm i))
  let Jv : Matrix (Fin v) (Fin v) ℚ := Matrix.of fun _ _ => (1 : ℚ)
  have hAsq : A * A = ((k : ℚ) - (mu : ℚ)) • 1 + ((lam : ℚ) - (mu : ℚ)) • A + (mu : ℚ) • Jv := by
    ext i j
    have h0 := congrFun (congrFun (hG.adjMatrix_sq_eq ℚ) (eV.symm i)) (eV.symm j)
    have hmul : (A * A) i j = (G.adjMatrix ℚ * G.adjMatrix ℚ) (eV.symm i) (eV.symm j) := by
      simp only [A, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eV.symm
        (fun w => G.adjMatrix ℚ (eV.symm i) w * G.adjMatrix ℚ w (eV.symm j))
    rw [hmul, h0]
    simp only [A, Jv, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  let M : Matrix (Fin v) (Fin v) ℚ := (2 : ℚ) • A + ((mu : ℚ) - (lam : ℚ)) • 1
  have hMsymm : Mᵀ = M := by
    simp only [M, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hAsymm]
  have hMsq : M * M = (srgDiscriminant k lam mu : ℚ) • 1 + (4 * (mu : ℚ)) • Jv := by
    have h1A : (((mu : ℚ) - (lam : ℚ)) • (1 : Matrix (Fin v) (Fin v) ℚ)) * ((2 : ℚ) • A) =
        (2 * ((mu : ℚ) - (lam : ℚ))) • A := by
      rw [smul_mul_smul_comm, one_mul, mul_comm]
    have hA1 : ((2 : ℚ) • A) * (((mu : ℚ) - (lam : ℚ)) • (1 : Matrix (Fin v) (Fin v) ℚ)) =
        (2 * ((mu : ℚ) - (lam : ℚ))) • A := by
      rw [smul_mul_smul_comm, mul_one]
    have h11 : (((mu : ℚ) - (lam : ℚ)) • (1 : Matrix (Fin v) (Fin v) ℚ)) *
        (((mu : ℚ) - (lam : ℚ)) • 1) = (((mu : ℚ) - (lam : ℚ)) ^ 2) • 1 := by
      rw [smul_mul_smul_comm, one_mul, sq]
    have hAA : ((2 : ℚ) • A) * ((2 : ℚ) • A) = (4 : ℚ) • (A * A) := by
      rw [smul_mul_smul_comm]; norm_num
    have h1 : M * M = (4 : ℚ) • (A * A) + (4 * ((mu : ℚ) - (lam : ℚ))) • A +
        (((mu : ℚ) - (lam : ℚ)) ^ 2) • 1 := by
      simp only [M]
      rw [add_mul, mul_add, mul_add, hAA, hA1, h1A, h11]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1, hAsq]
    ext i j
    simp only [srgDiscriminant, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = n + 1 := ⟨v - 1, by omega⟩
  let B : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => M i.succ j.succ - M i.succ 0
  let liftVec : (Fin n → ℚ) → (Fin (n + 1) → ℚ) :=
    fun y => Fin.cases (-∑ j : Fin n, y j) y
  have hsum_lift : ∀ y : Fin n → ℚ, ∑ i : Fin (n + 1), liftVec y i = 0 := fun y => by
    rw [Fin.sum_univ_succ]
    simp only [liftVec, Fin.cases_zero, Fin.cases_succ, neg_add_cancel]
  have hM_sum0 : ∀ x : Fin (n + 1) → ℚ, (∑ i, x i) = 0 → ∑ i, (M.mulVec x) i = 0 := by
    intro x hx0
    have hcol : ∀ j : Fin (n + 1),
        ∑ i : Fin (n + 1), M i j = 2 * (k : ℚ) + (mu : ℚ) - (lam : ℚ) := by
      intro j
      have htr : ∑ i : Fin (n + 1), M i j = ∑ i : Fin (n + 1), M j i :=
        Finset.sum_congr rfl fun i _ => congrFun (congrFun hMsymm j) i
      rw [htr]
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hArow j, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    calc
      ∑ i : Fin (n + 1), (M.mulVec x) i
        = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), M i j * x j := rfl
      _ = ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), M i j) * x j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = (2 * (k : ℚ) + (mu : ℚ) - (lam : ℚ)) * ∑ j : Fin (n + 1), x j := by
          simp only [hcol, ← Finset.mul_sum]
      _ = 0 := by rw [hx0, mul_zero]
  have hB_intertwine : ∀ y : Fin n → ℚ, M.mulVec (liftVec y) = liftVec (B.mulVec y) := by
    intro y
    have hsucc : ∀ i : Fin n, (M.mulVec (liftVec y)) i.succ = (B.mulVec y) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, liftVec, Fin.cases_zero,
        Fin.cases_succ, B, Matrix.of_apply]
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    ext k_idx
    refine Fin.cases ?_ (fun i => by simpa only [liftVec, Fin.cases_succ] using hsucc i) k_idx
    have hs := hM_sum0 (liftVec y) (hsum_lift y)
    rw [Fin.sum_univ_succ] at hs
    simp only [hsucc, liftVec, Fin.cases_zero] at hs ⊢
    linarith
  have hJv_zero : ∀ y : Fin n → ℚ, Jv.mulVec (liftVec y) = 0 := by
    intro y; ext i
    simp only [Jv, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, hsum_lift y,
      Pi.zero_apply]
  have hBsq : B * B = (srgDiscriminant k lam mu : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let y : Fin n → ℚ := Pi.single j (1 : ℚ)
    have h2 : M.mulVec (M.mulVec (liftVec y)) = (srgDiscriminant k lam mu : ℚ) • liftVec y := by
      rw [Matrix.mulVec_mulVec, hMsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hJv_zero y, smul_zero, add_zero]
    rw [hB_intertwine y, hB_intertwine (B.mulVec y)] at h2
    ext i
    have hi := congrFun h2 i.succ
    simpa only [Matrix.mulVec_mulVec, liftVec, Fin.cases_succ, Pi.smul_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec] using hi
  have hBtrace : B.trace = (srgTraceOrth (n + 1) k lam mu : ℚ) := by
    have hsumA0 : ∑ i : Fin n, A i.succ 0 = (k : ℚ) := by
      have hr0 := hArow 0
      rw [Fin.sum_univ_succ, hAdiag 0, zero_add] at hr0
      rw [← hr0]
      refine Finset.sum_congr rfl fun i _ => congrFun (congrFun hAsymm 0) i.succ
    have hdiagB : ∀ i : Fin n, B i i = ((mu : ℚ) - (lam : ℚ)) - 2 * A i.succ 0 := fun i => by
      dsimp only [B, M]
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        hAdiag i.succ, Fin.succ_ne_zero i, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
        mul_one, add_zero]
    have htr_sum : B.trace = ∑ i : Fin n, (((mu : ℚ) - (lam : ℚ)) - 2 * A i.succ 0) := by
      unfold Matrix.trace Matrix.diag
      exact Finset.sum_congr rfl fun i _ => hdiagB i
    rw [htr_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsumA0]
    push_cast [srgTraceOrth]
    ring
  by_cases hSqΔ : IsSquare (srgDiscriminant k lam mu)
  · right
    obtain ⟨dℤ, hdℤ⟩ := hSqΔ
    let d : ℕ := dℤ.natAbs
    have hd_sq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu := by
      have habs : (d : ℤ) ^ 2 = dℤ ^ 2 := by
        dsimp only [d]
        rw [Int.natCast_natAbs, sq_abs]
      rw [habs, sq, ← hdℤ]
    have hd_ge1 : 1 ≤ d := by
      by_contra hd0
      have hd_eq0 : d = 0 := by omega
      rw [hd_eq0] at hd_sq
      omega
    have hBsq_d : B * B = ((d : ℚ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      have hcast : ((d : ℚ) ^ 2) = (srgDiscriminant k lam mu : ℚ) := by exact_mod_cast hd_sq
      rw [hcast, hBsq]
    obtain ⟨mp, mm, hmpmm, htr_mp⟩ := trace_and_mult_of_sq_eq_smul B hd_ge1 hBsq_d
    rw [hBtrace] at htr_mp
    have htr_int : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth (n + 1) k lam mu := by
      exact_mod_cast htr_mp
    have hmp_pos : 1 ≤ mp := by
      by_contra hmp0
      have hmpz : mp = 0 := by omega
      rw [hmpz] at hmpmm htr_int
      rw [zero_add] at hmpmm
      subst hmpmm
      have h2k : 2 * (k : ℤ) = (mm : ℤ) * ((mu : ℤ) - (lam : ℤ) + (d : ℤ)) := by
        simp only [srgTraceOrth, Nat.cast_zero, zero_sub, mul_neg, Nat.cast_add,
          Nat.cast_one] at htr_int
        linarith
      have hd_ge : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≤ (d : ℤ) ^ 2 := by
        rw [hd_sq, srgDiscriminant]; omega
      have hsum_pos : 1 ≤ (mu : ℤ) - (lam : ℤ) + (d : ℤ) := by
        by_cases hsum0 : (mu : ℤ) - (lam : ℤ) + (d : ℤ) ≤ 0
        · have h1 : (d : ℤ) ≤ (lam : ℤ) - (mu : ℤ) := by omega
          have hd1_int : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_ge1
          have h2 : (d : ℤ) ^ 2 ≤ ((lam : ℤ) - (mu : ℤ)) ^ 2 := by nlinarith
          have h3 : (k : ℤ) = (mu : ℤ) := by
            have h4 := hd_sq; unfold srgDiscriminant at h4; omega
          omega
        · omega
      have hkn : (k : ℤ) < (mm : ℤ) := by exact_mod_cast (show k < mm by omega)
      have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hmm_ge2 : (2 : ℤ) ≤ (mm : ℤ) := by omega
      by_cases hsum1 : (mu : ℤ) - (lam : ℤ) + (d : ℤ) = 1
      · have hml_eq : (lam : ℤ) - (mu : ℤ) = (d : ℤ) - 1 := by omega
        have hkm_ge : (1 : ℤ) ≤ (k : ℤ) - (mu : ℤ) := by
          by_cases hkm0 : k = mu
          · subst hkm0
            have hlt_int : (lam : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hlam_lt
            have hd1_int : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_ge1
            omega
          · have hlt : mu < k := lt_of_le_of_ne hmu_le_k (Ne.symm hkm0)
            have hlt_int : (mu : ℤ) < (k : ℤ) := by exact_mod_cast hlt
            omega
        have hd_sq' := hd_sq
        unfold srgDiscriminant at hd_sq'
        rw [hml_eq] at hd_sq'
        nlinarith
      · have hsum_ge2 : 2 ≤ (mu : ℤ) - (lam : ℤ) + (d : ℤ) := by omega
        nlinarith
    have hmm_pos : 1 ≤ mm := by
      by_contra hmm0
      have hmmz : mm = 0 := by omega
      rw [hmmz] at hmpmm htr_int
      rw [add_zero] at hmpmm
      subst hmpmm
      have h2k : 2 * (k : ℤ) = (mp : ℤ) * ((mu : ℤ) - (lam : ℤ) - (d : ℤ)) := by
        simp only [srgTraceOrth, Nat.cast_zero, sub_zero, Nat.cast_add,
          Nat.cast_one] at htr_int
        linarith
      have hd_ge : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≤ (d : ℤ) ^ 2 := by
        rw [hd_sq, srgDiscriminant]; omega
      have hd1_int : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_ge1
      have hdiff_le : (mu : ℤ) - (lam : ℤ) - (d : ℤ) ≤ 0 := by nlinarith
      have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hmp_nn : (0 : ℤ) ≤ (mp : ℤ) := Nat.cast_nonneg mp
      nlinarith
    exact ⟨d, mp, mm, hd_ge1, hmp_pos, hmm_pos, hd_sq, by omega, htr_int⟩
  · left
    let W : Submodule ℚ (Fin (n + 1) → ℚ) :=
      { carrier := {x | ∑ i : Fin (n + 1), x i = 0}
        add_mem' := fun {a b} ha hb => by
          change ∑ i, (a i + b i) = 0
          rw [Finset.sum_add_distrib, ha, hb, add_zero]
        zero_mem' := by
          change ∑ _i : Fin (n + 1), (0 : ℚ) = 0
          exact Finset.sum_const_zero
        smul_mem' := fun r {a} ha => by
          change ∑ i, r * a i = 0
          rw [← Finset.mul_sum, ha, mul_zero] }
    have hInvW : ∀ x ∈ W, M.mulVec x ∈ W := fun x hx => hM_sum0 x hx
    have hSymmW : ∀ u ∈ W, ∀ w ∈ W,
        dotProduct (M.mulVec u) w = dotProduct u (M.mulVec w) := by
      intro u _ w _
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm,
        dotProduct_comm]
    have hSqW : ∀ x ∈ W, M.mulVec (M.mulVec x) = (srgDiscriminant k lam mu : ℚ) • x := by
      intro x hx
      rw [Matrix.mulVec_mulVec, hMsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]
      have hJx : Jv.mulVec x = 0 := by
        ext i
        have hx' : ∑ j : Fin (n + 1), x j = 0 := hx
        simp only [Jv, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, hx', Pi.zero_apply]
      rw [hJx, smul_zero, add_zero]
    have htrW0 : LinearMap.trace ℚ W (LinearMap.restrict M.mulVecLin hInvW) = 0 :=
      symm_involution_trace_zero_of_not_isSquare
        (not_isSquare_rat_of_not_isSquare_int hSqΔ) W hInvW hSymmW hSqW
    let eW : (Fin n → ℚ) ≃ₗ[ℚ] W :=
      { toFun := fun y => ⟨liftVec y, hsum_lift y⟩
        map_add' := fun y₁ y₂ => by
          apply Subtype.ext; ext i
          refine Fin.cases ?_ (fun j => rfl) i
          simp only [Submodule.coe_add, Pi.add_apply, liftVec, Fin.cases_zero,
            Finset.sum_add_distrib, neg_add]
        map_smul' := fun r y => by
          apply Subtype.ext; ext i
          refine Fin.cases ?_ (fun j => rfl) i
          simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, liftVec, Fin.cases_zero,
            smul_eq_mul, ← Finset.mul_sum, mul_neg]
        invFun := fun x j => x.val j.succ
        left_inv := fun y => by ext j; rfl
        right_inv := fun x => by
          apply Subtype.ext; ext i
          refine Fin.cases ?_ (fun j => rfl) i
          have hx := x.property
          change ∑ k_idx : Fin (n + 1), x.val k_idx = 0 at hx
          rw [Fin.sum_univ_succ] at hx
          simp only [liftVec, Fin.cases_zero]
          linarith }
    have hconjW : eW.toLinearMap ∘ₗ B.mulVecLin ∘ₗ eW.symm.toLinearMap =
        LinearMap.restrict M.mulVecLin hInvW := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let y : Fin n → ℚ := eW.symm x
      have hy : eW y = x := eW.apply_symm_apply x
      change (eW (B.mulVec y)).val = M.mulVec x.val
      have hx_val : x.val = liftVec y := congrArg Subtype.val hy.symm
      rw [hx_val]
      exact (hB_intertwine y).symm
    have hBtr0 : B.trace = 0 := by
      rw [← Matrix.trace_mulVecLin_eq, trace_conj_linearEquiv eW B.mulVecLin, hconjW, htrW0]
    rw [hBtrace] at hBtr0
    have htr_int0 : srgTraceOrth (n + 1) k lam mu = 0 := by exact_mod_cast hBtr0
    have hml1 : mu - lam = 1 ∧ n = 2 * k := by
      have htr_exp : (n : ℤ) * ((mu : ℤ) - (lam : ℤ)) = 2 * (k : ℤ) := by
        simp only [srgTraceOrth, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htr_int0
        linarith
      have hn_gt : (k : ℤ) < (n : ℤ) := by exact_mod_cast (show k < n by omega)
      have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hn_pos : (1 : ℤ) ≤ (n : ℤ) := by omega
      have hml_pos : 1 ≤ (mu : ℤ) - (lam : ℤ) := by nlinarith
      have hml_lt : (mu : ℤ) - (lam : ℤ) < 2 := by nlinarith
      have hml_eq1 : (mu : ℤ) - (lam : ℤ) = 1 := by omega
      rw [hml_eq1, mul_one] at htr_exp
      omega
    have hlam_eq : lam + 1 = mu := by
      have htr_exp : (n : ℤ) * ((mu : ℤ) - (lam : ℤ)) = 2 * (k : ℤ) := by
        simp only [srgTraceOrth, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htr_int0
        linarith
      have hn2k : n = 2 * k := hml1.right
      rw [hn2k] at htr_exp
      push_cast at htr_exp
      have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hml_eq1 : (mu : ℤ) - (lam : ℤ) = 1 := by nlinarith
      omega
    have hk_eq : k = 2 * mu := by
      have hr : k * (k - lam - 1) = (n + 1 - k - 1) * mu := hrect
      have hn2k : n + 1 - k - 1 = k := by omega
      rw [hn2k] at hr
      have hkc : k - lam - 1 = mu := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hr
      omega
    exact ⟨hSqΔ, htr_int0, by omega, hk_eq, hlam_eq⟩

private theorem sum_cube_nonneg_of_symm_idem {V : Type u} [Fintype V]
    (E : Matrix V V ℚ) (hSymm : Eᵀ = E) (hIdem : E * E = E) :
    0 ≤ ∑ i : V, ∑ j : V, (E i j) ^ 3 := by
  have hstep : ∀ i j : V, ∑ a : V, E a i * E a j = E i j := fun i j => by
    have h1 : (Eᵀ * E) i j = E i j := by rw [hSymm, hIdem]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h1
  have h1 : ∀ a b : V, ∑ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
      ∑ i : V, ∑ j : V, (E a i * E a j) * (E b i * E b j) * E i j := by
    intro a b
    have hexp : ∀ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
        ∑ i : V, ∑ j : V, ((E a i * E a j) * (E b i * E b j)) * (E c i * E c j) := by
      intro c
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hstep i j]
  have h2 : ∀ a : V, ∑ b : V, ∑ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
      ∑ i : V, ∑ j : V, (E a i * E a j) * (E i j * E i j) := by
    intro a
    simp_rw [h1 a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc (E a i * E a j), ← Finset.mul_sum, ← Finset.sum_mul, hstep i j]
  have heq : ∑ a : V, ∑ b : V, ∑ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
      ∑ i : V, ∑ j : V, (E i j) ^ 3 := by
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hstep i j]
    ring
  rw [← heq]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => sq_nonneg _

private theorem srg_krein_poly_nonneg {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hv_pos : 1 ≤ v)
    (θ₁ θ₂ : ℚ) (hθ_ne : θ₁ ≠ θ₂)
    (hsum : θ₁ + θ₂ = (lam : ℚ) - (mu : ℚ))
    (hprod : θ₁ * θ₂ = (mu : ℚ) - (k : ℚ))
    (hvmu : ((k : ℚ) - θ₁) * ((k : ℚ) - θ₂) = (v : ℚ) * (mu : ℚ)) :
    0 ≤ (θ₁ - θ₂) * (k : ℚ) * ((k : ℚ) - θ₂) ^ 2 * (-θ₂ - 1) *
      (((k : ℚ) + θ₁) * (θ₂ + 1) ^ 2 - (θ₁ + 1) * ((k : ℚ) + θ₁ + 2 * θ₁ * θ₂)) := by
  classical
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff0 : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hθ_ne
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let c : ℚ := ((k : ℚ) - θ₂) / (v : ℚ)
  let X : Matrix V V ℚ := A - θ₂ • 1 - c • J
  let E : Matrix V V ℚ := (θ₁ - θ₂)⁻¹ • X
  have hAT : Aᵀ = A := SimpleGraph.transpose_adjMatrix G
  have hJT : Jᵀ = J := rfl
  have hAJ : A * J = (k : ℚ) • J := by
    ext u w
    simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply, mul_one,
      ← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, smul_eq_mul, Matrix.smul_apply]
    rw [hG.regular u]
  have hJA : J * A = (k : ℚ) • J := by
    have ht := congrArg Matrix.transpose hAJ
    simpa only [Matrix.transpose_mul, hAT, hJT, Matrix.transpose_smul] using ht
  have hJJ : J * J = (v : ℚ) • J := by
    ext u w
    simp only [J, Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      hG.card_eq, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
  have hESymm : Eᵀ = E := by
    simp only [E, X, Matrix.transpose_smul, Matrix.transpose_sub, hAT, hJT, Matrix.transpose_one]
  have hXX : X * X = (θ₁ - θ₂) • X := by
    have hAsq : A * A = ((k : ℚ) - (mu : ℚ)) • 1 + ((lam : ℚ) - (mu : ℚ)) • A + (mu : ℚ) • J :=
      hG.adjMatrix_sq_eq ℚ
    have hc_rel : (mu : ℚ) - (2 * c * ((k : ℚ) - θ₂) - c ^ 2 * (v : ℚ)) = -(θ₁ - θ₂) * c := by
      dsimp only [c]
      field_simp [hv0]
      have hvm : (mu : ℚ) * (v : ℚ) = ((k : ℚ) - θ₁) * ((k : ℚ) - θ₂) := by
        rw [mul_comm, hvmu]
      linear_combination hvm
    have hexp : X * X = A * A - (2 * θ₂) • A + (θ₂ ^ 2) • 1 -
        (2 * c * ((k : ℚ) - θ₂) - c ^ 2 * (v : ℚ)) • J := by
      have hA1 : A * (θ₂ • (1 : Matrix V V ℚ)) = θ₂ • A := by rw [mul_smul_comm, mul_one]
      have h1A : (θ₂ • (1 : Matrix V V ℚ)) * A = θ₂ • A := by rw [smul_mul_assoc, one_mul]
      have h11 : (θ₂ • (1 : Matrix V V ℚ)) * (θ₂ • 1) = (θ₂ ^ 2) • 1 := by
        rw [smul_mul_smul_comm, one_mul, sq]
      have h1J : (θ₂ • (1 : Matrix V V ℚ)) * (c • J) = (θ₂ * c) • J := by
        rw [smul_mul_smul_comm, one_mul]
      have hJ1 : (c • J) * (θ₂ • (1 : Matrix V V ℚ)) = (c * θ₂) • J := by
        rw [smul_mul_smul_comm, mul_one]
      have hAcJ : A * (c • J) = (c * (k : ℚ)) • J := by
        rw [mul_smul_comm, hAJ, smul_smul]
      have hcJA : (c • J) * A = (c * (k : ℚ)) • J := by
        rw [smul_mul_assoc, hJA, smul_smul]
      have hcJJ : (c • J) * (c • J) = (c ^ 2 * (v : ℚ)) • J := by
        rw [smul_mul_smul_comm, hJJ, smul_smul, ← sq]
      have hXY : X * X =
          (A - θ₂ • 1) * (A - θ₂ • 1) - (A - θ₂ • 1) * (c • J) -
            ((c • J) * (A - θ₂ • 1) - (c • J) * (c • J)) := by
        dsimp only [X]
        generalize A - θ₂ • (1 : Matrix V V ℚ) = Y
        rw [sub_mul, mul_sub, mul_sub]
      have hpart1 : (A - θ₂ • 1) * (A - θ₂ • 1) = A * A - θ₂ • A - (θ₂ • A - (θ₂ ^ 2) • 1) := by
        rw [sub_mul, mul_sub, mul_sub, hA1, h1A, h11]
      have hpart2 : (A - θ₂ • 1) * (c • J) = (c * (k : ℚ)) • J - (θ₂ * c) • J := by
        rw [sub_mul, hAcJ, h1J]
      have hpart3 : (c • J) * (A - θ₂ • 1) = (c * (k : ℚ)) • J - (c * θ₂) • J := by
        rw [mul_sub, hcJA, hJ1]
      rw [hXY, hpart1, hpart2, hpart3, hcJJ]
      ext u w
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hAsq]
    ext u w
    dsimp only [X, A, J]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    linear_combination
      ((G.adjMatrix ℚ u w) * (-hsum) + (1 : Matrix V V ℚ) u w * hprod + hc_rel)
  have hEIdem : E * E = E := by
    simp only [E, smul_mul_smul_comm, hXX, smul_smul]
    congr 1
    field_simp [hdiff0]
  have hnn := sum_cube_nonneg_of_symm_idem E hESymm hEIdem
  have hrow_sum : ∀ u : V, ∑ w : V, (X u w) ^ 3 =
      (-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 + ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3 := by
    intro u
    let N := G.neighborFinset u
    let M := (insert u N)ᶜ
    have hpart : (Finset.univ : Finset V) = insert u (N ∪ M) := by
      ext w
      dsimp only [M]
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_compl]
      tauto
    have hdisjNM : Disjoint N M := by
      rw [Finset.disjoint_left]
      intro w hwN hwM
      dsimp only [M] at hwM
      rw [Finset.mem_compl, Finset.mem_insert] at hwM
      exact hwM (Or.inr hwN)
    have huNM : u ∉ N ∪ M := by
      rw [Finset.mem_union, not_or]
      refine ⟨G.notMem_neighborFinset_self u, ?_⟩
      dsimp only [M]
      rw [Finset.mem_compl, not_not]
      exact Finset.mem_insert_self u N
    have hNcard : N.card = k := (G.card_neighborFinset_eq_degree u).trans (hG.regular u)
    have hMcard : (M.card : ℚ) = (v : ℚ) - 1 - (k : ℚ) := by
      have hc1 : (insert u N).card = k + 1 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), hNcard]
      have hc2 : M.card + (insert u N).card = v := by
        rw [Finset.card_compl_add_card, hG.card_eq]
      have hle : k + 1 ≤ v := by omega
      have hMnat : M.card = v - (k + 1) := by omega
      rw [hMnat, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      ring
    rw [hpart, Finset.sum_insert huNM, Finset.sum_union hdisjNM]
    have hdiag : (X u u) ^ 3 = (-θ₂ - c) ^ 3 := by
      congr 1
      simp only [X, A, J, Matrix.sub_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        G.loopless.irrefl u, ↓reduceIte, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      ring
    have hNval : ∀ w ∈ N, (X u w) ^ 3 = (1 - c) ^ 3 := fun w hw => by
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      congr 1
      simp only [X, A, J, Matrix.sub_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        hadj, ↓reduceIte, Matrix.one_apply, hadj.ne, Matrix.of_apply, smul_eq_mul]
      ring
    have hMval : ∀ w ∈ M, (X u w) ^ 3 = (-c) ^ 3 := fun w hw => by
      simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
        not_or] at hw
      congr 1
      simp only [X, A, J, Matrix.sub_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        hw.right, ↓reduceIte, Matrix.one_apply, Ne.symm hw.left, Matrix.of_apply, smul_eq_mul]
      ring
    rw [hdiag, Finset.sum_congr rfl hNval, Finset.sum_congr rfl hMval, Finset.sum_const,
      Finset.sum_const, hNcard, nsmul_eq_mul, nsmul_eq_mul, hMcard]
    ring
  have hXsum : ∑ u : V, ∑ w : V, (X u w) ^ 3 =
      (v : ℚ) * ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 + ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3) := by
    simp_rw [hrow_sum]
    rw [Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
  have hEsum : ∑ u : V, ∑ w : V, (E u w) ^ 3 =
      ((θ₁ - θ₂)⁻¹) ^ 3 * ∑ u : V, ∑ w : V, (X u w) ^ 3 := by
    simp only [E, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hscale : 0 ≤ (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 * ∑ u : V, ∑ w : V, (E u w) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg v) (sq_nonneg _)) (by positivity)) hnn
  have hid : (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 * ∑ u : V, ∑ w : V, (E u w) ^ 3 =
      (θ₁ - θ₂) * (k : ℚ) * ((k : ℚ) - θ₂) ^ 2 * (-θ₂ - 1) *
        (((k : ℚ) + θ₁) * (θ₂ + 1) ^ 2 - (θ₁ + 1) * ((k : ℚ) + θ₁ + 2 * θ₁ * θ₂)) := by
    have hV2 : (v : ℚ) ^ 2 *
        ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 + ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3) =
        (v : ℚ) ^ 2 * ((k : ℚ) - θ₂ ^ 3) -
          3 * (v : ℚ) * ((k : ℚ) + θ₂ ^ 2) * ((k : ℚ) - θ₂) +
          2 * ((k : ℚ) - θ₂) ^ 3 := by
      dsimp only [c]
      field_simp [hv0]
      ring
    have hE4 : (θ₁ - θ₂) ^ 4 * (((θ₁ - θ₂)⁻¹) ^ 3) = θ₁ - θ₂ := by
      field_simp [hdiff0]
    have hstep1 : (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 * ∑ u : V, ∑ w : V, (E u w) ^ 3 =
        (θ₁ - θ₂) *
          (((v : ℚ) * (mu : ℚ)) ^ 2 * ((k : ℚ) - θ₂ ^ 3) -
            3 * ((v : ℚ) * (mu : ℚ)) * (mu : ℚ) * ((k : ℚ) + θ₂ ^ 2) * ((k : ℚ) - θ₂) +
            2 * (mu : ℚ) ^ 2 * ((k : ℚ) - θ₂) ^ 3) := by
      rw [hEsum, hXsum]
      calc
        (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 *
            (((θ₁ - θ₂)⁻¹) ^ 3 * ((v : ℚ) * ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 +
              ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3)))
          = ((θ₁ - θ₂) ^ 4 * ((θ₁ - θ₂)⁻¹) ^ 3) * (mu : ℚ) ^ 2 *
              ((v : ℚ) ^ 2 * ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 +
                ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3)) := by ring
        _ = (θ₁ - θ₂) * (mu : ℚ) ^ 2 *
              ((v : ℚ) ^ 2 * ((k : ℚ) - θ₂ ^ 3) -
                3 * (v : ℚ) * ((k : ℚ) + θ₂ ^ 2) * ((k : ℚ) - θ₂) +
                2 * ((k : ℚ) - θ₂) ^ 3) := by rw [hE4, hV2]
        _ = _ := by ring
    have hmu_k : (mu : ℚ) = (k : ℚ) + θ₁ * θ₂ := by linarith
    rw [hstep1, ← hvmu, hmu_k]
    ring
  exact hid ▸ hscale

/-- **Tier 2 — Scott's (1973) Krein inequalities via pure-`ℚ` Bose–Mesner cubic SOS:** when
`srgDiscriminant k lam mu = d ^ 2` (`1 ≤ d`), both Krein bounds hold for the restricted integer
eigenvalues `r = (λ - μ + d) / 2` and `s = (λ - μ - d) / 2`. -/
theorem IsStronglyRegular.scott_krein_bounds
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu d : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) (hmu : 1 ≤ mu)
    (hd : 1 ≤ d) (hsq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu) :
    let r : ℤ := ((lam : ℤ) - (mu : ℤ) + (d : ℤ)) / 2
    let s : ℤ := ((lam : ℤ) - (mu : ℤ) - (d : ℤ)) / 2
    2 * r = (lam : ℤ) - (mu : ℤ) + (d : ℤ) ∧
      2 * s = (lam : ℤ) - (mu : ℤ) - (d : ℤ) ∧
      (r + 1) * ((k : ℤ) + r + 2 * r * s) ≤ ((k : ℤ) + r) * (s + 1) ^ 2 ∧
      (s + 1) * ((k : ℤ) + s + 2 * r * s) ≤ ((k : ℤ) + s) * (r + 1) ^ 2 := by
  classical
  intro r s
  obtain ⟨hlam_lt, hrect, _, _, _⟩ := hG.degree_mul_eq_and_compl hk hkv
  obtain ⟨_, _, hmu_le_k⟩ := hG.exists_adj_and_nonadj hk hkv
  have h2r_raw : 2 * (((lam : ℤ) - (mu : ℤ) + (d : ℤ)) / 2) =
      (lam : ℤ) - (mu : ℤ) + (d : ℤ) := by
    let q := ((lam : ℤ) - (mu : ℤ) + (d : ℤ)) / 2
    have hpar : (lam : ℤ) - (mu : ℤ) + (d : ℤ) = 2 * q ∨
        (lam : ℤ) - (mu : ℤ) + (d : ℤ) = 2 * q + 1 := by omega
    rcases hpar with h0 | h1
    · exact h0.symm
    · exfalso
      have hd_eq : (d : ℤ) = 2 * q + 1 - ((lam : ℤ) - (mu : ℤ)) := by omega
      have hsq' : (2 * q + 1 - ((lam : ℤ) - (mu : ℤ))) ^ 2 =
          ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := by
        rw [← hd_eq, hsq, srgDiscriminant]
      have hpar' : 4 * (q ^ 2 + q - q * ((lam : ℤ) - (mu : ℤ)) - ((k : ℤ) - (mu : ℤ))) -
          2 * ((lam : ℤ) - (mu : ℤ)) + 1 = 0 := by linear_combination hsq'
      omega
  have h2s_raw : 2 * (((lam : ℤ) - (mu : ℤ) - (d : ℤ)) / 2) =
      (lam : ℤ) - (mu : ℤ) - (d : ℤ) := by omega
  suffices ∀ r₀ s₀ : ℤ,
      2 * r₀ = (lam : ℤ) - (mu : ℤ) + (d : ℤ) →
      2 * s₀ = (lam : ℤ) - (mu : ℤ) - (d : ℤ) →
      2 * r₀ = (lam : ℤ) - (mu : ℤ) + (d : ℤ) ∧
        2 * s₀ = (lam : ℤ) - (mu : ℤ) - (d : ℤ) ∧
        (r₀ + 1) * ((k : ℤ) + r₀ + 2 * r₀ * s₀) ≤ ((k : ℤ) + r₀) * (s₀ + 1) ^ 2 ∧
        (s₀ + 1) * ((k : ℤ) + s₀ + 2 * r₀ * s₀) ≤ ((k : ℤ) + s₀) * (r₀ + 1) ^ 2 from
    this r s h2r_raw h2s_raw
  clear r s h2r_raw h2s_raw
  intro r s h2r h2s
  have hrs_sum : r + s = (lam : ℤ) - (mu : ℤ) := by linarith
  have hrs_diff : r - s = (d : ℤ) := by linarith
  have hrs_prod : r * s = (mu : ℤ) - (k : ℤ) := by
    have h4 : 4 * (r * s) = (2 * r) * (2 * s) := by ring
    rw [h2r, h2s] at h4
    have hsq' := hsq
    unfold srgDiscriminant at hsq'
    nlinarith
  have hvmu_int : ((k : ℤ) - r) * ((k : ℤ) - s) = (v : ℤ) * (mu : ℤ) := by
    have hr_int : (k : ℤ) * ((k : ℤ) - (lam : ℤ) - 1) =
        ((v : ℤ) - (k : ℤ) - 1) * (mu : ℤ) := by
      have hr' := hrect
      rw [Nat.sub_sub, Nat.sub_sub] at hr'
      zify [hlam_lt, show k + 1 ≤ v by omega] at hr'
      linear_combination hr'
    linear_combination -(k : ℤ) * hrs_sum + hrs_prod + hr_int
  have hd1_int : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have hk1_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hmu1_int : (1 : ℤ) ≤ (mu : ℤ) := by exact_mod_cast hmu
  have hkv_int : (k : ℤ) + 1 < (v : ℤ) := by exact_mod_cast hkv
  have hmk_int : (mu : ℤ) ≤ (k : ℤ) := by exact_mod_cast hmu_le_k
  have hr_nn : 0 ≤ r := by
    have hd2 : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≤ (d : ℤ) ^ 2 := by
      rw [hsq, srgDiscriminant]; omega
    nlinarith
  have hs_le_neg2 : s ≤ -2 := by
    have hd2 : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≤ (d : ℤ) ^ 2 := by
      rw [hsq, srgDiscriminant]; omega
    have hs_nonpos : s ≤ 0 := by nlinarith
    by_contra hs_gt
    have hs01 : s = 0 ∨ s = -1 := by omega
    rcases hs01 with hs0 | hs1
    · rw [hs0, mul_zero] at hrs_prod
      rw [hs0, sub_zero] at hvmu_int
      nlinarith
    · rw [hs1] at hrs_prod hvmu_int
      have hkm : (k : ℤ) - r = (mu : ℤ) := by linarith
      rw [hkm] at hvmu_int
      nlinarith
  have hkr_pos : 1 ≤ (k : ℤ) - r := by
    have hks_pos : 1 ≤ (k : ℤ) - s := by omega
    have hvmu_pos : 1 ≤ (v : ℤ) * (mu : ℤ) := by nlinarith
    nlinarith
  have hk1 : (r + 1) * ((k : ℤ) + r + 2 * r * s) ≤ ((k : ℤ) + r) * (s + 1) ^ 2 := by
    have hq := srg_krein_poly_nonneg hG (by omega) (r : ℚ) (s : ℚ)
      (by exact_mod_cast (show r ≠ s by omega))
      (by exact_mod_cast hrs_sum)
      (by exact_mod_cast hrs_prod)
      (by exact_mod_cast hvmu_int)
    have hq_int : 0 ≤ (r - s) * (k : ℤ) * ((k : ℤ) - s) ^ 2 * (-s - 1) *
        (((k : ℤ) + r) * (s + 1) ^ 2 - (r + 1) * ((k : ℤ) + r + 2 * r * s)) := by
      exact_mod_cast hq
    have hpre_pos : 0 < (r - s) * (k : ℤ) * ((k : ℤ) - s) ^ 2 * (-s - 1) :=
      mul_pos (mul_pos (mul_pos (by omega) (by omega)) (pow_pos (by omega) 2)) (by omega)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hq_int hpre_pos)
  have hk2 : (s + 1) * ((k : ℤ) + s + 2 * r * s) ≤ ((k : ℤ) + s) * (r + 1) ^ 2 := by
    have hvmu_swap : ((k : ℤ) - s) * ((k : ℤ) - r) = (v : ℤ) * (mu : ℤ) := by
      rw [mul_comm]; exact hvmu_int
    have hq := srg_krein_poly_nonneg hG (by omega) (s : ℚ) (r : ℚ)
      (by exact_mod_cast (show s ≠ r by omega))
      (by exact_mod_cast (by linarith : s + r = (lam : ℤ) - (mu : ℤ)))
      (by exact_mod_cast (by rw [mul_comm]; exact hrs_prod : s * r = (mu : ℤ) - (k : ℤ)))
      (by exact_mod_cast hvmu_swap)
    have hq_int : 0 ≤ (s - r) * (k : ℤ) * ((k : ℤ) - r) ^ 2 * (-r - 1) *
        (((k : ℤ) + s) * (r + 1) ^ 2 - (s + 1) * ((k : ℤ) + s + 2 * s * r)) := by
      exact_mod_cast hq
    have hpre_pos : 0 < (s - r) * (k : ℤ) * ((k : ℤ) - r) ^ 2 * (-r - 1) := by
      have hsr : (s - r) * (-r - 1) = (d : ℤ) * (r + 1) := by
        linear_combination (r + 1) * hrs_diff
      have hprod_eq : (s - r) * (k : ℤ) * ((k : ℤ) - r) ^ 2 * (-r - 1) =
          (d : ℤ) * (r + 1) * (k : ℤ) * ((k : ℤ) - r) ^ 2 := by
        linear_combination ((k : ℤ) * ((k : ℤ) - r) ^ 2) * hsr
      rw [hprod_eq]
      exact mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (pow_pos (by omega) 2)
    have hdiff_nn := nonneg_of_mul_nonneg_right hq_int hpre_pos
    have hrs_comm : 2 * s * r = 2 * r * s := by ring
    rw [hrs_comm] at hdiff_nn
    linarith
  exact ⟨h2r, h2s, hk1, hk2⟩

private theorem exists_sign_det_ne_zero (L A : Matrix (Fin 4) (Fin 4) ℚ) (hL : L.det ≠ 0) :
    ∃ b : Fin 4 → Bool,
      (Matrix.diagonal (fun i => if b i then (1 : ℚ) else -1) * L - A).det ≠ 0 := by
  let sgn : Bool → ℚ
    | true => 1
    | false => -1
  have hrow : ∀ (k : Fin 4) (F : Matrix (Fin 4) (Fin 4) ℚ),
      (F.updateRow k (L k - A k)).det + (F.updateRow k (L k + A k)).det =
        2 * (F.updateRow k (L k)).det := by
    intro k F
    rw [← Matrix.det_updateRow_add]
    have h2 : (L k - A k) + (L k + A k) = (2 : ℚ) • L k := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2, Matrix.det_updateRow_smul]
  let vec4 : Bool → Bool → Bool → Bool → Fin 4 → ℚ := fun b₀ b₁ b₂ b₃ i =>
    match i.val with
    | 0 => sgn b₀
    | 1 => sgn b₁
    | 2 => sgn b₂
    | _ => sgn b₃
  let M_of : Bool → Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℚ :=
    fun b₀ b₁ b₂ b₃ i j => L i j - vec4 b₀ b₁ b₂ b₃ i * A i j
  let R₃ : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℚ :=
    fun b₀ b₁ b₂ i j => if i.val = 3 then L 3 j else M_of b₀ b₁ b₂ true i j
  let R₂ : Bool → Bool → Matrix (Fin 4) (Fin 4) ℚ :=
    fun b₀ b₁ i j => if i.val = 2 then L 2 j else R₃ b₀ b₁ true i j
  let R₁ : Bool → Matrix (Fin 4) (Fin 4) ℚ :=
    fun b₀ i j => if i.val = 1 then L 1 j else R₂ b₀ true i j
  have hupd_eq : ∀ (G : Matrix (Fin 4) (Fin 4) ℚ) (k : Fin 4) (kv : ℕ),
      k.val = kv → ∀ (i j : Fin 4) (v : Fin 4 → ℚ),
        G.updateRow k v i j = if i.val = kv then v j else G i j := by
    intro G k kv hkv i j v
    subst hkv
    rw [Matrix.updateRow_apply]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
    · have hval : i.val ≠ k.val := fun h => hik (Fin.ext h)
      simp only [hik, hval, ↓reduceIte]
  have hsum16 : (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, (M_of b₀ b₁ b₂ b₃).det) =
      16 * L.det := by
    simp only [Fintype.sum_bool]
    have step3 : ∀ b₀ b₁ b₂ : Bool,
        (M_of b₀ b₁ b₂ true).det + (M_of b₀ b₁ b₂ false).det = 2 * (R₃ b₀ b₁ b₂).det := by
      intro b₀ b₁ b₂
      have ht : M_of b₀ b₁ b₂ true = (R₃ b₀ b₁ b₂).updateRow 3 (L 3 - A 3) := by
        ext i j; rw [hupd_eq _ 3 3 rfl]
        fin_cases i <;> (dsimp only [R₃, M_of, vec4, sgn, Pi.sub_apply]; norm_num [Fin.isValue])
      have hf : M_of b₀ b₁ b₂ false = (R₃ b₀ b₁ b₂).updateRow 3 (L 3 + A 3) := by
        ext i j; rw [hupd_eq _ 3 3 rfl]
        fin_cases i <;> (dsimp only [R₃, M_of, vec4, sgn, Pi.add_apply]; norm_num [Fin.isValue])
      have hFF : (R₃ b₀ b₁ b₂).updateRow 3 (L 3) = R₃ b₀ b₁ b₂ := by
        ext i j; rw [hupd_eq _ 3 3 rfl]
        fin_cases i <;> (dsimp only [R₃]; norm_num [Fin.isValue])
      rw [ht, hf, hrow 3 (R₃ b₀ b₁ b₂), hFF]
    simp_rw [step3, ← mul_add]
    have step2 : ∀ b₀ b₁ : Bool,
        (R₃ b₀ b₁ true).det + (R₃ b₀ b₁ false).det = 2 * (R₂ b₀ b₁).det := by
      intro b₀ b₁
      have ht : R₃ b₀ b₁ true = (R₂ b₀ b₁).updateRow 2 (L 2 - A 2) := by
        ext i j; rw [hupd_eq _ 2 2 rfl]
        fin_cases i <;> (dsimp only [R₂, R₃, M_of, vec4, sgn, Pi.sub_apply]; norm_num [Fin.isValue])
      have hf : R₃ b₀ b₁ false = (R₂ b₀ b₁).updateRow 2 (L 2 + A 2) := by
        ext i j; rw [hupd_eq _ 2 2 rfl]
        fin_cases i <;> (dsimp only [R₂, R₃, M_of, vec4, sgn, Pi.add_apply]; norm_num [Fin.isValue])
      have hFF : (R₂ b₀ b₁).updateRow 2 (L 2) = R₂ b₀ b₁ := by
        ext i j; rw [hupd_eq _ 2 2 rfl]
        fin_cases i <;> (dsimp only [R₂]; norm_num [Fin.isValue])
      rw [ht, hf, hrow 2 (R₂ b₀ b₁), hFF]
    simp_rw [step2, ← mul_add]
    have step1 : ∀ b₀ : Bool,
        (R₂ b₀ true).det + (R₂ b₀ false).det = 2 * (R₁ b₀).det := by
      intro b₀
      have ht : R₂ b₀ true = (R₁ b₀).updateRow 1 (L 1 - A 1) := by
        ext i j; rw [hupd_eq _ 1 1 rfl]
        fin_cases i <;>
          (dsimp only [R₁, R₂, R₃, M_of, vec4, sgn, Pi.sub_apply]; norm_num [Fin.isValue])
      have hf : R₂ b₀ false = (R₁ b₀).updateRow 1 (L 1 + A 1) := by
        ext i j; rw [hupd_eq _ 1 1 rfl]
        fin_cases i <;>
          (dsimp only [R₁, R₂, R₃, M_of, vec4, sgn, Pi.add_apply]; norm_num [Fin.isValue])
      have hFF : (R₁ b₀).updateRow 1 (L 1) = R₁ b₀ := by
        ext i j; rw [hupd_eq _ 1 1 rfl]
        fin_cases i <;> (dsimp only [R₁]; norm_num [Fin.isValue])
      rw [ht, hf, hrow 1 (R₁ b₀), hFF]
    simp_rw [step1, ← mul_add]
    have ht0 : R₁ true = L.updateRow 0 (L 0 - A 0) := by
      ext i j; rw [hupd_eq _ 0 0 rfl]
      fin_cases i <;>
        (dsimp only [R₁, R₂, R₃, M_of, vec4, sgn, Pi.sub_apply]; norm_num [Fin.isValue])
    have hf0 : R₁ false = L.updateRow 0 (L 0 + A 0) := by
      ext i j; rw [hupd_eq _ 0 0 rfl]
      fin_cases i <;>
        (dsimp only [R₁, R₂, R₃, M_of, vec4, sgn, Pi.add_apply]; norm_num [Fin.isValue])
    have hLL : L.updateRow 0 (L 0) = L := by
      ext i j; rw [hupd_eq _ 0 0 rfl]
      fin_cases i <;> norm_num [Fin.isValue]
    rw [ht0, hf0, hrow 0 L, hLL]
    ring
  have hne16 : (16 : ℚ) * L.det ≠ 0 := mul_ne_zero (by norm_num) hL
  rw [← hsum16] at hne16
  by_contra hall
  push Not at hall
  refine hne16 (Finset.sum_eq_zero fun b₀ _ => Finset.sum_eq_zero fun b₁ _ =>
    Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun b₃ _ => ?_)
  let b : Fin 4 → Bool := fun i =>
    match i.val with
    | 0 => b₀
    | 1 => b₁
    | 2 => b₂
    | _ => b₃
  let D : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal fun i => if b i then (1 : ℚ) else -1
  have hDD : D * D = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      cases b i <;> norm_num
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hprod : D * (D * L - A) = M_of b₀ b₁ b₂ b₃ := by
    rw [mul_sub, ← mul_assoc, hDD, one_mul]
    ext i j
    dsimp only [M_of, D]
    rw [Matrix.sub_apply, Matrix.diagonal_mul]
    fin_cases i
    · dsimp only [vec4, sgn, b]; cases b₀ <;> rfl
    · dsimp only [vec4, sgn, b]; cases b₁ <;> rfl
    · dsimp only [vec4, sgn, b]; cases b₂ <;> rfl
    · dsimp only [vec4, sgn, b]; cases b₃ <;> rfl
  rw [← hprod, Matrix.det_mul, hall b, mul_zero]

private theorem reindex_orth {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) {q : ℚ} {M : Matrix I I ℚ} (hM : Mᵀ * M = q • 1) :
    (Matrix.reindex e e M)ᵀ * Matrix.reindex e e M = q • 1 := by
  ext i j
  have h0 := congrFun (congrFun hM (e.symm i)) (e.symm j)
  have hmul : ((Matrix.reindex e e M)ᵀ * Matrix.reindex e e M) i j =
      (Mᵀ * M) (e.symm i) (e.symm j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun k => M k (e.symm i) * M k (e.symm j))
  rw [hmul, h0]
  simp only [Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

private theorem bruck_ryser_reduce_four {m : ℕ} {q : ℚ}
    (L : Matrix (Fin 4) (Fin 4) ℚ) (hL_orth : Lᵀ * L = q • 1) (hL_det : L.det ≠ 0)
    (M : Matrix (Fin (4 + m)) (Fin (4 + m)) ℚ) (hM : Mᵀ * M = q • 1) :
    ∃ M' : Matrix (Fin m) (Fin m) ℚ, M'ᵀ * M' = q • 1 := by
  let M_sum : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℚ :=
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M
  have hMs : M_sumᵀ * M_sum = q • 1 := reindex_orth finSumFinEquiv.symm hM
  let A : Matrix (Fin 4) (Fin 4) ℚ := M_sum.toBlocks₁₁
  let B : Matrix (Fin 4) (Fin m) ℚ := M_sum.toBlocks₁₂
  let C : Matrix (Fin m) (Fin 4) ℚ := M_sum.toBlocks₂₁
  let D : Matrix (Fin m) (Fin m) ℚ := M_sum.toBlocks₂₂
  obtain ⟨b, hdet⟩ := exists_sign_det_ne_zero L A hL_det
  let D_eps : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal fun i => if b i then (1 : ℚ) else -1
  let P : Matrix (Fin 4) (Fin 4) ℚ := D_eps * L - A
  have hP_unit : IsUnit P.det := Ne.isUnit hdet
  let K : Matrix (Fin 4) (Fin m) ℚ := P⁻¹ * B
  have hPK : P * K = B := by
    dsimp only [K]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
  have hAK : A * K + B = D_eps * L * K := by
    have h1 : D_eps * L * K - A * K = B := by rw [← Matrix.sub_mul, hPK]
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at h2 ⊢
    linarith
  have hDeps_orth : D_epsᵀ * D_eps = 1 := by
    ext i j
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      cases b i <;> norm_num
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  let M' : Matrix (Fin m) (Fin m) ℚ := C * K + D
  refine ⟨M', ?_⟩
  let W : Matrix (Fin 4 ⊕ Fin m) (Fin m) ℚ :=
    Matrix.of fun i j =>
      match i with | .inl i₄ => K i₄ j | .inr iₘ => (1 : Matrix (Fin m) (Fin m) ℚ) iₘ j
  have hW_eq : (M_sum * W)ᵀ * (M_sum * W) = q • (Wᵀ * W) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M_sumᵀ), hMs,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hMW : M_sum * W = Matrix.of fun i j =>
      match i with | .inl i₄ => (D_eps * L * K) i₄ j | .inr iₘ => M' iₘ j := by
    ext i j
    cases i with
    | inl i₄ =>
      have h1 : (M_sum * W) (.inl i₄) j = (A * K + B) i₄ j := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [W, A, B, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.of_apply,
          Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, hAK]; rfl
    | inr iₘ =>
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [W, M', C, D, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hLHS : (M_sum * W)ᵀ * (M_sum * W) = q • (Kᵀ * K) + M'ᵀ * M' := by
    have hDK : (D_eps * L * K)ᵀ * (D_eps * L * K) = q • (Kᵀ * K) := by
      calc
        (D_eps * L * K)ᵀ * (D_eps * L * K)
          = Kᵀ * (Lᵀ * ((D_epsᵀ * D_eps) * (L * K))) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Kᵀ * ((Lᵀ * L) * K) := by
              rw [hDeps_orth, Matrix.one_mul, ← Matrix.mul_assoc (Lᵀ)]
        _ = q • (Kᵀ * K) := by
              rw [hL_orth, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    rw [hMW, ← hDK]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  have hRHS : q • (Wᵀ * W) = q • (Kᵀ * K) + q • (1 : Matrix (Fin m) (Fin m) ℚ) := by
    have hWW : Wᵀ * W = Kᵀ * K + (1 : Matrix (Fin m) (Fin m) ℚ) := by
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [W, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.one_apply]
      congr 1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        eq_comm]
    rw [hWW, smul_add]
  exact add_left_cancel (hLHS.symm.trans (hW_eq.trans hRHS))

private theorem aubry_two_squares_of_rat_sq_add_sq {n : ℕ}
    {r₀ r₁ : ℚ} (hr : r₀ ^ 2 + r₁ ^ 2 = (n : ℚ)) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  suffices ∀ z : ℕ, 1 ≤ z → ∀ x y : ℤ, x ^ 2 + y ^ 2 = (n : ℤ) * (z : ℤ) ^ 2 →
      ∃ a b : ℕ, a ^ 2 + b ^ 2 = n by
    let z : ℕ := r₀.den * r₁.den
    have hz : 1 ≤ z := Nat.mul_pos r₀.pos r₁.pos
    let x : ℤ := r₀.num * (r₁.den : ℤ)
    let y : ℤ := r₁.num * (r₀.den : ℤ)
    have hx_eq : (x : ℚ) = r₀ * (z : ℚ) := by
      have hnum : (r₀.num : ℚ) = r₀ * (r₀.den : ℚ) := r₀.mul_den_eq_num.symm
      dsimp only [x, z]
      simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnum]
      ring
    have hy_eq : (y : ℚ) = r₁ * (z : ℚ) := by
      have hnum : (r₁.num : ℚ) = r₁ * (r₁.den : ℚ) := r₁.mul_den_eq_num.symm
      dsimp only [y, z]
      simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnum]
      ring
    have hxy_rat : ((x ^ 2 + y ^ 2 : ℤ) : ℚ) = (((n : ℤ) * (z : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hx_eq, hy_eq, ← hr]
      ring
    exact this z hz x y (Int.cast_injective hxy_rat)
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro hz1 x y hxy
    by_cases hz_eq1 : z = 1
    · subst hz_eq1
      refine ⟨x.natAbs, y.natAbs, ?_⟩
      zify
      simpa only [sq_abs, Nat.cast_one, one_pow, mul_one] using hxy
    · have hz2 : 2 ≤ z := by omega
      let zℤ : ℤ := (z : ℤ)
      have hzℤ2 : (2 : ℤ) ≤ zℤ := by dsimp only [zℤ]; omega
      let m : ℤ := (2 * x + zℤ) / (2 * zℤ)
      let q : ℤ := (2 * y + zℤ) / (2 * zℤ)
      let r : ℤ := x - m * zℤ
      let s : ℤ := y - q * zℤ
      have hrem_bd : ∀ a : ℤ, 4 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) ^ 2 ≤ zℤ ^ 2 := by
        intro a
        have h1 := Int.emod_add_mul_ediv (2 * a + zℤ) (2 * zℤ)
        have h2 := Int.emod_nonneg (2 * a + zℤ) (by omega : 2 * zℤ ≠ 0)
        have h3 := Int.emod_lt_of_pos (2 * a + zℤ) (by omega : 0 < 2 * zℤ)
        have h4 : -zℤ ≤ 2 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) ∧
            2 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) < zℤ := ⟨by linarith, by linarith⟩
        nlinarith
      have hr_bd : 4 * r ^ 2 ≤ zℤ ^ 2 := hrem_bd x
      have hs_bd : 4 * s ^ 2 ≤ zℤ ^ 2 := hrem_bd y
      let t : ℤ := ((n : ℤ) + m ^ 2 + q ^ 2) * zℤ - 2 * (m * x + q * y)
      have hzt : zℤ * t = r ^ 2 + s ^ 2 := by
        dsimp only [t, r, s]
        linear_combination -hxy
      have ht_nn : 0 ≤ t := by nlinarith
      have ht_lt : t < zℤ := by nlinarith
      by_cases ht0 : t = 0
      · rw [ht0, mul_zero] at hzt
        have hr0 : r = 0 := by nlinarith
        have hs0 : s = 0 := by nlinarith
        have hx_m : x = m * zℤ := by dsimp only [r] at hr0; linarith
        have hy_q : y = q * zℤ := by dsimp only [s] at hs0; linarith
        rw [hx_m, hy_q] at hxy
        have hmq : m ^ 2 + q ^ 2 = (n : ℤ) := by nlinarith
        refine ⟨m.natAbs, q.natAbs, ?_⟩
        zify
        simpa only [sq_abs] using hmq
      · have ht1 : 1 ≤ t := by omega
        let tℕ : ℕ := t.toNat
        have ht_cast : (tℕ : ℤ) = t := Int.toNat_of_nonneg ht_nn
        have htℕ1 : 1 ≤ tℕ := by omega
        have htℕ_lt : tℕ < z := by dsimp only [zℤ] at ht_lt; omega
        let x' : ℤ := m * t + (m ^ 2 + q ^ 2 - (n : ℤ)) * r
        let y' : ℤ := q * t + (m ^ 2 + q ^ 2 - (n : ℤ)) * s
        have ht2 : 2 * (m * r + q * s) = ((n : ℤ) - m ^ 2 - q ^ 2) * zℤ - t := by
          dsimp only [r, s, t]; ring
        have hxy' : x' ^ 2 + y' ^ 2 = (n : ℤ) * (tℕ : ℤ) ^ 2 := by
          rw [ht_cast]
          dsimp only [x', y']
          linear_combination
            t * (m ^ 2 + q ^ 2 - (n : ℤ)) * ht2 -
              (m ^ 2 + q ^ 2 - (n : ℤ)) ^ 2 * hzt
        exact ih tℕ htℕ_lt htℕ1 x' y' hxy'

/-- **Tier 3 — Belevitch (1950) / van Lint–Seidel (1966) conference two-square theorem:** every
conference graph `SRG(4 * mu + 1, 2 * mu, mu - 1, mu)` (`1 ≤ mu`) has order `v = a ^ 2 + b ^ 2`. -/
theorem IsStronglyRegular.conference_exists_sq_add_sq
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {mu : ℕ}
    (hmu : 1 ≤ mu) (hG : IsStronglyRegular G (4 * mu + 1) (2 * mu) (mu - 1) mu) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = 4 * mu + 1 := by
  classical
  let n : ℕ := 4 * mu + 1
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let S : Matrix V V ℚ := J - 1 - (2 : ℚ) • A
  have hAT : Aᵀ = A := SimpleGraph.transpose_adjMatrix G
  have hJT : Jᵀ = J := rfl
  have hAJ : A * J = (2 * (mu : ℚ)) • J := by
    ext u w
    simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply, mul_one,
      ← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, smul_eq_mul, Matrix.smul_apply]
    rw [hG.regular u, Nat.cast_mul, Nat.cast_ofNat]
  have hJA : J * A = (2 * (mu : ℚ)) • J := by
    have ht := congrArg Matrix.transpose hAJ
    simpa only [Matrix.transpose_mul, hAT, hJT, Matrix.transpose_smul] using ht
  have hJJ : J * J = (n : ℚ) • J := by
    ext u w
    simp only [J, Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      hG.card_eq, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul, n]
  have hSS : S * S = (n : ℚ) • 1 - J := by
    have hAsq : A * A = ((2 * mu : ℕ) - (mu : ℚ)) • 1 + (((mu - 1 : ℕ) : ℚ) - (mu : ℚ)) • A +
        (mu : ℚ) • J := hG.adjMatrix_sq_eq ℚ
    have hJ1 : J * (1 : Matrix V V ℚ) = J := mul_one J
    have h1J : (1 : Matrix V V ℚ) * J = J := one_mul J
    have h11 : (1 : Matrix V V ℚ) * 1 = 1 := one_mul 1
    have hJ2A : J * ((2 : ℚ) • A) = (4 * (mu : ℚ)) • J := by
      rw [mul_smul_comm, hJA, smul_smul]; ring_nf
    have h2AJ : ((2 : ℚ) • A) * J = (4 * (mu : ℚ)) • J := by
      rw [smul_mul_assoc, hAJ, smul_smul]; ring_nf
    have h12A : (1 : Matrix V V ℚ) * ((2 : ℚ) • A) = (2 : ℚ) • A := one_mul _
    have h2A1 : ((2 : ℚ) • A) * 1 = (2 : ℚ) • A := mul_one _
    have h2A2A : ((2 : ℚ) • A) * ((2 : ℚ) • A) = (4 : ℚ) • (A * A) := by
      rw [smul_mul_smul_comm]; norm_num
    have hSY : S * S =
        (J - 1) * (J - 1) - (J - 1) * ((2 : ℚ) • A) -
          (((2 : ℚ) • A) * (J - 1) - ((2 : ℚ) • A) * ((2 : ℚ) • A)) := by
      dsimp only [S]
      generalize J - (1 : Matrix V V ℚ) = Y
      rw [sub_mul, mul_sub, mul_sub]
    have hp1 : (J - 1) * (J - 1) = (n : ℚ) • J - J - (J - 1) := by
      rw [sub_mul, mul_sub, mul_sub, hJJ, hJ1, h1J, h11]
    have hp2 : (J - 1) * ((2 : ℚ) • A) = (4 * (mu : ℚ)) • J - (2 : ℚ) • A := by
      rw [sub_mul, hJ2A, h12A]
    have hp3 : ((2 : ℚ) • A) * (J - 1) = (4 * (mu : ℚ)) • J - (2 : ℚ) • A := by
      rw [mul_sub, h2AJ, h2A1]
    rw [hSY, hp1, hp2, hp3, h2A2A, hAsq]
    ext u w
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, n,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hmu]
    ring
  have hSrow : ∀ u : V, ∑ w : V, S u w = 0 := fun u => by
    have h1 : ∑ w : V, A u w = 2 * (mu : ℚ) := by
      simp only [A, SimpleGraph.adjMatrix_apply, ← Finset.sum_filter,
        ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
      rw [hG.regular u, Nat.cast_mul, Nat.cast_ofNat]
    simp only [S, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hG.card_eq,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hSSymm : Sᵀ = S := by
    simp only [S, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hAT, hJT]
  let M_opt : Matrix (Option V) (Option V) ℚ := Matrix.of fun x y =>
    match x, y with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some u, some w => S u w
  have hMopt_symm : M_optᵀ = M_opt := by
    ext x y
    cases x <;> cases y <;> simp only [M_opt, Matrix.transpose_apply, Matrix.of_apply]
    exact congrFun (congrFun hSSymm _) _
  have hMopt_orth : M_optᵀ * M_opt = (n : ℚ) • 1 := by
    rw [hMopt_symm]
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_option]
    cases x with
    | none =>
      cases y with
      | none =>
        simp only [M_opt, Matrix.of_apply, mul_zero, mul_one, Finset.sum_const, Finset.card_univ,
          hG.card_eq, nsmul_eq_mul, zero_add, smul_eq_mul, Matrix.smul_apply,
          Matrix.one_apply_eq, n]
      | some w =>
        have hcol : ∑ u : V, S u w = 0 := by
          have ht : ∑ u : V, S u w = ∑ u : V, S w u :=
            Finset.sum_congr rfl fun u _ => congrFun (congrFun hSSymm w) u
          exact ht.trans (hSrow w)
        simp only [M_opt, Matrix.of_apply, zero_mul, one_mul, hcol, add_zero, Matrix.smul_apply,
          Matrix.one_apply_ne (nofun : (none : Option V) ≠ some w), mul_zero, smul_eq_mul]
    | some u =>
      cases y with
      | none =>
        simp only [M_opt, Matrix.of_apply, mul_zero, mul_one, hSrow u, zero_add, Matrix.smul_apply,
          Matrix.one_apply_ne (nofun : (some u : Option V) ≠ none), mul_zero, smul_eq_mul]
      | some w =>
        have h1 : 1 * (1 : ℚ) + ∑ z : V, S u z * S z w = 1 + (S * S) u w := by
          rw [one_mul, Matrix.mul_apply]
        simp only [M_opt, Matrix.of_apply]
        rw [h1, hSS]
        simp only [Matrix.sub_apply, Matrix.smul_apply, J, Matrix.of_apply, Matrix.one_apply,
          Option.some.injEq, smul_eq_mul]
        split_ifs <;> ring
  obtain ⟨a₄, b₄, c₄, d₄, habcd⟩ := Nat.sum_four_squares n
  let L : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
    match i, j with
    | 0, 0 => (a₄ : ℚ) | 0, 1 => -(b₄ : ℚ) | 0, 2 => -(c₄ : ℚ) | 0, 3 => -(d₄ : ℚ)
    | 1, 0 => (b₄ : ℚ) | 1, 1 =>  (a₄ : ℚ) | 1, 2 => -(d₄ : ℚ) | 1, 3 =>  (c₄ : ℚ)
    | 2, 0 => (c₄ : ℚ) | 2, 1 =>  (d₄ : ℚ) | 2, 2 =>  (a₄ : ℚ) | 2, 3 => -(b₄ : ℚ)
    | 3, 0 => (d₄ : ℚ) | 3, 1 => -(c₄ : ℚ) | 3, 2 =>  (b₄ : ℚ) | 3, 3 =>  (a₄ : ℚ)
  have hnq : (a₄ : ℚ) ^ 2 + (b₄ : ℚ) ^ 2 + (c₄ : ℚ) ^ 2 + (d₄ : ℚ) ^ 2 = (n : ℚ) := by
    exact_mod_cast habcd
  have hL_orth : Lᵀ * L = (n : ℚ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      fin_cases i <;> (dsimp only [L, Fin.isValue]; linear_combination hnq)
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (dsimp only [L, Fin.isValue]; ring)
  have hL_det : L.det ≠ 0 := by
    have hdet_sq : L.det * L.det = (n : ℚ) ^ 4 := by
      have h1 := congrArg Matrix.det hL_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
        Matrix.det_one, mul_one] at h1
      exact h1
    intro h0
    rw [h0, zero_mul] at hdet_sq
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    linarith [pow_pos hn_pos 4]
  have hcard_opt : Fintype.card (Option V) = 2 + 4 * mu := by
    rw [Fintype.card_option, hG.card_eq]; omega
  let eOpt : Option V ≃ Fin (2 + 4 * mu) := Fintype.equivFinOfCardEq hcard_opt
  let M₀ : Matrix (Fin (2 + 4 * mu)) (Fin (2 + 4 * mu)) ℚ := Matrix.reindex eOpt eOpt M_opt
  have hM₀ : M₀ᵀ * M₀ = (n : ℚ) • 1 := reindex_orth eOpt hMopt_orth
  have hdesc :
      ∀ t : ℕ, (∃ M : Matrix (Fin (2 + 4 * t)) (Fin (2 + 4 * t)) ℚ, Mᵀ * M = (n : ℚ) • 1) →
        ∃ M₂ : Matrix (Fin 2) (Fin 2) ℚ, M₂ᵀ * M₂ = (n : ℚ) • 1 := by
    intro t
    induction t with
    | zero => exact id
    | succ t iht =>
      rintro ⟨Mt, hMt⟩
      let eRe : Fin (2 + 4 * (t + 1)) ≃ Fin (4 + (2 + 4 * t)) := finCongr (by omega)
      exact iht (bruck_ryser_reduce_four L hL_orth hL_det
        (Matrix.reindex eRe eRe Mt) (reindex_orth eRe hMt))
  obtain ⟨M₂, hM₂⟩ := hdesc mu ⟨M₀, hM₀⟩
  have h00 := congrFun (congrFun hM₂ 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, ← sq] at h00
  exact aubry_two_squares_of_rat_sq_add_sq h00

/-- Concrete nonexistence witnesses across all three tiers: `(22, 7, 0, 3)` and `(9, 4, 0, 3)`
(Tier 1), `(28, 9, 0, 4)` and `(28, 18, 12, 10)` (Tier 2 Krein), and `(21, 10, 4, 5)` and
`(33, 16, 7, 8)` (Tier 3 conference two-square). -/
theorem not_exists_isStronglyRegular_obstruction_witnesses :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ IsStronglyRegular G 22 7 0 3 ∧
      ¬ IsStronglyRegular G 9 4 0 3 ∧
      ¬ IsStronglyRegular G 28 9 0 4 ∧
      ¬ IsStronglyRegular G 28 18 12 10 ∧
      ¬ IsStronglyRegular G 21 10 4 5 ∧
      ¬ IsStronglyRegular G 33 16 7 8 := by
  intro V _ G _
  have h28_9 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ¬ IsStronglyRegular H 28 9 0 4 := by
    intro W _ H _ hH
    have hk := hH.scott_krein_bounds (by decide) (by decide) (by decide) (d := 6) (by decide)
      (by decide)
    norm_num at hk
  refine ⟨?_, ?_, h28_9 V G, ?_, ?_, ?_⟩
  · intro hG
    obtain ⟨_, hcases⟩ := hG.rationality_and_multiplicity_integrality (by decide) (by decide)
      (by decide)
    rcases hcases with ⟨_, _, hv, _⟩ | ⟨d, mp, mm, hd1, _, _, hdsq, _, htr⟩
    · omega
    · norm_num [srgDiscriminant] at hdsq
      have hdsq_nat : d ^ 2 = 25 := by exact_mod_cast hdsq
      have hd5 : d = 5 := by nlinarith
      rw [hd5] at htr
      norm_num [srgTraceOrth] at htr
      omega
  · intro hG
    obtain ⟨_, hcases⟩ := hG.rationality_and_multiplicity_integrality (by decide) (by decide)
      (by decide)
    rcases hcases with ⟨_, htr0, _⟩ | ⟨d, _, _, hd1, _, _, hdsq, _⟩
    · norm_num [srgTraceOrth] at htr0
    · norm_num [srgDiscriminant] at hdsq
      have hdsq_nat : d ^ 2 = 13 := by exact_mod_cast hdsq
      have hd4 : d ≤ 4 := by nlinarith
      interval_cases d <;> omega
  · intro hG
    classical
    obtain ⟨_, _, _, _, hcompl⟩ := hG.degree_mul_eq_and_compl (by decide) (by decide)
    exact h28_9 V Gᶜ hcompl
  · intro hG
    obtain ⟨a, b, hab⟩ := hG.conference_exists_sq_add_sq (mu := 5) (by decide)
    have ha : a ≤ 4 := by nlinarith
    have hb : b ≤ 4 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · intro hG
    obtain ⟨a, b, hab⟩ := hG.conference_exists_sq_add_sq (mu := 8) (by decide)
    have ha : a ≤ 5 := by nlinarith
    have hb : b ≤ 5 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega

/-- Quadratic-residue Paley graph on a finite field `F` with `Fintype.card F % 4 = 1`. -/
@[expose] def paleySRGGraph (F : Type u) [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : SimpleGraph F where
  Adj u w := u ≠ w ∧ ∃ r : F, r ≠ 0 ∧ r ^ 2 = w - u
  symm := ⟨fun u w h => by
    obtain ⟨hne, r, hr0, hr⟩ := h
    obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
    have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
    have hι0 : ι ≠ 0 := left_ne_zero_of_mul (hι ▸ neg_ne_zero.mpr one_ne_zero)
    refine ⟨hne.symm, ι * r, mul_ne_zero hι0 hr0, ?_⟩
    rw [mul_pow, hι2, hr, neg_one_mul, neg_sub]⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `paleySRGGraph`. -/
instance instDecidableRelPaleySRGGraphAdj (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) : DecidableRel (paleySRGGraph F hq).Adj :=
  fun u w => inferInstanceAs (Decidable (u ≠ w ∧ ∃ r : F, r ≠ 0 ∧ r ^ 2 = w - u))

/-- Every Paley graph on a finite field `F` of size `q ≥ 5` with `q % 4 = 1` is strongly regular
with conference parameters `(q, (q - 1) / 2, (q - 5) / 4, (q - 1) / 4)`. -/
theorem isStronglyRegular_paleySRGGraph (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (hq5 : 5 ≤ Fintype.card F) :
    IsStronglyRegular (paleySRGGraph F hq) (Fintype.card F)
      ((Fintype.card F - 1) / 2) ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) := by
  have hchar2 : ringChar F ≠ 2 := fun hc => by
    have heven := FiniteField.even_card_of_char_two hc
    omega
  have h2ne0 : (2 : F) ≠ 0 := by
    intro h20
    have hdvd : ringChar F ∣ 2 :=
      (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa only [Nat.cast_ofNat] using h20)
    have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hchar2 h2
  have hpair_sq : ∀ {r : F}, r ≠ 0 →
      (Finset.univ.filter fun x : F => x ≠ 0 ∧ x ^ 2 = r ^ 2) = {r, -r} := by
    intro r hr0
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_sq_iff_eq_or_eq_neg,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => h.right, fun h => ⟨?_, h⟩⟩
    rcases h with rfl | rfl
    · exact hr0
    · exact neg_ne_zero.mpr hr0
  have hpair_card : ∀ {r : F}, r ≠ 0 → ({r, -r} : Finset F).card = 2 := by
    intro r hr0
    refine Finset.card_pair fun h => ?_
    have h2r : (2 : F) * r = 0 := by linear_combination h
    exact mul_ne_zero h2ne0 hr0 h2r
  let SqSet : Finset F := Finset.univ.filter fun a : F => ∃ r : F, r ≠ 0 ∧ r ^ 2 = a
  have hSq_card : 2 * SqSet.card = Fintype.card F - 1 := by
    let nz : Finset F := Finset.univ.erase 0
    have hnz : nz.card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hfib : nz.card = ∑ a ∈ SqSet, (nz.filter fun x => x ^ 2 = a).card := by
      refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
      have hx' : x ∈ nz := hx
      rw [Finset.mem_erase] at hx'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx'.left, rfl⟩
    have hterm : ∀ a ∈ SqSet, (nz.filter fun x => x ^ 2 = a).card = 2 := by
      intro a ha
      obtain ⟨_, r, hr0, rfl⟩ := Finset.mem_filter.mp ha
      have heq : (nz.filter fun x => x ^ 2 = r ^ 2) = {r, -r} := by
        rw [← hpair_sq hr0]
        ext x
        dsimp only [nz]
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      rw [heq, hpair_card hr0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hfib
    rw [hfib] at hnz
    omega
  obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
  have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
  have hι0 : ι ≠ 0 := left_ne_zero_of_mul (hι ▸ neg_ne_zero.mpr one_ne_zero)
  let nz : Finset F := Finset.univ.erase 0
  have h4CN_eq : ∀ {u w : F}, u ≠ w →
      4 * commonNeighborCard (paleySRGGraph F hq) u w =
        (nz.filter fun a => a ^ 2 ≠ w - u ∧ a ^ 2 ≠ -(w - u)).card := by
    intro u w hne
    let d : F := w - u
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
    let P : Finset (F × F) := (nz ×ˢ nz).filter fun p => p.fst ^ 2 - p.snd ^ 2 = d
    let CN : Finset F := Finset.univ.filter fun z =>
      (paleySRGGraph F hq).Adj u z ∧ (paleySRGGraph F hq).Adj w z
    have h4CN : 4 * CN.card = P.card := by
      have hfib : P.card = ∑ z ∈ CN, (P.filter fun p => u + p.fst ^ 2 = z).card := by
        refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
        have hp' : p ∈ P := hp
        dsimp only [P, nz] at hp'
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true] at hp'
        obtain ⟨⟨hx0, hy0⟩, hxy⟩ := hp'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, p.fst, hx0, ?_⟩,
          ⟨?_, p.snd, hy0, ?_⟩⟩
        · intro h
          have h0 : p.fst ^ 2 = 0 := by linear_combination -h
          exact pow_ne_zero 2 hx0 h0
        · ring
        · intro h
          have hw_eq : w = u + p.fst ^ 2 := h
          have hy2 : p.snd ^ 2 = 0 := by dsimp only [d] at hxy; linear_combination -hxy - hw_eq
          exact pow_ne_zero 2 hy0 hy2
        · dsimp only [d] at hxy; linear_combination -hxy
      have hterm : ∀ z ∈ CN, (P.filter fun p => u + p.fst ^ 2 = z).card = 4 := by
        intro z hz
        have hz' : z ∈ CN := hz
        dsimp only [CN] at hz'
        rw [Finset.mem_filter] at hz'
        obtain ⟨_, ⟨_, x₀, hx₀, hx₀_sq⟩, ⟨_, y₀, hy₀, hy₀_sq⟩⟩ := hz'
        have hset : (P.filter fun p => u + p.fst ^ 2 = z) =
            ({x₀, -x₀} : Finset F) ×ˢ ({y₀, -y₀} : Finset F) := by
          ext ⟨x, y⟩
          dsimp only [P, nz]
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
            Finset.mem_univ, and_true]
          have hpx := Finset.ext_iff.mp (hpair_sq hx₀) x
          have hpy := Finset.ext_iff.mp (hpair_sq hy₀) y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpx hpy
          rw [← hpx, ← hpy, hx₀_sq, hy₀_sq]
          refine ⟨fun ⟨⟨⟨hx, hy⟩, hdiff⟩, hux⟩ =>
            ⟨⟨hx, by linear_combination hux⟩,
              ⟨hy, by dsimp only [d] at hdiff; linear_combination hux - hdiff⟩⟩,
            fun ⟨⟨hx, hzx⟩, ⟨hy, hzw⟩⟩ =>
              ⟨⟨⟨hx, hy⟩, by dsimp only [d]; linear_combination hzx - hzw⟩,
                by linear_combination hzx⟩⟩
        rw [hset, Finset.card_product, hpair_card hx₀, hpair_card hy₀]
      rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    let Aset : Finset F := nz.filter fun a => a ^ 2 ≠ d ∧ a ^ 2 ≠ -d
    have hPA : P.card = Aset.card := by
      refine Finset.card_bij (fun p _ => p.fst + p.snd) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        dsimp only [P, nz] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true] at hp
        obtain ⟨⟨hx0, hy0⟩, hxy⟩ := hp
        have hprod : (x + y) * (x - y) = d := by linear_combination hxy
        have ha0 : x + y ≠ 0 := left_ne_zero_of_mul (hprod ▸ hd0)
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, ?_, ?_⟩
        · intro had
          have hsub : x - y = x + y :=
            mul_left_cancel₀ ha0 (by linear_combination hprod - had)
          exact mul_ne_zero h2ne0 hy0 (by linear_combination -hsub)
        · intro hand
          have hsub : x - y = -(x + y) :=
            mul_left_cancel₀ ha0 (by linear_combination hprod + hand)
          exact mul_ne_zero h2ne0 hx0 (by linear_combination hsub)
      · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hsum_eq
        dsimp only [P, nz] at hp₁ hp₂
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true] at hp₁ hp₂
        have hp1 : (x₁ + y₁) * (x₁ - y₁) = d := by linear_combination hp₁.right
        have hp2 : (x₂ + y₂) * (x₂ - y₂) = d := by linear_combination hp₂.right
        have ha0 : x₁ + y₁ ≠ 0 := left_ne_zero_of_mul (hp1 ▸ hd0)
        have hdiff_eq : x₁ - y₁ = x₂ - y₂ :=
          mul_left_cancel₀ ha0 (hp1.trans (hp2.symm.trans (by rw [hsum_eq])))
        exact Prod.ext
          (mul_left_cancel₀ h2ne0 (by linear_combination hsum_eq + hdiff_eq))
          (mul_left_cancel₀ h2ne0 (by linear_combination hsum_eq - hdiff_eq))
      · intro a ha
        dsimp only [Aset, nz] at ha
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha
        obtain ⟨ha0, had, hand⟩ := ha
        let x := (2 : F)⁻¹ * (a + d * a⁻¹)
        let y := (2 : F)⁻¹ * (a - d * a⁻¹)
        refine ⟨(x, y), ?_, ?_⟩
        · dsimp only [P, nz]
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
            Finset.mem_univ, and_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro hx0
            have h2x : a * ((2 : F) * x) = a ^ 2 + d := by
              dsimp only [x]; field_simp [h2ne0, ha0]
            rw [hx0, mul_zero] at h2x
            exact hand (by linear_combination -h2x)
          · intro hy0
            have h2y : a * ((2 : F) * y) = a ^ 2 - d := by
              dsimp only [y]; field_simp [h2ne0, ha0]
            rw [hy0, mul_zero] at h2y
            exact had (by linear_combination -h2y)
          · dsimp only [x, y]; field_simp [h2ne0, ha0]; ring
        · dsimp only [x, y]; field_simp [h2ne0]; ring
    exact h4CN.trans hPA
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro u
    have hnb : (paleySRGGraph F hq).neighborFinset u =
        SqSet.map ⟨fun a => u + a, add_right_injective u⟩ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      dsimp only [SqSet]
      simp only [paleySRGGraph, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨_, r, hr0, hr⟩ => ⟨w - u, ⟨r, hr0, hr⟩, add_sub_cancel u w⟩, ?_⟩
      rintro ⟨a, ⟨r, hr0, rfl⟩, rfl⟩
      refine ⟨fun h => ?_, r, hr0, by ring⟩
      have h0 : r ^ 2 = 0 := by linear_combination -h
      exact pow_ne_zero 2 hr0 h0
    rw [← (paleySRGGraph F hq).card_neighborFinset_eq_degree, hnb, Finset.card_map]
    omega
  · intro u w hadj
    obtain ⟨hne, r₀, hr₀, hr₀_sq⟩ := hadj
    let d : F := w - u
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
    have h4 := h4CN_eq hne
    let Aset : Finset F := nz.filter fun a => a ^ 2 ≠ d ∧ a ^ 2 ≠ -d
    let Bad : Finset F := nz.filter fun a => a ^ 2 = d ∨ a ^ 2 = -d
    have hpartA : Aset.card + Bad.card = Fintype.card F - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := nz) (p := fun a => a ^ 2 ≠ d ∧ a ^ 2 ≠ -d)
      have h2 : (nz.filter fun a => ¬(a ^ 2 ≠ d ∧ a ^ 2 ≠ -d)) = Bad := by
        ext a; dsimp only [Bad]; simp only [Finset.mem_filter, not_and_or, Classical.not_not]
      rw [h2, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at h1
      exact h1
    have hBad4 : Bad.card = 4 := by
      have hBunion : Bad = {r₀, -r₀} ∪ {ι * r₀, -(ι * r₀)} := by
        ext a
        have hp1 := Finset.ext_iff.mp (hpair_sq hr₀) a
        have hp2 := Finset.ext_iff.mp (hpair_sq (mul_ne_zero hι0 hr₀)) a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_pow, hι2, hr₀_sq,
          neg_one_mul] at hp1 hp2
        dsimp only [Bad, nz, d]
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_union, ← hp1, ← hp2]
        tauto
      have hdisj : Disjoint ({r₀, -r₀} : Finset F) {ι * r₀, -(ι * r₀)} := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        have hs1 : a ^ 2 = d := by
          rcases Finset.mem_insert.mp ha₁ with rfl | h
          · exact hr₀_sq
          · rw [Finset.mem_singleton.mp h, neg_sq]; exact hr₀_sq
        have hs2 : a ^ 2 = -d := by
          rcases Finset.mem_insert.mp ha₂ with rfl | h
          · rw [mul_pow, hι2, hr₀_sq, neg_one_mul]
          · rw [Finset.mem_singleton.mp h, neg_sq, mul_pow, hι2, hr₀_sq, neg_one_mul]
        exact mul_ne_zero h2ne0 hd0 (by linear_combination -hs1 + hs2)
      rw [hBunion, Finset.card_union_of_disjoint hdisj, hpair_card hr₀,
        hpair_card (mul_ne_zero hι0 hr₀)]
    have h4A : 4 * commonNeighborCard (paleySRGGraph F hq) u w = Aset.card := h4
    omega
  · intro u w hne hnadj
    have h4 := h4CN_eq hne
    have hA_eq : (nz.filter fun a => a ^ 2 ≠ w - u ∧ a ^ 2 ≠ -(w - u)) = nz := by
      refine Finset.filter_eq_self.mpr fun a ha => ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).left
      refine ⟨fun had => hnadj ⟨hne, a, ha0, had⟩, fun hand => hnadj ⟨hne, ι * a,
        mul_ne_zero hι0 ha0, by rw [mul_pow, hι2, hand, neg_one_mul, neg_neg]⟩⟩
    rw [hA_eq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at h4
    omega

/-! ### 3. Hoffman–Singleton (1960) Moore graph classification & `C_5`, Petersen, `HoSi` (`v=50`) -/

/-- `G` is a Moore graph of girth `5` and degree `k`: `2 ≤ k`, `k`-regular, `#V = k ^ 2 + 1`,
triangle-free (`CliqueFree 3`), and `C_4`-free (`commonNeighborCard G u w ≤ 1` for `u ≠ w`). -/
structure IsMooreGraphGirthFive {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  /-- Degree at least `2`. -/
  two_le : 2 ≤ k
  /-- Regularity of degree `k`. -/
  regular : G.IsRegularOfDegree k
  /-- Vertex count attains the diameter-`2` Moore bound `k ^ 2 + 1`. -/
  card_eq : Fintype.card V = k ^ 2 + 1
  /-- No triangles (`CliqueFree 3`). -/
  triangleFree : G.CliqueFree 3
  /-- No `4`-cycles (`commonNeighborCard G u w ≤ 1` for `u ≠ w`). -/
  c4Free : ∀ u w : V, u ≠ w → commonNeighborCard G u w ≤ 1

private theorem commonNeighborCard_adj_eq_zero_of_cliqueFree_three {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3) {u w : V}
    (hadj : G.Adj u w) : commonNeighborCard G u w = 0 := by
  classical
  unfold commonNeighborCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨huz, hwz⟩
  exact htri {u, w, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, huz, hwz⟩)

private theorem cliqueFree_three_of_adj_common_zero {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ u w : V, G.Adj u w → commonNeighborCard G u w = 0) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, w, z, hadj, huz, hwz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hc := h0 u w hadj
  unfold commonNeighborCard at hc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  exact hc (Finset.mem_univ z) ⟨huz, hwz⟩

/-- Equivalence between girth-`5` Moore graphs of degree `k` and `SRG(k ^ 2 + 1, k, 0, 1)` with
`2 ≤ k`. -/
theorem isMooreGraphGirthFive_iff_isStronglyRegular {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsMooreGraphGirthFive G k ↔ 2 ≤ k ∧ IsStronglyRegular G (k ^ 2 + 1) k 0 1 := by
  classical
  refine ⟨fun hG => ⟨hG.two_le, hG.card_eq, hG.regular,
      fun u w hadj => commonNeighborCard_adj_eq_zero_of_cliqueFree_three hG.triangleFree hadj,
      ?_⟩, ?_⟩
  · intro u w hne hnadj
    let N : Finset V := G.neighborFinset u
    let M : Finset V := (insert u N)ᶜ
    have hN : N.card = k := (G.card_neighborFinset_eq_degree u).trans (hG.regular u)
    have hM : M.card = k * (k - 1) := by
      rw [Finset.card_compl, hG.card_eq,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), hN]
      have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hG.two_le
      zify [hk1, show k + 1 ≤ k ^ 2 + 1 by nlinarith]
      ring
    have hwM : w ∈ M := by
      simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
        not_or]
      exact ⟨hne.symm, hnadj⟩
    have hsumL : ∑ x ∈ N, (G.neighborFinset x ∩ M).card = k * (k - 1) := by
      have hterm : ∀ x ∈ N, (G.neighborFinset x ∩ M).card = k - 1 := by
        intro x hx
        have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
        have heq : G.neighborFinset x ∩ M = (G.neighborFinset x).erase u := by
          ext z
          simp only [M, N, Finset.mem_inter, Finset.mem_compl, Finset.mem_insert,
            SimpleGraph.mem_neighborFinset, Finset.mem_erase, not_or]
          refine ⟨fun ⟨hzx, hzu, _⟩ => ⟨hzu, hzx⟩, fun ⟨hzu, hzx⟩ => ⟨hzx, hzu, fun huz => ?_⟩⟩
          exact hG.triangleFree {u, x, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hux, huz, hzx⟩)
        rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hux.symm),
          G.card_neighborFinset_eq_degree, hG.regular x]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hN, smul_eq_mul]
    have hsumR : ∑ y ∈ M, commonNeighborCard G u y = k * (k - 1) := by
      have hswap : ∑ y ∈ M, commonNeighborCard G u y =
          ∑ x ∈ N, (G.neighborFinset x ∩ M).card := by
        simp only [commonNeighborCard_eq_card_inter, Finset.card_eq_sum_ones]
        calc
          ∑ y ∈ M, ∑ x ∈ G.neighborFinset u ∩ G.neighborFinset y, 1
            = ∑ y ∈ M, ∑ x ∈ N, if G.Adj x y then 1 else 0 :=
              Finset.sum_congr rfl fun y _ => by
                rw [← Finset.sum_filter]; congr 1; ext x
                dsimp only [N]
                simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
                  G.adj_comm]
          _ = ∑ x ∈ N, ∑ y ∈ M, if G.Adj x y then 1 else 0 := Finset.sum_comm
          _ = ∑ x ∈ N, ∑ y ∈ G.neighborFinset x ∩ M, 1 :=
              Finset.sum_congr rfl fun x _ => by
                rw [← Finset.sum_filter]; congr 1; ext y
                simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
                  and_comm]
      exact hswap.trans hsumL
    have hle1 : ∀ y ∈ M, commonNeighborCard G u y ≤ 1 := by
      intro y hy
      simp only [M, Finset.mem_compl, Finset.mem_insert, not_or] at hy
      exact hG.c4Free u y (Ne.symm hy.left)
    by_contra hne1
    have hlt1 : commonNeighborCard G u w < 1 := lt_of_le_of_ne (hle1 w hwM) hne1
    have hlt_sum : ∑ y ∈ M, commonNeighborCard G u y < ∑ _y ∈ M, 1 :=
      Finset.sum_lt_sum hle1 ⟨w, hwM, hlt1⟩
    rw [hsumR, Finset.sum_const, hM, smul_eq_mul, mul_one] at hlt_sum
    exact lt_irrefl _ hlt_sum
  · rintro ⟨hk2, hSRG⟩
    refine ⟨hk2, hSRG.regular, hSRG.card_eq, cliqueFree_three_of_adj_common_zero hSRG.adj_common,
      fun u w hne => ?_⟩
    by_cases hadj : G.Adj u w
    · rw [hSRG.adj_common u w hadj]; exact Nat.zero_le 1
    · rw [hSRG.nonadj_common u w hne hadj]

/-- **Local characterization of girth-`5` Moore graphs:** a finite nonempty graph is a girth-`5`
Moore graph for some `k` iff it is triangle-free, has no universal vertex, and every two distinct
non-adjacent vertices have a unique common neighbor. -/
theorem exists_isMooreGraphGirthFive_iff_local {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ k : ℕ, IsMooreGraphGirthFive G k) ↔
      G.CliqueFree 3 ∧ (∀ u : V, ∃ w : V, w ≠ u ∧ ¬ G.Adj u w) ∧
        ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hG⟩
    obtain ⟨hk2, hSRG⟩ := (isMooreGraphGirthFive_iff_isStronglyRegular G k).mp hG
    refine ⟨hG.triangleFree, fun u => ?_, hSRG.nonadj_common⟩
    have hcard_lt : (insert u (G.neighborFinset u)).card < Fintype.card V := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
        G.card_neighborFinset_eq_degree, hG.regular u, hG.card_eq]
      nlinarith
    have hpos : 0 < ((insert u (G.neighborFinset u))ᶜ).card := by
      rw [Finset.card_compl]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hw
    exact ⟨w, hw.left, hw.right⟩
  · rintro ⟨htri, hnonuniv, hmu⟩
    have hdeg_nonadj_le : ∀ {u w : V}, u ≠ w → ¬ G.Adj u w → G.degree u ≤ G.degree w := by
      intro u w hne hnadj
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hmu u w hne hnadj)
      have hz_mem : z ∈ Finset.univ.filter fun y => G.Adj u y ∧ G.Adj w y := by
        rw [hz]; exact Finset.mem_singleton_self z
      obtain ⟨_, huz, hwz⟩ := Finset.mem_filter.mp hz_mem
      have hz_uniq : ∀ y : V, G.Adj u y → G.Adj w y → y = z := fun y huy hwy => by
        have hy : y ∈ ({z} : Finset V) := hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy, hwy⟩
        exact Finset.mem_singleton.mp hy
      have hinj_ex : ∀ x ∈ (G.neighborFinset u).erase z,
          ∃ y ∈ (G.neighborFinset w).erase z, G.Adj x y := by
        intro x hx
        obtain ⟨hxz, hux⟩ := Finset.mem_erase.mp hx
        rw [SimpleGraph.mem_neighborFinset] at hux
        have hxw_ne : x ≠ w := fun h => hnadj (h ▸ hux)
        have hxw_nadj : ¬ G.Adj x w := fun h => hxz (hz_uniq x hux h.symm)
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hmu x w hxw_ne hxw_nadj)
        have hy_mem : y ∈ Finset.univ.filter fun t => G.Adj x t ∧ G.Adj w t := by
          rw [hy]; exact Finset.mem_singleton_self y
        obtain ⟨_, hxy, hwy⟩ := Finset.mem_filter.mp hy_mem
        have hyz : y ≠ z := fun hy_eq => by
          subst hy_eq
          exact htri {u, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hux, huz, hxy⟩)
        exact ⟨y, Finset.mem_erase.mpr ⟨hyz, (G.mem_neighborFinset w y).mpr hwy⟩, hxy⟩
      choose f hf_mem hf_adj using fun x (hx : x ∈ (G.neighborFinset u).erase z) => hinj_ex x hx
      let g : V → V := fun x => if hx : x ∈ (G.neighborFinset u).erase z then f x hx else z
      have hg_maps :
          Set.MapsTo g ((G.neighborFinset u).erase z) ((G.neighborFinset w).erase z) := by
        intro x hx
        rw [Finset.mem_coe] at hx ⊢
        dsimp only [g]
        simpa only [hx, ↓reduceDIte] using hf_mem x hx
      have hg_inj : Set.InjOn g ((G.neighborFinset u).erase z) := by
        intro x₁ hx₁ x₂ hx₂ hg_eq
        simp only [Finset.mem_coe] at hx₁ hx₂
        dsimp only [g] at hg_eq
        simp only [hx₁, hx₂, ↓reduceDIte] at hg_eq
        let y := f x₁ hx₁
        have hy_w : y ∈ (G.neighborFinset w).erase z := hf_mem x₁ hx₁
        obtain ⟨hyz, hwy⟩ := Finset.mem_erase.mp hy_w
        rw [SimpleGraph.mem_neighborFinset] at hwy
        have huy_ne : u ≠ y := fun h => hnadj (h ▸ hwy).symm
        have huy_nadj : ¬ G.Adj u y := fun h => hyz (hz_uniq y h hwy)
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hmu u y huy_ne huy_nadj)
        have hx₁_c : x₁ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (G.mem_neighborFinset u x₁).mp (Finset.mem_of_mem_erase hx₁),
            (hf_adj x₁ hx₁).symm⟩
        have hx₂_c : x₂ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (G.mem_neighborFinset u x₂).mp (Finset.mem_of_mem_erase hx₂),
            (hg_eq ▸ hf_adj x₂ hx₂).symm⟩
        exact (Finset.mem_singleton.mp hx₁_c).trans (Finset.mem_singleton.mp hx₂_c).symm
      have hcard_le := Finset.card_le_card_of_injOn g hg_maps hg_inj
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u z).mpr huz),
        Finset.card_erase_of_mem ((G.mem_neighborFinset w z).mpr hwz),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard_le
      have hdu_pos : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset u z).mpr huz⟩
      have hdw_pos : 1 ≤ G.degree w := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset w z).mpr hwz⟩
      have hsub_le : G.degree u - 1 ≤ G.degree w - 1 := hcard_le
      omega
    have hdeg_nonadj : ∀ {u w : V}, u ≠ w → ¬ G.Adj u w → G.degree u = G.degree w :=
      fun hne hnadj => le_antisymm (hdeg_nonadj_le hne hnadj)
        (hdeg_nonadj_le hne.symm fun h => hnadj h.symm)
    have hdeg_adj_two : ∀ {u w : V}, G.Adj u w → G.degree u ≠ G.degree w → G.degree u = 2 := by
      intro u w hadj hne_deg
      obtain ⟨a₀, ha₀_ne, ha₀_nadj⟩ := hnonuniv u
      obtain ⟨b₀, hb₀_ne, hb₀_nadj⟩ := hnonuniv w
      have hb_adj_u : ∀ b : V, b ≠ w → ¬ G.Adj w b → G.Adj u b := by
        intro b hb_ne hb_nadj
        have hdb : G.degree b = G.degree w := hdeg_nonadj hb_ne fun h => hb_nadj h.symm
        have hbu : b ≠ u := fun h => hb_nadj (h ▸ hadj.symm)
        by_contra hnub
        exact hne_deg ((hdeg_nonadj hbu fun h => hnub h.symm).symm.trans hdb)
      have hab_adj : ∀ a b : V, a ≠ u → ¬ G.Adj u a → b ≠ w → ¬ G.Adj w b → G.Adj a b := by
        intro a b ha_ne ha_nadj hb_ne hb_nadj
        have hda : G.degree a = G.degree u := hdeg_nonadj ha_ne fun h => ha_nadj h.symm
        have hdb : G.degree b = G.degree w := hdeg_nonadj hb_ne fun h => hb_nadj h.symm
        have hab_ne : a ≠ b := fun h => by
          have h_eq : G.degree a = G.degree b := by rw [h]
          exact hne_deg (hda.symm.trans (h_eq.trans hdb))
        by_contra hnab
        exact hne_deg (hda.symm.trans ((hdeg_nonadj hab_ne hnab).trans hdb))
      have hBw_eq : (G.neighborFinset u).erase w = {b₀} := by
        ext b
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun ⟨hbw, hub⟩ => ?_, fun hb_eq => ?_⟩
        · have hnwb : ¬ G.Adj w b := fun hwb =>
            htri {u, w, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, hub, hwb⟩)
          by_contra hbb₀
          have hnb_b₀ : ¬ G.Adj b b₀ := fun hbb =>
            htri {u, b, b₀} (SimpleGraph.is3Clique_triple_iff.mpr
              ⟨hub, hb_adj_u b₀ hb₀_ne hb₀_nadj, hbb⟩)
          have hc1 := hmu b b₀ hbb₀ hnb_b₀
          have hsub2 : ({u, a₀} : Finset V) ⊆
              Finset.univ.filter fun z => G.Adj b z ∧ G.Adj b₀ z := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hub.symm, (hb_adj_u b₀ hb₀_ne hb₀_nadj).symm⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hab_adj a₀ b ha₀_ne ha₀_nadj hbw hnwb).symm,
                (hab_adj a₀ b₀ ha₀_ne ha₀_nadj hb₀_ne hb₀_nadj).symm⟩
          have hle2 := Finset.card_le_card hsub2
          rw [Finset.card_pair ha₀_ne.symm] at hle2
          unfold commonNeighborCard at hc1
          omega
        · rw [hb_eq]
          exact ⟨hb₀_ne, hb_adj_u b₀ hb₀_ne hb₀_nadj⟩
      have hc := congrArg Finset.card hBw_eq
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr hadj),
        G.card_neighborFinset_eq_degree, Finset.card_singleton] at hc
      have hpos : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
      omega
    have hdeg_all : ∀ u w : V, G.degree u = G.degree w := by
      intro u w
      by_cases huw : u = w
      · rw [huw]
      · by_cases hadj : G.Adj u w
        · by_contra hne_deg
          exact hne_deg ((hdeg_adj_two hadj hne_deg).trans
            (hdeg_adj_two hadj.symm (Ne.symm hne_deg)).symm)
        · exact hdeg_nonadj huw hadj
    obtain ⟨u₀⟩ := ‹Nonempty V›
    let k := G.degree u₀
    have hreg : G.IsRegularOfDegree k := fun v => hdeg_all v u₀
    obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := hnonuniv u₀
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (hmu u₀ w₀ hw₀_ne.symm hw₀_nadj)
    have hz₀_mem : z₀ ∈ Finset.univ.filter fun z => G.Adj u₀ z ∧ G.Adj w₀ z := by
      rw [hz₀]; exact Finset.mem_singleton_self z₀
    obtain ⟨_, hu₀z₀, _⟩ := Finset.mem_filter.mp hz₀_mem
    have hk1 : 1 ≤ k := by
      rw [← hreg u₀, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z₀, (G.mem_neighborFinset u₀ z₀).mpr hu₀z₀⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hk_eq1 : k = 1 := by omega
      have hnb_u₀ : G.neighborFinset u₀ = {z₀} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr
          ⟨(G.mem_neighborFinset u₀ z₀).mpr hu₀z₀, fun x hx => ?_⟩
        have hc : (G.neighborFinset u₀).card = 1 := by
          rw [G.card_neighborFinset_eq_degree, hreg u₀, hk_eq1]
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc
        have hx_c : x = c := Finset.mem_singleton.mp (hc_eq ▸ hx)
        have hz_c : z₀ = c :=
          Finset.mem_singleton.mp (hc_eq ▸ (G.mem_neighborFinset u₀ z₀).mpr hu₀z₀)
        exact hx_c.trans hz_c.symm
      obtain ⟨y, hy_ne, hy_nadj⟩ := hnonuniv z₀
      have hy_ne_u₀ : u₀ ≠ y := fun h => hy_nadj (h ▸ hu₀z₀.symm)
      have hnadj_u₀y : ¬ G.Adj u₀ y := fun h => by
        have hy_in : y ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ y).mpr h
        rw [hnb_u₀, Finset.mem_singleton] at hy_in
        exact hy_ne hy_in
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hmu u₀ y hy_ne_u₀ hnadj_u₀y)
      have hx_mem : x ∈ Finset.univ.filter fun t => G.Adj u₀ t ∧ G.Adj y t := by
        rw [hx]; exact Finset.mem_singleton_self x
      obtain ⟨_, hu₀x, hyx⟩ := Finset.mem_filter.mp hx_mem
      have hx_eq : x = z₀ :=
        Finset.mem_singleton.mp (hnb_u₀ ▸ (G.mem_neighborFinset u₀ x).mpr hu₀x)
      exact hy_nadj (hx_eq ▸ hyx.symm)
    have hkv : k + 1 < Fintype.card V := by
      have hw₀_not : w₀ ∉ insert u₀ (G.neighborFinset u₀) := by
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
        exact ⟨hw₀_ne, hw₀_nadj⟩
      have hsub : insert w₀ (insert u₀ (G.neighborFinset u₀)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw₀_not,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u₀),
        G.card_neighborFinset_eq_degree, hreg u₀, Finset.card_univ] at hle
      omega
    have hSRG0 : IsStronglyRegular G (Fintype.card V) k 0 1 :=
      ⟨rfl, hreg, fun u w hadj => commonNeighborCard_adj_eq_zero_of_cliqueFree_three htri hadj,
        hmu⟩
    obtain ⟨_, hrect, _, _, _⟩ := hSRG0.degree_mul_eq_and_compl hk1 hkv
    have hcard_eq : Fintype.card V = k ^ 2 + 1 := by
      have hr : k * (k - 1) = Fintype.card V - (k + 1) := by
        rw [← Nat.sub_sub]
        simpa only [Nat.sub_zero, mul_one] using hrect
      have hk_le : k + 1 ≤ Fintype.card V := by omega
      zify [hk1, hk_le] at hr
      have hr' : (Fintype.card V : ℤ) = (k : ℤ) ^ 2 + 1 := by linear_combination -hr
      exact_mod_cast hr'
    exact ⟨k, (isMooreGraphGirthFive_iff_isStronglyRegular G k).mpr
      ⟨hk2, hcard_eq ▸ hSRG0⟩⟩

/-- **Hoffman–Singleton Theorem (1960):** every girth-`5` Moore graph of degree `k` has
`k ∈ {2, 3, 7, 57}` (`#V ∈ {5, 10, 50, 3250}`; existence at `k = 57` remains open). -/
theorem hoffman_singleton_classification {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsMooreGraphGirthFive G k) :
    (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57) ∧
      (Fintype.card V = 5 ∨ Fintype.card V = 10 ∨ Fintype.card V = 50 ∨ Fintype.card V = 3250) := by
  obtain ⟨hk2, hSRG⟩ := (isMooreGraphGirthFive_iff_isStronglyRegular G k).mp hG
  have hk1 : 1 ≤ k := by omega
  have hkv : k + 1 < k ^ 2 + 1 := by nlinarith
  obtain ⟨_, hcases⟩ := hSRG.rationality_and_multiplicity_integrality hk1 hkv (by decide)
  have hk_vals : k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
    rcases hcases with ⟨_, _, _, hk_eq, _⟩ | ⟨d, mp, mm, hd1, _, _, hdsq, _, htr⟩
    · exact Or.inl hk_eq
    · have hdsq' : (d : ℤ) ^ 2 = 4 * (k : ℤ) - 3 := by
        simp only [srgDiscriminant, Nat.cast_zero, Nat.cast_one] at hdsq
        linarith
      have htr' : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = (k : ℤ) ^ 2 - 2 * (k : ℤ) := by
        simp only [srgTraceOrth, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
          Nat.cast_pow] at htr
        linarith
      have hd_dvd : (d : ℤ) ∣ 15 := by
        have h16 : (d : ℤ) * (16 * ((mp : ℤ) - (mm : ℤ)) - ((d : ℤ) ^ 3 - 2 * (d : ℤ))) =
            -15 := by
          linear_combination 16 * htr' - ((d : ℤ) ^ 2 + 4 * (k : ℤ) - 5) * hdsq'
        exact ⟨-(16 * ((mp : ℤ) - (mm : ℤ)) - ((d : ℤ) ^ 3 - 2 * (d : ℤ))),
          by linear_combination h16⟩
      have hd_nat : d ∣ 15 := Int.natCast_dvd_natCast.mp hd_dvd
      have hd_le : d ≤ 15 := Nat.le_of_dvd (by decide) hd_nat
      interval_cases d <;> omega
  refine ⟨hk_vals, ?_⟩
  rcases hk_vals with rfl | rfl | rfl | rfl <;> simp only [hG.card_eq] <;> decide

/-- The `5`-cycle `C_5` realizes the `k = 2, #V = 5` girth-`5` Moore graph. -/
theorem isMooreGraphGirthFive_cycleGraph_five :
    IsMooreGraphGirthFive (SimpleGraph.cycleGraph 5) 2 := by
  refine (isMooreGraphGirthFive_iff_isStronglyRegular (SimpleGraph.cycleGraph 5) 2).mpr
    ⟨by decide, rfl, ?_, ?_, ?_⟩
  · intro v; revert v; decide
  · intro u w; revert u w; decide
  · intro u w; revert u w; decide

/-- Vertex type `{S : Finset (Fin 5) // S.card = 2}` of the Kneser Petersen graph (`#V = 10`). -/
abbrev PetersenMooreVertex : Type := {S : Finset (Fin 5) // S.card = 2}

/-- The Petersen graph `KG(5, 2)` on `2`-subsets of `Fin 5`, adjacent iff disjoint. -/
@[expose] def petersenMooreGraph : SimpleGraph PetersenMooreVertex where
  Adj A B := Disjoint A.val B.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by
    have h0 : A.val = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp h
    have hc := A.property
    rw [h0, Finset.card_empty] at hc
    exact absurd hc (by decide)⟩

/-- Computable decidable adjacency for `petersenMooreGraph`. -/
instance instDecidableRelPetersenMooreGraphAdj : DecidableRel petersenMooreGraph.Adj :=
  fun A B => inferInstanceAs (Decidable (Disjoint A.val B.val))

/-- `petersenMooreGraph` realizes the `k = 3, #V = 10, #E = 15` girth-`5` Moore graph. -/
theorem isMooreGraphGirthFive_petersenMooreGraph :
    IsMooreGraphGirthFive petersenMooreGraph 3 ∧
      petersenMooreGraph.edgeFinset.card = 15 := by
  have hcard : Fintype.card PetersenMooreVertex = 10 := by
    have heq : Fintype.card PetersenMooreVertex =
        ((Finset.univ : Finset (Fin 5)).powersetCard 2).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun A => ⟨A.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.property⟩⟩
          invFun := fun B => ⟨B.val, (Finset.mem_powersetCard.mp B.property).right⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hreg : petersenMooreGraph.IsRegularOfDegree 3 := by
    intro A
    have hbij : (petersenMooreGraph.neighborFinset A).card =
        ((A.valᶜ).powersetCard 2).card := by
      refine Finset.card_bij (fun B _ => B.val) ?_ ?_ ?_
      · intro B hB
        rw [SimpleGraph.mem_neighborFinset] at hB
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_compl_iff_disjoint_left.mpr hB, B.property⟩
      · intro B₁ _ B₂ _ hval
        exact Subtype.ext hval
      · intro S hS
        obtain ⟨hsub, hsc⟩ := Finset.mem_powersetCard.mp hS
        exact ⟨⟨S, hsc⟩,
          (petersenMooreGraph.mem_neighborFinset A ⟨S, hsc⟩).mpr
            (Finset.subset_compl_iff_disjoint_left.mp hsub), rfl⟩
    rw [← petersenMooreGraph.card_neighborFinset_eq_degree, hbij, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin, A.property]
    decide
  have hSRG : IsStronglyRegular petersenMooreGraph 10 3 0 1 := by
    refine ⟨hcard, hreg, ?_, ?_⟩
    · intro A B hadj
      unfold commonNeighborCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C _ ⟨hAC, hBC⟩
      have hu : (A.val ∪ B.val ∪ C.val).card = 6 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
          Finset.card_union_of_disjoint hadj, A.property, B.property, C.property]
      have hle : (A.val ∪ B.val ∪ C.val).card ≤ 5 :=
        (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin 5)
      omega
    · intro A B hne hnadj
      have hne_val : A.val ≠ B.val := fun h => hne (Subtype.ext h)
      have hinter_pos : 0 < (A.val ∩ B.val).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnadj)
      have hinter_lt : (A.val ∩ B.val).card < 2 := by
        by_contra hge
        have heq_inter : A.val ∩ B.val = A.val :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [A.property]; omega)
        have hsub : A.val ⊆ B.val := heq_inter ▸ Finset.inter_subset_right
        have heq_AB : A.val = B.val :=
          Finset.eq_of_subset_of_card_le hsub (by rw [A.property, B.property])
        exact hne_val heq_AB
      have hunion_card : (A.val ∪ B.val).card = 3 := by
        have hie := Finset.card_union_add_card_inter A.val B.val
        rw [A.property, B.property] at hie
        omega
      let C₀ : Finset (Fin 5) := (A.val ∪ B.val)ᶜ
      have hC₀_card : C₀.card = 2 := by
        rw [Finset.card_compl, Fintype.card_fin, hunion_card]
      have hfilt : (Finset.univ.filter fun C : PetersenMooreVertex =>
          petersenMooreGraph.Adj A C ∧ petersenMooreGraph.Adj B C) = {⟨C₀, hC₀_card⟩} := by
        ext C
        rw [Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff]
        dsimp only [petersenMooreGraph]
        refine ⟨fun ⟨_, hAC, hBC⟩ => ?_, fun hC => ⟨Finset.mem_univ _, ?_⟩⟩
        · have hsub : C.val ⊆ C₀ :=
            Finset.subset_compl_iff_disjoint_left.mpr (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hC₀_card, C.property])
        · rw [hC]
          exact Finset.disjoint_union_left.mp
            (Finset.subset_compl_iff_disjoint_left.mp (Finset.Subset.refl C₀))
      unfold commonNeighborCard
      rw [hfilt, Finset.card_singleton]
  have hmoore : IsMooreGraphGirthFive petersenMooreGraph 3 :=
    (isMooreGraphGirthFive_iff_isStronglyRegular petersenMooreGraph 3).mpr ⟨by decide, hSRG⟩
  refine ⟨hmoore, ?_⟩
  have hdeg_sum := petersenMooreGraph.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hdeg_sum
  omega

/-- Vertex type `(ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)` (`#V = 50`) of the Hoffman–Singleton
graph. -/
abbrev HoffmanSingletonVertex : Type :=
  (ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)

/-- Boolean adjacency predicate of Robertson's pentagon–pentagram Hoffman–Singleton graph. -/
@[expose] def hoffmanSingletonAdj : HoffmanSingletonVertex → HoffmanSingletonVertex → Bool
  | .inl p, .inl q => decide (p.fst = q.fst ∧ (q.snd - p.snd = 1 ∨ p.snd - q.snd = 1))
  | .inr p, .inr q => decide (p.fst = q.fst ∧ (q.snd - p.snd = 2 ∨ p.snd - q.snd = 2))
  | .inl p, .inr q => decide (q.snd = p.fst * q.fst + p.snd)
  | .inr q, .inl p => decide (q.snd = p.fst * q.fst + p.snd)

/-- The `50`-vertex, `7`-regular, `175`-edge Hoffman–Singleton graph. -/
@[expose] def hoffmanSingletonGraph : SimpleGraph HoffmanSingletonVertex where
  Adj u w := hoffmanSingletonAdj u w = true
  symm := ⟨fun u w h => by
    cases u <;> cases w <;>
      simpa only [hoffmanSingletonAdj, decide_eq_true_eq, eq_comm, or_comm] using h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl p =>
      simp only [hoffmanSingletonAdj, decide_eq_true_eq, sub_self] at h
      exact absurd h.right (by decide)
    | inr q =>
      simp only [hoffmanSingletonAdj, decide_eq_true_eq, sub_self] at h
      exact absurd h.right (by decide)⟩

/-- Computable decidable adjacency for `hoffmanSingletonGraph`. -/
instance instDecidableRelHoffmanSingletonGraphAdj : DecidableRel hoffmanSingletonGraph.Adj :=
  fun u w => inferInstanceAs (Decidable (hoffmanSingletonAdj u w = true))

private theorem IsStronglyRegular.edist_le_two_of_pos_mu {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hmu : 1 ≤ mu) (u w : V) :
    G.edist u w ≤ 2 := by
  classical
  by_cases huw : u = w
  · subst huw; simp only [SimpleGraph.edist_self, zero_le]
  · by_cases hadj : G.Adj u w
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; exact by decide
    · have hc : 0 < commonNeighborCard G u w := by
        rw [hG.nonadj_common u w huw hadj]; exact hmu
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hc
      obtain ⟨_, huz, hwz⟩ := Finset.mem_filter.mp hz
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons huz
        (SimpleGraph.Walk.cons hwz.symm SimpleGraph.Walk.nil))).trans_eq
          (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; rfl)

/-- `hoffmanSingletonGraph` is a girth-`5` Moore graph of degree `7` (`#V = 50, #E = 175`,
`SRG(50, 7, 0, 1)`, diameter `2`), proved by `ZMod 5` linear algebra. -/
theorem isMooreGraphGirthFive_hoffmanSingletonGraph :
    IsMooreGraphGirthFive hoffmanSingletonGraph 7 ∧
      IsStronglyRegular hoffmanSingletonGraph 50 7 0 1 ∧
      hoffmanSingletonGraph.edgeFinset.card = 175 ∧
      ∀ u w : HoffmanSingletonVertex, hoffmanSingletonGraph.edist u w ≤ 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Fintype.card HoffmanSingletonVertex = 50 := by
    rw [Fintype.card_sum, Fintype.card_prod, ZMod.card 5]
  have hsum_card : ∀ (P : HoffmanSingletonVertex → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => P (.inl p)).card +
        (Finset.univ.filter fun q : ZMod 5 × ZMod 5 => P (.inr q)).card := by
    intro P _
    have h1 : (Finset.univ.filter P).card = ∑ x : HoffmanSingletonVertex, if P x then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have h2 : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => P (.inl p)).card =
        ∑ p : ZMod 5 × ZMod 5, if P (.inl p) then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have h3 : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 => P (.inr q)).card =
        ∑ q : ZMod 5 × ZMod 5, if P (.inr q) then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    rw [h1, h2, h3]
    exact Fintype.sum_sum_type fun x => if P x then 1 else 0
  have h1_ne0 : (1 : ZMod 5) ≠ 0 := one_ne_zero
  have h2_ne0 : (2 : ZMod 5) ≠ 0 := by decide +revert
  have hpent_deg : ∀ c j : ZMod 5, c ≠ 0 →
      (Finset.univ.filter fun j' : ZMod 5 => j' - j = c ∨ j - j' = c).card = 2 := by
    decide +revert
  have hpent_cn : ∀ c j₁ j₂ : ZMod 5, c ≠ 0 → j₁ ≠ j₂ →
      (Finset.univ.filter fun j : ZMod 5 =>
        (j - j₁ = c ∨ j₁ - j = c) ∧ (j - j₂ = c ∨ j₂ - j = c)).card =
        if (j₂ - j₁ = c ∨ j₁ - j₂ = c) then 0 else 1 := by
    decide +revert
  have hcross_cn : ∀ δ : ZMod 5,
      (if (δ = 1 ∨ -δ = 1) then 1 else 0) + (if (-δ = 2 ∨ δ = 2) then 1 else 0) =
        if δ = 0 then 0 else 1 := by
    decide +revert
  have hpair_fst' : ∀ (i₀ : ZMod 5) (Q : ZMod 5 → Prop) [DecidablePred Q],
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => i₀ = p.fst ∧ Q p.snd).card =
        (Finset.univ.filter Q).card := by
    intro i₀ Q _
    refine Finset.card_bij (fun p _ => p.snd) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).right.right⟩
    · intro p₁ hp₁ p₂ hp₂ hs
      have h1 := (Finset.mem_filter.mp hp₁).right.left
      have h2 := (Finset.mem_filter.mp hp₂).right.left
      exact Prod.ext (h1.symm.trans h2) hs
    · intro x hx
      exact ⟨(i₀, x), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hx).right⟩, rfl⟩
  have hgraph_fn : ∀ f : ZMod 5 → ZMod 5,
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.snd = f p.fst).card = 5 := by
    intro f
    have hc : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.snd = f p.fst).card =
        (Finset.univ : Finset (ZMod 5)).card := by
      refine Finset.card_bij (fun p _ => p.fst) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hf_eq
        have h1 := (Finset.mem_filter.mp hp₁).right
        have h2 := (Finset.mem_filter.mp hp₂).right
        exact Prod.ext hf_eq (h1.trans (by rw [hf_eq, ← h2]))
      · intro x _
        exact ⟨(x, f x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hc, Finset.card_univ, ZMod.card 5]
  have hreg : hoffmanSingletonGraph.IsRegularOfDegree 7 := by
    intro u
    rw [← hoffmanSingletonGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, hsum_card]
    cases u with
    | inl p =>
      simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
      rw [hpair_fst' p.fst (fun j' => j' - p.snd = 1 ∨ p.snd - j' = 1),
        hpent_deg 1 p.snd h1_ne0, hgraph_fn (fun a => p.fst * a + p.snd)]
    | inr q =>
      simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
      have heq_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => q.snd = p.fst * q.fst + p.snd) =
          Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.snd = q.snd - p.fst * q.fst := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
      rw [heq_inl, hgraph_fn (fun i => q.snd - i * q.fst),
        hpair_fst' q.fst (fun b' => b' - q.snd = 2 ∨ q.snd - b' = 2),
        hpent_deg 2 q.snd h2_ne0]
  have hcn_formula : ∀ u w : HoffmanSingletonVertex, u ≠ w →
      commonNeighborCard hoffmanSingletonGraph u w =
        if hoffmanSingletonGraph.Adj u w then 0 else 1 := by
    have hstep_eq_card : ∀ (x₀ y₀ y₁ c : ZMod 5),
        (Finset.univ.filter fun r : ZMod 5 × ZMod 5 =>
          (x₀ = r.fst ∧ (r.snd - y₀ = c ∨ y₀ - r.snd = c)) ∧ r.snd = y₁).card =
          if (y₁ - y₀ = c ∨ y₀ - y₁ = c) then 1 else 0 := by
      intro x₀ y₀ y₁ c
      split_ifs with hc
      · refine Finset.card_eq_one.mpr ⟨(x₀, y₁), ?_⟩
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨⟨hf, _⟩, hs⟩ => ⟨hf.symm, hs⟩,
          fun ⟨hf, hs⟩ => by rw [hf, hs]; exact ⟨⟨rfl, hc⟩, rfl⟩⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ ⟨⟨_, hst⟩, hs⟩
        rw [hs] at hst
        exact hc hst
    have hsame_fst_step : ∀ (c : ZMod 5) (p₁ p₂ : ZMod 5 × ZMod 5), p₁.fst = p₂.fst →
        (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
          (p₁.fst = p.fst ∧ (p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c)) ∧
            (p₂.fst = p.fst ∧ (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c))).card =
          (Finset.univ.filter fun x : ZMod 5 =>
            (x - p₁.snd = c ∨ p₁.snd - x = c) ∧ (x - p₂.snd = c ∨ p₂.snd - x = c)).card := by
      intro c p₁ p₂ hfst
      have heq_f : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
          (p₁.fst = p.fst ∧ (p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c)) ∧
            (p₂.fst = p.fst ∧ (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c))) =
          Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
            p₁.fst = p.fst ∧ ((p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c) ∧
              (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c)) := by
        ext p
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun ⟨h0, ⟨h1, h2⟩, ⟨_, h4⟩⟩ => ⟨h0, h1, h2, h4⟩,
          fun ⟨h0, h1, h2, h4⟩ => ⟨h0, ⟨h1, h2⟩, ⟨hfst ▸ h1, h4⟩⟩⟩
      rw [heq_f, hpair_fst' p₁.fst (fun x => (x - p₁.snd = c ∨ p₁.snd - x = c) ∧
        (x - p₂.snd = c ∨ p₂.snd - x = c))]
    have hdiff_fst_zero : ∀ (c : ZMod 5) (p₁ p₂ : ZMod 5 × ZMod 5), p₁.fst ≠ p₂.fst →
        (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
          (p₁.fst = p.fst ∧ (p.snd - p₁.snd = c ∨ p₁.snd - p.snd = c)) ∧
            (p₂.fst = p.fst ∧ (p.snd - p₂.snd = c ∨ p₂.snd - p.snd = c))).card = 0 := by
      intro c p₁ p₂ hfst
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hfst (h1.trans h2.symm)
    have htwo_lines_card : ∀ (m₁ b₁ m₂ b₂ : ZMod 5), m₁ ≠ m₂ →
        (Finset.univ.filter fun r : ZMod 5 × ZMod 5 =>
          r.snd = m₁ * r.fst + b₁ ∧ r.snd = m₂ * r.fst + b₂).card = 1 := by
      intro m₁ b₁ m₂ b₂ hm
      let x₀ : ZMod 5 := (m₁ - m₂)⁻¹ * (b₂ - b₁)
      have hdiff0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
      refine Finset.card_eq_one.mpr ⟨(x₀, m₁ * x₀ + b₁), ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hr1, hr2⟩ => ?_⟩
      · have hx : (m₁ - m₂) * r.fst = b₂ - b₁ := by linear_combination -h1 + h2
        have hrx : r.fst = x₀ := by dsimp only [x₀]; rw [← hx, inv_mul_cancel_left₀ hdiff0]
        exact ⟨hrx, by rw [← hrx]; exact h1⟩
      · rw [hr1, hr2]
        refine ⟨rfl, ?_⟩
        dsimp only [x₀]
        field_simp [hdiff0]
        ring
    have hinl_inr : ∀ p q : ZMod 5 × ZMod 5,
        commonNeighborCard hoffmanSingletonGraph (.inl p) (.inr q) =
          if hoffmanSingletonGraph.Adj (.inl p) (.inr q) then 0 else 1 := by
      intro p q
      unfold commonNeighborCard
      rw [hsum_card]
      simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
      let δ : ZMod 5 := q.snd - (p.fst * q.fst + p.snd)
      have hc1 : (Finset.univ.filter fun p' : ZMod 5 × ZMod 5 =>
          (p.fst = p'.fst ∧ (p'.snd - p.snd = 1 ∨ p.snd - p'.snd = 1)) ∧
            q.snd = p'.fst * q.fst + p'.snd).card = if (δ = 1 ∨ -δ = 1) then 1 else 0 := by
        have hf1 : (Finset.univ.filter fun p' : ZMod 5 × ZMod 5 =>
            (p.fst = p'.fst ∧ (p'.snd - p.snd = 1 ∨ p.snd - p'.snd = 1)) ∧
              q.snd = p'.fst * q.fst + p'.snd) =
            Finset.univ.filter fun p' : ZMod 5 × ZMod 5 =>
              (p.fst = p'.fst ∧ (p'.snd - p.snd = 1 ∨ p.snd - p'.snd = 1)) ∧
                p'.snd = p.snd + δ := by
          ext p'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨hf, hs⟩, hq⟩ =>
              ⟨⟨hf, hs⟩, by rw [← hf] at hq; dsimp only [δ]; linear_combination -hq⟩,
            fun ⟨⟨hf, hs⟩, hq⟩ => ⟨⟨hf, hs⟩, by rw [← hf, hq]; dsimp only [δ]; ring⟩⟩
        have hd1 : p.snd + δ - p.snd = δ := by ring
        have hd2 : p.snd - (p.snd + δ) = -δ := by ring
        rw [hf1, hstep_eq_card p.fst p.snd (p.snd + δ) 1, hd1, hd2]
      have hc2 : (Finset.univ.filter fun q' : ZMod 5 × ZMod 5 =>
          q'.snd = p.fst * q'.fst + p.snd ∧
            (q.fst = q'.fst ∧ (q'.snd - q.snd = 2 ∨ q.snd - q'.snd = 2))).card =
          if (-δ = 2 ∨ δ = 2) then 1 else 0 := by
        have hf2 : (Finset.univ.filter fun q' : ZMod 5 × ZMod 5 =>
            q'.snd = p.fst * q'.fst + p.snd ∧
              (q.fst = q'.fst ∧ (q'.snd - q.snd = 2 ∨ q.snd - q'.snd = 2))) =
            Finset.univ.filter fun q' : ZMod 5 × ZMod 5 =>
              (q.fst = q'.fst ∧ (q'.snd - q.snd = 2 ∨ q.snd - q'.snd = 2)) ∧
                q'.snd = q.snd - δ := by
          ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hq, hf, hs⟩ =>
              ⟨⟨hf, hs⟩, by rw [← hf] at hq; dsimp only [δ]; linear_combination hq⟩,
            fun ⟨⟨hf, hs⟩, hq⟩ => ⟨by rw [← hf, hq]; dsimp only [δ]; ring, hf, hs⟩⟩
        have hd1 : q.snd - δ - q.snd = -δ := by ring
        have hd2 : q.snd - (q.snd - δ) = δ := by ring
        rw [hf2, hstep_eq_card q.fst q.snd (q.snd - δ) 2, hd1, hd2]
      rw [hc1, hc2, hcross_cn δ]
      have hδ0 : δ = 0 ↔ q.snd = p.fst * q.fst + p.snd :=
        ⟨fun h => by dsimp only [δ] at h; linear_combination h,
          fun h => by dsimp only [δ]; linear_combination h⟩
      by_cases h : q.snd = p.fst * q.fst + p.snd
      · simp only [h, hδ0.mpr h, ↓reduceIte]
      · have hn0 : δ ≠ 0 := fun hc => h (hδ0.mp hc)
        simp only [h, hn0, ↓reduceIte]
    intro u w hne
    cases u with
    | inl p₁ =>
      cases w with
      | inl p₂ =>
        unfold commonNeighborCard
        rw [hsum_card]
        simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
        by_cases hfst : p₁.fst = p₂.fst
        · have hsnd_ne : p₁.snd ≠ p₂.snd := fun hs => hne (congrArg Sum.inl (Prod.ext hfst hs))
          have hc_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
              (p₁.fst = p.fst ∧ (p.snd - p₁.snd = 1 ∨ p₁.snd - p.snd = 1)) ∧
                (p₂.fst = p.fst ∧ (p.snd - p₂.snd = 1 ∨ p₂.snd - p.snd = 1))).card =
              if (p₂.snd - p₁.snd = 1 ∨ p₁.snd - p₂.snd = 1) then 0 else 1 := by
            rw [hsame_fst_step 1 p₁ p₂ hfst, hpent_cn 1 p₁.snd p₂.snd h1_ne0 hsnd_ne]
          have hc_inr : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 =>
              q.snd = p₁.fst * q.fst + p₁.snd ∧ q.snd = p₂.fst * q.fst + p₂.snd).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro q _ ⟨h1, h2⟩
            rw [← hfst] at h2
            exact hsnd_ne (by linear_combination -h1 + h2)
          rw [hc_inl, hc_inr, add_zero]
          simp only [hfst, true_and]
        · rw [hdiff_fst_zero 1 p₁ p₂ hfst, htwo_lines_card p₁.fst p₁.snd p₂.fst p₂.snd hfst,
            zero_add]
          simp only [hfst, false_and, ↓reduceIte]
      | inr q => exact hinl_inr p₁ q
    | inr q₁ =>
      cases w with
      | inl p =>
        rw [commonNeighborCard_comm]
        simp only [hoffmanSingletonGraph.adj_comm]
        exact hinl_inr p q₁
      | inr q₂ =>
        unfold commonNeighborCard
        rw [hsum_card]
        simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
        by_cases hfst : q₁.fst = q₂.fst
        · have hsnd_ne : q₁.snd ≠ q₂.snd := fun hs => hne (congrArg Sum.inr (Prod.ext hfst hs))
          have hc_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
              q₁.snd = p.fst * q₁.fst + p.snd ∧ q₂.snd = p.fst * q₂.fst + p.snd).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p _ ⟨h1, h2⟩
            rw [← hfst] at h2
            exact hsnd_ne (h1.trans h2.symm)
          have hc_inr : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 =>
              (q₁.fst = q.fst ∧ (q.snd - q₁.snd = 2 ∨ q₁.snd - q.snd = 2)) ∧
                (q₂.fst = q.fst ∧ (q.snd - q₂.snd = 2 ∨ q₂.snd - q.snd = 2))).card =
              if (q₂.snd - q₁.snd = 2 ∨ q₁.snd - q₂.snd = 2) then 0 else 1 := by
            rw [hsame_fst_step 2 q₁ q₂ hfst, hpent_cn 2 q₁.snd q₂.snd h2_ne0 hsnd_ne]
          rw [hc_inl, hc_inr, zero_add]
          simp only [hfst, true_and]
        · have hc_inl : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
              q₁.snd = p.fst * q₁.fst + p.snd ∧ q₂.snd = p.fst * q₂.fst + p.snd).card = 1 := by
            have hf : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
                q₁.snd = p.fst * q₁.fst + p.snd ∧ q₂.snd = p.fst * q₂.fst + p.snd) =
                Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
                  p.snd = -q₁.fst * p.fst + q₁.snd ∧ p.snd = -q₂.fst * p.fst + q₂.snd := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ => ⟨by linear_combination -h1, by linear_combination -h2⟩,
                fun ⟨h1, h2⟩ => ⟨by linear_combination -h1, by linear_combination -h2⟩⟩
            rw [hf]
            exact htwo_lines_card (-q₁.fst) q₁.snd (-q₂.fst) q₂.snd (neg_inj.not.mpr hfst)
          rw [hc_inl, hdiff_fst_zero 2 q₁ q₂ hfst, add_zero]
          simp only [hfst, false_and, ↓reduceIte]
  have hSRG : IsStronglyRegular hoffmanSingletonGraph 50 7 0 1 :=
    ⟨hcard, hreg,
      fun u w hadj => by rw [hcn_formula u w hadj.ne]; simp only [hadj, ↓reduceIte],
      fun u w hne hnadj => by rw [hcn_formula u w hne]; simp only [hnadj, ↓reduceIte]⟩
  have hmoore : IsMooreGraphGirthFive hoffmanSingletonGraph 7 :=
    (isMooreGraphGirthFive_iff_isStronglyRegular hoffmanSingletonGraph 7).mpr ⟨by decide, hSRG⟩
  have hedges : hoffmanSingletonGraph.edgeFinset.card = 175 := by
    have hdeg_sum := hoffmanSingletonGraph.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hdeg_sum
    omega
  exact ⟨hmoore, hSRG, hedges, hSRG.edist_le_two_of_pos_mu (by decide)⟩

/-! ### 4. Erdős–Rényi–Sós (1966) Celebrated Friendship Theorem -/

/-- `G` is a friendship graph if every two distinct vertices have a unique common neighbor. -/
@[expose] def IsFriendshipGraph {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u w : V, u ≠ w → commonNeighborCard G u w = 1

/-- `G` is a windmill graph if it has a universal hub vertex `u` and every vertex `w ≠ u` has
degree `2`. -/
@[expose] def IsWindmillGraph {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u : V, (∀ w : V, w ≠ u → G.Adj u w) ∧ ∀ w : V, w ≠ u → G.degree w = 2

/-- **Erdős–Rényi–Sós Friendship Theorem (1966):** a finite nonempty simple graph is a friendship
graph if and only if it is a windmill graph. -/
theorem erdos_renyi_sos_friendship_iff {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFriendshipGraph G ↔ IsWindmillGraph G := by
  classical
  refine ⟨fun hF => ?_, fun hW => ?_⟩
  · by_cases huniv : ∃ u : V, ∀ w : V, w ≠ u → G.Adj u w
    · obtain ⟨u, hu⟩ := huniv
      refine ⟨u, hu, fun w hwu => ?_⟩
      have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr (hu w hwu).symm
      have herase : (G.neighborFinset w).erase u =
          Finset.univ.filter fun z => G.Adj u z ∧ G.Adj w z := by
        ext z
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨hzu, hzw⟩ => ⟨hu z hzu, hzw⟩, fun ⟨huz, hzw⟩ => ⟨huz.ne', hzw⟩⟩
      have hc := congrArg Finset.card herase
      rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree] at hc
      have hc1 : (Finset.univ.filter fun z => G.Adj u z ∧ G.Adj w z).card = 1 :=
        hF u w hwu.symm
      have hpos : 1 ≤ G.degree w := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, hu_mem⟩
      omega
    · exfalso
      push Not at huniv
      have hdeg_le : ∀ {u w : V}, u ≠ w → ¬ G.Adj u w → G.degree u ≤ G.degree w := by
        intro u w hne hnadj
        have hex : ∀ x ∈ G.neighborFinset u, ∃ y ∈ G.neighborFinset w, G.Adj x y := by
          intro x hx
          have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
          have hxw : x ≠ w := fun h => hnadj (h ▸ hux)
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hF x w hxw)
          have hym : y ∈ Finset.univ.filter fun z => G.Adj x z ∧ G.Adj w z := by
            rw [hy]; exact Finset.mem_singleton_self y
          obtain ⟨_, hxy, hwy⟩ := Finset.mem_filter.mp hym
          exact ⟨y, (G.mem_neighborFinset w y).mpr hwy, hxy⟩
        choose f hf_mem hf_adj using fun x (hx : x ∈ G.neighborFinset u) => hex x hx
        let g : V → V := fun x => if hx : x ∈ G.neighborFinset u then f x hx else u
        have hg_maps : Set.MapsTo g (G.neighborFinset u) (G.neighborFinset w) := by
          intro x hx
          rw [Finset.mem_coe] at hx ⊢
          dsimp only [g]
          simpa only [hx, ↓reduceDIte] using hf_mem x hx
        have hg_inj : Set.InjOn g (G.neighborFinset u) := by
          intro x₁ hx₁ x₂ hx₂ hg_eq
          simp only [Finset.mem_coe] at hx₁ hx₂
          dsimp only [g] at hg_eq
          simp only [hx₁, hx₂, ↓reduceDIte] at hg_eq
          let y := f x₁ hx₁
          have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (hf_mem x₁ hx₁)
          have huy_ne : u ≠ y := fun h => hnadj (h ▸ hwy).symm
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hF u y huy_ne)
          have hx₁_c : x₁ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (G.mem_neighborFinset u x₁).mp hx₁, (hf_adj x₁ hx₁).symm⟩
          have hx₂_c : x₂ ∈ ({c} : Finset V) := hc ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (G.mem_neighborFinset u x₂).mp hx₂, (hg_eq ▸ hf_adj x₂ hx₂).symm⟩
          exact (Finset.mem_singleton.mp hx₁_c).trans (Finset.mem_singleton.mp hx₂_c).symm
        simpa only [G.card_neighborFinset_eq_degree] using
          Finset.card_le_card_of_injOn g hg_maps hg_inj
      have hdeg_nonadj : ∀ {u w : V}, u ≠ w → ¬ G.Adj u w → G.degree u = G.degree w :=
        fun hne hnadj => le_antisymm (hdeg_le hne hnadj)
          (hdeg_le hne.symm fun h => hnadj h.symm)
      obtain ⟨u₀⟩ := ‹Nonempty V›
      obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := huniv u₀
      let k := G.degree u₀
      obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (hF u₀ w₀ hw₀_ne.symm)
      have hz₀_mem : z₀ ∈ Finset.univ.filter fun z => G.Adj u₀ z ∧ G.Adj w₀ z := by
        rw [hz₀]; exact Finset.mem_singleton_self z₀
      obtain ⟨_, hu₀z₀, _⟩ := Finset.mem_filter.mp hz₀_mem
      have hz₀_uniq : ∀ z : V, G.Adj u₀ z → G.Adj w₀ z → z = z₀ := fun z h1 h2 =>
        Finset.mem_singleton.mp (hz₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1, h2⟩)
      have hdeg_ne_z₀ : ∀ x : V, x ≠ z₀ → G.degree x = k := by
        intro x hxz
        by_cases hxu : x = u₀
        · rw [hxu]
        · by_cases hxw : x = w₀
          · rw [hxw]; exact (hdeg_nonadj hw₀_ne.symm hw₀_nadj).symm
          · by_cases hux : G.Adj u₀ x
            · have hnwx : ¬ G.Adj w₀ x := fun hwx => hxz (hz₀_uniq x hux hwx)
              exact (hdeg_nonadj (Ne.symm hxw) hnwx).symm.trans
                (hdeg_nonadj hw₀_ne.symm hw₀_nadj).symm
            · exact (hdeg_nonadj (Ne.symm hxu) hux).symm
      have hreg : G.IsRegularOfDegree k := by
        intro x
        by_cases hxz : x = z₀
        · subst hxz
          obtain ⟨y, hy_ne, hy_nadj⟩ := huniv x
          exact (hdeg_nonadj hy_ne.symm hy_nadj).trans (hdeg_ne_z₀ y hy_ne)
        · exact hdeg_ne_z₀ x hxz
      have hk1 : 1 ≤ k := by
        rw [← hreg u₀, ← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z₀, (G.mem_neighborFinset u₀ z₀).mpr hu₀z₀⟩
      have hkv : k + 1 < Fintype.card V := by
        have hw₀_not : w₀ ∉ insert u₀ (G.neighborFinset u₀) := by
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
          exact ⟨hw₀_ne, hw₀_nadj⟩
        have hle := Finset.card_le_card
          (Finset.subset_univ (insert w₀ (insert u₀ (G.neighborFinset u₀))))
        rw [Finset.card_insert_of_notMem hw₀_not,
          Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u₀),
          G.card_neighborFinset_eq_degree, hreg u₀, Finset.card_univ] at hle
        omega
      have hSRG : IsStronglyRegular G (Fintype.card V) k 1 1 :=
        ⟨rfl, hreg, fun u w hadj => hF u w hadj.ne, fun u w hne _ => hF u w hne⟩
      obtain ⟨_, hrect, _, _, _⟩ := hSRG.degree_mul_eq_and_compl hk1 hkv
      have hk3 : 3 ≤ k := by
        by_contra hlt3
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with hk_eq | hk_eq <;> rw [hk_eq] at hrect hkv <;> omega
      obtain ⟨_, hcases⟩ := hSRG.rationality_and_multiplicity_integrality hk1 hkv (by decide)
      rcases hcases with ⟨_, _, _, _, hlam1⟩ | ⟨d, mp, mm, hd1, _, _, hdsq, _, htr⟩
      · omega
      · simp only [srgDiscriminant, srgTraceOrth, Nat.cast_one, sub_self,
          zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, zero_sub] at hdsq htr
        have hd_even : 2 ∣ d := by
          have hd2_even : (2 : ℤ) ∣ (d : ℤ) ^ 2 := ⟨2 * ((k : ℤ) - 1), by linarith⟩
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two (Int.natCast_dvd_natCast.mp hd2_even)
        obtain ⟨c, rfl⟩ := hd_even
        have hc_sq : c ^ 2 + 1 = k := by
          have h1 : (c : ℤ) ^ 2 + 1 = (k : ℤ) := by
            push_cast at hdsq
            linarith
          exact_mod_cast h1
        have hc2 : 2 ≤ c := by nlinarith
        have hc_dvd1 : (c : ℤ) ∣ 1 := by
          refine ⟨(mm : ℤ) - (mp : ℤ) - (c : ℤ), ?_⟩
          have h2 : (c : ℤ) * ((mp : ℤ) - (mm : ℤ)) = -((c : ℤ) ^ 2 + 1) := by
            have hk_int : (k : ℤ) = (c : ℤ) ^ 2 + 1 := by exact_mod_cast hc_sq.symm
            rw [hk_int] at htr
            push_cast at htr
            linarith
          linear_combination h2
        have hc_nat : c ∣ 1 := Int.natCast_dvd_natCast.mp hc_dvd1
        have hc_le1 : c ≤ 1 := Nat.le_of_dvd (by decide) hc_nat
        omega
  · obtain ⟨u, huniv, hdeg2⟩ := hW
    have hex_partner : ∀ w : V, w ≠ u →
        ∃ p : V, p ≠ u ∧ (G.neighborFinset w).erase u = {p} := by
      intro w hwu
      have hu_in : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr (huniv w hwu).symm
      have hc1 : ((G.neighborFinset w).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu_in, G.card_neighborFinset_eq_degree, hdeg2 w hwu]
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      have hp_mem : p ∈ (G.neighborFinset w).erase u := by
        rw [hp]; exact Finset.mem_singleton_self p
      exact ⟨p, (Finset.mem_erase.mp hp_mem).left, hp⟩
    choose partner hp_ne_u hp_erase using hex_partner
    have hnb_pair : ∀ w : V, (hw : w ≠ u) → G.neighborFinset w = {u, partner w hw} := by
      intro w hw
      have hu_in : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr (huniv w hw).symm
      rw [← Finset.insert_erase hu_in, hp_erase w hw]
    have hp_invol : ∀ w : V, (hw : w ≠ u) → partner (partner w hw) (hp_ne_u w hw) = w := by
      intro w hw
      let p := partner w hw
      have hp_in : p ∈ (G.neighborFinset w).erase u := by
        rw [hp_erase w hw]; exact Finset.mem_singleton_self p
      have hwp : G.Adj w p := (G.mem_neighborFinset w p).mp (Finset.mem_of_mem_erase hp_in)
      have hw_in : w ∈ (G.neighborFinset p).erase u :=
        Finset.mem_erase.mpr ⟨hw, (G.mem_neighborFinset p w).mpr hwp.symm⟩
      rw [hp_erase p (hp_ne_u w hw)] at hw_in
      exact (Finset.mem_singleton.mp hw_in).symm
    have hub_inter_card : ∀ {w : V} (hw : w ≠ u),
        (G.neighborFinset u ∩ G.neighborFinset w).card = 1 := by
      intro w hw
      have heq : G.neighborFinset u ∩ G.neighborFinset w = {partner w hw} := by
        rw [hnb_pair w hw]
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨huz, hzw⟩ => ?_, fun hz => ?_⟩
        · rcases hzw with hzu | rfl
          · rw [hzu] at huz
            exact absurd huz (G.loopless.irrefl u)
          · rfl
        · rw [hz]; exact ⟨huniv _ (hp_ne_u w hw), Or.inr rfl⟩
      rw [heq, Finset.card_singleton]
    intro x y hxy
    rw [commonNeighborCard_eq_card_inter]
    by_cases hxu : x = u
    · rw [hxu]
      exact hub_inter_card (hxu ▸ hxy.symm)
    · by_cases hyu : y = u
      · rw [hyu, Finset.inter_comm]
        exact hub_inter_card hxu
      · have hp_ne : partner x hxu ≠ partner y hyu := fun h => by
          have h1 := hp_invol x hxu
          have h2 := hp_invol y hyu
          have h3 : partner (partner x hxu) (hp_ne_u x hxu) =
              partner (partner y hyu) (hp_ne_u y hyu) := by
            congr 1
          exact hxy (h1.symm.trans (h3.trans h2))
        have heq : G.neighborFinset x ∩ G.neighborFinset y = {u} := by
          rw [hnb_pair x hxu, hnb_pair y hyu]
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨h1, h2⟩ => ?_, fun hz => by rw [hz]; exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
          rcases h1 with rfl | rfl
          · rfl
          · rcases h2 with h2 | h2
            · exact h2
            · exact absurd h2 hp_ne
        rw [heq, Finset.card_singleton]

/-- Every finite nonempty friendship graph has odd order `Odd (Fintype.card V)`. -/
theorem IsFriendshipGraph.odd_card {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsFriendshipGraph G) :
    Odd (Fintype.card V) := by
  classical
  obtain ⟨u, huniv, hdeg2⟩ := (erdos_renyi_sos_friendship_iff G).mp hG
  have hu_deg : G.degree u = Fintype.card V - 1 := by
    have hnb : G.neighborFinset u = Finset.univ.erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.ne', huniv w⟩
    rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
  have hsum : ∑ v : V, G.degree v = 3 * (Fintype.card V - 1) := by
    rw [← Finset.insert_erase (Finset.mem_univ u), Finset.sum_insert (Finset.notMem_erase u _),
      hu_deg]
    have hrest : ∀ w ∈ Finset.univ.erase u, G.degree w = 2 :=
      fun w hw => hdeg2 w (Finset.mem_erase.mp hw).left
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, smul_eq_mul]
    omega
  have h2e := G.sum_degrees_eq_twice_card_edges
  rw [hsum] at h2e
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hdvd : 2 ∣ Fintype.card V - 1 := by
    have h3 : 2 ∣ 3 * (Fintype.card V - 1) := ⟨G.edgeFinset.card, h2e⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 3) h3)
  obtain ⟨t, ht⟩ := hdvd
  exact ⟨t, by omega⟩

/-- Canonical `t`-blade windmill graph `Wd(3, t)` on `Fin (2 * t + 1)`. -/
@[expose] def windmillGraph (t : ℕ) : SimpleGraph (Fin (2 * t + 1)) where
  Adj u w := u ≠ w ∧ (u.val = 0 ∨ w.val = 0 ∨ (u.val - 1) / 2 = (w.val - 1) / 2)
  symm := ⟨fun _ _ h => ⟨h.left.symm, by
    rcases h.right with h0 | h0 | hdiv
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h0
    · exact Or.inr (Or.inr hdiv.symm)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `windmillGraph t`. -/
instance instDecidableRelWindmillGraphAdj (t : ℕ) : DecidableRel (windmillGraph t).Adj :=
  fun u w => inferInstanceAs
    (Decidable (u ≠ w ∧ (u.val = 0 ∨ w.val = 0 ∨ (u.val - 1) / 2 = (w.val - 1) / 2)))

/-- Every `windmillGraph t` (`t : ℕ`) is a friendship graph. -/
theorem isFriendshipGraph_windmillGraph (t : ℕ) :
    IsFriendshipGraph (windmillGraph t) := by
  refine (erdos_renyi_sos_friendship_iff (windmillGraph t)).mpr ⟨0, ?_, ?_⟩
  · intro w hw0
    exact ⟨hw0.symm, Or.inl rfl⟩
  · intro w hw0
    have hw_pos : 1 ≤ w.val := Nat.pos_of_ne_zero fun h => hw0 (Fin.ext h)
    let pval : ℕ := if w.val % 2 = 1 then w.val + 1 else w.val - 1
    have hp_lt : pval < 2 * t + 1 := by dsimp only [pval]; split_ifs <;> omega
    let p : Fin (2 * t + 1) := ⟨pval, hp_lt⟩
    have h0_ne_p : (0 : Fin (2 * t + 1)) ≠ p := by
      intro h
      have hv : 0 = pval := congrArg Fin.val h
      dsimp only [pval] at hv; split_ifs at hv; omega
    have hnb : (windmillGraph t).neighborFinset w = {0, p} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset]
      simp only [windmillGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
      dsimp only [p, pval]
      have hw_lt : w.val < 2 * t + 1 := w.isLt
      have hz_lt : z.val < 2 * t + 1 := z.isLt
      split_ifs <;> omega
    rw [← (windmillGraph t).card_neighborFinset_eq_degree, hnb, Finset.card_pair h0_ne_p]

end Cslib.Combinatorics.MooreAndFriendship
