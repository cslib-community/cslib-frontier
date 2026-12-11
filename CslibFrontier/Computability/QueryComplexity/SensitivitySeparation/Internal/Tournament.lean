/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Order.Interval.Finset.Fin

/-!
# Superquadratic sensitivity separation: tournament

Defines tournaments on `Fin k`, regular tournaments on `2 * M ^ 2 + 1` vertices with outdegree
`M ^ 2`, the explicit cyclic regular tournament `regularCyclicTournament M`, and good labelings:
edge labelings `label : Fin k → Fin k → Fin r` such that no sixteen vertices admit a target
assignment `m` with `label i j = m j` on every internal edge `i → j`. Basic facts about edge
orientations and sinks are recorded.

## Main definitions

* `Tournament`: a loopless digraph on `Fin k` with exactly one edge between distinct vertices.
* `RegularTournament`: a tournament on `2 * M ^ 2 + 1` vertices of outdegree `M ^ 2`.
* `GoodLabeling`: an edge labeling admitting no target-constant set of sixteen vertices.
* `regularCyclicTournament`: the cyclic tournament on `2 * M ^ 2 + 1` vertices of outdegree `M ^ 2`.

## Main results

* `Tournament.adj_or_reverse`: distinct vertices are joined in one of the two directions.
* `Tournament.internal_sink_unique`: a vertex set has at most one internal sink.
* `GoodLabeling.good_implies_card_lt_sixteen`: a set on which the labeling is target-constant has
  fewer than `16` vertices.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (files
  lean/OAI/Combinatorics/Sensitivity/Tournament.lean and
  lean/OAI/Combinatorics/Sensitivity/TournamentCyclic.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation.Internal

/-- A loopless directed graph with exactly one edge between distinct vertices. -/
structure Tournament (k : ℕ) extends Digraph (Fin k) where
  /-- No vertex has an edge to itself. -/
  loopless : ∀ i, ¬ Adj i i
  /-- Exactly one orientation occurs between distinct vertices. -/
  edge_compl : ∀ {i j}, i ≠ j → (Adj i j ↔ ¬ Adj j i)

open scoped Classical in
/-- A tournament on `2 * M ^ 2 + 1` vertices with uniform outdegree `M ^ 2`. -/
structure RegularTournament (M : ℕ) extends Tournament (2 * M ^ 2 + 1) where
  /-- Every vertex has the prescribed number of outgoing neighbors. -/
  outdegree : ∀ i, (Finset.univ.filter (Adj i)).card = M ^ 2

/-- An edge labeling obstructing every target-constant labeling on sixteen vertices. -/
structure GoodLabeling {k : ℕ} (T : Tournament k) (r : ℕ) where
  /-- Label assigned to each ordered pair of vertices. -/
  label : Fin k → Fin k → Fin r
  /-- Every sixteen-vertex target assignment disagrees on a directed edge. -/
  good : ∀ I : Finset (Fin k), I.card = 16 → ∀ m : Fin k → Fin r,
    ∃ i ∈ I, ∃ j ∈ I, T.Adj i j ∧ label i j ≠ m j

namespace Tournament
variable {k : ℕ} (T : Tournament k)

/-- Adjacent vertices are distinct. -/
theorem ne_of_adj {i j : Fin k} (h : T.Adj i j) : i ≠ j := by
  rintro rfl
  exact T.loopless i h

/-- An edge `i → j` excludes the reverse edge `j → i`. -/
theorem not_adj_reverse {i j : Fin k} (h : T.Adj i j) : ¬ T.Adj j i :=
  (T.edge_compl (T.ne_of_adj h)).mp h

/-- Distinct vertices are joined by an edge in at least one of the two directions. -/
theorem adj_or_reverse {i j : Fin k} (h : i ≠ j) : T.Adj i j ∨ T.Adj j i :=
  or_iff_not_imp_right.mpr (T.edge_compl h).mpr

/-- Two vertices of a set `I`, neither having an outgoing edge into `I`, are equal. -/
theorem internal_sink_unique {I : Finset (Fin k)} {i j : Fin k}
    (hi : i ∈ I) (hj : j ∈ I)
    (hsi : ∀ v ∈ I, ¬ T.Adj i v) (hsj : ∀ v ∈ I, ¬ T.Adj j v) : i = j := by
  by_contra h
  exact (T.adj_or_reverse h).elim (hsi j hj) (hsj i hi)

end Tournament

namespace GoodLabeling
variable {k r : ℕ} {T : Tournament k} (A : GoodLabeling T r)

/-- If `A.label i j = m j` for every edge `i → j` inside `I`, for some target assignment `m`, then
`I` has fewer than `16` vertices. -/
theorem good_implies_card_lt_sixteen (I : Finset (Fin k)) (m : Fin k → Fin r)
    (h : ∀ i ∈ I, ∀ j ∈ I, T.Adj i j → A.label i j = m j) : I.card < 16 := by
  by_contra hn
  obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hn)
  obtain ⟨i, hi, j, hj, hij, hne⟩ := A.good J hJ m
  exact hne (h i (hJI hi) j (hJI hj) hij)

end GoodLabeling

/-- Orient the odd cyclic graph by the first half of the nonzero cyclic differences. -/
private def cyclicTournament (a : ℕ) : Tournament (2 * a + 1) where
  Adj i j := 0 < (j - i).val ∧ (j - i).val ≤ a
  loopless i := by simp
  edge_compl := by
    intro i j hij
    have hδ : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    have hp : 0 < (j - i).val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hδ)
    have hb := (j - i).isLt
    have hn : (i - j).val = 2 * a + 1 - (j - i).val := by
      rw [← neg_sub j i, Fin.val_neg, ite_eq_right hδ]
    change (0 < (j - i).val ∧ (j - i).val ≤ a) ↔ ¬ (0 < (i - j).val ∧ (i - j).val ≤ a)
    rw [hn]
    omega

open scoped Classical in
/-- Every vertex of `cyclicTournament a` has exactly `a` outgoing neighbors. -/
private theorem cyclicTournament_outdegree (a : ℕ) (i : Fin (2 * a + 1)) :
    (Finset.univ.filter ((cyclicTournament a).Adj i)).card = a := by
  have he : (Finset.Ioc (0 : Fin (2 * a + 1)) ⟨a, by omega⟩).card =
      (Finset.univ.filter ((cyclicTournament a).Adj i)).card :=
    Finset.card_equiv (Equiv.addLeft i) (by
      intro x
      simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [cyclicTournament, Equiv.coe_addLeft, add_sub_cancel_left, Fin.lt_def, Fin.le_def,
        Fin.val_zero])
  simpa only [Fin.card_Ioc, Fin.val_zero, Nat.sub_zero] using he.symm

/-- The cyclic tournament on `2 * M ^ 2 + 1` vertices has outdegree `M ^ 2`. -/
def regularCyclicTournament (M : ℕ) : RegularTournament M where
  toTournament := cyclicTournament (M ^ 2)
  outdegree := cyclicTournament_outdegree (M ^ 2)

end Cslib.QueryComplexity.SensitivitySeparation.Internal
