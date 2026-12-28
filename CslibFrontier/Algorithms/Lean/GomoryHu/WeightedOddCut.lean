/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GomoryHu.Basic
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
import CslibFrontier.Algorithms.Lean.GomoryHu.Existence
import CslibFrontier.Algorithms.Lean.GomoryHu.OddCut
import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween

/-!
# Minimum odd cuts for symmetric weights

For a nonempty even vertex set, a Gomory–Hu tree has an odd fundamental side that minimizes
cut weight over all odd vertex sets. This side detects whether any odd cut has weight below one.
-/

public section

namespace Cslib.Algorithms.Lean.GomoryHu

open Cslib.ForMathlib.SimpleGraph (edgeSide)
open Cslib.WeightedCut (cutWeight cutWeight_compl_of_symm
  cutWeight_union_add_cutWeight_inter_le_of_nonneg)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a nonempty even vertex set with symmetric weights nonnegative off the diagonal, there
is a Gomory–Hu tree with an odd fundamental side of minimum weight among all odd cuts.
Its weight is below one exactly when some odd cut has weight below one. -/
theorem exists_min_odd_cutWeight_edgeSide [Nonempty V] {M : Type*} [AddCommMonoid M]
    [LinearOrder M] [IsOrderedCancelAddMonoid M] [One M] {W : V → V → M}
    (hWs : ∀ u v, W u v = W v u) (hWn : ∀ u v, u ≠ v → 0 ≤ W u v)
    (hV : Even (Fintype.card V)) :
    ∃ (T : SimpleGraph V) (d : T.Dart), IsGomoryHuTree (cutWeight W) T ∧
      Odd (edgeSide T d.fst d.snd).card ∧
      (∀ X : Finset V, Odd X.card → cutWeight W (edgeSide T d.fst d.snd) ≤ cutWeight W X) ∧
      (cutWeight W (edgeSide T d.fst d.snd) < 1 ↔
        ∃ X : Finset V, Odd X.card ∧ cutWeight W X < 1) := by
  obtain ⟨T, hT⟩ := exists_isGomoryHuTree (cutWeight_compl_of_symm hWs)
    (cutWeight_union_add_cutWeight_inter_le_of_nonneg W hWn)
  obtain ⟨d, hodd, hmin⟩ :=
    hT.exists_min_odd_edgeSide (U := Finset.univ) hV Finset.univ_nonempty
  simp only [Finset.inter_univ] at hodd hmin
  exact ⟨T, d, hT, hodd, hmin, fun h => ⟨_, hodd, h⟩,
    fun ⟨X, hX, hlt⟩ => (hmin X hX).trans_lt hlt⟩

end Cslib.Algorithms.Lean.GomoryHu
