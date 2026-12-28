/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GomoryHu.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OddEdgeSide
import Mathlib.Data.Fintype.Lattice

/-!
# Minimum odd-terminal cuts from Gomory–Hu trees

An independent proof that a Gomory–Hu tree contains a minimum cut with odd intersection with
an even, nonempty terminal set. The parity lemma supplies a crossing tree edge with an odd
side. Its oriented minimum-cut property bounds the weight of that side by the original cut.

## Main results

* `Cslib.Algorithms.Lean.GomoryHu.IsGomoryHuTree.exists_min_odd_edgeSide`: a fundamental side
  minimizes the cut function over all odd-terminal cuts.
-/

public section

namespace Cslib.Algorithms.Lean.GomoryHu

open Finset SimpleGraph
open Cslib.ForMathlib.SimpleGraph (edgeSide exists_crossing_odd_edgeSide)

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

/-- For an even, nonempty terminal set `U`, a Gomory–Hu tree has an oriented edge whose side
has odd intersection with `U` and minimizes `f` over all cuts with this property. -/
theorem IsGomoryHuTree.exists_min_odd_edgeSide {β : Type*} [LinearOrder β]
    {f : Finset V → β} (hT : IsGomoryHuTree f T) {U : Finset V}
    (hU : Even U.card) (hne : U.Nonempty) :
    ∃ d : T.Dart, Odd (edgeSide T d.fst d.snd ∩ U).card ∧
      ∀ X : Finset V, Odd (X ∩ U).card → f (edgeSide T d.fst d.snd) ≤ f X := by
  obtain ⟨u, hu⟩ := hne
  have : Nonempty {X : Finset V // Odd (X ∩ U).card} :=
    ⟨⟨{u}, by simp [singleton_inter_of_mem hu]⟩⟩
  obtain ⟨⟨X, hX⟩, hmin⟩ := Finite.exists_min (fun X : {X : Finset V // Odd (X ∩ U).card} => f X)
  obtain ⟨d, ha, hb, hodd⟩ := exists_crossing_odd_edgeSide hT.isTree hU hX
  exact ⟨d, hodd, fun Y hY => ((hT.isMinCutBetween_edgeSide d.adj).le ha hb).trans (hmin ⟨Y, hY⟩)⟩

end Cslib.Algorithms.Lean.GomoryHu
