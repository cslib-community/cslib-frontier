/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PerfectElimination
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! A chordless four-cycle is not chordal; a triangle is chordal.
The positive example also exercises restriction to a vertex subset and graph isomorphism. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Chordal

open SimpleGraph Cslib.ForMathlib.SimpleGraph

/-- The walk `0, 1, 2, 3, 0` around the square. -/
def square : (cycleGraph 4).Walk 0 0 :=
  .cons (by decide : (cycleGraph 4).Adj 0 1)
    (.cons (by decide : (cycleGraph 4).Adj 1 2)
      (.cons (by decide : (cycleGraph 4).Adj 2 3)
        (.cons (by decide : (cycleGraph 4).Adj 3 0) .nil)))

/-- The walk around the square is a simple cycle. -/
theorem square_isCycle : square.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  exact ⟨by rw [Walk.isPath_def]; decide, by decide⟩

/-- The walk around the square is chordless. -/
theorem square_isChordless : square.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  decide

/-- The four-cycle is not chordal. -/
example : ¬IsChordal (cycleGraph 4) := fun h =>
  h square square_isCycle (by decide) square_isChordless

/-- A triangle is chordal: every simple cycle has length at most three. -/
theorem triangle_isChordal : IsChordal (⊤ : SimpleGraph (Fin 3)) := by
  intro v p hp hlen
  have hcard := hp.nodup_dropLast_support.length_le_card
  simp only [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel,
    Fintype.card_fin] at hcard
  omega

/-- Restricting the triangle to two vertices preserves chordality. -/
example : IsChordal ((⊤ : SimpleGraph (Fin 3)).induce {v | v ≠ 2}) :=
  triangle_isChordal.induce _

/-- Renaming the triangle's vertices preserves chordality. -/
example (e : (⊤ : SimpleGraph (Fin 3)) ≃g cycleGraph 3) : IsChordal (cycleGraph 3) :=
  (Cslib.ForMathlib.SimpleGraph.Iso.isChordal_iff e).mp triangle_isChordal

end CslibFrontierTests.Chordal
