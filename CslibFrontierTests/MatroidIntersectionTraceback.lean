/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.SearchAugment
import CslibFrontier.Algorithms.Lean.MaxFlow.LevelGraph
import Mathlib.Combinatorics.Matroid.Constructions

/-!
# Recovering and applying an exchange path stored as predecessor words

The matching initially contains the middle edge of a three-edge path. The predecessor table
stores the two extra graph nodes and shifts every edge index by two. Applying the recovered
path replaces the middle edge by both outer edges and preserves the two scratch sentinels.
A second instance has two one-vertex shortest walks and checks both choices of predecessor.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionTraceback

open Cslib.WordRAM Cslib.Algorithms.WordRAM.MatroidIntersection

private def data (last : ℕ) : Data 8 :=
  ⟨![0, 25, 9, 9, 9, 9, 8, 12], fun i =>
    if i = 1 then last else if i = 4 then 2 else if i = 2 then 3 else if i = 8 then 1
    else if i = 11 then 27 else if i = 15 then 29 else 0⟩

private def run (last : ℕ) : Option (List ℕ) :=
  (tracebackAugment.eval 5 4 (data last)).map fun (d, t) =>
    [t, d.mem 1, d.mem 2, d.mem 4, d.mem 8, d.mem 9, d.mem 10,
      d.mem 11, d.mem 12, d.mem 13, d.mem 14, d.mem 15]

example : run 4 = some [54, 4, 3, 2, 0, 1, 1, 27, 2, 0, 1, 29] := by decide +kernel

-- A direct link between the two sentinel vertices emits no label and performs no toggle.
example : run 0 = some [9, 0, 3, 2, 1, 0, 0, 27, 0, 0, 0, 29] := by decide +kernel

open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow

private def tiedData (i : Fin 2) : Data 8 :=
  ⟨![8, 0, 0, 0, 0, 0, 4, 12], fun a => if a = 9 then i.val + 2 else 0⟩

/-- Both free matroids accept either candidate. For each possible predecessor at the sink,
the combined theorem identifies the selected singleton walk, its emitted label and its bitmap. -/
example (i : Fin 2) :
    let M := Matroid.freeOn (Set.univ : Set (Fin 2))
    IsShortestExchAugWalk M M Finset.univ ∅ [i] ∧
      ∃ z, Exec 4 tracebackAugment (tiedData i) z 24 ∧ z.mem 12 = i.val ∧
        ∀ j : Fin 2, z.mem (4 + j.val) = if j = i then 1 else 0 := by
  intro M
  let b : Block := ⟨4, 2⟩
  have hind (S : Finset (Fin 2)) : true = true ↔ M.Indep (S : Set (Fin 2)) := by simp [M]
  obtain ⟨p, z, short, -, chain, stored, run, bits, -⟩ :=
    tracebackAugment_exec_of_predecessors (w := 4) b (indep₁ := fun _ => true)
      (indep₂ := fun _ => true) hind hind ∅ (tiedData i) rfl
      (by unfold Block.Realizes; decide +revert)
      (by decide +revert) (by decide) (by decide +revert)
      (by
        intro a ha _ ho
        change 12 ≤ a at ha
        change 4 ≤ a ∧ a < 6 at ho
        omega)
      (by rw [← Network.Flow.bfsDist_eq_resDist]; decide)
      (by simp only [← Network.Flow.bfsDist_eq_resDist]; revert i; decide)
  have hle := short.2 [i] (by
    simp [M, b, IsExchAugWalk, IsExchSource, IsExchSink, IsExchWalk])
  have hpos := List.length_pos_iff_ne_nil.mpr short.1.choose
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (le_antisymm hle hpos)
  have hji : i = j := Fin.ext (Nat.add_right_cancel (show i.val + 2 = j.val + 2 from chain.rel))
  subst j
  refine ⟨by simpa [b] using short, z, run, (Block.holdsList_cons_iff.mp stored).1, fun j => ?_⟩
  simpa [b, membership, Block.read, Finset.symmDiff_def] using bits j

/-- The evaluator also returns the selected label and exactly one set bit in 24 instructions. -/
example : ∀ i : Fin 2,
    (tracebackAugment.eval 4 2 (tiedData i)).map (fun (z, t) => [t, z.mem 12, z.mem 4, z.mem 5]) =
      some [24, i.val, if i = 0 then 1 else 0, if i = 1 then 1 else 0] := by decide +kernel

end CslibFrontierTests.MatroidIntersectionTraceback
