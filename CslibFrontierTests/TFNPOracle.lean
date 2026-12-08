/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Concrete clients for the search classes relative to an oracle. -/

public section

namespace CslibFrontierTests.TFNPOracle

open Cslib Cslib.Complexity Turing.MultiTapeTM

open Classical in
/-- The search problem whose only solution of `x` is the one-bit answer of the oracle to `x`. -/
def answerRel (A : Set (List Bool)) (x w : List Bool) : Prop := w = [decide (x ∈ A)]

open Classical in
/-- The answer relation of every oracle is total and decided with one query to that oracle, so it
is in `TFNP` relative to the oracle. -/
example (A : Set (List Bool)) : answerRel A ∈ TFNPWithOracle A encBits := by
  refine ⟨⟨⟨1, fun x w h => by subst h; simp⟩,
    fun xw => decide (xw.2 = [decide (xw.1 ∈ A)]), ?_, fun _ _ => by simp [answerRel]⟩,
    fun x => ⟨_, rfl⟩⟩
  exact ((computableInPolyTimeWithOracle_mem A).preprocess
    (ComputableInPolyTime.fst encBits encBits)).map_with
    (g := fun xw b => decide (xw.2 = [b])) (by fun_prop)

open Classical in
/-- Relative to every oracle, the answer relation is solved in polynomial time: return the
answer. -/
example (A : Set (List Bool)) : answerRel A ∈ FPSearchWithOracle A encBits := by
  refine ⟨⟨⟨1, fun x w h => by subst h; simp⟩,
    fun xw => decide (xw.2 = [decide (xw.1 ∈ A)]), ?_, fun _ _ => by simp [answerRel]⟩,
    fun x => some [decide (x ∈ A)], ?_, solvesSearch_some fun _ => rfl⟩
  · exact ((computableInPolyTimeWithOracle_mem A).preprocess
      (ComputableInPolyTime.fst encBits encBits)).map_with
      (g := fun xw b => decide (xw.2 = [b])) (by fun_prop)
  · exact (computableInPolyTimeWithOracle_mem A).map (g := fun b => some [b]) (by fun_prop)

end CslibFrontierTests.TFNPOracle

end
