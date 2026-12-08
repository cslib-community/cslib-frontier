/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.FewValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Concrete clients for the search classes relative to an oracle. -/

public section

namespace CslibFrontierTests.TFNPOracle

open Cslib Cslib.Complexity Turing.MultiTapeTM

open Classical in
/-- The search problem whose only solution of `x` is the one-bit answer of the oracle to `x`. -/
def answerRel (A : Set (List Bool)) (x w : List Bool) : Prop := w = [decide (x ∈ A)]

open Classical in
/-- The answer relation of every oracle is decided with one query to that oracle. -/
theorem answerRel_mem_FNPWithOracle (A : Set (List Bool)) :
    answerRel A ∈ FNPWithOracle A encBits := by
  refine ⟨⟨1, fun x w h => by subst h; simp⟩,
    fun xw => decide (xw.2 = [decide (xw.1 ∈ A)]), ?_, fun _ _ => by simp [answerRel]⟩
  exact ((computableInPolyTimeWithOracle_mem A).preprocess
    (ComputableInPolyTime.fst encBits encBits)).map_with
    (g := fun xw b => decide (xw.2 = [b])) (by fun_prop)

/-- The answer relation of every oracle is total, so it is in `TFNP` relative to the oracle. -/
example (A : Set (List Bool)) : answerRel A ∈ TFNPWithOracle A encBits :=
  ⟨answerRel_mem_FNPWithOracle A, fun _ => ⟨_, rfl⟩⟩

open Classical in
/-- Relative to every oracle, the answer relation is solved in polynomial time: return the
answer. -/
example (A : Set (List Bool)) : answerRel A ∈ FPSearchWithOracle A encBits :=
  ⟨answerRel_mem_FNPWithOracle A, fun x => some [decide (x ∈ A)],
    (computableInPolyTimeWithOracle_mem A).map (g := fun b => some [b]) (by fun_prop),
    solvesSearch_some fun _ => rfl⟩

/-- The answer relation is a total single-bit-valued `NPMV` function relative to its oracle, so the
class `NPbV` of Fenner, Fortnow, Naik and Rogers is not empty, and its refinement in `PF` is the
oracle answer itself. -/
example (A : Set (List Bool)) :
    answerRel A ∈ NPbVWithOracle A encBits ∧ IsTotalSearch (answerRel A) ∧
      PolyTimeSelectableWithOracle A encBits (answerRel A) := by
  classical
  exact ⟨⟨FNPWithOracle_subset_NPMVWithOracle (answerRel_mem_FNPWithOracle A),
      fun _ _ h => by subst h; rfl⟩, fun _ => ⟨_, rfl⟩,
    fun x => [decide (x ∈ A)],
    (computableInPolyTimeWithOracle_mem A).map (g := fun b => [b]) (by fun_prop), fun _ => rfl⟩

/-- The answer relation is single-valued, so the class `NPSV` is not empty either. -/
example (A : Set (List Bool)) : answerRel A ∈ NPSVWithOracle A encBits :=
  ⟨FNPWithOracle_subset_NPMVWithOracle (answerRel_mem_FNPWithOracle A),
    fun _ _ _ h h' => h.trans h'.symm⟩

open Classical in
/-- The answer relation has one value at every instance, so it is in `NPkV` for every `k ≥ 1`. -/
example (A : Set (List Bool)) : answerRel A ∈ NPkVWithOracle A encBits 1 :=
  ⟨FNPWithOracle_subset_NPMVWithOracle (answerRel_mem_FNPWithOracle A),
    fun x => ⟨{[decide (x ∈ A)]}, by simp, fun _ h => by simp [answerRel] at h; simp [h]⟩⟩

end CslibFrontierTests.TFNPOracle

end
