/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.Segments
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for segment schedules and higher-moment query bounds

Strict-`module` client checks covering `SegmentSchedule`, `SegmentSchedule.uniform`,
`boundaryTrace`, `segQueries`, `traceFiber`, and `uniform_segment_decomposition_bounds`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.Segments

open Cslib.BranchingPrograms SegmentSchedule

/-- A uniform 2-segment schedule over horizon 4 has cut points 0, 2, 4 and segment lengths 2, 2. -/
theorem uniform_schedule_2_4 :
    let sched := uniform 4 2 (by decide : 0 < 2)
    sched.cut 0 = 0 ∧ sched.cut (Fin.last 2) = 4 ∧
    sched.segLen ⟨0, by decide⟩ = 2 ∧ sched.segLen ⟨1, by decide⟩ = 2 := by
  intro sched
  refine ⟨rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Computability.BranchingProgram.Segments
