/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `prob_time_simps`

Declares the simp set `prob_time_simps` in its own initialization module so finite-control time
schedule, profile, and budget modules can tag and compose normalization equations across files.

## Main definitions

* `prob_time_simps`: unfolds and normalizes finite-control step schedules (`seqTime`,
  `prepareSteps`, `samplePrepareSteps`, `keepPrepSteps`, `keepPrepPostSteps`, `wrapSteps`),
  constant envelopes (`stepEnvelope_const`), and `ControlProfile` / `StageControlBudget` /
  `PolyControlBudget` wrappers without expanding nonlinear `gluePoly` products.
-/

public meta section

/-- The simp set `prob_time_simps` unfolds and normalizes finite-control step schedules, constant
envelopes, and `ControlProfile` / `StageControlBudget` / `PolyControlBudget` wrappers while keeping
nonlinear `gluePoly` expressions abstract. -/
register_simp_attr prob_time_simps

end
