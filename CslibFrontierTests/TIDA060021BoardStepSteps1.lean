/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021BoardStepData

/-! # TIDA-060021 board step band: kernel checks for steps 1–25

Evaluates steps 1–25 of `boardStepBand` in integer arithmetic with shared Taylor matrices
`(S27, S26, Q)`, compiled in isolation so its kernel cache stays bounded and parallelizes with the
other step chunks and with `TIDA060021Board`.
-/

namespace CslibFrontierTests.TIDA060021BoardStep.StepData

/-- Steps 1–13 of `boardStepBand` pass the batched integer step checker. -/
public theorem boardStep_batch1a :
    stepsOkBatch 13 boardStepRows boardStepRawPts = true := by
  decide +kernel

/-- Steps 14–25 of `boardStepBand` pass the batched integer step checker. -/
public theorem boardStep_batch1b :
    stepsOkBatch 12 (boardStepRows.drop 13) (boardStepRawPts.drop 13) = true := by
  decide +kernel

end CslibFrontierTests.TIDA060021BoardStep.StepData
