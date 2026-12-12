/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.TIDA060021BoardStepData

/-! # TIDA-060021 board step band: kernel checks for steps 76–106

Evaluates steps 76–106 of `boardStepBand` in integer arithmetic with shared Taylor matrices
`(S27, S26, Q)`, compiled in isolation so its kernel cache stays bounded and parallelizes with the
other step chunks and with `TIDA060021Board`.
-/

namespace CslibFrontierTests.TIDA060021BoardStep.StepData

/-- Steps 76–88 of `boardStepBand` pass the batched integer step checker. -/
public theorem boardStep_batch4a :
    stepsOkBatch 13 (boardStepRows.drop 75) (boardStepRawPts.drop 75) = true := by
  decide +kernel

/-- Steps 89–100 of `boardStepBand` pass the batched integer step checker. -/
public theorem boardStep_batch4b :
    stepsOkBatch 12 (boardStepRows.drop 88) (boardStepRawPts.drop 88) = true := by
  decide +kernel

/-- Steps 101–106 of `boardStepBand` pass the batched integer step checker. -/
public theorem boardStep_batch4c :
    stepsOkBatch 6 (boardStepRows.drop 100) (boardStepRawPts.drop 100) = true := by
  decide +kernel

end CslibFrontierTests.TIDA060021BoardStep.StepData
