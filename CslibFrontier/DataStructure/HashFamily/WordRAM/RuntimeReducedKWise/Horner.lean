/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner.Contract
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner.Realization
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner.ReducedKWise

/-!
# Shared Parameterized Trinomial-Field Horner Engine

Umbrella module re-exporting the three components of the parameterized trinomial-field Horner
engine:

* `Horner.Contract`: limb-arithmetic and trinomial-reduction lemmas, the 13-word environment
  (`HornerEnv`), the limb-accessor bundle (`HornerOps`), the shared step programs
  (`innerClmulStepProg`, `outerClmulStepProg`, `reduceAddStepProg`, `hornerStepProg`), and the
  `Memory.FramedTriple` verification engine (`HornerContract`, `hornerStepProg_framedTriple`,
  `hornerLoopProg_framedTriple`).
* `Horner.Realization`: safety-predicate bundle (`HornerSafePreds`), `HornerSafeBridge`,
  `Shared*Pre` preconditions, and compositional `Realizes .exact` / `RealizesBounded .exact`
  certificates (`realizes_hornerStepProg`, `realizes_hornerLoopProg`,
  `realizesBounded_hornerStepProg`).
* `Horner.ReducedKWise`: concrete `RuntimeReducedKWise` instantiation (`hornerStepGenProg`,
  `HornerStepPre`, `realizesBounded_hornerStepGen`, `HornerLoopSpec`, `hornerLoop_spec`).

## Implementation notes

Downstream callers that only need the parameterized engine (such as `TrinomialEvalProg`) and
callers that also need the concrete `RuntimeReducedKWise` specialization (`RuntimeReducedKWise`)
may import either this umbrella module or the specific submodule directly.

## References

* [BenderFarachColtonKuszmaulKuszmaul2024]
* [LiLiangYuZhou2024]
-/
