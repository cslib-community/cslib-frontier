/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.ChannelCode

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.ChannelCode`

Strict-`module` client tests (no `import all`, no `sorry`, no `native_decide`) exercising:
* `encChannelOpCode` injectivity and tagged layout on all four constructors;
* `ChannelOpCode.WellFormed` positive and negative instances (including `condGate` wire
  disjointness);
* `ChannelOpCode.realSteps`, `ChannelOpCode.toRealSteps`, and `wellFormed_toRealSteps`;
* `isDensityMatrix_evalDM`, `onesProb_nonneg`, `onesProb_le_one`, `onesProb_toRealSteps`,
  `acceptProb_toRealSteps`, and `acceptProb_map_unitary`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.ChannelCode

open Cslib.Quantum

/-- Sample well-formed 2-qubit channel circuit exercising all four `ChannelOpCode` constructors,
including a phase gate and a classically controlled Hadamard gate. -/
def sampleOps : List ChannelOpCode :=
  [ .unitary (false, true, 0, [])
  , .unitary (true, false, 0, [])
  , .measure 0
  , .condGate 0 (false, true, 1, [])
  , .reset 1
  ]

theorem sampleOps_wellFormed : ∀ op ∈ sampleOps, op.WellFormed 2 := by
  intro op hop
  simp only [sampleOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A `condGate` whose control wire appears in the target gate's qubits is not well formed. -/
theorem condGate_self_not_wellFormed :
    ¬ ChannelOpCode.WellFormed 2 (.condGate 0 (false, true, 0, [])) := by
  decide

/-- Tagged encoding bits for all four constructors and injectivity of `encChannelOpCode`. -/
example :
    (encChannelOpCode (.unitary (false, true, 0, []))).take 2 = [false, false] ∧
    (encChannelOpCode (.measure 0)).take 2 = [false, true] ∧
    (encChannelOpCode (.reset 0)).take 2 = [true, false] ∧
    (encChannelOpCode (.condGate 0 (false, true, 1, []))).take 2 = [true, true] ∧
    encChannelOpCode (.measure 0) ≠ encChannelOpCode (.reset 0) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro h
  have := encChannelOpCode.injective h
  cases this

/-- Real-encoding lowering preserves well-formedness on `2 + 1 = 3` qubits and matches acceptance
and measurement probabilities identically. -/
theorem sampleOps_real_lowering_checks :
    (∀ s ∈ ChannelOpCode.toRealSteps 2 sampleOps, s.WellFormed 3) ∧
    IsDensityMatrix (ChannelOpCode.evalDM 2 sampleOps) ∧
    0 ≤ ChannelOpCode.onesProb 2 sampleOps [0, 1] ∧
    ChannelOpCode.onesProb 2 sampleOps [0, 1] ≤ 1 ∧
    RealChannelStep.onesProb 3 (ChannelOpCode.toRealSteps 2 sampleOps) [0, 1] =
      ChannelOpCode.onesProb 2 sampleOps [0, 1] ∧
    RealChannelStep.acceptProb 3 (ChannelOpCode.toRealSteps 2 sampleOps) =
      ChannelOpCode.acceptProb 2 sampleOps ∧
    ChannelOpCode.acceptProb 2 [.unitary (false, true, 0, [])] =
      PhaseGateCode.acceptProb 2 [(false, true, 0, [])] [] :=
  ⟨ ChannelOpCode.wellFormed_toRealSteps sampleOps_wellFormed
  , ChannelOpCode.isDensityMatrix_evalDM sampleOps_wellFormed
  , ChannelOpCode.onesProb_nonneg sampleOps_wellFormed [0, 1]
  , ChannelOpCode.onesProb_le_one sampleOps_wellFormed [0, 1]
  , ChannelOpCode.onesProb_toRealSteps sampleOps_wellFormed (by decide)
  , ChannelOpCode.acceptProb_toRealSteps sampleOps_wellFormed (by decide)
  , ChannelOpCode.acceptProb_map_unitary 2 [(false, true, 0, [])]
  ⟩

end CslibFrontierTests.Computability.Circuit.Quantum.ChannelCode
