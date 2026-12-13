/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.ChannelCode
import CslibFrontier.Computability.Circuit.Quantum.DeferredMeasurement

/-!
# Tests for `ChannelCode` and `DeferredMeasurement`

Strict-`module` client tests exercising:
* `encChannelOpCode` tagged layout and injectivity on all four constructors;
* `ChannelOpCode.WellFormed` positive (1-, 2-, 3-wire `condGate`, `measure`, `reset`) and negative
  (`condGate` control/target wire collision) instances;
* real-encoding lowering (`ChannelOpCode.toRealSteps`) and deferred-measurement compilation
  (`deferOps`) preserving well-formedness and measurement/acceptance probabilities.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Quantum.ChannelCode

open Cslib.Quantum Cslib.Quantum.DeferredMeasurement

/-- Sample well-formed 4-qubit channel circuit exercising all four `ChannelOpCode` constructors
and 1-, 2-, and 3-wire classically controlled gates. -/
private def sampleOps : List ChannelOpCode :=
  [ .unitary ⟨false, ⟨true, 0, []⟩⟩
  , .unitary ⟨true, ⟨false, 0, []⟩⟩
  , .measure 0
  , .condGate 0 ⟨false, ⟨true, 1, []⟩⟩
  , .condGate 0 ⟨false, ⟨false, 2, [1]⟩⟩
  , .condGate 0 ⟨false, ⟨false, 3, [1, 2]⟩⟩
  , .reset 1
  ]

private theorem sampleOps_wellFormed : ∀ op ∈ sampleOps, op.WellFormed 4 := by
  intro op hop
  simp only [sampleOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Tagged encoding bits for all four constructors, injectivity of `encChannelOpCode`, and a
negative `WellFormed` witness (`condGate` whose control wire collides with its target). -/
example :
    (encChannelOpCode (.unitary ⟨false, ⟨true, 0, []⟩⟩)).take 2 = [false, false] ∧
    (encChannelOpCode (.measure 0)).take 2 = [false, true] ∧
    (encChannelOpCode (.reset 0)).take 2 = [true, false] ∧
    (encChannelOpCode (.condGate 0 ⟨false, ⟨true, 1, []⟩⟩)).take 2 = [true, true] ∧
    encChannelOpCode (.measure 0) ≠ encChannelOpCode (.reset 0) ∧
    ¬ ChannelOpCode.WellFormed 2 (.condGate 0 ⟨false, ⟨true, 0, []⟩⟩) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, by decide⟩
  intro h
  cases encChannelOpCode.injective h

/-- Real-encoding lowering (`toRealSteps`) and deferred measurement (`deferOps`) preserve
well-formedness and match measurement and acceptance probabilities on `sampleOps`. -/
example :
    (∀ s ∈ ChannelOpCode.toRealSteps 4 sampleOps, s.WellFormed 5) ∧
    RealChannelStep.acceptProb 5 (ChannelOpCode.toRealSteps 4 sampleOps) =
      ChannelOpCode.acceptProb 4 sampleOps ∧
    (∀ g ∈ deferOps 4 sampleOps, g.WellFormed (4 + deferAncillas sampleOps)) ∧
    PhaseGateCode.onesProb (4 + deferAncillas sampleOps) (deferOps 4 sampleOps) [0, 2] [] =
      ChannelOpCode.onesProb 4 sampleOps [0, 2] ∧
    PhaseGateCode.acceptProb (4 + deferAncillas sampleOps) (deferOps 4 sampleOps) [] =
      ChannelOpCode.acceptProb 4 sampleOps :=
  ⟨ ChannelOpCode.wellFormed_toRealSteps sampleOps_wellFormed
  , ChannelOpCode.acceptProb_toRealSteps sampleOps_wellFormed (by decide)
  , wellFormed_deferOps sampleOps_wellFormed
  , onesProb_deferOps sampleOps_wellFormed (by decide)
  , acceptProb_deferOps sampleOps_wellFormed (by decide)
  ⟩

end CslibFrontierTests.Computability.Circuit.Quantum.ChannelCode
