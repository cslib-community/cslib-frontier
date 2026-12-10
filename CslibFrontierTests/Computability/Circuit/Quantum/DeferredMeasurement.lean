/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.DeferredMeasurement

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.DeferredMeasurement`

Strict-`module` client tests exercising `deferAncillas`, `deferOps`, linear overhead bounds,
unitary-circuit identity, well-formedness preservation, and exact measurement/acceptance
probability preservation on concrete channel circuits covering all constructors and arities.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.DeferredMeasurement

open Cslib.Quantum
open Cslib.Quantum.DeferredMeasurement

/-- Sample well-formed 4-qubit channel circuit exercising unitary gates, measurement, reset,
and 1-, 2-, and 3-wire classically controlled gates. -/
def sampleOps : List ChannelOpCode :=
  [ .unitary (false, true, 0, [])
  , .unitary (true, false, 0, [])
  , .measure 0
  , .condGate 0 (false, true, 1, [])
  , .condGate 0 (false, false, 2, [1])
  , .condGate 0 (false, false, 3, [1, 2])
  , .reset 1
  ]

theorem sampleOps_wellFormed : ∀ op ∈ sampleOps, op.WellFormed 4 := by
  intro op hop
  simp only [sampleOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Unitary circuits compile identically with zero fresh ancillas. -/
example :
    deferOps 4 ([(false, true, 0, []), (true, false, 1, [0])].map ChannelOpCode.unitary) =
      [(false, true, 0, []), (true, false, 1, [0])] ∧
    deferAncillas ([(false, true, 0, []), (true, false, 1, [0])].map ChannelOpCode.unitary) = 0 :=
  ⟨deferOps_map_unitary 4 _, deferAncillas_map_unitary _⟩

/-- Deferred compilation satisfies the ancilla/gate bounds, preserves well-formedness, and matches
all measurement and acceptance probabilities identically. -/
theorem sampleOps_deferred_checks :
    deferAncillas sampleOps ≤ 4 * sampleOps.length ∧
    (deferOps 4 sampleOps).length ≤ 20 * sampleOps.length ∧
    (∀ g ∈ deferOps 4 sampleOps, g.WellFormed (4 + deferAncillas sampleOps)) ∧
    PhaseGateCode.onesProb (4 + deferAncillas sampleOps) (deferOps 4 sampleOps) [0, 2] [] =
      ChannelOpCode.onesProb 4 sampleOps [0, 2] ∧
    PhaseGateCode.acceptProb (4 + deferAncillas sampleOps) (deferOps 4 sampleOps) [] =
      ChannelOpCode.acceptProb 4 sampleOps :=
  ⟨ deferAncillas_le sampleOps
  , length_deferOps_le 4 sampleOps
  , wellFormed_deferOps sampleOps_wellFormed
  , onesProb_deferOps sampleOps_wellFormed (by decide)
  , acceptProb_deferOps sampleOps_wellFormed (by decide)
  ⟩

end CslibFrontierTests.Computability.Circuit.Quantum.DeferredMeasurement
