/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Interactive.GKR.WiringDelegation
meta import CslibFrontier.Computability.Interactive.GKR.WiringEvaluation
meta import CslibFrontier.Computability.Interactive.GKR.Uniform

/-!
# Checking GKR wiring claims away from the Boolean cube

The two gates use triples `000` and `111`. At the query point `(2,3,4)` modulo seven their
wiring extensions take the different values `1` and `3`.
-/

-- This test driver exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.GKRWiringDelegation

open Cslib.Interactive.GKR Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

private def gates (_ : Unit) : LayeredCircuit where
  depth := 1
  width _ := 1
  gate _ a := if a 0 then .mul else .add
  left _ a := a
  right _ a := a

private def wiring (q : WiringQuery Unit) : Bool :=
  decide (q.outGate = [decide (q.gate = Gate.mul)] ∧
    q.leftGate = q.outGate ∧ q.rightGate = q.outGate)

private def query (g : Gate) (p : ℕ) : WiringMLEQuery Unit :=
  ⟨(), g, 0, p, [2], [3], [4]⟩

-- Exercise the executable evaluator through its public entry point.
section
set_option linter.hashCommand false

#guard evalWiringByEnumeration gates wiring (query .add 7) == 1
#guard evalWiringByEnumeration gates wiring (query .mul 7) == 3
#guard evalWiringByEnumeration gates wiring (query .mul 8) == 0
#guard evalWiringByEnumeration gates wiring (query .add 0) == 0
#guard evalWiringByEnumeration gates wiring { query .add 7 with w := [] } == 2

end

/-- A zero modulus is invalid even when the raw evaluator returns the claimed zero. -/
example : ¬ (query .mul 0, 0) ∈ wiringValueLanguage gates := by
  simp [wiringValueLanguage, query]

example : ¬ ({ query .add 7 with layer := 1 }, 1) ∈ wiringValueLanguage gates := by
  simp [wiringValueLanguage, gates]

/-- info: 'Cslib.Interactive.GKR.computableInO_evalWiringByEnumeration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Interactive.GKR.computableInO_evalWiringByEnumeration

/-- info: 'Cslib.Interactive.GKR.exists_wiringValue_verifier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Interactive.GKR.exists_wiringValue_verifier

end CslibFrontierTests.GKRWiringDelegation
