/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
meta import CslibFrontier.Computability.Interactive.GKR.WiringEvaluation
meta import CslibFrontier.Computability.Interactive.GKR.Uniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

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

/-- A false layer with a short binary representation cannot wrap to a valid layer. -/
example : ¬ (⟨(), 2 ^ 64, 7, [2], [3], [4], 0, 0, 0⟩ : LineEquation Unit).Correct gates := by
  simp [LineEquation.Correct, gates]

/-- With both endpoints zero, the line equation holds exactly for the zero residue. -/
example (v : ℕ) :
    (⟨(), 0, 7, [2], [3], [4], v, 0, 0⟩ : LineEquation Unit).Correct gates ↔
      (v : ZMod 7) = 0 := by
  simp [LineEquation.Correct, LayeredCircuit.combine, gates]

-- The depth is the input length, so the last valid layer may be exponential in its
-- encoded address length. The unary-index wiring query distinguishes layer zero from later layers.
private def deep (n : ℕ) : LayeredCircuit where
  depth := n
  width _ := 0
  gate i _ := if i = 0 then .add else .mul
  left _ a := a
  right _ a := a

private def deepWiring (q : WiringQuery ℕ) : Bool :=
  decide ((if q.layer = 0 then Gate.add else .mul) = q.gate)

open ComputableInLogSpace in
example : {q : LineEquation ℕ | q.Correct deep} ∈ PSPACE (encLineEquation ℕ encNat) ∧
    (⟨2 ^ 64 + 1, 2 ^ 64, 7, [], [], [], 0, 0, 0⟩ : LineEquation ℕ).Correct deep ∧
    ¬ (⟨2 ^ 64, 2 ^ 64, 7, [], [], [], 0, 0, 0⟩ : LineEquation ℕ).Correct deep := by
  have hfields : ComputableInLogSpace
      (fun q : WiringQuery ℕ => (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate))
      (encWiringQuery ℕ encUnary encNat) (encWiringQueryFields ℕ encUnary encNat) :=
    of_eq (encWiringQuery_apply ℕ encUnary encNat)
  have hgate := fst' (snd' hfields)
  have hlayer := fst' (snd' (snd' hfields))
  have hlookup : ComputableInLogSpace deepWiring (encWiringQuery ℕ encUnary encNat) encBool := by
    unfold deepWiring
    simpa only [decide_eq_true_eq] using
      equal (ComputableInLogSpace.ite (equal hlayer (const 0)) (const Gate.add) (const Gate.mul))
        hgate
  refine ⟨lineEquation_mem_PSPACE_of_unaryWiring ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) hlookup ?_, ?_, ?_⟩
  · intro n g i _ a b c
    have hab : a = b := funext fun j => Fin.elim0 j
    have hac : a = c := funext fun j => Fin.elim0 j
    apply Bool.eq_iff_iff.mpr
    simp only [deepWiring, LayeredCircuit.isWiring, decide_eq_true_eq]
    exact ⟨fun hg => ⟨hg, hab, hac⟩, And.left⟩
  · simp [LineEquation.Correct, deep, LayeredCircuit.combine]
  · simp [LineEquation.Correct, deep]

/-- info: 'Cslib.Interactive.GKR.exists_delegatedLineVerifier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Interactive.GKR.exists_delegatedLineVerifier

/-- info: 'Cslib.Interactive.GKR.computableInO_evalWiringByEnumeration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Interactive.GKR.computableInO_evalWiringByEnumeration

/-- info: 'Cslib.Interactive.GKR.exists_wiringValue_verifier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cslib.Interactive.GKR.exists_wiringValue_verifier

end CslibFrontierTests.GKRWiringDelegation
