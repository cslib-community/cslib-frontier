/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Algorithms.Lean.GraphIsomorphism.Nonuniform
public meta import CslibFrontier.Algorithms.Lean.GraphIsomorphism.Nonuniform

/-! Concrete clients for exhaustive synthesis and minimum graph-isomorphism advice.
Large advice is verified semantically; only tiny instances execute the exhaustive synthesizer. -/

set_option linter.privateModule false

namespace CslibFrontierTests.GraphIsomorphismNonuniform

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Algorithms.Lean.GraphIsomorphism

-- With no inputs and no gates, no scalar output exists.
example : synthesize? (n := 0) (fun _ => false) 0 = none := by decide

-- A zero-gate circuit can read its input but cannot negate it.
example : (synthesize? (fun x : BitString 1 => x 0) 0).isSome = true := by decide
example : synthesize? (fun x : BitString 1 => !(x 0)) 0 = none := by decide

-- Execute the complete increasing-budget search and the resulting zero-input circuit.
/-- info: (1, true) -/
#guard_msgs in
#eval let c := minimize (n := 0) (fun _ => true)
      (c.size, c.eval interpretation Fin.elim0 0)

-- Execute a nonconstant synthesis problem and check both input values.
/-- info: (1, true, false) -/
#guard_msgs in
#eval let c := minimize (fun x : BitString 1 => !(x 0))
      (c.size, c.eval interpretation (fun _ => false) 0,
        c.eval interpretation (fun _ => true) 0)

private def path : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
private def triangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩
private def relabeledPath : Graph := ⟨[7, 5, 9, 5], [(9, 5), (5, 7), (7, 100)]⟩

-- Exhaustive preprocessing follows the existing semantics for duplicate declarations and
-- edges whose endpoints are not both declared vertices.
example : denseDecision 3 (denseInput 3 path relabeledPath) = true := by decide
example : denseDecision 3 (denseInput 3 path triangle) = false := by decide

-- Empty graphs are isomorphic; an isolated vertex remains distinct from an empty graph.
example : denseDecision 0 Fin.elim0 = true := by decide
example : runWithCircuit (adviceCircuit 0) ⟨⟨[], []⟩, ⟨[3], []⟩⟩ = false := by decide

-- The evaluator consumes precomputed advice, with correctness obtained from the dense circuit
-- specification rather than re-running its enormous offline synthesis.
example : runWithCircuit (adviceCircuit 3) ⟨path, relabeledPath⟩ = true := by
  simp only [runWithCircuit, ← Circuit.eval_eq_evalOutput, eval_adviceCircuit]
  decide

example : runWithCircuit (adviceCircuit 3) ⟨path, triangle⟩ = false := by
  simp only [runWithCircuit, ← Circuit.eval_eq_evalOutput, eval_adviceCircuit]
  decide

-- Check the first vertex-count guard independently of the second.
example : runWithCircuit (adviceCircuit 0) ⟨⟨[3], []⟩, ⟨[], []⟩⟩ = false := by decide

-- Malformed dense input: two identical looped matrices must still be rejected.
example : denseDecision 1 (fun _ => true) = false := by decide

-- Malformed dense input: both matrices are identical but asymmetric. Their sole true entries
-- are (0,1), at row-major indices 1 and 5.
example : denseDecision 2 (fun i => decide (i.val = 1 ∨ i.val = 5)) = false := by decide

-- Actual GI advice generation is executable even at the zero-vertex boundary.
/-- info: (1, true) -/
#guard_msgs in
#eval let c := adviceCircuit 0
      (c.size, c.eval interpretation Fin.elim0 0)

end CslibFrontierTests.GraphIsomorphismNonuniform
