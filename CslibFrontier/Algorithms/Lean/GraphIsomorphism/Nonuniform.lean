/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.GraphIsomorphism.Decision
public import CslibFrontier.Computability.Circuit.Boolean.Minimize
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

/-!
# Minimum nonuniform graph-isomorphism circuits

`adviceCircuit n` constructs a smallest De Morgan circuit for graph isomorphism on pairs of
`n`-vertex simple graphs represented by `2 * n²` adjacency bits. Malformed matrices are rejected.
The construction exhaustively synthesizes a circuit offline; evaluation takes the resulting
circuit as an explicit argument. Advice depends only on `n`, never on the input graphs.

The formal results are unconditional correctness and minimum gate count. They do not prove
Babai's quasipolynomial upper bound: that remaining formalization is tracked in
[issue #11385](https://github.com/cslib-community/cslib-frontier/issues/11385).
Mathematically, Babai's corrected graph-isomorphism algorithm and time-to-circuit simulation
provide quasipolynomial-size circuits, so minimum circuits satisfy the same asymptotic bound.
The exhaustive preprocessing itself has no such time bound. The source for the external
algorithmic bound is [Babai's corrected manuscript, abstract][Babai2017GraphIsomorphism].

`runWithCircuit` accepts the precomputed circuit and graphs in the existing edge-list model.
It first checks the vertex counts and uses the certified gate-list evaluator, preserving the
distinction between advice generation and online evaluation. Its correctness theorem uses the
existing `Complexity.GraphIsomorphism` problem; it does not change the graph representation or encode an isomorphism witness as input.

## Main definitions

* `Cslib.Algorithms.Lean.GraphIsomorphism.adviceCircuit`: executable offline synthesis of the
  minimum circuit for a fixed vertex count.
* `Cslib.Algorithms.Lean.GraphIsomorphism.runWithCircuit`: evaluation with explicit circuit advice.

## Main results

* `Cslib.Algorithms.Lean.GraphIsomorphism.eval_adviceCircuit`: agreement with the complete dense
  truth table, including malformed inputs.
* `Cslib.Algorithms.Lean.GraphIsomorphism.size_adviceCircuit`: optimality in the existing De
  Morgan circuit-size measure.
* `Cslib.Algorithms.Lean.GraphIsomorphism.runWithCircuit_adviceCircuit_eq_true_iff`: correctness
  on edge-list graph instances, with the vertex-count checks included.
-/

public section

namespace Cslib.Algorithms.Lean.GraphIsomorphism

open Circuits Circuits.Boolean Complexity

/-- Offline synthesis of a minimum De Morgan circuit for the complete dense graph-isomorphism
truth table at vertex count `n`. All advice is determined by `n` alone. -/
def adviceCircuit (n : ℕ) : Circuit signature (2 * (n * n)) 1 :=
  minimize (denseDecision n)

/-- Every dense input, including malformed matrices, receives the same answer as the exhaustive
decision procedure. -/
@[simp]
theorem eval_adviceCircuit (n : ℕ) (x : BitString (2 * (n * n))) :
    (adviceCircuit n).eval interpretation x 0 = denseDecision n x :=
  congrFun (minimize_computes (denseDecision n) x) 0

/-- The synthesized advice attains the existing De Morgan gate complexity of the dense
graph-isomorphism function. This equality is an optimality statement, not a quasipolynomial bound. -/
theorem size_adviceCircuit (n : ℕ) :
    (adviceCircuit n).size = complexity interpretation (single (denseDecision n)) :=
  size_minimize_eq_complexity (denseDecision n)

/-- Evaluate already synthesized circuit advice on edge-list graphs. Reject an input unless
both graphs have the vertex count expected by the circuit. This function does not synthesize
the advice. -/
@[expose]
def runWithCircuit {n : ℕ} (c : Circuit signature (2 * (n * n)) 1)
    (x : GraphIsomorphismInstance) : Bool :=
  decide (x.first.distinctVertices.length = n) &&
    decide (x.second.distinctVertices.length = n) &&
    evalOutput (List.ofFn (denseInput n x.first x.second)) c.code.1 (c.outputs 0).toNat

/-- Evaluation using the synthesized advice accepts exactly the isomorphic graph pairs of the
expected vertex count. Repeated vertices and undeclared edge endpoints follow the existing
graph-isomorphism semantics. -/
theorem runWithCircuit_adviceCircuit_eq_true_iff (n : ℕ) (x : GraphIsomorphismInstance) :
    runWithCircuit (adviceCircuit n) x = true ↔
      x.first.distinctVertices.length = n ∧ x.second.distinctVertices.length = n ∧
        x ∈ Complexity.GraphIsomorphism := by
  simp only [runWithCircuit, ← Circuit.eval_eq_evalOutput, Bool.and_eq_true,
    decide_eq_true_eq, eval_adviceCircuit]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h⟩
    exact ⟨h₀, h₁, (denseDecision_denseInput_eq_true_iff h₀ h₁).mp h⟩
  · rintro ⟨h₀, h₁, h⟩
    exact ⟨⟨h₀, h₁⟩, (denseDecision_denseInput_eq_true_iff h₀ h₁).mpr h⟩

end Cslib.Algorithms.Lean.GraphIsomorphism
