/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.CapacityCircuit

/-!
# Gates with arbitrary scalar activations and mixed capacity costs

Every gate of a real-weight program with arbitrary scalar activations `ℝ → Bool` forms its own
scalar block. Given the values of earlier gates, an input-reading gate `j` applies its activation
`(p.lines j).op.activate` to `t + c` in its aggregated weighted input sum `t`, for a constant `c`
collecting the contributions of earlier gates. When its activation changes at most `T j` times,
the gate's block has capacity cost `max 1 (4 * T j)`, while gates with zero aggregated input
weights are constant in the input sum and have cost `1`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.ActivationOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.activationSignature`,
  `Cslib.Circuits.Boolean.WeightedThreshold.activationInterpretation`: real-weight gates with
  arbitrary scalar activations `ℝ → Bool`.
* `Cslib.Circuits.Boolean.WeightedThreshold.ofWeightedThresholdOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ofWeightedThreshold`: embedding of the weighted
  threshold signature into the activation signature.
* `Cslib.Circuits.Boolean.WeightedThreshold.activationInputGates`: gates with a nonzero
  aggregated direct-input coefficient.
* `Cslib.Circuits.Boolean.WeightedThreshold.activationBlockDecomposition`: gate-by-gate scalar
  block decomposition, specializing `weightedBlockDecomposition`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.cost_activationBlockDecomposition`: exact cost
  `∏ j ∈ activationInputGates p, max 1 (4 * T j)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_activations`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_activations`: the C4 mixed
  activation capacity bound.

## References

* [S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*,
  Threshold/Internal/Activation][Schlesinger2026Algebraic]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ}

/-- A real-weight linear-combination operation with an arbitrary scalar activation. -/
structure ActivationOp where
  /-- The number of argument slots. -/
  arity : ℕ
  /-- The coefficient of each argument slot. -/
  weight : Fin arity → ℝ
  /-- The scalar activation applied to the weighted sum. -/
  activate : ℝ → Bool

/-- The signature of real-weight gates with arbitrary scalar activations. -/
abbrev activationSignature : Signature := ⟨ActivationOp, ActivationOp.arity⟩

/-- A gate applies its scalar activation to its weighted sum. -/
def activationInterpretation : Interpretation activationSignature Bool :=
  fun op x => op.activate (∑ a, op.weight a * (x a).toNat)

/-- A threshold gate is the activation `t ↦ decide (threshold ≤ t)`. -/
noncomputable def ofWeightedThresholdOp (op : Op) : ActivationOp :=
  ⟨op.arity, op.weight, fun t => decide (op.threshold ≤ t)⟩

/-- The weighted threshold basis embeds gate for gate into the activation basis. -/
noncomputable def ofWeightedThreshold : signature.Hom activationSignature :=
  ⟨ofWeightedThresholdOp, fun _ => rfl⟩

/-- Embedding a weighted threshold gate into the activation basis preserves its semantics. -/
instance preserves_ofWeightedThreshold :
    ofWeightedThreshold.Preserves interpretation activationInterpretation :=
  ⟨fun _ _ => rfl⟩

/-- The gates of an activation program with a nonzero aggregated direct-input coefficient. -/
noncomputable def activationInputGates (p : Program activationSignature n g) : Finset (Fin g) :=
  univ.filter fun gate => ∃ i, wireWeight (p.lines gate) ActivationOp.weight (.input i) ≠ 0

/-- Revealing the gate evaluation of an activation program one gate at a time gives a scalar
block decomposition with per-gate change bounds `T`. -/
noncomputable abbrev activationBlockDecomposition (p : Program activationSignature n g)
    (readout : (Fin g → Bool) → Bool) (T : Fin g → ℕ)
    (hT : ∀ j ∈ activationInputGates p, ChangesAtMost (p.lines j).op.activate (T j)) :
    BlockDecomposition
      (fun x => readout (p.eval activationInterpretation x)) (Fin g → Bool) :=
  weightedBlockDecomposition p ActivationOp.weight ActivationOp.activate readout
    (activationInputGates p) T
    (fun _ hj i => by
      classical
      by_contra hi
      exact hj (mem_filter.mpr ⟨mem_univ _, i, hi⟩))
    hT

/-- Each input-reading gate `j` costs `max 1 (4 * T j)`, and every other gate costs `1`. -/
theorem cost_activationBlockDecomposition (p : Program activationSignature n g)
    (readout : (Fin g → Bool) → Bool) (T : Fin g → ℕ)
    (hT : ∀ j ∈ activationInputGates p, ChangesAtMost (p.lines j).op.activate (T j)) :
    (activationBlockDecomposition p readout T hT).cost =
      ∏ j ∈ activationInputGates p, max 1 (4 * T j) :=
  cost_weightedBlockDecomposition ..

/-- **C4: mixed activation gate costs.** If an activation program computes `f` through a Boolean
readout of its gate values, and each input-reading gate `j` has activation changing at most `T j`
times, then `2 ^ n < 4 * K ^ 2 * ∏ j ∈ activationInputGates p, max 1 (4 * T j)`. -/
theorem two_pow_lt_of_activations (p : Program activationSignature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K : ℕ}
    (T : Fin g → ℕ)
    (hT : ∀ j ∈ activationInputGates p, ChangesAtMost (p.lines j).op.activate (T j))
    (hreadout : ∀ x, readout (p.eval activationInterpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ j ∈ activationInputGates p, max 1 (4 * T j) := by
  simpa only [cost_activationBlockDecomposition] using
    (activationBlockDecomposition p readout T hT).two_pow_lt_mul_cost
      fun b => by simpa only [hreadout] using hf b

/-- The C4 mixed-activation bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_of_activations (c : Circuit activationSignature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K : ℕ}
    (T : Fin c.size → ℕ)
    (hT : ∀ j ∈ activationInputGates c.program,
      ChangesAtMost (c.program.lines j).op.activate (T j))
    (hcomputes : ∀ x, c.eval activationInterpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ j ∈ activationInputGates c.program, max 1 (4 * T j) := by
  obtain ⟨gate, hgate⟩ := houtput
  exact two_pow_lt_of_activations c.program (fun z => z gate) T hT
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes) hf

end Cslib.Circuits.Boolean.WeightedThreshold
