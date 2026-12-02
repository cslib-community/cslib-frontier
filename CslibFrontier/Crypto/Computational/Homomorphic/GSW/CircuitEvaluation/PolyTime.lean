/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.CircuitEvaluation
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Serialized.Evaluation.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Layered.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform native GSW circuit evaluation

The layered evaluator has one uniform polynomial clock in its full encoded input: the unary
dimensions, the circuit code and every input ciphertext. Copies are cut to the ciphertext width
and constants and NAND outputs have exactly that width, so every layer's encoding is bounded by
its node count times the ciphertext width, even on malformed circuits, references and words.
No correctness, key or noise hypothesis is used.

## Main results

* `Cslib.Crypto.Homomorphic.GSW.computableInPolyTime_constSerialized`: noiseless constants.
* `Cslib.Crypto.Homomorphic.GSW.computableInPolyTime_evaluateNode`,
  `.computableInPolyTime_evaluateLayer`, `.computableInPolyTime_evaluateLayers`: layers.
* `Cslib.Crypto.Homomorphic.GSW.computableInPolyTime_evaluateCircuit`: compile and evaluate a
  circuit, including the selection of its output wire.

## References

* [C. Gentry, A. Sahai and B. Waters, Section 3.3][GentrySahaiWaters2013]
-/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool} {n w : α → ℕ}

attribute [local fun_prop] flatMapToBitsWithInput

@[local fun_prop]
private theorem listGetD_binary_bits {wires : α → List (List Bool)} {idx : α → ℕ}
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hidx : ComputableInPolyTime idx input encNat) :
    ComputableInPolyTime (fun a => (wires a).getD (idx a) []) input encBits :=
  listGetD_binary [] hwires hidx

/-- Write a noiseless constant ciphertext, charging every output bit. -/
@[fun_prop]
theorem computableInPolyTime_constSerialized {μ : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hμ : ComputableInPolyTime μ input encBool) :
    ComputableInPolyTime (fun a => constSerialized (n a) (w a) (μ a)) input encBits := by
  polytime [constSerialized]

/-- Evaluate one node on arbitrary wires, including invalid binary references. -/
@[fun_prop]
theorem computableInPolyTime_evaluateNode {wires : α → List (List Bool)}
    {node : α → Layered.Node}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hnode : ComputableInPolyTime node input Layered.encNode) :
    ComputableInPolyTime (fun a => evaluateNode (n a) (w a) (wires a) (node a))
      input encBits := by
  have _ : ComputableInPolyTime (fun a => (node a).code) input
      (encProd (encProd encBool encBool) (encProd encNat encNat)) :=
    Layered.computableInPolyTime_nodeCode.comp hnode
  refine (show ComputableInPolyTime (fun a =>
      if (node a).code.1.1 then
        if (node a).code.1.2 then
          nandSerialized (n a) (w a) ((wires a).getD (node a).code.2.1 [])
            ((wires a).getD (node a).code.2.2 [])
        else ((wires a).getD (node a).code.2.1 []).take (((n a + 1) * w a) ^ 2)
      else constSerialized (n a) (w a) (node a).code.1.2) input encBits by fun_prop).of_enc_eq
    fun a => by cases node a <;> rfl

/-- Evaluate every node of a computed layer, charging the complete output list. -/
@[fun_prop]
theorem computableInPolyTime_evaluateLayer {wires : α → List (List Bool)}
    {layer : α → List Layered.Node}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hlayer : ComputableInPolyTime layer input (encList Layered.encNode)) :
    ComputableInPolyTime (fun a => evaluateLayer (n a) (w a) (wires a) (layer a))
      input (encList encBits) := by
  polytime [evaluateLayer]

/-- Every node output has at most the square ciphertext width, on arbitrary wires. -/
theorem length_evaluateNode_le (n w : ℕ) (wires : List (List Bool)) (node : Layered.Node) :
    (evaluateNode n w wires node).length ≤ ((n + 1) * w) ^ 2 := by
  cases node with
  | const μ => exact (length_constSerialized n w μ).le
  | copy i => exact List.length_take_le _ _
  | nand i j => exact (length_nandSerialized n w _ _).le

/-- Evaluate all layers in order, with a uniform polynomial clock on arbitrary inputs. Each layer
adds at most its node count times the encoded ciphertext width. -/
@[fun_prop]
theorem computableInPolyTime_evaluateLayers {wires : α → List (List Bool)}
    {layers : α → List (List Layered.Node)}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hlayers : ComputableInPolyTime layers input (encList (encList Layered.encNode))) :
    ComputableInPolyTime (fun a => evaluateLayers (n a) (w a) (wires a) (layers a))
      input (encList encBits) := by
  let growth (a : α) :=
    (encList (encList Layered.encNode) (layers a)).length * (2 * ((n a + 1) * w a) ^ 2 + 1)
  have hpoly : PolyBounded (fun a => (input a).length) growth :=
    (show ComputableInPolyTime growth input encUnary by
      have _ := (encoding_length (encList (encList Layered.encNode))).comp hlayers
      dsimp only [growth]
      fun_prop).polyBounded_length.mono fun _ => by simp [encUnary_apply]
  unfold evaluateLayers
  refine foldlWithInput_of_bounded_growth (encA := encList Layered.encNode)
    (step := fun a => evaluateLayer (n a) (w a)) hwires
    ⟨hlayers, by fun_prop, inferInstance, inferInstance⟩ ⟨hpoly, fun a state layer hlayer => ?_⟩
  have hrow : (encList encBits (evaluateLayer (n a) (w a) state layer)).length ≤
      layer.length * (2 * ((n a + 1) * w a) ^ 2 + 1) := by
    simpa only [evaluateLayer, List.length_map] using
      length_encList_le encBits (evaluateLayer (n a) (w a) state layer) fun c hc => by
        obtain ⟨node, _, rfl⟩ := List.mem_map.mp hc
        simpa only [encBits_apply] using length_evaluateNode_le (n a) (w a) state node
  have hle : layer.length ≤ (encList (encList Layered.encNode) (layers a)).length :=
    (length_le_length_encList Layered.encNode _).trans
      (length_le_encList_of_mem (encList Layered.encNode) hlayer)
  exact hrow.trans (Nat.le_add_left_of_le (Nat.mul_le_mul_right _ hle))

/-- Compile a circuit given by its unary arity and code, evaluate it on arbitrary ciphertext
words and select its first designated output, in native polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evaluateCircuit {C : α → Σ k, Circuit signature k 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hC : ComputableInPolyTime C input (encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    ComputableInPolyTime (fun a => evaluateCircuit (n a) (w a) (C a) (inputs a))
      input encBits := by
  have hv := (Boolean.computableInPolyTime_arity_code 1).comp hC
  have hcompiled := Layered.computableInPolyTime_compile hv.fst' hv.snd'
  exact listGetD_binary_bits (computableInPolyTime_evaluateLayers hn hw hinputs hcompiled.fst')
    (by fun_prop)

end Cslib.Crypto.Homomorphic.GSW
