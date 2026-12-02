/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Layered
public import CslibFrontier.Crypto.Computational.Homomorphic.Efficiency
public import CslibFrontier.Computability.Circuit.Boolean.Layered.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime

/-!
# Uniform polynomial-time evaluation of encrypted layers

The actual evaluator has one uniform polynomial clock for the full encoded public input.
Binary wire lookups are bounded before unary conversion. Every node's output is truncated at
the generated decryption circuit's unary input arity, which bounds state growth even on malformed
keys, links, ciphertexts and node references. Correctness, fixed widths and secrecy assumptions
are not used in these runtime certificates.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateNode`: evaluate one node and truncate its output.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateLayer`: traverse a complete layer.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateLayerStep`: advance the public loop state.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateLayers`: execute the complete public loop.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2][Gentry2009]
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Circuits Probability Turing.MultiTapeTM

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  (hevaluate : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))
  (hD : ComputableInPolyTime
    (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1))
  {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {pk : α → List Bool}
  {encryptedKey inputs : α → List (List Bool)} {node : α → Boolean.Layered.Node}
  {layer : α → List Boolean.Layered.Node}

include hD in
private theorem computableInPolyTime_decryptionArity :
    ComputableInPolyTime (fun n => secretWidth n + ciphertextWidth n) encUnary encUnary :=
  ((Boolean.computableInPolyTime_arity_code 1).comp hD).fst'

include hencrypt hevaluate hD in
/-- Execute the actual node program, including binary lookups and unconditional truncation. -/
@[fun_prop]
theorem isPPTOn_evaluateNode
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hek : ComputableInPolyTime encryptedKey input (encList encBits))
    (hinputs : ComputableInPolyTime inputs input (encList encBits))
    (hnode : ComputableInPolyTime node input Boolean.Layered.encNode) :
    IsPPTOn input encBits
      (fun a => evaluateNode D (n a) (pk a) (encryptedKey a) (inputs a) (node a)) := by
  have hfirst := ComputableInPolyTime.listGetD_binary (encA := encBits)
    (i := fun a => (node a).code.2.1) [] hinputs (by fun_prop)
  have hsecond := ComputableInPolyTime.listGetD_binary (encA := encBits)
    (i := fun a => (node a).code.2.2) [] hinputs (by fun_prop)
  have hcap := (computableInPolyTime_decryptionArity D hD).comp hn
  have hraw : IsPPTOn input encBits (fun a =>
      if (node a).code.1.1 then
        if (node a).code.1.2 then
          refreshNand D (n a) (pk a) (encryptedKey a)
            ((inputs a).getD (node a).code.2.1 []) ((inputs a).getD (node a).code.2.2 [])
        else refresh D (n a) (pk a) (encryptedKey a) ((inputs a).getD (node a).code.2.1 [])
      else E.encrypt (n a) (pk a) (node a).code.1.2) := by
    apply IsPPTOn.cond (by polytime)
    · exact IsPPTOn.cond (by polytime)
        (isPPTOn_refreshNand hencrypt hevaluate D hD hn hpk hek hfirst hsecond)
        (isPPTOn_refresh hencrypt hevaluate D hD hn hpk hek hfirst)
    · ppt
  refine (hraw.map_with (ComputableInPolyTime.bitsTakeWithInput (.snd _ _)
    (hcap.comp (.fst _ _)))).congr fun a => by cases node a <;> rfl

include hencrypt hevaluate hD in
/-- Evaluate every node of a computed layer, charging the entire input and output lists. -/
@[fun_prop]
theorem isPPTOn_evaluateLayer
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hek : ComputableInPolyTime encryptedKey input (encList encBits))
    (hinputs : ComputableInPolyTime inputs input (encList encBits))
    (hlayer : ComputableInPolyTime layer input (encList Boolean.Layered.encNode)) :
    IsPPTOn input (encList encBits)
      (fun a => evaluateLayer D (n a) (pk a) (encryptedKey a) (inputs a) (layer a)) := by
  ppt [evaluateLayer]

variable {publicKeys : α → List (List Bool)} {encryptedKeys : α → List (List (List Bool))}
  {layers : α → List (List Boolean.Layered.Node)} {state : α → ℕ × List (List Bool)}

include hencrypt hevaluate hD in
/-- Read the next public key, encrypted link and layer with a unary loop index, then advance it. -/
@[fun_prop]
theorem isPPTOn_evaluateLayerStep
    (hn : ComputableInPolyTime n input encUnary)
    (hpks : ComputableInPolyTime publicKeys input (encList encBits))
    (heks : ComputableInPolyTime encryptedKeys input (encList (encList encBits)))
    (hlayers : ComputableInPolyTime layers input
      (encList (encList Boolean.Layered.encNode)))
    (hstate : ComputableInPolyTime state input (encProd encUnary (encList encBits))) :
    IsPPTOn input (encProd encUnary (encList encBits))
      (fun a =>
        evaluateLayerStep D (n a) (publicKeys a) (encryptedKeys a) (layers a) (state a)) := by
  ppt [evaluateLayerStep]

include hencrypt hevaluate hD in
/-- Evaluate all layers with a strict polynomial clock in their full public encoding. The state
bound covers malformed keys and references, without `Scheme.Correct`, `FixedWidth` or input
validity premises. Secret keys are not arguments to the algorithm. -/
@[fun_prop]
theorem isPPTOn_evaluateLayers
    (hn : ComputableInPolyTime n input encUnary)
    (hpks : ComputableInPolyTime publicKeys input (encList encBits))
    (heks : ComputableInPolyTime encryptedKeys input (encList (encList encBits)))
    (hinputs : ComputableInPolyTime inputs input (encList encBits))
    (hlayers : ComputableInPolyTime layers input
      (encList (encList Boolean.Layered.encNode))) :
    IsPPTOn input (encList encBits)
      (fun a => evaluateLayers D (n a) (publicKeys a) (encryptedKeys a) (inputs a) (layers a)) := by
  have hcap := (computableInPolyTime_decryptionArity D hD).comp hn
  have hencoded : ComputableInPolyTime
      (fun a => (encList (encList Boolean.Layered.encNode) (layers a)).length) input encUnary :=
    ComputableInPolyTime.length_bits.comp hlayers.encoding_comp
  have hgrowth_poly : PolyBounded (fun a => (input a).length)
      (fun a => 2 + (encList (encList Boolean.Layered.encNode) (layers a)).length *
        (2 * (secretWidth (n a) + ciphertextWidth (n a)) + 1)) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by fun_prop : ComputableInPolyTime (fun a =>
        2 + (encList (encList Boolean.Layered.encNode) (layers a)).length *
          (2 * (secretWidth (n a) + ciphertextWidth (n a)) + 1))
        input encUnary).polyBounded_length
  refine (IsPPTOn.iterateWith_of_bounded_growth
    (stateEncoding := encProd encUnary (encList encBits))
    (by polytime) (by polytime) (by ppt) hgrowth_poly
    fun a state next hnext => ?_).map (by polytime)
  supp_cases hnext [evaluateLayerStep] with ⟨outputs, houtputs, rfl⟩
  have hbounds := evaluateLayer_bounds D (n a) ((publicKeys a).getD state.1 [])
    ((encryptedKeys a).getD state.1 []) state.2 ((layers a).getD state.1 []) outputs houtputs
  have hrow : (encList encBits outputs).length ≤
      ((layers a).getD state.1 []).length *
        (2 * (secretWidth (n a) + ciphertextWidth (n a)) + 1) := by
    rw [← hbounds.1]
    exact length_encList_le encBits outputs fun _ hc => by
      simpa only [encBits_apply] using hbounds.2 _ hc
  have hlayer : ((layers a).getD state.1 []).length ≤
      (encList (encList Boolean.Layered.encNode) (layers a)).length := by
    by_cases hi : state.1 < (layers a).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (length_le_length_encList Boolean.Layered.encNode _).trans
        (length_le_encList_of_mem (encList Boolean.Layered.encNode) (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      exact Nat.zero_le _
  have houtput := hrow.trans (Nat.mul_le_mul_right _ hlayer)
  enc_len

end Cslib.Crypto.Homomorphic.Scheme
