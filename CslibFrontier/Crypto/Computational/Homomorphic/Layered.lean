/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Layered
public import CslibFrontier.Crypto.Computational.Homomorphic.Refresh
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Crypto.Computational.Homomorphic.Efficiency
import CslibFrontier.Computability.Circuit.Boolean.Layered.PolyTime
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Homomorphic evaluation of consecutive layers: algorithms, correctness and runtime

Constants are encrypted under the target public key, copies are refreshed, and NANDs use the
augmented decryption circuit. Every output is truncated to the base decryption circuit's arity.
On valid executions truncation changes nothing; on malformed inputs it still bounds the next layer's
wire volume. This unconditional bound is needed for strict polynomial-time evaluation.

Only public keys and encrypted key links are runtime inputs. Secret keys appear in correctness
predicates, never in the evaluator. `EncryptedWires` pairs every plaintext with a ciphertext of
the required width and decryption, without asserting that intermediate ciphertexts are fresh.
Along a generated key chain, the loop advances the invariant one key per scheduled layer, and
the evaluator admits a uniform strict polynomial clock in the full encoded public input without
correctness, fixed-width or secrecy premises.

`Homomorphic.Evaluation` composes this theorem with the ordinary-circuit compiler and output
selection. `Homomorphic.Leveled.Correctness` packages the endpoint distinction in a
depth-budgeted scheme; security remains a separate obligation.

## Main definitions

* `Cslib.Crypto.Homomorphic.Scheme.EncryptedWires`: the invariant between adjacent layers.
* `Cslib.Crypto.Homomorphic.Scheme.evaluateNode`: evaluate and bound a single node.
* `Cslib.Crypto.Homomorphic.Scheme.evaluateLayer`: traverse a layer with independent calls.
* `Cslib.Crypto.Homomorphic.Scheme.evaluateLayers`: the public bounded loop over all layers.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.encryptedWires_evaluateLayer`: correct evaluation from the
  preceding key to the target key, including constants, copies and repeated inputs.
* `Cslib.Crypto.Homomorphic.Scheme.encryptedWires_evaluateLayers`: the complete loop preserves
  the layer invariant along a valid chain.
* `Cslib.Crypto.Homomorphic.Scheme.encryptedWires_evaluateLayers_of_generatedChain`: correctness
  for every supported key-chain sample and pointwise fresh input encryptions.
* `Cslib.Crypto.Homomorphic.Scheme.encryptedWires_evaluateLayers_drop`: evaluating a layer
  schedule starting at an arbitrary offset in a generated key chain.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateNode`: evaluate one node and truncate its output.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateLayer`: traverse a complete layer.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateLayerStep`: advance the public loop state.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_evaluateLayers`: execute the complete public loop.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2,
  pp. 171--172][Gentry2009]
-/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Circuits.Boolean

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- Pair the plaintext wires with ciphertexts of the right width and decryption. This includes
equality of wire counts, and makes no fresh-encryption assumption. -/
def EncryptedWires (E : Scheme) (ciphertextWidth : ℕ → ℕ) (n : ℕ) (sk : List Bool)
    (bits : List Bool) (inputs : List (List Bool)) : Prop :=
  List.Forall₂ (fun bit ciphertext =>
    ciphertext.length = ciphertextWidth n ∧ E.decrypt n sk ciphertext = bit) bits inputs

/-- A valid wire lookup preserves both width and decryption. -/
theorem EncryptedWires.getD {n : ℕ} {sk bits : List Bool} {inputs : List (List Bool)}
    (h : E.EncryptedWires ciphertextWidth n sk bits inputs) {i : ℕ} (hi : i < bits.length) :
    (inputs.getD i []).length = ciphertextWidth n ∧
      E.decrypt n sk (inputs.getD i []) = bits.getD i false :=
  List.Forall₂.getD h hi false []

/-- Selecting valid ciphertext wires preserves their width and plaintexts, with no key change.
Output order and repetitions are exactly those of the index list. -/
theorem EncryptedWires.select {n : ℕ} {sk bits : List Bool} {inputs : List (List Bool)}
    (h : E.EncryptedWires ciphertextWidth n sk bits inputs) {outputs : List ℕ}
    (houtputs : ∀ i ∈ outputs, i < bits.length) :
    E.EncryptedWires ciphertextWidth n sk (BitString.readPositions outputs bits)
      (outputs.map (inputs.getD · [])) := by
  simp only [EncryptedWires, BitString.readPositions, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same]
  exact fun i hi => h.getD (houtputs i hi)

/-- Fresh encryptions initialize the stronger invariant used after evaluation. -/
theorem FreshInputs.encryptedWires (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    {bits : List Bool} {inputs : List (List Bool)} (h : E.FreshInputs n keys.1 bits inputs) :
    E.EncryptedWires ciphertextWidth n keys.2 bits inputs :=
  h.imp fun bit ciphertext hc =>
    ⟨hwidth.encrypt_length n keys hkeys bit ciphertext hc,
      hE.decrypt_encrypt n keys hkeys bit ciphertext hc⟩

/-- Truncation at the decryption circuit's input arity leaves every valid ciphertext unchanged.
The arity can be read from the generated circuit without computing the width functions. -/
theorem take_decryptionArity_eq {n : ℕ} {ciphertext : List Bool}
    (h : ciphertext.length = ciphertextWidth n) :
    ciphertext.take (secretWidth n + ciphertextWidth n) = ciphertext :=
  List.take_of_length_le (by omega)

/-- Evaluate one node under the target public key, then bound its result on every input. -/
def evaluateNode (n : ℕ) (pk : List Bool) (encryptedKey inputs : List (List Bool))
    (node : Layered.Node) : ProbComp (List Bool) :=
  (List.take (secretWidth n + ciphertextWidth n)) <$>
    match node with
    | .const bit => E.encrypt n pk bit
    | .copy i => refresh D n pk encryptedKey (inputs.getD i [])
    | .nand i j => refreshNand D n pk encryptedKey (inputs.getD i []) (inputs.getD j [])

/-- Execute each node using the same preceding layer and encrypted secret key. -/
def evaluateLayer (n : ℕ) (pk : List Bool) (encryptedKey inputs : List (List Bool))
    (layer : List Layered.Node) : ProbComp (List (List Bool)) :=
  layer.mapM (evaluateNode D n pk encryptedKey inputs)

/-- One level of the public loop. The state stores the next level and its current wires.
The public-key list starts at the first target key, after the input-encryption key. -/
def evaluateLayerStep (n : ℕ) (publicKeys : List (List Bool))
    (encryptedKeys : List (List (List Bool))) (layers : List (List Layered.Node))
    (state : ℕ × List (List Bool)) : ProbComp (ℕ × List (List Bool)) :=
  (fun outputs => (state.1 + 1, outputs)) <$>
    evaluateLayer D n (publicKeys.getD state.1 []) (encryptedKeys.getD state.1 [])
      state.2 (layers.getD state.1 [])

/-- Evaluate all scheduled layers. Missing public data uses empty defaults; correctness requires
a valid chain, while the efficiency certificate covers these malformed inputs as well. -/
def evaluateLayers (n : ℕ) (publicKeys : List (List Bool))
    (encryptedKeys : List (List (List Bool))) (inputs : List (List Bool))
    (layers : List (List Layered.Node)) : ProbComp (List (List Bool)) :=
  Prod.snd <$> OracleComp.iterate layers.length
    (evaluateLayerStep D n publicKeys encryptedKeys layers) (0, inputs)

/-- A node's output is bounded even with invalid wires, keys, or encrypted key links. -/
theorem length_evaluateNode_le (n : ℕ) (pk : List Bool) (encryptedKey inputs : List (List Bool))
    (node : Layered.Node) (result : List Bool)
    (h : result ∈ (ProbComp.eval (evaluateNode D n pk encryptedKey inputs node)).support) :
    result.length ≤ secretWidth n + ciphertextWidth n := by
  rw [evaluateNode.eq_def, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact List.length_take_le _ _

/-- Every execution has the scheduled number of output wires, each bounded by the decryption
circuit's arity. No correctness, validity, or key-generation premise is used. -/
theorem evaluateLayer_bounds (n : ℕ) (pk : List Bool) (encryptedKey inputs : List (List Bool))
    (layer : List Layered.Node) (outputs : List (List Bool))
    (h : outputs ∈ (ProbComp.eval (evaluateLayer D n pk encryptedKey inputs layer)).support) :
    outputs.length = layer.length ∧
      ∀ ciphertext ∈ outputs, ciphertext.length ≤ secretWidth n + ciphertextWidth n := by
  rw [evaluateLayer, ProbComp.mem_support_mapM_iff] at h
  refine ⟨h.length_eq.symm, ?_⟩
  induction h with
  | nil => simp
  | cons hnode _ ih =>
    exact List.forall_mem_cons.mpr ⟨length_evaluateNode_le D n pk encryptedKey inputs _ _ hnode, ih⟩

/-- Valid nodes move the invariant to the target key. No intermediate freshness is needed. -/
theorem evaluateNode_correct (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Bootstrappable D)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (sk : List Bool) (hsk : sk.length = secretWidth n)
    (encryptedKey : List (List Bool)) (hek : E.FreshInputs n keys.1 sk encryptedKey)
    (bits : List Bool) (inputs : List (List Bool))
    (hinputs : E.EncryptedWires ciphertextWidth n sk bits inputs)
    (node : Layered.Node) (hnode : node.Valid bits.length) (result : List Bool)
    (hresult : result ∈
      (ProbComp.eval (evaluateNode D n keys.1 encryptedKey inputs node)).support) :
    result.length = ciphertextWidth n ∧ E.decrypt n keys.2 result = node.eval bits := by
  rw [evaluateNode.eq_def, ProbComp.eval_map, PMF.mem_support_map_iff] at hresult
  obtain ⟨raw, hraw, rfl⟩ := hresult
  suffices hrawSpec : raw.length = ciphertextWidth n ∧
      E.decrypt n keys.2 raw = node.eval bits by
    simpa only [take_decryptionArity_eq hrawSpec.1] using hrawSpec
  cases node with
  | const bit =>
    exact ⟨hwidth.encrypt_length n keys hkeys bit raw hraw,
      hE.decrypt_encrypt n keys hkeys bit raw hraw⟩
  | copy _ =>
    have hi := hinputs.getD hnode
    exact ⟨length_refresh D hwidth hD n keys hkeys sk _ hsk hi.1 encryptedKey hek raw hraw,
      (decrypt_refresh D hE hD n keys hkeys sk _ hsk hi.1 encryptedKey hek raw hraw).trans hi.2⟩
  | nand _ _ =>
    have hi := hinputs.getD hnode.1
    have hj := hinputs.getD hnode.2
    have hdec :=
      decrypt_refreshNand D hE hD n keys hkeys sk _ _ hsk hi.1 hj.1 encryptedKey hek raw hraw
    exact ⟨length_refreshNand D hwidth hD n keys hkeys sk _ _ hsk hi.1 hj.1 encryptedKey hek
      raw hraw, by simpa only [Layered.Node.eval, hi.2, hj.2] using hdec⟩

/-- Evaluating a valid layer preserves the exact wire count, ciphertext width and plaintext
values under the next key. -/
theorem encryptedWires_evaluateLayer (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Bootstrappable D)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (sk : List Bool) (hsk : sk.length = secretWidth n)
    (encryptedKey : List (List Bool)) (hek : E.FreshInputs n keys.1 sk encryptedKey)
    (bits : List Bool) (inputs : List (List Bool))
    (hinputs : E.EncryptedWires ciphertextWidth n sk bits inputs)
    (layer : List Layered.Node) (hlayer : ∀ node ∈ layer, node.Valid bits.length)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateLayer D n keys.1 encryptedKey inputs layer)).support) :
    E.EncryptedWires ciphertextWidth n keys.2 (Layered.evalLayer bits layer) outputs := by
  rw [evaluateLayer, ProbComp.mem_support_mapM_iff] at houtputs
  rw [EncryptedWires, Layered.evalLayer, List.forall₂_map_left_iff]
  induction houtputs with
  | nil => exact .nil
  | cons hnode _ ih =>
    exact .cons (evaluateNode_correct D hE hwidth hD n keys hkeys sk hsk encryptedKey hek
      bits inputs hinputs _ (hlayer _ (by simp)) _ hnode) (ih fun _ hn => hlayer _ (by simp [hn]))

end Cslib.Crypto.Homomorphic.Scheme

end

public section

section

namespace Cslib.Crypto.Homomorphic.Scheme

open Circuits.Boolean

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- Evaluate all layers along an acyclic key chain. Correctness requires valid references;
the public algorithm itself is defined on every input. The initial wires may already be
evaluated ciphertexts, provided that their width and decryption are correct. -/
theorem encryptedWires_evaluateLayers (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Bootstrappable D)
    (n : ℕ) (keys : List (List Bool × List Bool))
    (links : List (List (List Bool))) (layers : List (List Layered.Node))
    (hcount : layers.length + 1 ≤ keys.length)
    (hkeys : ∀ key ∈ keys, key ∈ (ProbComp.eval (E.keyGen n)).support)
    (hlinks : E.ValidLinks n keys links) (bits : List Bool) (inputs : List (List Bool))
    (hinputs : E.EncryptedWires ciphertextWidth n (keys.getD 0 ([], [])).2 bits inputs)
    (hvalid : Layered.WellFormed bits.length layers) (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateLayers D n (keys.tail.map Prod.fst) links inputs layers)).support) :
    E.EncryptedWires ciphertextWidth n (keys.getD layers.length ([], [])).2
      (Layered.eval bits layers) outputs := by
  have hkey (i : ℕ) (hi : i ≤ layers.length) :
      keys.getD i ([], []) ∈ (ProbComp.eval (E.keyGen n)).support := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hkeys _ (List.getElem_mem _)
  have hpk (i : ℕ) :
      (keys.tail.map Prod.fst).getD i [] = (keys.getD (i + 1) ([], [])).1 := by
    change (keys.tail.map Prod.fst).getD i (Prod.fst (([], []) : List Bool × List Bool)) = _
    rw [List.getD_map]
    cases keys <;> rfl
  rw [evaluateLayers, ProbComp.eval_map, PMF.mem_support_map_iff] at houtputs
  obtain ⟨state, hstate, rfl⟩ := houtputs
  simpa only [List.take_length] using (ProbComp.iterate_invariant layers.length
    (evaluateLayerStep D n (keys.tail.map Prod.fst) links layers) (0, inputs)
    (fun i state => state.1 = i ∧
      E.EncryptedWires ciphertextWidth n (keys.getD i ([], [])).2
        (Layered.eval bits (layers.take i)) state.2)
    ⟨rfl, hinputs⟩
    (fun i hi state hinvariant next hnext => by
      rw [evaluateLayerStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
      obtain ⟨newWires, hnewWires, rfl⟩ := hnext
      rw [hinvariant.1, hpk] at hnewWires
      refine ⟨congrArg (· + 1) hinvariant.1, ?_⟩
      rw [Layered.eval_take_succ bits layers hi]
      exact encryptedWires_evaluateLayer D hE hwidth hD n (keys.getD (i + 1) ([], []))
        (hkey _ (by omega)) (keys.getD i ([], [])).2
        (hwidth.secret_length n _ (hkey i hi.le)) (links.getD i [])
        (hlinks.getD (by have := hlinks.length_eq; omega))
        (Layered.eval bits (layers.take i)) state.2 hinvariant.2
        (layers.getD i []) (hvalid.valid_getD hi) newWires hnewWires)
    state hstate).2

/-- The actual sampler supplies all key and link premises. Each fresh input is under the
initial key, and each final output decrypts under the key after the last scheduled layer. -/
theorem encryptedWires_evaluateLayers_of_generatedChain (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Bootstrappable D)
    (n : ℕ) (keys : List (List Bool × List Bool))
    (links : List (List (List Bool))) (layers : List (List Layered.Node))
    (hchain : (keys, links) ∈ (ProbComp.eval (E.generateKeyChain n layers.length)).support)
    (bits : List Bool) (inputs : List (List Bool))
    (hinputs : E.FreshInputs n (keys.getD 0 ([], [])).1 bits inputs)
    (hvalid : Layered.WellFormed bits.length layers) (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateLayers D n (keys.tail.map Prod.fst) links inputs layers)).support) :
    E.EncryptedWires ciphertextWidth n (keys.getD layers.length ([], [])).2
      (Layered.eval bits layers) outputs := by
  obtain ⟨hcount, hkeys, hlinks⟩ :=
    (E.mem_support_generateKeyChain_iff n layers.length keys links).1 hchain
  have hfirst : keys.getD 0 ([], []) ∈ (ProbComp.eval (E.keyGen n)).support := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hkeys _ (List.getElem_mem _)
  exact encryptedWires_evaluateLayers D hE hwidth hD n keys links layers hcount.ge hkeys hlinks
    bits inputs (hinputs.encryptedWires hE hwidth hfirst) hvalid outputs houtputs

/-- Evaluate a layer schedule starting at index `start` in a generated key chain of total depth
`total`, advancing the wire invariant from key `start` to key `start + layers.length`. -/
theorem encryptedWires_evaluateLayers_drop (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Bootstrappable D)
    (n total start : ℕ) (keys : List (List Bool × List Bool))
    (links : List (List (List Bool))) (layers : List (List Layered.Node))
    (htotal : start + layers.length ≤ total)
    (hchain : (keys, links) ∈ (ProbComp.eval (E.generateKeyChain n total)).support)
    (bits : List Bool) (inputs : List (List Bool))
    (hinputs : E.EncryptedWires ciphertextWidth n (keys.getD start ([], [])).2 bits inputs)
    (hvalid : Layered.WellFormed bits.length layers) (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateLayers D n ((keys.map Prod.fst).tail.drop start)
        (links.drop start) inputs layers)).support) :
    E.EncryptedWires ciphertextWidth n (keys.getD (start + layers.length) ([], [])).2
      (Layered.eval bits layers) outputs := by
  obtain ⟨hcount, hkeys, hlinks⟩ :=
    (E.mem_support_generateKeyChain_iff n total keys links).1 hchain
  have hpk :
      (keys.map Prod.fst).tail.drop start = (keys.drop start).tail.map Prod.fst := by
    cases keys <;> simp [List.map_drop]
  have hgetEnd : (keys.drop start).getD layers.length ([], []) =
      keys.getD (start + layers.length) ([], []) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hpk] at houtputs
  rw [← hgetEnd]
  exact encryptedWires_evaluateLayers D hE hwidth hD n (keys.drop start)
    (links.drop start) layers (by rw [List.length_drop]; omega)
    (fun k hk => hkeys k (List.mem_of_mem_drop hk)) (hlinks.drop start) bits inputs
    (by simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using hinputs)
    hvalid outputs houtputs

end Cslib.Crypto.Homomorphic.Scheme

end

section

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
  have _ := computableInPolyTime_decryptionArity D hD
  have hraw : IsPPTOn input encBits (fun a =>
      if (node a).code.1.1 then
        if (node a).code.1.2 then
          refreshNand D (n a) (pk a) (encryptedKey a)
            ((inputs a).getD (node a).code.2.1 []) ((inputs a).getD (node a).code.2.2 [])
        else refresh D (n a) (pk a) (encryptedKey a) ((inputs a).getD (node a).code.2.1 [])
      else E.encrypt (n a) (pk a) (node a).code.1.2) := by
    have _ := ComputableInPolyTime.listGetD_binary (encA := encBits)
      (i := fun a => (node a).code.2.1) [] hinputs (by fun_prop)
    have _ := ComputableInPolyTime.listGetD_binary (encA := encBits)
      (i := fun a => (node a).code.2.2) [] hinputs (by fun_prop)
    realize_ppt
  refine (hraw.map_with
    (f := fun a x => x.take (secretWidth (n a) + ciphertextWidth (n a)))
    (by realize_ppt)).congr fun a => by cases node a <;> rfl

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
      (fun a => evaluateLayer D (n a) (pk a) (encryptedKey a) (inputs a) (layer a)) :=
  IsPPTOn.mapMWith (element := Boolean.Layered.encNode) (by realize_ppt) hlayer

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
  realize_ppt [evaluateLayerStep]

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
  have _ := (computableInPolyTime_decryptionArity D hD).comp hn
  refine (IsPPTOn.iterateWith_of_bounded_growth
    (stateEncoding := encProd encUnary (encList encBits))
    (growth := fun a => 2 + (encList (encList Boolean.Layered.encNode) (layers a)).length *
      (2 * (secretWidth (n a) + ciphertextWidth (n a)) + 1))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by growth_poly)
    fun a state next hnext => ?_).map (by realize_ppt)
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

end

end
