/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Circular
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation
public import CslibFrontier.Crypto.Encoding
import CslibFrontier.Crypto.Computational.Homomorphic.Efficiency
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.DepthTime.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Fixed-key homomorphic bootstrapping: construction, correctness, runtime and security

Generate one base key and publish encryptions of its secret bits under the same public key.
Every compiled circuit layer reuses this artifact. The private key and ciphertext representation
remain those of the base scheme: no tag, depth budget or key transition is needed.

Evaluation accepts every finite De Morgan circuit, and all algorithms are total on their raw
inputs. Decryption executes the actual decryption circuit on padded or truncated input. The
same supported base key and self-encrypted secret can be reused at every compiled layer,
preserving exact ciphertext width and decryption even when inputs are outputs of previous
evaluations (GHV multi-hop notion [GentryHaleviVaikuntanathan2010], instantiated by
`evaluate_twoHop_spec`). Uniform strict PPT certificates require only base algorithm
certificates and a uniform generator for the decryption circuits.

For security, the circular premise concerns the actual joint public artifact: one public key
and the complete vector encrypting its own secret bits. The proof replaces self-encryptions by
zero encryptions in each challenge world, and reduces the middle comparison to ordinary base
IND-CPA via an explicit `zeroAdversary` that samples an independent key only to learn the
common supported secret length. No efficient width function, correctness or bootstrappability
premise is needed for this security transfer.

## Main definitions

* `Cslib.Crypto.Homomorphic.FixedKey.encPublicKey`: the serialized public artifact.
* `Cslib.Crypto.Homomorphic.FixedKey.publicKeyDecoder`: its total decoder.
* `Cslib.Crypto.Homomorphic.FixedKey.keyGen`: sample one key and its self-encrypted secret.
* `Cslib.Crypto.Homomorphic.FixedKey.evaluateCircuit`: compile and evaluate under the same key.
* `Cslib.Crypto.Homomorphic.FixedKey.scheme`: the actual construction for every finite circuit.
* `Cslib.Crypto.Homomorphic.FixedKey.decryptionCircuits`: reuse the actual decryption circuit.
* `Cslib.Crypto.Homomorphic.FixedKey.publicKeyGame`: adaptive challenge on a public artifact.
* `Cslib.Crypto.Homomorphic.FixedKey.zeroAdversary`: the actual base-game reduction.

## Main results

* `Cslib.Crypto.Homomorphic.FixedKey.mem_support_keyGen_iff`: exact supported key artifacts.
* `Cslib.Crypto.Homomorphic.FixedKey.encryptedWires_evaluateCircuit`: arbitrary circuit outputs
  retain their plaintexts and width under the same key.
* `Cslib.Crypto.Homomorphic.FixedKey.evaluate_spec`: the constructed evaluator accepts earlier
  evaluated ciphertexts with the correct width and decryption.
* `Cslib.Crypto.Homomorphic.FixedKey.encryptedWires_of_evaluate`: outputs of pointwise fixed-key
  evaluations again satisfy the wire invariant and can be fed into further evaluations.
* `Cslib.Crypto.Homomorphic.FixedKey.evaluate_twoHop_spec`: two-hop fixed-key evaluation produces
  a base-width ciphertext that decrypts to the composed circuit value.
* `Cslib.Crypto.Homomorphic.FixedKey.correct`: perfect correctness for every finite circuit.
* `Cslib.Crypto.Homomorphic.FixedKey.fixedWidth`: unchanged secret and ciphertext widths.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_keyGen`: generate the fixed public artifact.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_encrypt`: encrypt after total artifact decoding.
* `Cslib.Crypto.Homomorphic.FixedKey.computableInPolyTime_decrypt`: execute decryption.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_evaluate`: evaluate the complete circuit uniformly.
* `Cslib.Crypto.Homomorphic.FixedKey.polynomiallyBounded_widths`: bound both unchanged widths.
* `Cslib.Crypto.Homomorphic.FixedKey.polynomiallyBounded_decryptionSize`: bound circuit size.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_publicKeyGame`: native artifact postprocessing.
* `Cslib.Crypto.Homomorphic.FixedKey.isPPT_zeroAdversary`: native reduction admissibility.
* `Cslib.Crypto.Homomorphic.FixedKey.eval_zeroAdversary`: exact zero-vector simulation.
* `Cslib.Crypto.Homomorphic.FixedKey.negligible_publicKeyGame`: replacing the self-encrypted
  public vector by zero encryptions changes either adaptive challenge world negligibly.
* `Cslib.Crypto.Homomorphic.FixedKey.advantage_keyGen_le`: exact pointwise base-to-circular
  advantage bound for `keyGen E` without a decryption-circuit parameter.
* `Cslib.Crypto.Homomorphic.FixedKey.indCPA_scheme`: the actual fixed-key scheme preserves
  IND-CPA under the explicit additional one-key circular premise.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, pp. 171--172,
  the self-loop construction][Gentry2009]
* [D. Boneh, S. Halevi, M. Hamburg, R. Ostrovsky,
  *Circular-Secure Encryption from Decision Diffie-Hellman*][BonehHaleviHamburgOstrovsky2008],
  Section 2.1.
* [C. Gentry, S. Halevi, and V. Vaikuntanathan, *$i$-Hop Homomorphic Encryption and
  Rerandomizable Yao Circuits*][GentryHaleviVaikuntanathan2010]
-/

@[expose] public section

section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Turing.MultiTapeTM

/-- Use the joint circular-experiment encoding for the fixed public artifact. -/
abbrev encPublicKey : (List Bool × List (List Bool)) ↪ List Bool :=
  Encryption.encCircularPublicKey

/-- Decode every public string with the standard total framing behavior. -/
def publicKeyDecoder : Decoder encPublicKey := Decoder.bits.pair Decoder.bits.list

@[simp] theorem publicKeyDecoder_decode_enc (pk : List Bool) (encryptedKey : List (List Bool)) :
    publicKeyDecoder.decode (encPublicKey (pk, encryptedKey)) = (pk, encryptedKey) :=
  publicKeyDecoder.decode_enc _

end Cslib.Crypto.Homomorphic.FixedKey

end

section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Circuits Circuits.Boolean

/-- Sample one supported key and encrypt every secret bit under its own public key. -/
def keyGen (E : Scheme) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let keys ← E.keyGen n
  let encryptedKey ← E.encryptBits n keys.1 keys.2
  pure (encPublicKey (keys.1, encryptedKey), keys.2)

/-- Decode the public artifact and use ordinary base encryption, without adding a tag. -/
def encrypt (E : Scheme) (n : ℕ) (pk : List Bool) (bit : Bool) : ProbComp (List Bool) :=
  E.encrypt n (publicKeyDecoder.decode pk).1 bit

/-- Every supported serialized artifact comes from one actual key sample and supported
pointwise encryptions of that same key's secret. -/
theorem mem_support_keyGen_iff (E : Scheme) (n : ℕ) (output : List Bool × List Bool) :
    output ∈ (ProbComp.eval (keyGen E n)).support ↔
      ∃ keys encryptedKey, keys ∈ (ProbComp.eval (E.keyGen n)).support ∧
        E.FreshInputs n keys.1 keys.2 encryptedKey ∧
        output = (encPublicKey (keys.1, encryptedKey), keys.2) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, E.mem_support_encryptBits_iff]
  aesop

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- Execute the decryption circuit on every input word, padding or truncating as necessary. -/
def decrypt (n : ℕ) (sk ciphertext : List Bool) : Bool :=
  (D.circuit n).eval interpretation
    (BitString.ofList (secretWidth n + ciphertextWidth n) (sk ++ ciphertext)) 0

/-- Compile arbitrary raw code and reuse the same public key and encrypted secret at each
scheduled layer. The repetition count is computed from the actual code. -/
def evaluateCircuit (n : ℕ) (pk : List Bool) (encryptedKey inputs : List (List Bool))
    (inputCount : ℕ) (code : List (Op × List ℕ) × List ℕ) : ProbComp (List (List Bool)) :=
  let count := 2 * depthCode inputCount code
  Scheme.evaluateCircuit D n (List.replicate count pk) (List.replicate count encryptedKey)
    inputs inputCount code

/-- Evaluate a finite single-output circuit under the one serialized public artifact. -/
def evaluate (n : ℕ) (pk : List Bool) (c : Σ m, Circuit signature m 1)
    (inputs : List (List Bool)) : ProbComp (List Bool) :=
  let artifact := publicKeyDecoder.decode pk
  (fun outputs => outputs.headD []) <$>
    evaluateCircuit D n artifact.1 artifact.2 inputs c.1 c.2.code

/-- Fixed-key bootstrapping permits every finite Boolean circuit. Correctness, uniform
efficiency and circular-security hypotheses are not bundled into the algorithms. -/
def scheme : Scheme where
  keyGen := keyGen E
  encrypt := encrypt E
  decrypt := decrypt D
  evaluate := evaluate D
  permitted _ _ := True

end Cslib.Crypto.Homomorphic.FixedKey

end

section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Circuits Circuits.Boolean

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- Executing the decryption circuit agrees with base decryption on every well-sized word. -/
theorem decrypt_eq (n : ℕ) (sk ciphertext : List Bool)
    (hsk : sk.length = secretWidth n) (hc : ciphertext.length = ciphertextWidth n) :
    decrypt D n sk ciphertext = E.decrypt n sk ciphertext :=
  D.correct n sk ciphertext hsk hc

/-- On the unchanged secret and ciphertext representation, both schemes have the same
well-sized encrypted-wire relation. No freshness hypothesis is needed. -/
theorem encryptedWires_iff (n : ℕ) (sk : List Bool) (hsk : sk.length = secretWidth n)
    (bits : List Bool) (inputs : List (List Bool)) :
    (scheme D).EncryptedWires ciphertextWidth n sk bits inputs ↔
      E.EncryptedWires ciphertextWidth n sk bits inputs := by
  constructor <;> intro h <;> apply h.imp <;> intro bit ciphertext hc
  · exact ⟨hc.1, (decrypt_eq D n sk ciphertext hsk hc.1).symm.trans hc.2⟩
  · exact ⟨hc.1, (decrypt_eq D n sk ciphertext hsk hc.1).trans hc.2⟩

/-- Repeating one supported key and its self-encrypted secret evaluates any finite circuit.
The starting wires may already have been evaluated; output selection also handles depth zero. -/
theorem encryptedWires_evaluateCircuit (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (encryptedKey : List (List Bool)) (hlink : E.FreshInputs n keys.1 keys.2 encryptedKey)
    {inputCount outputCount : ℕ} (c : Circuit signature inputCount outputCount)
    (x : Fin inputCount → Bool) (inputs : List (List Bool))
    (hinputs : E.EncryptedWires ciphertextWidth n keys.2 (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateCircuit D n keys.1 encryptedKey inputs inputCount c.code)).support) :
    E.EncryptedWires ciphertextWidth n keys.2 (List.ofFn (c.eval interpretation x)) outputs := by
  have hlinks (count : ℕ) : E.ValidLinks n (List.replicate (count + 1) keys)
      (List.replicate count encryptedKey) := by
    induction count with
    | zero => simp [Scheme.ValidLinks]
    | succ count ih =>
      simpa only [Scheme.ValidLinks, List.replicate_succ, List.tail_cons,
        List.zip_cons_cons] using .cons hlink ih
  simp only [evaluateCircuit, depthCode_code] at houtputs
  simpa only [List.getD_replicate keys (Nat.lt_succ_self _)] using
    Scheme.encryptedWires_evaluateCircuit D hE hwidth hD n
      (List.replicate (2 * c.depth + 1) keys) (List.replicate (2 * c.depth) encryptedKey) c
      (by simp) (fun _ hkey => List.eq_of_mem_replicate hkey ▸ hkeys) (hlinks _) x inputs
      (by simpa only [List.getD_replicate keys (Nat.zero_lt_succ _)] using hinputs) outputs
      (by simpa only [List.replicate_succ, List.tail_cons, List.map_replicate] using houtputs)

/-- Fresh fixed-key encryptions retain the exact base width and decrypt under the base secret. -/
theorem encrypt_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D).keyGen n)).support)
    (bit : Bool) (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval ((scheme D).encrypt n keys.1 bit)).support) :
    ciphertext.length = ciphertextWidth n ∧ (scheme D).decrypt n keys.2 ciphertext = bit := by
  obtain ⟨base, encryptedKey, hbase, _, rfl⟩ := (mem_support_keyGen_iff E n keys).1 hkeys
  change ciphertext ∈ (ProbComp.eval (encrypt E n (encPublicKey _) bit)).support at hc
  simp only [encrypt, publicKeyDecoder_decode_enc] at hc
  have hlength := hwidth.encrypt_length n base hbase bit ciphertext hc
  refine ⟨hlength, ?_⟩
  change decrypt D n base.2 ciphertext = bit
  rw [decrypt_eq D n base.2 ciphertext (hwidth.secret_length n base hbase) hlength]
  exact hE.decrypt_encrypt n base hbase bit ciphertext hc

/-- Fresh inputs satisfy the constructed scheme's stronger wire invariant. -/
theorem freshInputs_encryptedWires (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval ((scheme D).keyGen n)).support)
    {bits : List Bool} {inputs : List (List Bool)}
    (hinputs : (scheme D).FreshInputs n keys.1 bits inputs) :
    (scheme D).EncryptedWires ciphertextWidth n keys.2 bits inputs :=
  hinputs.imp fun bit ciphertext hc => encrypt_spec D hE hwidth n keys hkeys bit ciphertext hc

/-- Every supported evaluator result has the exact base width and correct decryption under
the same secret key. The inputs may be prior evaluation outputs; they need not be fresh. -/
theorem evaluate_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D).keyGen n)).support)
    (c : Σ m, Circuit signature m 1) (bits : List Bool) (inputs : List (List Bool))
    (hbits : bits.length = c.1)
    (hinputs : (scheme D).EncryptedWires ciphertextWidth n keys.2 bits inputs)
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval ((scheme D).evaluate n keys.1 c inputs)).support) :
    ciphertext.length = ciphertextWidth n ∧
      (scheme D).decrypt n keys.2 ciphertext =
        c.2.eval interpretation (BitString.ofList c.1 bits) 0 := by
  obtain ⟨base, encryptedKey, hbase, hlink, rfl⟩ := (mem_support_keyGen_iff E n keys).1 hkeys
  have hsk := hwidth.secret_length n base hbase
  change ciphertext ∈ (ProbComp.eval (evaluate D n (encPublicKey _) c inputs)).support at hc
  rw [evaluate, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨row, hrow, rfl⟩ := hc
  simp only [publicKeyDecoder_decode_enc] at hrow
  have hout := (encryptedWires_evaluateCircuit D hE hwidth hD n base hbase encryptedKey hlink c.2
    (BitString.ofList c.1 bits) inputs
    (by simpa only [BitString.ofFn_ofList hbits] using
      (encryptedWires_iff D n base.2 hsk bits inputs).1 hinputs) row hrow).getD (i := 0) (by simp)
  have hlength : (row.headD []).length = ciphertextWidth n := by
    simpa only [List.headD_eq_getD] using hout.1
  refine ⟨hlength, ?_⟩
  change decrypt D n base.2 (row.headD []) = _
  rw [decrypt_eq D n base.2 (row.headD []) hsk hlength, List.headD_eq_getD]
  simpa using hout.2

/-- Outputs of pointwise fixed-key evaluations again satisfy the wire invariant under the same
secret key, so they can be fed into subsequent homomorphic evaluations. -/
theorem encryptedWires_of_evaluate (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval ((scheme D).keyGen n)).support)
    {midBits : List Bool} {mids : List (List Bool)}
    (hmids : List.Forall₂
      (fun bit mid =>
        ∃ (c : Σ m, Circuit signature m 1) (bits : List Bool) (inputs : List (List Bool)),
          bits.length = c.1 ∧
            (scheme D).EncryptedWires ciphertextWidth n keys.2 bits inputs ∧
            mid ∈ (ProbComp.eval ((scheme D).evaluate n keys.1 c inputs)).support ∧
            c.2.eval interpretation (BitString.ofList c.1 bits) 0 = bit)
      midBits mids) :
    (scheme D).EncryptedWires ciphertextWidth n keys.2 midBits mids :=
  hmids.imp fun _ _ ⟨c, bits, inputs, hbits, hinputs, hmid, heval⟩ => by
    have hspec := evaluate_spec D hE hwidth hD n keys hkeys c bits inputs hbits hinputs _ hmid
    exact ⟨hspec.1, hspec.2.trans heval⟩

/-- Two-hop fixed-key evaluation: feeding outputs of first-hop circuit evaluations into an outer
circuit evaluation retains the base ciphertext width and decrypts to the composed circuit value. -/
theorem evaluate_twoHop_spec (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D).keyGen n)).support)
    (outer : Σ m, Circuit signature m 1) (midBits : List Bool) (mids : List (List Bool))
    (hmidBits : midBits.length = outer.1)
    (hmids : List.Forall₂
      (fun bit mid =>
        ∃ (c : Σ m, Circuit signature m 1) (bits : List Bool) (inputs : List (List Bool)),
          bits.length = c.1 ∧
            (scheme D).EncryptedWires ciphertextWidth n keys.2 bits inputs ∧
            mid ∈ (ProbComp.eval ((scheme D).evaluate n keys.1 c inputs)).support ∧
            c.2.eval interpretation (BitString.ofList c.1 bits) 0 = bit)
      midBits mids)
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval ((scheme D).evaluate n keys.1 outer mids)).support) :
    ciphertext.length = ciphertextWidth n ∧
      (scheme D).decrypt n keys.2 ciphertext =
        outer.2.eval interpretation (BitString.ofList outer.1 midBits) 0 :=
  evaluate_spec D hE hwidth hD n keys hkeys outer midBits mids hmidBits
    (encryptedWires_of_evaluate D hE hwidth hD hkeys hmids) ciphertext hc

/-- Actual bootstrapping constructs a correct scheme permitting every finite Boolean circuit. -/
theorem correct (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) : (scheme D).Correct where
  decrypt_encrypt n keys hkeys bit ciphertext hc :=
    (encrypt_spec D hE hwidth n keys hkeys bit ciphertext hc).2
  decrypt_evaluate n keys hkeys c _ bits inputs hbits hinputs ciphertext hc :=
    (evaluate_spec D hE hwidth hD n keys hkeys c bits inputs hbits
      (freshInputs_encryptedWires D hE hwidth hkeys hinputs) ciphertext hc).2

/-- Secret keys and all valid ciphertexts retain exactly the base widths, independently of
the evaluated circuit and any previous sequence of evaluations. -/
theorem fixedWidth (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) : (scheme D).FixedWidth secretWidth ciphertextWidth where
  secret_length n keys hkeys := by
    obtain ⟨base, encryptedKey, hbase, _, rfl⟩ := (mem_support_keyGen_iff E n keys).1 hkeys
    exact hwidth.secret_length n base hbase
  encrypt_length n keys hkeys bit ciphertext hc :=
    (encrypt_spec D hE hwidth n keys hkeys bit ciphertext hc).1
  evaluate_length n keys hkeys c _ bits inputs hbits hinputs ciphertext hc :=
    (evaluate_spec D hE hwidth hD n keys hkeys c bits inputs hbits
      (freshInputs_encryptedWires D hE hwidth hkeys hinputs) ciphertext hc).1

/-- The constructed scheme executes the same decryption circuit, including on malformed data. -/
def decryptionCircuits : DecryptionCircuits (scheme D) secretWidth ciphertextWidth where
  circuit := D.circuit
  correct _ _ _ _ _ := rfl

end Cslib.Crypto.Homomorphic.FixedKey

end

end

public section

section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Circuits Probability Turing.MultiTapeTM

variable {α : Type} {input : α ↪ List Bool} {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {n : α → ℕ} {pk sk ciphertext : α → List Bool}

include hkeyGen hencrypt in
/-- Generate one base key, encrypt its entire secret under that key, and serialize the artifact.
The key generator has no circuit-size or depth parameter. -/
@[fun_prop]
theorem isPPTOn_keyGen
    (hn : ComputableInPolyTime n input encUnary) :
    IsPPTOn input (encProd encBits encBits) (fun a => keyGen E (n a)) := by
  realize_ppt [keyGen, encPublicKey, Encryption.encCircularPublicKey]

include hencrypt in
/-- Decode any public word and encrypt under the decoded base public key. -/
@[fun_prop]
theorem isPPTOn_encrypt {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBits (fun a => encrypt E (n a) (pk a) (bit a)) := by
  realize_ppt [encrypt]

variable {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)
  (hD : ComputableInPolyTime
    (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1))

include hD in
/-- Execute the generated decryption circuit on every encoded secret and ciphertext, with
the circuit evaluator's total padding and truncation conventions. -/
@[fun_prop]
theorem computableInPolyTime_decrypt
    (hn : ComputableInPolyTime n input encUnary)
    (hsk : ComputableInPolyTime sk input encBits)
    (hc : ComputableInPolyTime ciphertext input encBits) :
    ComputableInPolyTime (fun a => decrypt D (n a) (sk a) (ciphertext a))
      input encBool :=
  Boolean.computableInPolyTime_evalCircuit (hD.comp hn) (hsk.bitsAppend hc)

variable (hevaluate : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))

include hencrypt hevaluate hD in
/-- Compute the actual output depth, repeat the public artifact, and run the compiler and
encrypted evaluator. Both binary indices and all copied artifact data are charged. -/
@[fun_prop]
theorem isPPTOn_evaluateCircuit {inputCount : α → ℕ}
    {encryptedKey inputs : α → List (List Bool)}
    {code : α → List (Boolean.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hek : ComputableInPolyTime encryptedKey input (encList encBits))
    (hinputs : ComputableInPolyTime inputs input (encList encBits))
    (hcount : ComputableInPolyTime inputCount input encUnary)
    (hcode : ComputableInPolyTime code input Boolean.encCode) :
    IsPPTOn input (encList encBits)
      (fun a => evaluateCircuit D (n a) (pk a) (encryptedKey a) (inputs a)
        (inputCount a) (code a)) := by
  realize_ppt [evaluateCircuit]

include hencrypt hevaluate hD in
/-- One uniform native certificate evaluates all finite circuits under the same public artifact.
It charges the complete encoded circuit and inputs without any correctness or width premise. -/
@[fun_prop]
theorem isPPTOn_evaluate {c : α → Σ m, Circuit Boolean.signature m 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hc : ComputableInPolyTime c input (Boolean.encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    IsPPTOn input encBits (fun a => evaluate D (n a) (pk a) (c a) (inputs a)) := by
  have hparts := (Boolean.computableInPolyTime_arity_code 1).comp hc
  have _ := hparts.fst'
  have _ := hparts.snd'
  realize_ppt [evaluate]

include hD in
/-- Unary input arity in the emitted decryption circuit bounds both unchanged widths
polynomially in the security parameter. No separate width-computability premise is needed. -/
theorem polynomiallyBounded_widths :
    PolynomiallyBounded secretWidth ∧ PolynomiallyBounded ciphertextWidth := by
  have hview := Boolean.computableInPolyTime_arity_code 1
  have htotal : PolynomiallyBounded (fun n => secretWidth n + ciphertextWidth n) :=
    (hview.fst'.comp hD).polynomiallyBounded
  exact ⟨htotal.mono_of_le (fun n => Nat.le_add_right (secretWidth n) (ciphertextWidth n)),
    htotal.mono_of_le (fun n => Nat.le_add_left (ciphertextWidth n) (secretWidth n))⟩

include hD in
/-- A uniform native circuit generator also bounds the number of decryption gates. -/
theorem polynomiallyBounded_decryptionSize :
    PolynomiallyBounded (fun n => (D.circuit n).size) := by
  have hview := Boolean.computableInPolyTime_arity_code 1
  have hlen : ComputableInPolyTime (fun n => (D.circuit n).code.1.length) encUnary encUnary :=
    (ComputableInPolyTime.length_list Boolean.encGate).comp (hview.snd'.fst'.comp hD)
  exact hlen.polynomiallyBounded.mono_of_le (fun n => (Circuit.length_code_fst (D.circuit n)).ge)

include hkeyGen hencrypt in
/-- The constructed scheme's actual key generator is strict PPT. -/
@[fun_prop]
theorem isPPTOn_scheme_keyGen :
    IsPPTOn encUnary (encProd encBits encBits) (scheme D).keyGen :=
  isPPTOn_keyGen hkeyGen hencrypt (by fun_prop)

include hencrypt in
/-- The constructed scheme's actual encryption algorithm is strict PPT. -/
@[fun_prop]
theorem isPPTOn_scheme_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
      (fun (n, pk, bit) => (scheme D).encrypt n pk bit) := by
  apply isPPTOn_encrypt hencrypt <;> fun_prop

include hD in
/-- The constructed scheme's actual decryption algorithm is total polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_scheme_decrypt :
    ComputableInPolyTime
      (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D).decrypt n sk c)
      (encProd encUnary (encProd encBits encBits)) encBool := by
  apply computableInPolyTime_decrypt D hD <;> fun_prop

include hencrypt hevaluate hD in
/-- The constructed scheme's actual evaluator is strict PPT uniformly in the full circuit. -/
@[fun_prop]
theorem isPPTOn_scheme_evaluate :
    IsPPTOn
      (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
      encBits (fun (n, pk, C, cts) => (scheme D).evaluate n pk C cts) := by
  apply isPPTOn_evaluate hencrypt D hD hevaluate <;> fun_prop

end Cslib.Crypto.Homomorphic.FixedKey

end

end

@[expose] public section

section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Probability Turing.MultiTapeTM

/-- Choose messages after seeing the complete artifact, then encrypt under its base public
key and retain the adversary's exact saved state. -/
def publicKeyGame (E : Scheme) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ)
    (artifact : List Bool × List (List Bool)) : ProbComp Bool := do
  let choice ← adversary.choose n (encPublicKey artifact)
  let ((m₀, m₁), state) := choice
  let ciphertext ← E.encrypt n artifact.1 (if bit then m₁ else m₀)
  adversary.guess n state ciphertext

/-- Build the zero-vector public artifact from the challenge public key. An independently
generated secret supplies only its length; the challenge secret is neither read nor saved. -/
def zeroAdversary (E : Scheme) (adversary : Encryption.Adversary) : Encryption.Adversary where
  choose n challengePk := do
    let auxiliary ← E.keyGen n
    let encrypted ← E.encryptBits n challengePk (List.replicate auxiliary.2.length false)
    adversary.choose n (encPublicKey (challengePk, encrypted))
  guess := adversary.guess

variable {E : Scheme}
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT)

include hencrypt hadversary

/-- Both adversary stages and the complete public encoding have native certificates. -/
theorem isPPTOn_publicKeyGame (bit : Bool) :
    IsPPTOn (encProd encUnary encPublicKey) encBool
      (fun p => publicKeyGame E adversary bit p.1 p.2) := by
  realize_ppt [publicKeyGame, encPublicKey, Encryption.encCircularPublicKey]

/-- The reduction is uniform strict PPT without any width-computability premise. -/
theorem isPPT_zeroAdversary
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen) :
    (zeroAdversary E adversary).IsPPT :=
  ⟨by realize_ppt [zeroAdversary, encPublicKey, Encryption.encCircularPublicKey], hadversary.guess⟩

omit hencrypt hadversary in
/-- A supported auxiliary key supplies exactly the challenge secret's length. Removing that
unused auxiliary sample then gives the complete zero-vector chosen-message experiment. -/
theorem eval_zeroAdversary (E : Scheme) (adversary : Encryption.Adversary)
    (bit : Bool) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    ProbComp.eval (Encryption.game E.keyGen E.encrypt (zeroAdversary E adversary) bit n) =
      ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n >>=
        publicKeyGame E adversary bit n) := by
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, zeroAdversary,
    Encryption.circularPublicKey, publicKeyGame, Scheme.encryptBits, Bool.false_eq_true, ↓reduceIte]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  conv_rhs => rw [hwidth keys hkeys]
  exact (Probability.PMF.bind_congr_on_support _ _ _ fun aux haux => by
    rw [hwidth aux haux]).trans (PMF.bind_const _ _)

end Cslib.Crypto.Homomorphic.FixedKey

end

end

public section

section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Probability Turing.MultiTapeTM

/-- The actual public marginal is the serialized self-encryption experiment. -/
theorem eval_keyGen_public (E : Scheme) (n : ℕ) :
    (ProbComp.eval (keyGen E n)).map Prod.fst =
      (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n)).map
        encPublicKey := by
  simp [keyGen, Encryption.circularPublicKey, Scheme.encryptBits, ProbComp.eval_bind,
    PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- The actual scheme challenge is the real public artifact followed by adaptive message
selection. The private secret component is never passed to the adversary. -/
theorem eval_game_keyGen (E : Scheme) (adversary : Encryption.Adversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.game (keyGen E) (encrypt E) adversary bit n) =
      ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n >>=
        publicKeyGame E adversary bit n) := by
  simp only [pmf_norm, Encryption.game, Encryption.gameOn, keyGen, encrypt, publicKeyGame,
    Encryption.circularPublicKey, Scheme.encryptBits, ↓reduceIte, publicKeyDecoder_decode_enc]

/-- The circular premise applies to the exact serialized public artifact of the construction. -/
theorem publicKey_indistinguishable_zero {E : Scheme}
    (hcircular : Encryption.CircularSecure E.keyGen E.encrypt) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (keyGen E n)).map Prod.fst)
      (fun n => (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n)).map
        encPublicKey) := by
  simpa only [eval_keyGen_public, Encryption.CircularSecure] using hcircular

/-- The circular premise protects either adaptive chosen-message experiment. Honest
encryption and both adversary stages are certified on their complete inputs. -/
theorem negligible_publicKeyGame {E : Scheme}
    (hcircular : Encryption.CircularSecure E.keyGen E.encrypt)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT) (bit : Bool) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n >>=
        publicKeyGame E adversary bit n))
      (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n >>=
        publicKeyGame E adversary bit n))) := by
  have hgame := isPPTOn_publicKeyGame hencrypt hadversary bit
  have htest : IsPPT encBool (fun n word =>
      publicKeyGame E adversary bit n (publicKeyDecoder.decode word)) := by
    realize_ppt
  have h := hcircular _ htest
  simpa only [pmf_norm, distinguishingGame_eq_bind, publicKeyDecoder.decode_enc] using h

/-- Exact pointwise IND-CPA advantage bound for `keyGen E`: the advantage is at most the sum of the
two real-versus-zero `publicKeyGame` advantages and the base `zeroAdversary` advantage, without a
decryption-circuit parameter. -/
theorem advantage_keyGen_le {E : Scheme} (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    Encryption.advantage (Encryption.game (keyGen E) (encrypt E) adversary) n ≤
      Game.advantage
        (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n >>=
          publicKeyGame E adversary false n))
        (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n >>=
          publicKeyGame E adversary false n)) +
      Encryption.advantage (Encryption.game E.keyGen E.encrypt (zeroAdversary E adversary)) n +
      Game.advantage
        (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n >>=
          publicKeyGame E adversary true n))
        (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n >>=
          publicKeyGame E adversary true n)) := by
  unfold Encryption.advantage
  rw [eval_game_keyGen, eval_game_keyGen,
    eval_zeroAdversary E adversary false n width hwidth,
    eval_zeroAdversary E adversary true n width hwidth]
  game_trans [
      ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n >>=
        publicKeyGame E adversary false n),
      ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n >>=
        publicKeyGame E adversary true n)]
    using [le_rfl, le_rfl, le_rfl]

/-- Self-encrypted evaluation keys preserve adaptive IND-CPA under ordinary base IND-CPA and
the separate joint circular premise. Fixed supported secret length is semantic; the reduction
learns it from an independent key sample and needs no computable width function. -/
theorem indCPA_keyGen {E : Scheme}
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hcircular : Encryption.CircularSecure E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    {width : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n) :
    Encryption.INDCPA (keyGen E) (encrypt E) := by
  intro adversary hadversary
  refine negligible_of_le
    (((negligible_publicKeyGame hcircular hencrypt hadversary false).add
      (hsecure (zeroAdversary E adversary) (isPPT_zeroAdversary hencrypt hadversary hkeyGen))).add
      (negligible_publicKeyGame hcircular hencrypt hadversary true)) fun n => ?_
  exact advantage_keyGen_le adversary n (width n) (hwidth n)

/-- The actual all-circuit fixed-key scheme is conditionally IND-CPA secure. The decryption
family identifies the construction but contributes no security assumption. -/
theorem indCPA_scheme {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hcircular : Encryption.CircularSecure E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    {width : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n) :
    Encryption.INDCPA (scheme D).keyGen (scheme D).encrypt :=
  indCPA_keyGen hsecure hcircular hkeyGen hencrypt hwidth

end Cslib.Crypto.Homomorphic.FixedKey

end

end
