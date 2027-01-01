/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Basic
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Security
public import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation
import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Layered.Padding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Correct, compact, efficient and secure acyclic leveled encryption

This module proves correctness, budget-independent widths, uniform native polynomial-time
efficiency, compact decryption circuits, and the complete bootstrapping endpoints for the
depth-budgeted leveled scheme `Leveled.scheme`.

The actual acyclic sampler and padded evaluator satisfy `Scheme.Correct` for every Boolean
circuit within the chosen depth budget, with fresh ciphertexts decrypting at the initial
endpoint and evaluated ciphertexts at the final endpoint (with multi-hop level-indexed
evaluation via `evaluateHop`). Secret keys have width `3 * secretWidth n + 1` and ciphertexts
have width `ciphertextWidth n + 1`, independent of the depth budget. All native certificates
are uniform in the unary security parameter and depth budget, charging complete key artifacts,
circuit codes, and ciphertext lists. Compactness provides both nonuniform (`P/poly`) and
uniformly generated polynomial-size circuits for the complete tagged decryption algorithm.

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.encEvaluateInput`: framed evaluator input
  `(1ⁿ, pk, C, cts)`.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.evaluateHop_spec`,
  `Cslib.Crypto.Homomorphic.Leveled.evaluateHop_twoHop_spec`: single- and two-hop evaluation
  correctness along the key chain.
* `Cslib.Crypto.Homomorphic.Leveled.correct`: perfect correctness of `scheme D budget`.
* `Cslib.Crypto.Homomorphic.Leveled.fixedWidth`: budget-independent secret and ciphertext widths.
* `Cslib.Crypto.Homomorphic.Leveled.computableInPolyTime_validPublicArtifact`,
  `Cslib.Crypto.Homomorphic.Leveled.computableInPolyTime_validSecretArtifact`,
  `Cslib.Crypto.Homomorphic.Leveled.computableInPolyTime_validTaggedCiphertext`: polynomial-time
  framing, chain-shape, tag, and payload-width validators.
* `Cslib.Crypto.Homomorphic.Leveled.isPPTOn_keyGen`, `isPPTOn_encrypt`,
  `computableInPolyTime_decrypt`, `isPPTOn_evaluateHop`, `isPPTOn_evaluate`: uniform native
  polynomial-time certificates.
* `Cslib.Crypto.Homomorphic.Leveled.exists_decrypt_parameter_bound`,
  `Cslib.Crypto.Homomorphic.Leveled.exists_decrypt_circuits`,
  `Cslib.Crypto.Homomorphic.Leveled.exists_uniform_decrypt_circuits`: budget-independent compact
  decryption bounds and circuit families.
* `Cslib.Crypto.Homomorphic.Leveled.correct_fixedWidth_indCPA`: a correct, secure constructed
  scheme with exact polynomial secret and ciphertext widths independent of the depth budget.
* `Cslib.Crypto.Homomorphic.Leveled.exists_scheme_of_polynomiallyBounded`: every polynomially
  bounded depth family is covered by an actual efficient and secure scheme.
* `Cslib.Crypto.Homomorphic.Leveled.schemeFamily_spec`: the depth-indexed family
  `fun d => scheme D (fun _ => d)` satisfies Gentry's Definition 3 with one uniform polynomial
  clock in `(n, d)` jointly across all depths.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Sections 1.1 and 2,
  Theorems 3 and 4][Gentry2009]
* [C. Gentry, S. Halevi, and V. Vaikuntanathan, *$i$-Hop Homomorphic Encryption and
  Rerandomizable Yao Circuits*][GentryHaleviVaikuntanathan2010]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Circuits Circuits.Boolean Probability Turing.MultiTapeTM

/-- Input `(1ⁿ, pk, C, cts)` of a homomorphic circuit evaluator: the unary security parameter `n`,
public-key word `pk`, and 1-output Boolean circuit `C` are framed in right-nested order before the
input ciphertext list `cts`, with no tag bits. -/
abbrev encEvaluateInput :
    ℕ × List Bool × (Σ m, Circuit Boolean.signature m 1) × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))

/-! ### Correctness and fixed widths -/

section Correctness

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- The serialized keys come from an actual supported acyclic chain. -/
theorem mem_support_keyGen_iff (n budget : ℕ) (output : List Bool × List Bool) :
    output ∈ (ProbComp.eval (keyGen E n budget)).support ↔
      ∃ keys links, (keys, links) ∈
        (ProbComp.eval (E.generateKeyChain n (2 * budget))).support ∧
        keyPair (2 * budget) keys links = output := by
  simp only [keyGen, ProbComp.eval_map, PMF.mem_support_map_iff, Prod.exists]

/-- A false tag selects the initial endpoint on valid payloads when both endpoints have width
`secretWidth n`. -/
theorem decrypt_false (n : ℕ) (first last payload : List Bool)
    (hfirst : first.length = secretWidth n) (hpayload : payload.length = ciphertextWidth n)
    (hlast : last.length = secretWidth n := by assumption) :
    decrypt D n (encSecretKey (first, last)) (false :: payload) =
      E.decrypt n first payload := by
  simpa only [decrypt, validSecretArtifact_encSecretKey, ↓reduceIte, secretKeyDecoder_decode_enc,
    hfirst, hlast, hpayload, beq_self_eq_true, Bool.and_self, Bool.false_eq_true] using
    D.correct n first payload hfirst hpayload

/-- A true tag selects the final endpoint on valid payloads when both endpoints have width
`secretWidth n`. -/
theorem decrypt_true (n : ℕ) (first last payload : List Bool)
    (hlast : last.length = secretWidth n) (hpayload : payload.length = ciphertextWidth n)
    (hfirst : first.length = secretWidth n := by assumption) :
    decrypt D n (encSecretKey (first, last)) (true :: payload) =
      E.decrypt n last payload := by
  simpa only [decrypt, validSecretArtifact_encSecretKey, ↓reduceIte, secretKeyDecoder_decode_enc,
    hfirst, hlast, hpayload, beq_self_eq_true, Bool.and_self] using
    D.correct n last payload hlast hpayload

/-- Evaluating a circuit of depth at most `step` starting at depth offset `offset` (`2 * offset`
into a generated chain of depth `2 * total`) advances the wire invariant to key
`2 * (offset + step)` and preserves the ordered output vector. -/
theorem encryptedWires_evaluateCircuit_drop (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (n total offset step : ℕ) (keys : List (List Bool × List Bool))
    (links : List (List (List Bool)))
    {inputCount outputCount : ℕ} (c : Circuit signature inputCount outputCount)
    (hstep : c.depth ≤ step) (htotal : offset + step ≤ total)
    (hchain : (keys, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * total))).support)
    (x : Fin inputCount → Bool) (inputs : List (List Bool))
    (hinputs : E.EncryptedWires ciphertextWidth n (keys.getD (2 * offset) ([], [])).2
      (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateCircuit D n step ((keys.map Prod.fst).tail.drop (2 * offset))
        (links.drop (2 * offset)) inputs inputCount c.code)).support) :
    E.EncryptedWires ciphertextWidth n (keys.getD (2 * (offset + step)) ([], [])).2
      (List.ofFn (c.eval interpretation x)) outputs := by
  have hlength :
      (Layered.padTo inputCount (2 * step) (Layered.compile inputCount c.code).1).length =
        2 * step :=
    Layered.length_padTo_of_le _ _ _ (Layered.length_compile c ▸ Nat.mul_le_mul_left 2 hstep)
  supp_cases houtputs [evaluateCircuit] with ⟨row, hrow, rfl⟩
  have h := Scheme.encryptedWires_evaluateLayers_drop D hE hwidth hD n (2 * total) (2 * offset) keys
    links (Layered.padTo inputCount (2 * step) (Layered.compile inputCount c.code).1)
    (by omega) hchain (List.ofFn x) inputs hinputs
    (by simpa only [List.length_ofFn] using (Layered.wellFormed_compile c).padTo (2 * step))
    row hrow
  rw [show Layered.eval (List.ofFn x)
      (Layered.padTo inputCount (2 * step) (Layered.compile inputCount c.code).1) =
        Layered.eval (List.ofFn x) (Layered.compile inputCount c.code).1 by
      simpa only [List.length_ofFn] using
        Layered.eval_padTo (List.ofFn x) (2 * step) (Layered.compile inputCount c.code).1,
    hlength, ← Nat.mul_add] at h
  simpa only [Layered.readPositions_eval_compile] using
    h.select (outputs := (Layered.compile inputCount c.code).2)
      (by simpa only [Layered.length_eval, List.length_ofFn] using Layered.outputs_valid_compile c)

/-- Padding reaches the budget's final key and preserves the original ordered output vector. -/
theorem encryptedWires_evaluateCircuit (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (n budget : ℕ) (keys : List (List Bool × List Bool)) (links : List (List (List Bool)))
    {inputCount outputCount : ℕ} (c : Circuit signature inputCount outputCount)
    (hbudget : c.depth ≤ budget)
    (hchain : (keys, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * budget))).support)
    (x : Fin inputCount → Bool) (inputs : List (List Bool))
    (hinputs : E.FreshInputs n (keys.getD 0 ([], [])).1 (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateCircuit D n budget (keys.tail.map Prod.fst) links inputs
        inputCount c.code)).support) :
    E.EncryptedWires ciphertextWidth n (keys.getD (2 * budget) ([], [])).2
      (List.ofFn (c.eval interpretation x)) outputs := by
  have hfirst := E.key_mem_support_of_generatedChain hchain (Nat.zero_le _)
  simpa only [Nat.zero_add] using
    encryptedWires_evaluateCircuit_drop D hE hwidth hD n budget 0 budget keys links c hbudget
      (Nat.zero_add budget).le hchain x inputs (hinputs.encryptedWires hE hwidth hfirst) outputs
      (by simpa only [Nat.mul_zero, List.drop_zero, List.map_tail] using houtputs)

private theorem validPublicArtifact_keyPair {n total : ℕ}
    {chain : List (List Bool × List Bool)} {links : List (List (List Bool))}
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * total))).support) :
    validPublicArtifact (keyPair (2 * total) chain links).1 = true := by
  obtain ⟨hkeys, hlinks⟩ := E.lengths_of_mem_support_generateKeyChain hchain
  simp only [keyPair, validPublicArtifact_encPublicKey, List.length_map, hkeys, hlinks,
    beq_self_eq_true, Nat.mul_mod_right, Bool.and_self]

/-- Removing fresh tags from supported encryptions under a valid public key gives fresh base
ciphertexts under the initial public key. -/
theorem freshInputs_tail {budget : ℕ → ℕ} {n : ℕ} {pk bits : List Bool}
    {inputs : List (List Bool)} (hpk : validPublicArtifact pk = true)
    (h : (scheme D budget).FreshInputs n pk bits inputs) :
    E.FreshInputs n ((publicKeyDecoder.decode pk).1.getD 0 []) bits
      (inputs.map List.tail) := by
  rw [Scheme.FreshInputs, List.forall₂_map_right_iff]
  refine h.imp fun _ ciphertext hc => ?_
  change ciphertext ∈ (ProbComp.eval (encrypt E n pk _)).support at hc
  simp only [encrypt, hpk, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨payload, hpayload, rfl⟩ := hc
  exact hpayload

private theorem exists_mem_left_of_forall₂ {α β : Type*} {R : α → β → Prop} {xs : List α}
    {ys : List β} (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hab _ ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hr⟩ := ih hmem
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

private theorem freshInputs_tags {budget : ℕ → ℕ} {n : ℕ} {pk bits : List Bool}
    {inputs : List (List Bool)} (hpk : validPublicArtifact pk = true)
    (h : (scheme D budget).FreshInputs n pk bits inputs) :
    ∀ ct ∈ inputs, ct.head? = some false := by
  intro ct hct
  obtain ⟨b, -, hc⟩ := exists_mem_left_of_forall₂ h hct
  change ct ∈ (ProbComp.eval (encrypt E n pk b)).support at hc
  simp only [encrypt, hpk, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨payload, -, rfl⟩ := hc
  rfl

private theorem encryptedWires_of_freshInputs (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) {budget : ℕ → ℕ} {n : ℕ}
    {chain : List (List Bool × List Bool)} {links : List (List (List Bool))}
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * budget n))).support)
    {bits : List Bool} {inputs : List (List Bool)}
    (hinputs : (scheme D budget).FreshInputs n (keyPair (2 * budget n) chain links).1 bits inputs) :
    E.EncryptedWires ciphertextWidth n (chain.getD 0 ([], [])).2 bits (inputs.map List.tail) := by
  have hin := freshInputs_tail D (validPublicArtifact_keyPair hchain) hinputs
  have hhead : (chain.map Prod.fst).getD 0 [] = (chain.getD 0 ([], [])).1 := by
    cases chain <;> rfl
  simp only [keyPair, publicKeyDecoder_decode_enc, hhead] at hin
  exact hin.encryptedWires hE hwidth (E.key_mem_support_of_generatedChain hchain (Nat.zero_le _))

/-- Evaluating one hop of depth at most `step` starting at offset `offset` on properly tagged,
width-matching inputs produces a `true`-tagged ciphertext of width `ciphertextWidth n + 1` whose
payload decrypts under key `2 * (offset + step)` to the evaluated circuit output. -/
theorem evaluateHop_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n total offset step : ℕ)
    (chain : List (List Bool × List Bool)) (links : List (List (List Bool)))
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * total))).support)
    (c : Σ m, Circuit signature m 1) (hstep : c.2.depth ≤ step) (htotal : offset + step ≤ total)
    (bits : List Bool) (inputs : List (List Bool)) (hbits : bits.length = c.1)
    (hinputs : E.EncryptedWires ciphertextWidth n (chain.getD (2 * offset) ([], [])).2
      bits (inputs.map List.tail))
    (htags : ∀ ct ∈ inputs, ct.head? = some (decide (offset ≠ 0)))
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval
      (evaluateHop D n offset step (keyPair (2 * total) chain links).1 c inputs)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      ciphertext.headD false = true ∧
      E.decrypt n (chain.getD (2 * (offset + step)) ([], [])).2 ciphertext.tail =
        c.2.eval interpretation (BitString.ofList c.1 bits) 0 := by
  have hvalidPk := validPublicArtifact_keyPair hchain
  obtain ⟨-, hlinksLen⟩ := E.lengths_of_mem_support_generateKeyChain hchain
  have hinLen : inputs.length = c.1 := by
    have := hinputs.length_eq
    simp only [List.length_map] at this
    omega
  have hall :
      inputs.all (validTaggedCiphertext (decide (offset ≠ 0)) (ciphertextWidth n)) = true := by
    rw [List.all_eq_true]
    intro ct hct
    have htag := htags ct hct
    cases ct with
    | nil => simp only [List.head?_nil, reduceCtorEq] at htag
    | cons b payload =>
      have hb : b = decide (offset ≠ 0) := Option.some.inj htag
      have hpay : payload.length = ciphertextWidth n := by
        have hmem : payload ∈ inputs.map List.tail :=
          List.mem_map.mpr ⟨b :: payload, hct, rfl⟩
        obtain ⟨_, -, hlen, -⟩ := exists_mem_left_of_forall₂ hinputs hmem
        exact hlen
      simp only [validTaggedCiphertext, hb, hpay, beq_self_eq_true, Bool.and_self]
  have hguard :
      (validPublicArtifact (keyPair (2 * total) chain links).1 &&
        decide (2 * (offset + step) ≤
          (publicKeyDecoder.decode (keyPair (2 * total) chain links).1).2.length) &&
        decide ((Layered.compile c.1 c.2.code).1.length ≤ 2 * step) &&
        (inputs.length == c.1) &&
        inputs.all (validTaggedCiphertext (decide (offset ≠ 0)) (ciphertextWidth n))) = true := by
    rw [hvalidPk]
    simp only [keyPair, publicKeyDecoder_decode_enc, hlinksLen, Layered.length_compile, hinLen,
      hall, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  simp only [evaluateHop, hguard, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨row, hrow, rfl⟩ := hc
  simp only [keyPair, publicKeyDecoder_decode_enc] at hrow
  have hout := (encryptedWires_evaluateCircuit_drop D hE hwidth hD n total offset step chain links
    c.2 hstep htotal hchain (BitString.ofList c.1 bits) (inputs.map List.tail)
    (by simpa only [BitString.ofFn_ofList hbits] using hinputs) row hrow).getD (i := 0) (by simp)
  refine ⟨by simpa only [List.length_cons, List.headD_eq_getD, Nat.add_right_cancel_iff]
    using hout.1, rfl, ?_⟩
  rw [List.tail_cons, List.headD_eq_getD]
  simpa using hout.2

/-- Pointwise hop evaluations at offset `offset` with step budget `step` advance `EncryptedWires`
on the stripped ciphertext payloads to `2 * (offset + step)` and tag every output with `true`. -/
theorem encryptedWires_of_evaluateHop (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    {n total offset step : ℕ} {chain : List (List Bool × List Bool)}
    {links : List (List (List Bool))}
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * total))).support)
    (htotal : offset + step ≤ total) {midBits : List Bool} {mids : List (List Bool)}
    (hmids : List.Forall₂
      (fun bit mid =>
        ∃ (c : Σ m, Circuit signature m 1) (bits : List Bool) (inputs : List (List Bool)),
          c.2.depth ≤ step ∧
            bits.length = c.1 ∧
            E.EncryptedWires ciphertextWidth n (chain.getD (2 * offset) ([], [])).2
              bits (inputs.map List.tail) ∧
            (∀ ct ∈ inputs, ct.head? = some (decide (offset ≠ 0))) ∧
            mid ∈ (ProbComp.eval
              (evaluateHop D n offset step (keyPair (2 * total) chain links).1 c inputs)).support ∧
            c.2.eval interpretation (BitString.ofList c.1 bits) 0 = bit)
      midBits mids) :
    E.EncryptedWires ciphertextWidth n (chain.getD (2 * (offset + step)) ([], [])).2
      midBits (mids.map List.tail) ∧
      ∀ mid ∈ mids, mid.head? = some true := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.EncryptedWires, List.forall₂_map_right_iff]
    exact hmids.imp fun _ mid ⟨c, bits, inputs, hstep, hbits, hinputs, htags, hmid, heval⟩ => by
      have hspec := evaluateHop_spec D hE hwidth hD n total offset step chain links hchain c
        hstep htotal bits inputs hbits hinputs htags _ hmid
      refine ⟨?_, hspec.2.2.trans heval⟩
      rw [List.length_tail, hspec.1, Nat.add_sub_cancel]
  · intro mid hmidMem
    obtain ⟨_, -, c, bits, inputs, hstep, hbits, hinputs, htags, hmid, -⟩ :=
      exists_mem_left_of_forall₂ hmids hmidMem
    have hspec := evaluateHop_spec D hE hwidth hD n total offset step chain links hchain c
      hstep htotal bits inputs hbits hinputs htags mid hmid
    cases mid with
    | nil =>
      simp only [List.length_nil] at hspec
      omega
    | cons tag payload =>
      have : tag = true := by simpa only [List.headD_cons] using hspec.2.1
      simp only [List.head?_cons, this]

/-- Final hop reaching the total budget `offset + step = budget n`: the output ciphertext has
width `ciphertextWidth n + 1` and decrypts under `(scheme D budget).decrypt` to the circuit
value. -/
theorem evaluateHop_final_spec (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (budget : ℕ → ℕ) (n offset step : ℕ)
    (chain : List (List Bool × List Bool)) (links : List (List (List Bool)))
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * budget n))).support)
    (hfinal : offset + step = budget n)
    (c : Σ m, Circuit signature m 1) (hstep : c.2.depth ≤ step)
    (bits : List Bool) (inputs : List (List Bool)) (hbits : bits.length = c.1)
    (hinputs : E.EncryptedWires ciphertextWidth n (chain.getD (2 * offset) ([], [])).2
      bits (inputs.map List.tail))
    (htags : ∀ ct ∈ inputs, ct.head? = some (decide (offset ≠ 0)))
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval
      (evaluateHop D n offset step (keyPair (2 * budget n) chain links).1 c inputs)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n (keyPair (2 * budget n) chain links).2 ciphertext =
        c.2.eval interpretation (BitString.ofList c.1 bits) 0 := by
  have hfirst := E.key_mem_support_of_generatedChain hchain (Nat.zero_le _)
  have hlast := E.key_mem_support_of_generatedChain hchain (Nat.le_refl _)
  have hspec := evaluateHop_spec D hE hwidth hD n (budget n) offset step chain links hchain c
    hstep (by omega) bits inputs hbits hinputs htags ciphertext hc
  rcases ciphertext with _ | ⟨tag, payload⟩
  · simp only [List.length_nil] at hspec
    omega
  · obtain rfl : tag = true := by simpa only [List.headD_cons] using hspec.2.1
    refine ⟨hspec.1, ?_⟩
    change decrypt D n (encSecretKey _) (true :: payload) = _
    rw [decrypt_true D n _ _ _ (hwidth.secret_length n _ hlast) (by simpa using hspec.1)
      (hwidth.secret_length n _ hfirst)]
    simpa [hfinal] using hspec.2.2

/-- Two-hop leveled evaluation: first-hop circuits of positive depth budget `step₁` evaluated on
fresh inputs via `evaluateHop D n 0 step₁ keys.1`, followed by a second-hop circuit `outer` of
depth at most `step₂` evaluated on the `true`-tagged intermediate ciphertexts via
`evaluateHop D n step₁ step₂ keys.1` with `step₁ + step₂ = budget n`, produces a ciphertext of
width `ciphertextWidth n + 1` that decrypts under `(scheme D budget).decrypt n keys.2` to the
composed circuit value. -/
theorem evaluateHop_twoHop_spec (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (budget : ℕ → ℕ) (n step₁ step₂ : ℕ) (hstep₁ : 0 < step₁) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D budget).keyGen n)).support)
    (hbudget : step₁ + step₂ = budget n)
    (outer : Σ m, Circuit signature m 1) (houter : outer.2.depth ≤ step₂)
    (midBits : List Bool) (mids : List (List Bool)) (hmidBits : midBits.length = outer.1)
    (hmids : List.Forall₂
      (fun bit mid =>
        ∃ (c : Σ m, Circuit signature m 1) (bits : List Bool) (inputs : List (List Bool)),
          c.2.depth ≤ step₁ ∧
            bits.length = c.1 ∧
            (scheme D budget).FreshInputs n keys.1 bits inputs ∧
            mid ∈ (ProbComp.eval (evaluateHop D n 0 step₁ keys.1 c inputs)).support ∧
            c.2.eval interpretation (BitString.ofList c.1 bits) 0 = bit)
      midBits mids)
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval (evaluateHop D n step₁ step₂ keys.1 outer mids)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n keys.2 ciphertext =
        outer.2.eval interpretation (BitString.ofList outer.1 midBits) 0 := by
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  have hmidSpec := encryptedWires_of_evaluateHop D hE hwidth hD hchain (offset := 0) (step := step₁)
    (by omega) (hmids.imp fun _ _ ⟨c, bits, inputs, hstep, hbits, hinputs, hmid, heval⟩ =>
      ⟨c, bits, inputs, hstep, hbits,
        encryptedWires_of_freshInputs D hE hwidth hchain hinputs,
        fun ct hct => by
          simpa only [ne_eq, not_true_eq_false, decide_false] using
            freshInputs_tags D (validPublicArtifact_keyPair hchain) hinputs ct hct,
        hmid, heval⟩)
  refine evaluateHop_final_spec D hE hwidth hD budget n step₁ step₂ chain links hchain hbudget
    outer houter midBits mids hmidBits (by simpa only [Nat.zero_add] using hmidSpec.1)
    (fun ct hct => by
      simpa only [ne_eq, Nat.ne_of_gt hstep₁, not_false_eq_true, decide_true] using
        hmidSpec.2 ct hct)
    ciphertext hc

/-- Fresh ciphertexts have the tagged base width and decrypt under the initial endpoint. -/
theorem encrypt_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (budget : ℕ → ℕ) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D budget).keyGen n)).support)
    (bit : Bool) (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval ((scheme D budget).encrypt n keys.1 bit)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n keys.2 ciphertext = bit := by
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  have hfirst := E.key_mem_support_of_generatedChain hchain (Nat.zero_le _)
  have hlast := E.key_mem_support_of_generatedChain hchain (Nat.le_refl _)
  have hvalidPk := validPublicArtifact_keyPair hchain
  change ciphertext ∈ (ProbComp.eval (encrypt E n _ bit)).support at hc
  simp only [encrypt, hvalidPk, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨payload, hpayload, rfl⟩ := hc
  have hhead : (chain.map Prod.fst).getD 0 [] = (chain.getD 0 ([], [])).1 := by
    cases chain <;> rfl
  simp only [keyPair, publicKeyDecoder_decode_enc, hhead] at hpayload
  have hlength := hwidth.encrypt_length n _ hfirst bit payload hpayload
  refine ⟨by simp [hlength], ?_⟩
  change decrypt D n (encSecretKey _) (false :: payload) = bit
  rw [decrypt_false D n _ _ _ (hwidth.secret_length n _ hfirst) hlength
    (hwidth.secret_length n _ hlast)]
  exact hE.decrypt_encrypt n _ hfirst bit payload hpayload

/-- Every supported permitted evaluation has the tagged base width and decrypts at the common
final endpoint. This includes circuits whose actual depth is smaller than the chosen budget. -/
theorem evaluate_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) (n : ℕ)
    (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D budget).keyGen n)).support)
    (c : Σ m, Circuit signature m 1) (hbudget : (scheme D budget).permitted n c)
    (bits : List Bool) (inputs : List (List Bool)) (hbits : bits.length = c.1)
    (hinputs : (scheme D budget).FreshInputs n keys.1 bits inputs)
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval ((scheme D budget).evaluate n keys.1 c inputs)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n keys.2 ciphertext =
        c.2.eval interpretation (BitString.ofList c.1 bits) 0 := by
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  dsimp only [scheme] at hc
  rw [← evaluateHop_zero] at hc
  exact evaluateHop_final_spec D hE hwidth hD budget n 0 (budget n) chain links hchain
    (Nat.zero_add _) c hbudget bits inputs hbits
    (encryptedWires_of_freshInputs D hE hwidth hchain hinputs)
    (fun ct hct => by
      simpa only [ne_eq, not_true_eq_false, decide_false] using
        freshInputs_tags D (validPublicArtifact_keyPair hchain) hinputs ct hct)
    ciphertext hc

private theorem correct_and_fixedWidth (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) :
    (scheme D budget).Correct ∧
      (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
        (fun n => ciphertextWidth n + 1) := by
  have henc := encrypt_spec D hE hwidth budget
  have heval := evaluate_spec D hE hwidth hD budget
  refine ⟨⟨fun n keys hkeys bit ct hc => (henc n keys hkeys bit ct hc).2,
      fun n keys hkeys c hb bits ins hbits hins ct hc =>
        (heval n keys hkeys c hb bits ins hbits hins ct hc).2⟩,
    ⟨fun n keys hkeys => ?_,
      fun n keys hkeys bit ct hc => (henc n keys hkeys bit ct hc).1,
      fun n keys hkeys c hb bits ins hbits hins ct hc =>
        (heval n keys hkeys c hb bits ins hbits hins ct hc).1⟩⟩
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  have hfirst := E.key_mem_support_of_generatedChain hchain (Nat.zero_le _)
  have hlast := E.key_mem_support_of_generatedChain hchain (Nat.le_refl _)
  simp only [keyPair, length_encSecretKey, hwidth.secret_length n _ hfirst,
    hwidth.secret_length n _ hlast]
  omega

/-- Bootstrappability constructs a correct scheme for every circuit within the depth budget.
No assumption of leveled correctness is used; the keys, padding, and evaluation are explicit. -/
theorem correct (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) : (scheme D budget).Correct :=
  (correct_and_fixedWidth D hE hwidth hD budget).1

/-- Private key and ciphertext lengths are independent of both circuit size and depth budget.
Public key size and key-generation work may grow with the budget. -/
theorem fixedWidth (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) :
    (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
      (fun n => ciphertextWidth n + 1) :=
  (correct_and_fixedWidth D hE hwidth hD budget).2

end Correctness

/-! ### Uniform native polynomial-time certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_publicKeyDecoder :
    ComputableInPolyTime publicKeyDecoder.decode encBits
      (encProd (encList encBits) (encList (encList encBits))) :=
  publicKeyDecoder.computableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_secretKeyDecoder :
    ComputableInPolyTime secretKeyDecoder.decode encBits (encProd encBits encBits) :=
  secretKeyDecoder.computableInPolyTime

/-- Canonical public-artifact framing and chain-shape validation is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_validPublicArtifact {pk : α → List Bool}
    (hpk : ComputableInPolyTime pk input encBits) :
    ComputableInPolyTime (fun a => validPublicArtifact (pk a)) input encBool := by
  have hreenc : ComputableInPolyTime (fun w : List Bool => encPublicKey (publicKeyDecoder.decode w))
      encBits encBits := publicKeyDecoder.computableInPolyTime.encoding_comp
  have hmod : ComputableInPolyTime (fun m : ℕ => m % 2 == 0) encUnary encBool := by
    have hbin : ComputableInPolyTime (fun m : ℕ => m % 2) encUnary encNat :=
      ComputableInPolyTime.binary_mod' ComputableInPolyTime.unary_to_binary
        (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.beq (encB := encNat) hbin (ComputableInPolyTime.const 0)
  have heven : ComputableInPolyTime
      (fun a => (publicKeyDecoder.decode (pk a)).2.length % 2 == 0) input encBool :=
    hmod.comp (by realize_ppt)
  realize_ppt [validPublicArtifact]

/-- Canonical secret-key framing validation is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validSecretArtifact {sk : α → List Bool}
    (hsk : ComputableInPolyTime sk input encBits) :
    ComputableInPolyTime (fun a => validSecretArtifact (sk a)) input encBool := by
  have hreenc : ComputableInPolyTime (fun w : List Bool => encSecretKey (secretKeyDecoder.decode w))
      encBits encBits := secretKeyDecoder.computableInPolyTime.encoding_comp
  realize_ppt [validSecretArtifact]

/-- Ciphertext tag and payload-width validation is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validTaggedCiphertext {tag : α → Bool} {payloadWidth : α → ℕ}
    {ct : α → List Bool}
    (htag : ComputableInPolyTime tag input encBool)
    (hwidth : ComputableInPolyTime payloadWidth input encUnary)
    (hct : ComputableInPolyTime ct input encBits) :
    ComputableInPolyTime (fun a => validTaggedCiphertext (tag a) (payloadWidth a) (ct a))
      input encBool := by
  have heq : (fun a => validTaggedCiphertext (tag a) (payloadWidth a) (ct a)) =
      fun a => !(ct a).isEmpty && ((ct a).headD false == tag a) &&
        ((ct a).tail.length == payloadWidth a) := by
    funext a
    cases ct a <;> simp only [validTaggedCiphertext, List.isEmpty_nil, List.isEmpty_cons,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, List.headD_cons,
      List.tail_cons]
  rw [heq]
  realize_ppt

/-- Serialize public projections and two secret endpoints, including the complete output words. -/
@[fun_prop]
theorem computableInPolyTime_keyPair {depth : α → ℕ}
    {keys : α → List (List Bool × List Bool)} {links : α → List (List (List Bool))}
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hkeys : ComputableInPolyTime keys input (encList (encProd encBits encBits)))
    (hlinks : ComputableInPolyTime links input (encList (encList encBits))) :
    ComputableInPolyTime (fun a => keyPair (depth a) (keys a) (links a))
      input (encProd encBits encBits) := by
  realize_ppt [keyPair, encPublicKey, encSecretKey]

variable {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {n budget : α → ℕ} {pk sk ciphertext : α → List Bool}

include hkeyGen hencrypt in
/-- The key sampler has one native clock uniform in both unary parameters. -/
@[fun_prop]
theorem isPPTOn_keyGen
    (hn : ComputableInPolyTime n input encUnary)
    (hbudget : ComputableInPolyTime budget input encUnary) :
    IsPPTOn input (encProd encBits encBits) (fun a => keyGen E (n a) (budget a)) := by
  realize_ppt [keyGen]

include hencrypt in
/-- Validate canonical public-key framing and chain shape, encrypt under its initial key, and add
the fresh tag. -/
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

private def decryptWithSecretWidth (n sW : ℕ) (sk ciphertext : List Bool) : Bool :=
  if validSecretArtifact sk then
    let endpoints := secretKeyDecoder.decode sk
    let cW := (secretWidth n + ciphertextWidth n) - sW
    match ciphertext with
    | [] => false
    | tag :: payload =>
      if (endpoints.1.length == sW) &&
          (endpoints.2.length == sW) &&
          (payload.length == cW) then
        let secret := if tag then endpoints.2 else endpoints.1
        (D.circuit n).eval interpretation
          (BitString.ofList (secretWidth n + ciphertextWidth n) (secret ++ payload)) 0
      else
        false
  else
    false

private theorem decryptWithSecretWidth_eq (n : ℕ) (sk ciphertext : List Bool) :
    decryptWithSecretWidth D n (secretWidth n) sk ciphertext = decrypt D n sk ciphertext := by
  unfold decryptWithSecretWidth decrypt
  cases validSecretArtifact sk <;> cases ciphertext <;> simp only [Nat.add_sub_cancel_left]

include hD in
private theorem computableInPolyTime_decryptWithSecretWidth {sW : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hsW : ComputableInPolyTime sW input encUnary)
    (hsk : ComputableInPolyTime sk input encBits)
    (hc : ComputableInPolyTime ciphertext input encBits) :
    ComputableInPolyTime (fun a => decryptWithSecretWidth D (n a) (sW a) (sk a) (ciphertext a))
      input encBool := by
  have hsum : ComputableInPolyTime (fun a => secretWidth (n a) + ciphertextWidth (n a))
      input encUnary := ((Boolean.computableInPolyTime_arity_code 1).fst'.comp hD).comp hn
  have hcW : ComputableInPolyTime
      (fun a => (secretWidth (n a) + ciphertextWidth (n a)) - sW a) input encUnary :=
    hsum.unary_sub' hsW
  have heval : ComputableInPolyTime
      (fun a => (D.circuit (n a)).eval interpretation
        (BitString.ofList (secretWidth (n a) + ciphertextWidth (n a))
          ((if (ciphertext a).headD false then (secretKeyDecoder.decode (sk a)).2
            else (secretKeyDecoder.decode (sk a)).1) ++ (ciphertext a).tail)) 0)
      input encBool :=
    Boolean.computableInPolyTime_evalCircuit (hD.comp hn) (by realize_ppt)
  have heq : (fun a => decryptWithSecretWidth D (n a) (sW a) (sk a) (ciphertext a)) =
      fun a =>
        validSecretArtifact (sk a) && !(ciphertext a).isEmpty &&
          ((secretKeyDecoder.decode (sk a)).1.length == sW a) &&
          ((secretKeyDecoder.decode (sk a)).2.length == sW a) &&
          ((ciphertext a).tail.length == (secretWidth (n a) + ciphertextWidth (n a)) - sW a) &&
          (D.circuit (n a)).eval interpretation
            (BitString.ofList (secretWidth (n a) + ciphertextWidth (n a))
              ((if (ciphertext a).headD false then (secretKeyDecoder.decode (sk a)).2
                else (secretKeyDecoder.decode (sk a)).1) ++ (ciphertext a).tail)) 0 := by
    funext a
    unfold decryptWithSecretWidth
    cases validSecretArtifact (sk a)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    · cases ciphertext a with
      | nil => simp only [↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.and_false,
          Bool.false_and]
      | cons tag payload =>
        simp only [↓reduceIte, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.headD_cons,
          List.tail_cons]
        cases ((secretKeyDecoder.decode (sk a)).1.length == sW a) <;>
          cases ((secretKeyDecoder.decode (sk a)).2.length == sW a) <;>
          cases (payload.length == secretWidth (n a) + ciphertextWidth (n a) - sW a) <;>
          simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte]
        rfl
  rw [heq]
  realize_ppt

include hD in
/-- Decryption is polynomial time on every encoded input given unary polynomial-time
`secretWidth (n ·)`, and contains no budget parameter. -/
@[fun_prop]
theorem computableInPolyTime_decrypt
    (hn : ComputableInPolyTime n input encUnary)
    (hsecret : ComputableInPolyTime (fun a => secretWidth (n a)) input encUnary)
    (hsk : ComputableInPolyTime sk input encBits)
    (hc : ComputableInPolyTime ciphertext input encBits) :
    ComputableInPolyTime (fun a => decrypt D (n a) (sk a) (ciphertext a))
      input encBool := by
  simpa only [decryptWithSecretWidth_eq] using
    computableInPolyTime_decryptWithSecretWidth D hD hn hsecret hsk hc

variable (hevaluate :
    IsPPTOn encEvaluateInput encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))

include hencrypt hevaluate hD in
/-- Compile, pad, evaluate and select outputs uniformly in the full raw code and unary budget. -/
@[fun_prop]
theorem isPPTOn_evaluateCircuit {inputCount : α → ℕ}
    {publicKeys inputs : α → List (List Bool)} {links : α → List (List (List Bool))}
    {code : α → List (Boolean.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hbudget : ComputableInPolyTime budget input encUnary)
    (hpks : ComputableInPolyTime publicKeys input (encList encBits))
    (hlinks : ComputableInPolyTime links input (encList (encList encBits)))
    (hinputs : ComputableInPolyTime inputs input (encList encBits))
    (hcount : ComputableInPolyTime inputCount input encUnary)
    (hcode : ComputableInPolyTime code input Boolean.encCode) :
    IsPPTOn input (encList encBits)
      (fun a => evaluateCircuit D (n a) (budget a) (publicKeys a) (links a) (inputs a)
        (inputCount a) (code a)) := by
  exact (Scheme.isPPTOn_evaluateLayers D hencrypt hevaluate hD hn hpks hlinks hinputs
    (by realize_ppt)).map_with (ComputableInPolyTime.mapWithInput (by realize_ppt)
      (ComputableInPolyTime.listGetD_binary [] (by realize_ppt) (by realize_ppt)))

include hencrypt hevaluate in
/-- Hop evaluation is strict PPT uniformly in the security parameter, depth offset, step budget,
public key, circuit, and input ciphertexts, including canonical public-key, chain-length, depth,
arity, tag, and payload-width checks. -/
@[fun_prop]
theorem isPPTOn_evaluateHop
    (hcircuits : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1))
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary)
    {offset step : α → ℕ}
    {c : α → Σ m, Circuit Boolean.signature m 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hoffset : ComputableInPolyTime offset input encUnary)
    (hstep : ComputableInPolyTime step input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hc : ComputableInPolyTime c input (Boolean.encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    IsPPTOn input encBits
      (fun a => evaluateHop D (n a) (offset a) (step a) (pk a) (c a) (inputs a)) := by
  have _ := (Boolean.computableInPolyTime_arity_code 1).fst'
  have _ := (Boolean.computableInPolyTime_arity_code 1).snd'
  have hciph : ComputableInPolyTime ciphertextWidth encUnary encUnary :=
    FixedKey.computableInPolyTime_ciphertextWidth D hcircuits hsecret
  have htag : ComputableInPolyTime (fun a => decide (offset a ≠ 0)) input encBool := by
    have heq : (fun a => decide (offset a ≠ 0)) = fun a => !(offset a == 0) := by
      funext a
      cases offset a <;> rfl
    rw [heq]
    realize_ppt
  have hall : ComputableInPolyTime
      (fun a => (inputs a).all
        (validTaggedCiphertext (decide (offset a ≠ 0)) (ciphertextWidth (n a))))
      input encBool :=
    ComputableInPolyTime.allWith
      (test := fun p : (Bool × ℕ) × List Bool => validTaggedCiphertext p.1.1 p.1.2 p.2)
      (by realize_ppt) (htag.prod (hciph.comp hn)) hinputs
  have hcomp : ComputableInPolyTime
      (fun a => decide ((Layered.compile (c a).1 (c a).2.code).1.length ≤ 2 * step a))
      input encBool := by
    realize_ppt
  have hchainLen : ComputableInPolyTime
      (fun a => decide (2 * (offset a + step a) ≤ (publicKeyDecoder.decode (pk a)).2.length))
      input encBool := by
    realize_ppt
  realize_ppt [evaluateHop]

include hencrypt hevaluate hD in
/-- The actual scheme evaluator is strict PPT, including on malformed artifacts and on circuits
outside the chosen depth budget. The native certificate charges the complete circuit input. -/
@[fun_prop]
theorem isPPTOn_evaluate
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary)
    {c : α → Σ m, Circuit Boolean.signature m 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hbudget : ComputableInPolyTime budget input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hc : ComputableInPolyTime c input (Boolean.encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    IsPPTOn input encBits
      (fun a => evaluate D (n a) (budget a) (pk a) (c a) (inputs a)) := by
  simpa only [← evaluateHop_zero] using
    isPPTOn_evaluateHop hencrypt D hevaluate hD hsecret hn (ComputableInPolyTime.const 0)
      hbudget hpk hc hinputs

include hD in
/-- The circuit generator emits its input arity in unary. Its native runtime certificate
therefore bounds both base widths and the two derived widths polynomially in `n`, independently
of the depth budget. No separate polynomial-width assumption is needed. -/
theorem polynomiallyBounded_widths :
    PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) := by
  have htotal : PolynomiallyBounded (fun n => secretWidth n + ciphertextWidth n) :=
    ((Boolean.computableInPolyTime_arity_code 1).fst'.comp hD).polynomiallyBounded
  have hsecret : PolynomiallyBounded secretWidth :=
    htotal.mono_of_le (fun n => Nat.le_add_right (secretWidth n) (ciphertextWidth n))
  have hciphertext : PolynomiallyBounded ciphertextWidth :=
    htotal.mono_of_le (fun n => Nat.le_add_left (ciphertextWidth n) (secretWidth n))
  constructor <;> fun_prop

include hkeyGen hencrypt in
/-- Substitute an efficiently computed unary depth budget into the constructed key generator. -/
@[fun_prop]
theorem isPPTOn_scheme_keyGen (budget : ℕ → ℕ)
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encBits) (scheme D budget).keyGen := by
  exact isPPTOn_keyGen hkeyGen hencrypt (by fun_prop) hbudget

include hencrypt in
/-- The constructed scheme's encryption certificate does not depend on computing its budget. -/
@[fun_prop]
theorem isPPTOn_scheme_encrypt (budget : ℕ → ℕ) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => (scheme D budget).encrypt n pk bit) := by
  apply isPPTOn_encrypt hencrypt <;> fun_prop

include hD in
/-- The constructed decryption algorithm and its polynomial clock are independent of the budget. -/
@[fun_prop]
theorem computableInPolyTime_scheme_decrypt (budget : ℕ → ℕ)
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary := by fun_prop) :
    ComputableInPolyTime
      (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D budget).decrypt n sk c)
      (encKeyedInput encBits) encBool := by
  apply computableInPolyTime_decrypt D hD <;> fun_prop

include hencrypt hevaluate hD in
/-- An efficient unary budget yields one uniform certificate for the constructed evaluator. -/
@[fun_prop]
theorem isPPTOn_scheme_evaluate (budget : ℕ → ℕ)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary := by fun_prop) :
    IsPPTOn encEvaluateInput encBits
      (fun (n, pk, C, cts) => (scheme D budget).evaluate n pk C cts) := by
  apply isPPTOn_evaluate hencrypt D hD hevaluate hsecret <;> fun_prop

end PolyTime

/-! ### Compact decryption circuits -/

section Compactness

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)
  (hD : ComputableInPolyTime
    (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1))

include hD in
/-- The native decryption computation has one time and space certificate for every depth budget.
On all words of the derived widths, both resources are bounded by a polynomial in the security
parameter alone. The native certificate itself covers arbitrary input words. -/
theorem exists_decrypt_parameter_bound
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary) :
    ∃ (time space : ℕ × List Bool × List Bool → ℕ) (bound : ℕ → ℕ),
      PolynomiallyBounded bound ∧
        (∀ budget : ℕ → ℕ, ComputableInTimeAndSpace
          (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D budget).decrypt n sk c)
          (encKeyedInput encBits) encBool time space) ∧
        ∀ n (sk ciphertext : List Bool),
          sk.length = 3 * secretWidth n + 1 →
          ciphertext.length = ciphertextWidth n + 1 →
          time (n, sk, ciphertext) ≤ bound n ∧ space (n, sk, ciphertext) ≤ bound n := by
  obtain ⟨time, space, ht, hs, hdecrypt⟩ :=
    computableInPolyTime_scheme_decrypt D hD (fun _ => 0) hsecret
  obtain ⟨ct, dt, ht⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hs⟩ := polynomiallyBounded_iff_le.mp hs
  obtain ⟨hkey, hciphertext⟩ := polynomiallyBounded_widths D hD
  let N := fun n => 2 * n + 1 + (2 * (3 * secretWidth n + 1) + 1 + (ciphertextWidth n + 1))
  have hN : PolynomiallyBounded N := by
    unfold N
    fun_prop
  refine ⟨fun p => time ((encKeyedInput encBits) p).length,
    fun p => space ((encKeyedInput encBits) p).length,
    fun n => ct * (N n + 1) ^ dt + cs * (N n + 1) ^ ds, by fun_prop, fun _ => hdecrypt, ?_⟩
  intro n sk ciphertext hsk hc
  have hlength : (encKeyedInput encBits (n, sk, ciphertext)).length = N n := by simp [N, hsk, hc]
  exact ⟨(ht _).trans (hlength ▸ Nat.le_add_right _ _),
    (hs _).trans (hlength ▸ Nat.le_add_left _ _)⟩

include hD in
/-- The actual decoder, framing and width checks, tag selection and base-circuit evaluation have
polynomial-size circuits on the derived key and ciphertext widths. One circuit family works for
every depth budget, and its specification includes every word of those widths, without a support
or validity premise. This is nonuniform circuit existence, not a circuit-generation certificate;
see `exists_uniform_decrypt_circuits` when `secretWidth` is computable in polynomial time in
unary. -/
theorem exists_decrypt_circuits :
    ∃ circuits : ∀ n, Circuit Boolean.signature
        ((3 * secretWidth n + 1) + (ciphertextWidth n + 1)) 1,
      PolynomiallyBounded (fun n => (circuits n).size) ∧
        ∀ (budget : ℕ → ℕ) n (sk ciphertext : List Bool),
          sk.length = 3 * secretWidth n + 1 →
          ciphertext.length = ciphertextWidth n + 1 →
          (circuits n).eval Boolean.interpretation
              (BitString.ofList ((3 * secretWidth n + 1) + (ciphertextWidth n + 1))
                (sk ++ ciphertext)) 0 =
            (scheme D budget).decrypt n sk ciphertext := by
  have hdec : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List Bool =>
        decryptWithSecretWidth D p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBool :=
    computableInPolyTime_decryptWithSecretWidth D hD
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨L, hL, hdecryptL⟩ := Boolean.PPoly.exists_of_polyTime hdec
  obtain ⟨c, p, hp, hc⟩ := Boolean.mem_PPoly_iff_exists_circuits.mp hL
  let K := fun n => 3 * secretWidth n + 1
  let C := fun n => ciphertextWidth n + 1
  let P := fun n => 2 * n + 1 + secretWidth n
  let N := fun n => (2 * P n + 1) + (2 * K n + 1 + C n)
  let parameter := fun n =>
    BitString.ofList (2 * P n + 1) (delimit (encProd encUnary encUnary (n, secretWidth n)))
  refine ⟨fun n =>
      ((c (N n)).comp (Boolean.substituteCircuit (Boolean.prependInputs (parameter n)))).comp
        (Boolean.substituteCircuit (Boolean.frameWiring (K n) (C n))), ?_, ?_⟩
  · obtain ⟨hK, hC⟩ := polynomiallyBounded_widths D hD
    have hS : PolynomiallyBounded secretWidth :=
      hK.mono_of_le fun n => by
        dsimp only [K]
        omega
    have hP : PolynomiallyBounded P := by
      unfold P
      fun_prop
    have hN : PolynomiallyBounded N := by
      unfold N K C
      fun_prop
    exact (show PolynomiallyBounded (fun n => 2 + (2 + p (N n))) by fun_prop).mono_of_le fun n =>
      Nat.add_le_add_left (Nat.add_le_add_left (hc (N n)).1 2) 2
  · intro budget n sk ciphertext hsk hciphertext
    simp only [Circuit.eval_comp, Boolean.eval_substituteCircuit]
    rw [(hc (N n)).2]
    change L.slice (N n) _ = decrypt D n sk ciphertext
    have hparamLen : (delimit (encProd encUnary encUnary (n, secretWidth n))).length =
        2 * P n + 1 := by
      simp [P]
    rw [← decryptWithSecretWidth_eq D n sk ciphertext, Bool.eq_iff_iff, Language.slice_eq_true_iff,
      BitString.ofList_append hsk hciphertext, Boolean.substitute_prependInputs,
      List.ofFn_fin_append, Boolean.ofFn_substitute_frameWiring, BitString.ofFn_ofList hsk,
      BitString.ofFn_ofList hciphertext, BitString.ofFn_ofList hparamLen]
    exact (hdecryptL ((n, secretWidth n), sk, ciphertext)).symm

include hD in
/-- When the base secret width is computable in polynomial time in unary, the actual decoder, tag
selection and base-circuit evaluation have a uniformly generated family of polynomial-size circuits
on the derived key and ciphertext widths. One circuit family and one native polynomial-time
generator work for every depth budget, and the specification covers all words of the prescribed
widths, without a support or validity premise. Since `hD` determines only the sum
`secretWidth n + ciphertextWidth n`, computing the wrapper arity
`(3 * secretWidth n + 1) + (ciphertextWidth n + 1)` and the split point between the secret key and
ciphertext uses `hsecret`. -/
theorem exists_uniform_decrypt_circuits
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary) :
    ∃ circuits : ∀ n, Circuit Boolean.signature
        ((3 * secretWidth n + 1) + (ciphertextWidth n + 1)) 1,
      ComputableInPolyTime
        (fun n => (⟨_, circuits n⟩ : Σ m, Circuit Boolean.signature m 1))
        encUnary (Boolean.encCircuit 1) ∧
      PolynomiallyBounded (fun n => (circuits n).size) ∧
      ∀ (budget : ℕ → ℕ) n (sk ciphertext : List Bool),
        sk.length = 3 * secretWidth n + 1 →
        ciphertext.length = ciphertextWidth n + 1 →
        (circuits n).eval Boolean.interpretation
            (BitString.ofList ((3 * secretWidth n + 1) + (ciphertextWidth n + 1))
              (sk ++ ciphertext)) 0 =
          (scheme D budget).decrypt n sk ciphertext := by
  have hciph : ComputableInPolyTime ciphertextWidth encUnary encUnary :=
    FixedKey.computableInPolyTime_ciphertextWidth D hD hsecret
  let K := fun n => 3 * secretWidth n + 1
  let W := fun n => K n + (ciphertextWidth n + 1)
  have hW : ComputableInPolyTime W encUnary encUnary := by realize_ppt [W, K]
  let F (p : ℕ × List Bool) : List Bool := [decrypt D p.1 (p.2.take (K p.1)) (p.2.drop (K p.1))]
  have hF : ComputableInPolyTime F (encProd encUnary encBits) encBits :=
    (show ComputableInPolyTime (fun p : ℕ × List Bool =>
        decrypt D p.1 (p.2.take (K p.1)) (p.2.drop (K p.1)))
      (encProd encUnary encBits) encBool by
      exact computableInPolyTime_decrypt D hD (by fun_prop) (by fun_prop) (by realize_ppt [K])
        (by realize_ppt [K])).of_enc_eq fun _ => rfl
  obtain ⟨circuits, hcode, hcorrect⟩ :=
    Complexity.CircuitValue.exists_uniformCircuitFamily
      (n := W) (m := fun _ => 1) hW (by fun_prop) hF
  refine ⟨circuits, (hW.prod hcode).of_enc_eq fun _ => Boolean.encCircuit_apply ..,
    ((ComputableInPolyTime.length_list Boolean.encGate).comp hcode.fst').polynomiallyBounded
      |>.mono_of_le fun n => (Circuit.length_code_fst (circuits n)).ge,
    fun budget n sk ciphertext hsk hciphertext => ?_⟩
  have h := hcorrect n (BitString.ofList (W n) (sk ++ ciphertext)) 0
  simp only [F, K, BitString.ofFn_ofList (by simp [W, K, hsk, hciphertext] :
      (sk ++ ciphertext).length = W n), List.take_left' hsk, List.drop_left' hsk,
    Fin.val_zero, List.getD_cons_zero] at h
  exact h

end Compactness

/-! ### Assembled leveled bootstrapping endpoints -/

/-- Assemble the actual construction's correctness, exact compact widths and IND-CPA security.
The native decryption-circuit generator bounds both widths; no output property is an input
hypothesis. Evaluation runtime additionally uses the base evaluator certificate, as stated by
`isPPTOn_scheme_evaluate`. -/
theorem correct_fixedWidth_indCPA {E : Scheme} {secretWidth ciphertextWidth budget : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable D)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1))
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    (scheme D budget).Correct ∧
      (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
        (fun n => ciphertextWidth n + 1) ∧
      PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) ∧
      Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt := by
  have hcf := correct_and_fixedWidth D hE hwidth hboot budget
  exact ⟨hcf.1, hcf.2, (polynomiallyBounded_widths D hD).1, (polynomiallyBounded_widths D hD).2,
    indCPA_scheme hsecure hkeyGen hencrypt hwidth.secret_length hbudget D⟩

/-- Every polynomially bounded depth family is covered by one actual leveled scheme with
polynomial widths, native algorithms and IND-CPA security. The selected unary budget dominates
the requested depth at every parameter, including its finite prefix. The requested depth family
itself need not be computable: only the selected polynomial majorant is executed. -/
theorem exists_scheme_of_polynomiallyBounded {E : Scheme}
    {secretWidth ciphertextWidth depth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable D)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    (hevaluate : IsPPTOn encEvaluateInput encBits
      (fun (n, pk, C, cts) => E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1)) (hdepth : PolynomiallyBounded depth) :
    ∃ budget : ℕ → ℕ,
      ComputableInPolyTime budget encUnary encUnary ∧
      (∀ n, depth n ≤ budget n) ∧
      (scheme D budget).Correct ∧
      (∀ n c, c.2.depth ≤ depth n → (scheme D budget).permitted n c) ∧
      (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
        (fun n => ciphertextWidth n + 1) ∧
      PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) ∧
      IsPPTOn encUnary (encProd encBits encBits) (scheme D budget).keyGen ∧
      IsPPTOn (encKeyedInput encBool) encBits
        (fun (n, pk, bit) => (scheme D budget).encrypt n pk bit) ∧
      ComputableInPolyTime
        (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D budget).decrypt n sk c)
        (encKeyedInput encBits) encBool ∧
      IsPPTOn encEvaluateInput encBits
        (fun (n, pk, C, cts) => (scheme D budget).evaluate n pk C cts) ∧
      Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt := by
  obtain ⟨coefficient, degree, hmajorant⟩ := polynomiallyBounded_iff_le.mp hdepth
  let budget := fun n => coefficient * (n + 1) ^ degree
  have hbudget : ComputableInPolyTime budget encUnary encUnary := by
    dsimp only [budget]
    fun_prop
  have hsecret : ComputableInPolyTime secretWidth encUnary encUnary :=
    FixedKey.computableInPolyTime_secretWidth hkeyGen hwidth.secret_length
  refine ⟨budget, hbudget, hmajorant, correct D hE hwidth hboot budget,
    (fun n c hc => hc.trans (hmajorant n)), fixedWidth D hE hwidth hboot budget,
    (polynomiallyBounded_widths D hD).1, (polynomiallyBounded_widths D hD).2,
    isPPTOn_scheme_keyGen hkeyGen hencrypt D budget hbudget,
    isPPTOn_scheme_encrypt hencrypt D budget,
    computableInPolyTime_scheme_decrypt D hD budget hsecret,
    isPPTOn_scheme_evaluate hencrypt D hD hevaluate budget hbudget hsecret,
    indCPA_scheme hsecure hkeyGen hencrypt hwidth.secret_length hbudget D⟩

/-- The depth-indexed family `fun d => scheme D (fun _ => d)` (`{E^(d) : d ∈ ℕ}` in
[Gentry2009, Definition 3, p. 170]) shares one uniform strict PPT clock jointly in `(n, d)`
for key generation, encryption and evaluation, and one deterministic polynomial clock jointly in
`(n, d)` for decryption, assuming unary polynomial-time `secretWidth` for width-checked
decryption and evaluation. Any budget-specific scheme `scheme D budget` is obtained by
substituting `d = budget n` at each parameter `n`. -/
theorem schemeFamily_spec {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    (hevaluate : IsPPTOn encEvaluateInput encBits
      (fun (n, pk, C, cts) => E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1))
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary) :
    PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) ∧
      IsPPTOn (encProd encUnary encUnary) (encProd encBits encBits)
        (fun p : ℕ × ℕ => (scheme D (fun _ => p.2)).keyGen p.1) ∧
      IsPPTOn
        (encProd encUnary (encProd encUnary (encProd encBits encBool)))
        encBits
        (fun (n, d, pk, bit) => (scheme D (fun _ => d)).encrypt n pk bit) ∧
      ComputableInPolyTime
        (fun ((n, d, sk, c) : ℕ × ℕ × List Bool × List Bool) =>
          (scheme D (fun _ => d)).decrypt n sk c)
        (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBool ∧
      IsPPTOn
        (encProd encUnary (encProd encUnary
          (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))))
        encBits
        (fun (n, d, pk, C, cts) => (scheme D (fun _ => d)).evaluate n pk C cts) := by
  refine ⟨(polynomiallyBounded_widths D hD).1, (polynomiallyBounded_widths D hD).2, ?_, ?_, ?_, ?_⟩
  · apply isPPTOn_keyGen hkeyGen hencrypt <;> fun_prop
  · apply isPPTOn_encrypt hencrypt <;> fun_prop
  · apply computableInPolyTime_decrypt D hD <;> fun_prop
  · apply isPPTOn_evaluate hencrypt D hD hevaluate hsecret <;> fun_prop

end Cslib.Crypto.Homomorphic.Leveled
