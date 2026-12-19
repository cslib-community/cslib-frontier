/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Protocols.OHTTP.Chunked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Chunked Oblivious HTTP: Word-Level Streaming OAE2 Security and Truncation Counterexample

This module formalizes word-level asymptotic streaming OAE2 confidentiality, ciphertext integrity,
and prefix/final-chunk truncation immunity for **Chunked Oblivious HTTP Messages**
(T. Pauly and M. Thomson, `draft-ietf-ohai-chunked-ohttp`, locator not verified) directly from the
existing standard nonce-based AEAD notions `NonceCipher.INDCPAAD`,
`NonceCipher.CiphertextIntegrity`, and `NonceCipher.AEAD` ([BonehShoup2023], Section 9.5),
together with a word-level PPT truncation counterexample when the `"final"` AAD check is omitted:

1. **Word-level counter-XOR nonce & finality-AAD framing (`chunkNonceWord`, `chunkAADWord`):**
   * `chunkNonceWord w baseNonce i = List.zipWith Bool.xor baseNonce (BitString.binaryWord w i)`
     reuses the library's big-endian binary word `BitString.binaryWord` and pointwise XOR, and
     `chunkNonceWord_bytesToBitsBE` proves exact bit-for-bit agreement with the byte-level RFC/draft
     nonce `chunkNonceTotal nN baseNonce i` from `CslibFrontier.Crypto.Protocols.OHTTP.Chunked`.
   * `chunkAADWord false = []` (non-final chunk `""`) and
     `chunkAADWord true = bytesToBitsBE chunkFinalAAD` (final chunk `"final"`), with injectivity
     `chunkAADWord_injective` and counter-nonce injectivity `chunkNonceWord_injective`.
2. **Streaming OAE2 confidentiality (`ohttpChunkedCPAGame`, `ohttpChunkedCPARed`,
   `ohttpChunkedCPA_indistinguishable_of_indcpaAD`):**
   * Adaptive streaming left-or-right challenge game where the adversary submits chunk pairs
     `(msg₀, msg₁, isFinal)` in sequence until the first `isFinal = true` chunk (or nonce cap
     `2 ^ nonceLen n`), encrypted under sequential counter-XOR nonces and finality AAD.
   * Explicit stateful reduction `ohttpChunkedCPARed` with strict oracle-PPT certificate
     `isOraclePPT_ohttpChunkedCPARed` and exact distribution equality
     `eval_ohttpChunkedCPAGame_eq_cpa`, yielding `ohttpChunkedCPA_indistinguishable_of_indcpaAD`
     directly from `NonceCipher.INDCPAAD`.
3. **Streaming OAE2 ciphertext integrity & prefix/final-chunk truncation immunity
   (`ohttpChunkedCIGame`, `ohttpChunkedTruncationGame`, `ohttpChunkedCIRed`,
   `ohttpChunkedCI_negligible_of_ciphertextIntegrity`,
   `ohttpChunkedTruncation_negligible_of_ciphertextIntegrity`, `ohttpChunkedOAE2_of_aead`):**
   * Adaptive streaming encryption oracle followed by a candidate ciphertext stream `Option (List
     (List Bool))`. The general integrity game accepts any non-empty decrypting stream within the
     nonce cap that is not a verbatim replay of a completed (`finished = true`) honest stream; the
     truncation game specifically captures proper prefix truncation
     (`0 < cts.length < stream.length ∧ cts = stream.take cts.length`).
   * Explicit stateful reduction `ohttpChunkedCIRed` with strict oracle-PPT certificate
     `isOraclePPT_ohttpChunkedCIRed` logs emitted `(ct, ad, nonce)` triples and extracts the first
     fresh chunk triple via `List.find?`, proving `succProbability_ohttpChunkedCIGame_le_ciGame`,
     `ohttpChunkedCI_negligible_of_ciphertextIntegrity`,
     `ohttpChunkedTruncation_negligible_of_ciphertextIntegrity`, and the unified
     `ohttpChunkedOAE2_of_aead` directly from `NonceCipher.AEAD`.
4. **Word-level defensive truncation counterexample (`ohttpChunkedNoFinalAADTruncationGame`,
   `ohttpChunkedNoFinalAADTruncAdv`, `ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
   `not_ohttpChunkedNoFinalAAD_truncation_negligible`):**
   * Replacing `chunkAADWord` with constant `[]` (dropping `"final"` AAD while retaining the
     counter-XOR nonce schedule) allows an explicit 2-chunk oracle-PPT adversary
     `ohttpChunkedNoFinalAADTruncAdv` (`isOraclePPT_ohttpChunkedNoFinalAADTruncAdv`) to truncate
     a 2-chunk stream to its first chunk and win with exact probability `1`, proving
     `¬ Negligible` for every correct cipher with `1 ≤ nonceLen n`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.chunkNonceWord`,
  `Cslib.Crypto.Protocols.OHTTP.chunkAADWord`: word-level Chunked OHTTP counter-XOR nonce and
  finality AAD.
* `Cslib.Crypto.Protocols.OHTTP.OHTTPChunkCPAQuery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkCPACodec`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCPAGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCPARed`: word-level streaming OAE2 CPA game and
  explicit reduction to `NonceCipher.INDCPAAD`.
* `Cslib.Crypto.Protocols.OHTTP.OHTTPChunkEncQuery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkEncCodec`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedStreamDecrypts`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCIGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedTruncationGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCIRed`: word-level streaming OAE2 integrity /
  truncation games and explicit reduction to `NonceCipher.CiphertextIntegrity`.
* `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedNoFinalAADTruncationGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedNoFinalAADTruncAdv`: weakened no-`"final"`-AAD
  truncation game and explicit 2-chunk PPT truncation adversary.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.chunkNonceWord_injective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkAADWord_injective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkNonceWord_bytesToBitsBE`: word-level nonce/AAD injectivity
  and exact bit-level agreement with byte-level `chunkNonceTotal`.
* `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpChunkedCPARed`,
  `Cslib.Crypto.Protocols.OHTTP.eval_ohttpChunkedCPAGame_eq_cpa`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCPA_indistinguishable_of_indcpaAD`: streaming OAE2
  confidentiality from `NonceCipher.INDCPAAD`.
* `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpChunkedCIRed`,
  `Cslib.Crypto.Protocols.OHTTP.succProbability_ohttpChunkedCIGame_le_ciGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCI_negligible_of_ciphertextIntegrity`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedTruncation_negligible_of_ciphertextIntegrity`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedOAE2_of_aead`: streaming OAE2 integrity and truncation
  immunity from `NonceCipher.CiphertextIntegrity` / `NonceCipher.AEAD`.
* `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpChunkedNoFinalAADTruncAdv`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
  `Cslib.Crypto.Protocols.OHTTP.not_ohttpChunkedNoFinalAAD_truncation_negligible`: word-level
  probability-1 PPT truncation counterexample when `"final"` AAD is omitted.

## References

* T. Pauly and M. Thomson, *Chunked Oblivious HTTP Messages*, IETF Internet-Draft
  `draft-ietf-ohai-chunked-ohttp` (locator not verified).
* V. T. Hoang, R. Reyhanitabar, P. Rogaway, and D. Vizár, *Online Authenticated-Encryption and its
  Nonce-Reuse Misuse-Resistance*, CRYPTO 2015 (OAE2; locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5 (Definitions 9.7–9.9, printed pp. 378–379).
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-level Chunked OHTTP counter-XOR nonces and finality AAD -/

/-- Word-level Chunked OHTTP per-chunk nonce `baseNonce ⊕ binaryWord w i`, computing the `w`-bit
big-endian counter-XOR schedule (`draft-ietf-ohai-chunked-ohttp`, locator not verified). -/
@[expose] def chunkNonceWord (w : ℕ) (baseNonce : List Bool) (i : ℕ) : List Bool :=
  List.zipWith Bool.xor baseNonce (BitString.binaryWord w i)

/-- Word-level Chunked OHTTP per-chunk AAD (`draft-ietf-ohai-chunked-ohttp`, locator not verified):
`[]` (`""`) for non-final chunks and `bytesToBitsBE chunkFinalAAD` (`"final"`, 40 bits) for the
final chunk. -/
@[expose] def chunkAADWord (isFinal : Bool) : List Bool :=
  if isFinal then bytesToBitsBE chunkFinalAAD else []

/-- Non-final word-level chunks use empty AAD `[]`. -/
@[simp, scoped grind =] theorem chunkAADWord_false : chunkAADWord false = [] := rfl

/-- Final word-level chunks use `bytesToBitsBE chunkFinalAAD`. -/
@[simp, scoped grind =] theorem chunkAADWord_true :
    chunkAADWord true = bytesToBitsBE chunkFinalAAD := rfl

/-- Word-level finality AAD has length at most `40` bits (`5` ASCII octets). -/
theorem length_chunkAADWord_le (isFinal : Bool) : (chunkAADWord isFinal).length ≤ 40 := by
  cases isFinal <;> decide

/-- Word-level finality AAD `chunkAADWord` is injective (`[] ≠ bytesToBitsBE "final"`). -/
theorem chunkAADWord_injective : Function.Injective chunkAADWord := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd (congrArg List.length h) (by decide)
  · exact absurd (congrArg List.length h) (by decide)
  · rfl

/-- In-range `chunkNonceWord w baseNonce i` has exact bit-length `w` whenever
`baseNonce.length = w` and `i < 2 ^ w`. -/
@[scoped grind =] theorem length_chunkNonceWord {w : ℕ} {baseNonce : List Bool} {i : ℕ}
    (hb : baseNonce.length = w) (hi : i < 2 ^ w) :
    (chunkNonceWord w baseNonce i).length = w := by
  simp [chunkNonceWord, hb, BitString.length_binaryWord hi]

/-- `chunkNonceWord w baseNonce i` never exceeds `baseNonce.length`. -/
theorem length_chunkNonceWord_le (w : ℕ) (baseNonce : List Bool) (i : ℕ) :
    (chunkNonceWord w baseNonce i).length ≤ baseNonce.length := by
  simp [chunkNonceWord]

/-- Strict injectivity of `chunkNonceWord` on `i < 2 ^ w` whenever `baseNonce.length = w`. -/
theorem chunkNonceWord_injective {w : ℕ} {baseNonce : List Bool} (hb : baseNonce.length = w)
    {i₁ i₂ : ℕ} (h₁ : i₁ < 2 ^ w) (h₂ : i₂ < 2 ^ w)
    (heq : chunkNonceWord w baseNonce i₁ = chunkNonceWord w baseNonce i₂) : i₁ = i₂ := by
  have hcancel := congrArg (List.zipWith Bool.xor baseNonce) heq
  dsimp only [chunkNonceWord] at hcancel
  rw [BitString.zipWith_xor_self_left baseNonce _ (hb.trans (BitString.length_binaryWord h₁).symm),
    BitString.zipWith_xor_self_left baseNonce _ (hb.trans (BitString.length_binaryWord h₂).symm)]
    at hcancel
  have hval := congrArg BitString.binaryValue hcancel
  simpa only [BitString.binaryValue_binaryWord] using hval

private theorem byteBitsBE_xorByte (a b : Byte) :
    byteBitsBE (xorByte a b) = List.zipWith Bool.xor (byteBitsBE a) (byteBitsBE b) := by
  have ha : (byteBitsBE a).length = 8 := BitString.length_binaryWord a.isLt
  have hb : (byteBitsBE b).length = 8 := BitString.length_binaryWord b.isLt
  have hab : (byteBitsBE (xorByte a b)).length = 8 := BitString.length_binaryWord (xorByte a b).isLt
  apply List.ext_getElem (by simp [ha, hb, hab])
  intro j hj _
  have hj8 : j < 8 := hab ▸ hj
  have hget (x : Byte) (hx : (byteBitsBE x).length = 8) :
      (byteBitsBE x)[j]'(hx.symm ▸ hj8) = x.val.testBit (7 - j) := by
    have hrev := BitString.binaryWord_reverse_eq_lowBits x.isLt
    have hidx : (byteBitsBE x).reverse[7 - j]'(by simp [hx]; omega) = x.val.testBit (7 - j) := by
      simp only [byteBitsBE, hrev, BitString.lowBits, List.getElem_map, List.getElem_range]
    rw [List.getElem_reverse] at hidx
    convert hidx using 2
    omega
  simp only [List.getElem_zipWith]
  rw [hget (xorByte a b) hab, hget a ha, hget b hb]
  exact Nat.testBit_xor a.val b.val (7 - j)

private theorem bytesToBitsBE_xorBytes (xs ys : List Byte) :
    bytesToBitsBE (xorBytes xs ys) =
      List.zipWith Bool.xor (bytesToBitsBE xs) (bytesToBitsBE ys) := by
  induction xs generalizing ys with
  | nil => simp [bytesToBitsBE]
  | cons x xs ih =>
    cases ys with
    | nil => simp [bytesToBitsBE]
    | cons y ys =>
      simp only [xorBytes_cons, bytesToBitsBE]
      rw [List.zipWith_append (by
        simp [byteBitsBE, BitString.length_binaryWord x.isLt, BitString.length_binaryWord y.isLt]),
        byteBitsBE_xorByte, ih]

/-- Exact bit-level bridge between `chunkNonceWord` and byte-level `chunkNonceTotal` from
`CslibFrontier.Crypto.Protocols.OHTTP.Chunked`. -/
theorem chunkNonceWord_bytesToBitsBE {nN : ℕ} {baseNonce : List Byte} {i : ℕ}
    (hi : i < 2 ^ (8 * nN)) :
    chunkNonceWord (8 * nN) (bytesToBitsBE baseNonce) i =
      bytesToBitsBE (chunkNonceTotal nN baseNonce i) := by
  have hi256 : i < 256 ^ nN := by
    simpa only [show (256 : ℕ) ^ nN = 2 ^ (8 * nN) by rw [Nat.pow_mul]] using hi
  have hi2osp : i2osp nN i = some (natToFixedBytesBE nN i).toList :=
    i2osp_eq_natToFixedBytesBE hi256
  simp only [chunkNonceWord, chunkNonceTotal, HPKE.computeNonce, hi2osp, Option.map_some,
    Option.getD_some, bytesToBitsBE_xorBytes, bytesToBitsBE_natToFixedBytesBE,
    Nat.mod_eq_of_lt hi]

/-! ### 2. Word-level Streaming OAE2 Confidentiality (`ohttpChunkedCPAGame`) -/

/-- A streaming Chunked OHTTP left-or-right challenge chunk query: candidate chunk plaintexts
`(msg₀, msg₁)` and finality flag `isFinal`. -/
structure OHTTPChunkCPAQuery where
  /-- Left candidate chunk plaintext. -/
  msg₀ : List Bool
  /-- Right candidate chunk plaintext. -/
  msg₁ : List Bool
  /-- Whether this chunk terminates the stream (`true` selects `"final"` AAD). -/
  isFinal : Bool
  deriving DecidableEq

/-- Canonical framed encoding of `OHTTPChunkCPAQuery`. -/
enc_structure encOHTTPChunkCPAQuery : OHTTPChunkCPAQuery where
  msg₀ : encBits, msg₁ : encBits, isFinal : encBool

/-- Total decoder for `encOHTTPChunkCPAQuery`. -/
@[expose] def decodeOHTTPChunkCPAQuery (word : List Bool) : Option OHTTPChunkCPAQuery :=
  match decodeFramed word with
  | some (m₀, rest) =>
    match decodeFramed rest with
    | some (m₁, tail) =>
      match tail with
      | [b] => some ⟨m₀, m₁, b⟩
      | _ => none
    | none => none
  | none => none

private theorem encOHTTPChunkCPAQuery_eq (q : OHTTPChunkCPAQuery) :
    encOHTTPChunkCPAQuery q =
      Cslib.Encoding.delimit q.msg₀ ++ (Cslib.Encoding.delimit q.msg₁ ++ [q.isFinal]) := rfl

/-- `decodeOHTTPChunkCPAQuery word = some q` iff `encOHTTPChunkCPAQuery q = word`. -/
@[simp, scoped grind =] theorem decodeOHTTPChunkCPAQuery_eq_some_iff (word : List Bool)
    (q : OHTTPChunkCPAQuery) :
    decodeOHTTPChunkCPAQuery word = some q ↔ encOHTTPChunkCPAQuery q = word := by
  rw [encOHTTPChunkCPAQuery_eq]
  constructor
  · intro h
    unfold decodeOHTTPChunkCPAQuery at h
    cases h₁ : decodeFramed word with
    | none => simp [h₁] at h
    | some p₁ =>
      rcases p₁ with ⟨m₀, rest⟩
      cases h₂ : decodeFramed rest with
      | none => simp [h₁, h₂] at h
      | some p₂ =>
        rcases p₂ with ⟨m₁, tail⟩
        cases tail with
        | nil => simp [h₁, h₂] at h
        | cons b tl =>
          cases tl with
          | nil =>
            simp only [h₁, h₂, Option.some.injEq] at h
            subst h
            rw [decodeFramed_eq_some_iff] at h₁ h₂
            simpa [← h₂] using h₁
          | cons _ _ => simp [h₁, h₂] at h
  · rintro rfl
    simp [decodeOHTTPChunkCPAQuery]

private theorem decodeOHTTPChunkCPAQuery_eq_ite (word : List Bool) :
    decodeOHTTPChunkCPAQuery word =
      let m₀ := Cslib.Encoding.undelimit word
      let rest := Cslib.Encoding.dropDelimited word
      let m₁ := Cslib.Encoding.undelimit rest
      let tail := Cslib.Encoding.dropDelimited rest
      let b := tail.headD false
      if Cslib.Encoding.delimit m₀ ++ Cslib.Encoding.delimit m₁ ++ [b] == word then
        some ⟨m₀, m₁, b⟩
      else none := by
  dsimp only
  cases hdec : decodeOHTTPChunkCPAQuery word with
  | none =>
    have hfalse : (Cslib.Encoding.delimit (Cslib.Encoding.undelimit word) ++
        Cslib.Encoding.delimit (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited word)) ++
        [(Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited word)).headD false] == word) =
        false := by
      refine beq_eq_false_iff_ne.mpr fun heq => ?_
      have hsome : decodeOHTTPChunkCPAQuery word = some ⟨_, _, _⟩ :=
        (decodeOHTTPChunkCPAQuery_eq_some_iff word _).mpr
          (by rw [encOHTTPChunkCPAQuery_eq]; simpa [List.append_assoc] using heq)
      exact nomatch hdec.symm.trans hsome
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | some q =>
    have hw : Cslib.Encoding.delimit q.msg₀ ++ (Cslib.Encoding.delimit q.msg₁ ++ [q.isFinal]) =
        word := by
      rw [← encOHTTPChunkCPAQuery_eq]
      exact (decodeOHTTPChunkCPAQuery_eq_some_iff word q).mp hdec
    rw [← hw]
    simp [List.append_assoc]

/-- Canonical word codec for streaming Chunked OHTTP CPA queries. -/
@[expose] def ohttpChunkCPACodec :
    OracleCodec Unit OHTTPChunkCPAQuery (fun _ => Option (List Bool)) where
  encodeQuery q := ((), encOHTTPChunkCPAQuery q)
  decodeQuery req := decodeOHTTPChunkCPAQuery req.2
  decodeQuery_eq_some_iff := fun ⟨u, w⟩ q => by
    cases u
    simp [decodeOHTTPChunkCPAQuery_eq_some_iff]
  encodeReply _ := encSilentOption encBits

/-- Challenger state for the word-level streaming Chunked OHTTP CPA game. -/
structure OHTTPChunkCPAState where
  /-- Whether all chunk queries so far were admissible (pre-final, valid pair, in nonce range). -/
  ok : Bool
  /-- Next chunk sequence number `ctr`. -/
  ctr : ℕ
  /-- Whether a final chunk (`isFinal = true`) has already been encrypted. -/
  finished : Bool
  deriving DecidableEq

/-- Canonical encoding of `OHTTPChunkCPAState` (with unary chunk counter `ctr`). -/
enc_structure encOHTTPChunkCPAState : OHTTPChunkCPAState where
  ok : encBool, ctr : encUnary, finished : encBool

/-- Stateful left-or-right streaming encryption oracle for Chunked OHTTP. -/
@[expose] def ohttpChunkedCPAOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (valid : List Bool → List Bool → Bool) (k baseNonce : List Bool) (b : Bool)
    (q : OHTTPChunkCPAQuery) : StateT OHTTPChunkCPAState ProbComp (Option (List Bool))
  | st =>
    if st.ok && !st.finished && valid q.msg₀ q.msg₁ && decide (st.ctr < 2 ^ nonceLen) then
      let ct := E.encrypt k (if b then q.msg₁ else q.msg₀) (chunkAADWord q.isFinal)
        (chunkNonceWord nonceLen baseNonce st.ctr)
      pure (some ct, ⟨true, st.ctr + 1, q.isFinal⟩)
    else
      pure (none, ⟨false, st.ctr, st.finished⟩)

/-- Typed streaming OAE2 left-or-right CPA experiment for Chunked OHTTP: samples key `k` and
uniform `nonceLen`-bit `baseNonce`, runs `adversary` against `ohttpChunkedCPAOracle`, and returns
`st.ok && guess`. -/
@[expose] noncomputable def ohttpChunkedCPAExperiment
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (valid : List Bool → List Bool → Bool)
    (adversary : ProbOracleComp (fun _ : OHTTPChunkCPAQuery => Option (List Bool)) Bool)
    (b : Bool) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedCPAOracle E nonceLen valid k baseNonce b))
      adversary).run ⟨true, 0, false⟩
  return (st.ok && guess)

/-- Word-level streaming OAE2 CPA game for Chunked OHTTP, adapting a `FunctionOracleComp Unit Bool`
distinguisher via `ohttpChunkCPACodec`. -/
@[expose] noncomputable def ohttpChunkedCPAGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (valid : List Bool → List Bool → Bool)
    (adversary : FunctionOracleComp Unit Bool) (b : Bool) : ProbComp Bool :=
  ohttpChunkedCPAExperiment E sampleKey nonceLen valid (ohttpChunkCPACodec.adapt adversary) b

/-- Stateful handler translating streaming Chunked OHTTP CPA queries into unique-nonce
`NonceCipher.adCPACodec` queries using `chunkNonceWord` and `chunkAADWord`. -/
@[expose] noncomputable def ohttpChunkedCPARedHandler
    (nonceLen : ℕ → ℕ) (valid : ℕ → List Bool → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (baseNonce : List Bool) (req : Unit × List Bool) (st : OHTTPChunkCPAState) :
    FunctionOracleComp Unit (List Bool × OHTTPChunkCPAState) :=
  match decodeOHTTPChunkCPAQuery req.2 with
  | none => pure ([], st)
  | some q =>
    if st.ok && !st.finished && valid n q.msg₀ q.msg₁ && decide (st.ctr < 2 ^ nonceLen n) then
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let cap := max (ctBound n q.msg₀.length) (ctBound n q.msg₁.length) + 1
      let qWord := Cslib.Encoding.delimit q.msg₀ ++ Cslib.Encoding.delimit q.msg₁ ++
        Cslib.Encoding.delimit ad ++ nonce
      (fun r => (r, ⟨true, st.ctr + 1, q.isFinal⟩)) <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord))
    else
      pure ([], ⟨false, st.ctr, st.finished⟩)

/-- Explicit streaming-CPA-to-`NonceCipher.INDCPAAD` reduction adversary. -/
@[expose] noncomputable def ohttpChunkedCPARed
    (nonceLen : ℕ → ℕ) (valid : ℕ → List Bool → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) :
    ℕ → List Bool → FunctionOracleComp Unit Bool :=
  fun n _ => do
    let baseNonce ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let (guess, st) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce))
        (adversary n [])).run ⟨true, 0, false⟩
    return (st.ok && guess)

private theorem ohttpChunkedCPARedHandler_eq_ite
    (nonceLen : ℕ → ℕ) (valid : ℕ → List Bool → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (baseNonce : List Bool) (req : Unit × List Bool) (st : OHTTPChunkCPAState) :
    ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce req st =
      let m₀ := Cslib.Encoding.undelimit req.2
      let rest := Cslib.Encoding.dropDelimited req.2
      let m₁ := Cslib.Encoding.undelimit rest
      let tail := Cslib.Encoding.dropDelimited rest
      let isFinal := tail.headD false
      if Cslib.Encoding.delimit m₀ ++ Cslib.Encoding.delimit m₁ ++ [isFinal] == req.2 then
        if st.ok && !st.finished && valid n m₀ m₁ && decide (st.ctr < 2 ^ nonceLen n) then
          let ad := chunkAADWord isFinal
          let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
          let cap := max (ctBound n m₀.length) (ctBound n m₁.length) + 1
          let qWord := Cslib.Encoding.delimit m₀ ++ Cslib.Encoding.delimit m₁ ++
            Cslib.Encoding.delimit ad ++ nonce
          (fun r => (r, ⟨true, st.ctr + 1, isFinal⟩)) <$>
            (List.take cap <$> ProbOracleComp.query ((), qWord))
        else
          pure ([], ⟨false, st.ctr, st.finished⟩)
      else
        pure ([], st) := by
  unfold ohttpChunkedCPARedHandler
  rw [decodeOHTTPChunkCPAQuery_eq_ite]
  dsimp only
  cases h : (Cslib.Encoding.delimit (Cslib.Encoding.undelimit req.2) ++
      Cslib.Encoding.delimit (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited req.2)) ++
      [(Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited req.2)).headD false] ==
        req.2) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_chunkAADWord {α : Type} {enc : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => chunkAADWord (f x)) enc encBits :=
  (ComputableInPolyTime.ite' hf (.const (bytesToBitsBE chunkFinalAAD)) (.const []))

private theorem computableInPolyTime_chunkNonceWord {α : Type} {enc : α ↪ List Bool}
    {w idx : α → ℕ} {base : α → List Bool}
    (hw : ComputableInPolyTime w enc encUnary)
    (hbase : ComputableInPolyTime base enc encBits)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun x => chunkNonceWord (w x) (base x) (idx x)) enc encBits :=
  ComputableInPolyTime.bitsZipWithInput Bool.xor hbase
    (Cslib.Complexity.binaryWord_polyTime hw (ComputableInPolyTime.unary_to_binary.comp hidx))

private theorem length_encOHTTPChunkCPAState (st : OHTTPChunkCPAState) :
    (encOHTTPChunkCPAState st).length = 2 * st.ctr + 5 := by
  change (Cslib.Encoding.delimit [st.ok] ++
    (Cslib.Encoding.delimit (List.replicate st.ctr true) ++ [st.finished])).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

/-- `ohttpChunkedCPARed` is a uniform strict oracle-PPT reduction (`IsOraclePPT encBool`). -/
theorem isOraclePPT_ohttpChunkedCPARed
    {nonceLen : ℕ → ℕ} {valid : ℕ → List Bool → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCtBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit Bool}
    (hAdv : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (ohttpChunkedCPARed nonceLen valid ctBound adversary) := by
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  have hhandler : IsOraclePPTOn
      (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCPAState)
      (encProd encBits encOHTTPChunkCPAState)
      (fun ⟨caller, req, st⟩ =>
        ohttpChunkedCPARedHandler nonceLen valid ctBound caller.1.1 caller.2 req st) := by
    simp_rw [ohttpChunkedCPARedHandler_eq_ite]
    have hlt : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState =>
          decide (x.2.2.ctr < 2 ^ nonceLen x.1.1.1))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCPAState) encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [encHandlerCall, callerEnc]))
        (ComputableInPolyTime.binary_two_pow.comp (by realize_ppt [encHandlerCall, callerEnc]))
    have hvalidCall : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState =>
          valid x.1.1.1 (Cslib.Encoding.undelimit x.2.1.2)
            (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited x.2.1.2)))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCPAState) encBool :=
      hValid.comp (show ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState =>
          (x.1.1.1, (Cslib.Encoding.undelimit x.2.1.2,
            Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited x.2.1.2))))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCPAState) encValidPairInput by
        realize_ppt [encHandlerCall, callerEnc, encValidPairInput])
    have had : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState =>
          chunkAADWord ((Cslib.Encoding.dropDelimited
            (Cslib.Encoding.dropDelimited x.2.1.2)).headD false))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCPAState) encBits :=
      computableInPolyTime_chunkAADWord (by realize_ppt [encHandlerCall, callerEnc])
    have hnonce : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState =>
          chunkNonceWord (nonceLen x.1.1.1) x.1.2 x.2.2.ctr)
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCPAState) encBits :=
      computableInPolyTime_chunkNonceWord
        (by realize_ppt [encHandlerCall, callerEnc])
        (by realize_ppt [encHandlerCall, callerEnc])
        (by realize_ppt [encHandlerCall, callerEnc])
    realize_ppt [encHandlerCall, callerEnc]
  have hrun := hAdv.run_interpret_preprocess_open_of_bounded_growth
    (input := callerEnc) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encOHTTPChunkCPAState)
    (handler := fun caller => ohttpChunkedCPARedHandler nonceLen valid ctBound caller.1.1 caller.2)
    (prepare := fun caller => (caller.1.1, ([] : List Bool)))
    (initial := fun _ => ⟨true, 0, false⟩)
    (by realize_ppt [callerEnc]) hhandler (.const _)
    (fun _ _ => True) (fun _ => trivial) (growth := fun _ _ => 2) (by growth_poly)
    (fun caller req st _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [ohttpChunkedCPARedHandler] at hres
      cases hdec : decodeOHTTPChunkCPAQuery req.2 with
      | none =>
        simp only [hdec] at hres
        supp_cases hres
        dsimp only; omega
      | some q =>
        simp only [hdec] at hres
        split_ifs at hres with hcond
        · supp_cases hres
          dsimp only
          simp only [length_encOHTTPChunkCPAState]
          omega
        · supp_cases hres
          dsimp only
          simp only [length_encOHTTPChunkCPAState]
          omega)
  realize_ppt [ohttpChunkedCPARed]

private theorem eval_ohttpChunkedCPAGame_eq_cpa_step
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ → ℕ) (valid : ℕ → List Bool → List Bool → Bool)
    (validMsg validNonce : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (k baseNonce : List Bool) (b : Bool)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : ∀ m d nonce, validMsg n m = true → validNonce n nonce = true →
      (E.encrypt k m d nonce).length ≤ ctBound n m.length)
    (hBase : baseNonce.length = nonceLen n)
    (req : Unit × List Bool)
    (p : OHTTPChunkCPAState × (Bool × List (List Bool)))
    (hinv : p.2.1 = true ∧ p.1.ctr ≤ 2 ^ nonceLen n ∧
      ∀ x ∈ p.2.2, ∃ i < p.1.ctr, x = chunkNonceWord (nonceLen n) baseNonce i) :
    let oOuter : Unit × List Bool → StateT (Bool × List (List Bool)) PMF (List Bool) :=
      adCPACodec.functionOracle (fun q st =>
        ProbComp.eval (E.cpaOracle (valid n) (validNonce n) k b q st))
    let oTarget : Unit × List Bool → StateT OHTTPChunkCPAState PMF (List Bool) :=
      ohttpChunkCPACodec.functionOracle (fun q st =>
        ProbComp.eval (ohttpChunkedCPAOracle E (nonceLen n) (valid n) k baseNonce b q st))
    (ProbOracleComp.runWith oOuter
      (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce req p.1) p.2).map
        (fun ((a, s'), _) => (a, s')) =
      oTarget req p.1 ∧
    ∀ res ∈ (ProbOracleComp.runWith oOuter
      (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce req p.1) p.2).support,
      res.2.1 = true ∧ res.1.2.ctr ≤ 2 ^ nonceLen n ∧
      ∀ x ∈ res.2.2, ∃ i < res.1.2.ctr, x = chunkNonceWord (nonceLen n) baseNonce i := by
  rcases p with ⟨st, okOut, seen⟩
  dsimp only at hinv
  rcases hinv with ⟨rfl, hctrLe, hseen⟩
  dsimp only [ohttpChunkedCPARedHandler]
  cases hdec : decodeOHTTPChunkCPAQuery req.2 with
  | none =>
    have hq : ohttpChunkCPACodec.decodeQuery req = none := hdec
    rw [ohttpChunkCPACodec.functionOracle_stateT_of_none _ hq]
    simp only [runWith_norm, pmf_norm]
    refine ⟨trivial, fun res hres => ?_⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨rfl, hctrLe, hseen⟩
  | some q =>
    have hqTar : ohttpChunkCPACodec.decodeQuery req = some q := hdec
    rw [ohttpChunkCPACodec.functionOracle_stateT_of_some _ hqTar]
    dsimp only [ohttpChunkedCPAOracle]
    by_cases hcond : (st.ok && !st.finished && valid n q.msg₀ q.msg₁ &&
        decide (st.ctr < 2 ^ nonceLen n)) = true
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hcond' := hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond'
      rcases hcond' with ⟨⟨⟨hstOk, hnotFin⟩, hval⟩, hlt⟩
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      have hnonceLen : nonce.length = nonceLen n := length_chunkNonceWord hBase hlt
      have hnonceVal : validNonce n nonce = true := hNonceValid nonce hnonceLen
      have hfresh : nonce ∉ seen := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := hseen nonce hmem
        have hlti : i < 2 ^ nonceLen n := hi.trans hlt
        have heqi := chunkNonceWord_injective hBase hlt hlti heq
        omega
      let outerQ : MessagePair (List Bool) × List Bool × List Bool :=
        (⟨q.msg₀, q.msg₁⟩, ad, nonce)
      have hqOut : adCPACodec.decodeQuery ((), Cslib.Encoding.delimit q.msg₀ ++
          Cslib.Encoding.delimit q.msg₁ ++ Cslib.Encoding.delimit ad ++ nonce) = some outerQ :=
        (adCPACodec.decodeQuery_eq_some_iff _ _).mpr (by
          simp [adCPACodec, outerQ, List.append_assoc])
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rw [adCPACodec.functionOracle_stateT_of_some _ hqOut]
      have hsel : (MessagePair.mk q.msg₀ q.msg₁).select b = if b then q.msg₁ else q.msg₀ := by
        cases b <;> rfl
      have hctLen : (E.encrypt k (if b then q.msg₁ else q.msg₀) ad nonce).length ≤
          max (ctBound n q.msg₀.length) (ctBound n q.msg₁.length) := by
        have hm := hValidMsg q.msg₀ q.msg₁ hval
        cases b
        · exact (hCt q.msg₀ ad nonce hm.1 hnonceVal).trans (Nat.le_max_left _ _)
        · exact (hCt q.msg₁ ad nonce hm.2 hnonceVal).trans (Nat.le_max_right _ _)
      have htake : List.take (max (ctBound n q.msg₀.length) (ctBound n q.msg₁.length) + 1)
          (encSilentOption encBits (some (E.encrypt k (if b then q.msg₁ else q.msg₀) ad nonce))) =
          encSilentOption encBits (some (E.encrypt k (if b then q.msg₁ else q.msg₀) ad nonce)) :=
        take_encSilentOption_some_of_le hctLen
      simp only [NonceCipher.cpaOracle, outerQ, hval, hnonceVal, Bool.true_and, Bool.and_true,
        decide_eq_true_eq, hfresh, not_false_eq_true, ↓reduceIte, hsel, pmf_norm, Prod.map, id_eq,
        adCPACodec, ohttpChunkCPACodec, htake]
      refine ⟨rfl, fun res hres => ?_⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres
      refine ⟨rfl, by dsimp only; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨st.ctr, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := hseen x hx
        exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      simp only [runWith_norm, pmf_norm, ohttpChunkCPACodec]
      refine ⟨rfl, fun res hres => ?_⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨rfl, hctrLe, hseen⟩

/-- Exact distribution equality between `ohttpChunkedCPAGame` and `NonceCipher.cpaExperiment` on
the explicit reduction `ohttpChunkedCPARed`. -/
theorem eval_ohttpChunkedCPAGame_eq_cpa
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ → ℕ)
    (valid : ℕ → List Bool → List Bool → Bool) (validMsg validNonce : ℕ → List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) (b : Bool)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : E.CiphertextLengthLE sampleKey (validMsg n) (validNonce n) (ctBound n)) :
    ProbComp.eval (ohttpChunkedCPAGame E sampleKey (nonceLen n) (valid n) (adversary n []) b) =
      ProbComp.eval (E.cpaExperiment sampleKey (valid n) (validNonce n)
        (adCPACodec.adapt (ohttpChunkedCPARed nonceLen valid ctBound adversary n [])) b) := by
  simp only [ohttpChunkedCPAGame, ohttpChunkedCPAExperiment, NonceCipher.eval_cpaExperiment,
    ohttpChunkedCPARed, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [adCPACodec.runWith_adapt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun baseNonce hBase => ?_
  have hBaseLen : baseNonce.length = nonceLen n :=
    BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hBase)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ohttpChunkCPACodec.runWith_adapt]
  let oOuter : Unit × List Bool → StateT (Bool × List (List Bool)) PMF (List Bool) :=
    adCPACodec.functionOracle (fun q st =>
      ProbComp.eval (E.cpaOracle (valid n) (validNonce n) k b q st))
  let oTarget : Unit × List Bool → StateT OHTTPChunkCPAState PMF (List Bool) :=
    ohttpChunkCPACodec.functionOracle (fun q st =>
      ProbComp.eval (ohttpChunkedCPAOracle E (nonceLen n) (valid n) k baseNonce b q st))
  let Inv : OHTTPChunkCPAState × (Bool × List (List Bool)) → Prop :=
    fun p => p.2.1 = true ∧ p.1.ctr ≤ 2 ^ nonceLen n ∧
      ∀ x ∈ p.2.2, ∃ i < p.1.ctr, x = chunkNonceWord (nonceLen n) baseNonce i
  let oWrap : Unit × List Bool →
      StateT (OHTTPChunkCPAState × (Bool × List (List Bool))) PMF (List Bool) :=
    fun req p =>
      (ProbOracleComp.runWith oOuter
        (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce req p.1) p.2).map
          fun ((a, s'), e') => (a, s', e')
  have hPreserve : ∀ req p, Inv p → ∀ a p', (a, p') ∈ (oWrap req p).support → Inv p' := by
    intro req p hinv a p' hr
    have hstep := eval_ohttpChunkedCPAGame_eq_cpa_step E nonceLen valid validMsg validNonce
      ctBound n k baseNonce b hNonceValid hValidMsg (hCt k hk) hBaseLen req p hinv
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨⟨⟨a₀, s'⟩, e'⟩, hres, heq⟩ := hr
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact hstep.2 ((a₀, s'), e') hres
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := oWrap) (oracle' := oTarget) (represent := Prod.fst) (invariant := Inv)
    (preserve := hPreserve)
    (step := fun req p hinv => by
      have hstep := eval_ohttpChunkedCPAGame_eq_cpa_step E nonceLen valid validMsg validNonce
        ctBound n k baseNonce b hNonceValid hValidMsg (hCt k hk) hBaseLen req p hinv
      simpa only [oWrap, PMF.map_comp, Function.comp_def] using hstep.1)
    (program := adversary n []) (s := (⟨true, 0, false⟩, (true, [])))
    (hs := ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩)
  have hInvRun : ∀ guess p',
      (guess, p') ∈ (ProbOracleComp.runWith oWrap (adversary n [])
        (⟨true, 0, false⟩, (true, []))).support → Inv p' :=
    ProbOracleComp.runWith_invariant oWrap Inv hPreserve (adversary n [])
      (⟨true, 0, false⟩, (true, [])) ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩
  have hrunEq :
      (ProbOracleComp.runWith oOuter
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce))
          (adversary n [])).run ⟨true, 0, false⟩) (true, [])).map
          (fun ((guess, st), (okOut, _)) => okOut && (st.ok && guess)) =
      (ProbOracleComp.runWith oTarget (adversary n []) ⟨true, 0, false⟩).map
        (fun (guess, st) => st.ok && guess) := by
    rw [ProbOracleComp.runWith_run_interpret]
    change ((ProbOracleComp.runWith oWrap (adversary n [])
        (⟨true, 0, false⟩, (true, []))).map (fun (a, s', e') => ((a, s'), e'))).map
          (fun ((guess, st), (okOut, _)) => okOut && (st.ok && guess)) = _
    rw [PMF.map_comp]
    have hmap :
        (ProbOracleComp.runWith oWrap (adversary n [])
          (⟨true, 0, false⟩, (true, []))).map
            ((fun ((guess, st), (okOut, _)) => okOut && (st.ok && guess)) ∘
              fun (a, s', e') => ((a, s'), e')) =
        (ProbOracleComp.runWith oWrap (adversary n [])
          (⟨true, 0, false⟩, (true, []))).map
            (fun (guess, (st, _)) => st.ok && guess) :=
      PMF.map_congr_on_support _ _ _ fun ⟨guess, st, okOut, seen⟩ hmem => by
        obtain ⟨hok, _, _⟩ := hInvRun guess (st, okOut, seen) hmem
        dsimp only at hok
        simp [hok]
    rw [hmap]
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun (guess, st) => st.ok && guess) hsim
  dsimp only [Function.comp_def]
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  exact hrunEq.symm

/-- Word-level Chunked OHTTP streaming OAE2 confidentiality: `NonceCipher.INDCPAAD` implies
computational indistinguishability of `ohttpChunkedCPAGame` across `b = false` and `b = true`
against all uniform strict `IsOraclePPT encBool` distinguishers. -/
theorem ohttpChunkedCPA_indistinguishable_of_indcpaAD
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {valid : ℕ → List Bool → List Bool → Bool} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ n m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hInd : NonceCipher.INDCPAAD E sampleKey valid validNonce) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) false))
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) true))
      (IsOraclePPT encBool) := by
  intro A hA
  have hRed := hInd (ohttpChunkedCPARed nonceLen valid ctBound A)
    (isOraclePPT_ohttpChunkedCPARed hNonceLen hValidPoly hCtPoly hA)
  refine hRed.congr fun n => ?_
  dsimp only
  rw [eval_ohttpChunkedCPAGame_eq_cpa (E n) (sampleKey n) nonceLen valid validMsg validNonce
    ctBound A n false (hNonceValid n) (hValidMsg n) (hCt n),
    eval_ohttpChunkedCPAGame_eq_cpa (E n) (sampleKey n) nonceLen valid validMsg validNonce
    ctBound A n true (hNonceValid n) (hValidMsg n) (hCt n)]

/-! ### 3. Word-level Streaming OAE2 Ciphertext Integrity & Truncation Immunity -/

/-- A streaming Chunked OHTTP encryption query: chunk plaintext `msg` and finality flag `isFinal`.
-/
structure OHTTPChunkEncQuery where
  /-- Chunk plaintext word. -/
  msg : List Bool
  /-- Whether this chunk terminates the stream (`true` selects `"final"` AAD). -/
  isFinal : Bool
  deriving DecidableEq

/-- Canonical framed encoding of `OHTTPChunkEncQuery`. -/
enc_structure encOHTTPChunkEncQuery : OHTTPChunkEncQuery where
  msg : encBits, isFinal : encBool

/-- Total decoder for `encOHTTPChunkEncQuery`. -/
@[expose] def decodeOHTTPChunkEncQuery (word : List Bool) : Option OHTTPChunkEncQuery :=
  match decodeFramed word with
  | some (m, [b]) => some ⟨m, b⟩
  | _ => none

private theorem encOHTTPChunkEncQuery_eq (q : OHTTPChunkEncQuery) :
    encOHTTPChunkEncQuery q = Cslib.Encoding.delimit q.msg ++ [q.isFinal] := rfl

/-- `decodeOHTTPChunkEncQuery word = some q` iff `encOHTTPChunkEncQuery q = word`. -/
@[simp, scoped grind =] theorem decodeOHTTPChunkEncQuery_eq_some_iff (word : List Bool)
    (q : OHTTPChunkEncQuery) :
    decodeOHTTPChunkEncQuery word = some q ↔ encOHTTPChunkEncQuery q = word := by
  rw [encOHTTPChunkEncQuery_eq]
  constructor
  · intro h
    unfold decodeOHTTPChunkEncQuery at h
    cases h₁ : decodeFramed word with
    | none => simp [h₁] at h
    | some p =>
      rcases p with ⟨m, tail⟩
      cases tail with
      | nil => simp [h₁] at h
      | cons b tl =>
        cases tl with
        | nil =>
          simp only [h₁, Option.some.injEq] at h
          subst h
          rw [decodeFramed_eq_some_iff] at h₁
          exact h₁
        | cons _ _ => simp [h₁] at h
  · rintro rfl
    simp [decodeOHTTPChunkEncQuery]

private theorem decodeOHTTPChunkEncQuery_eq_ite (word : List Bool) :
    decodeOHTTPChunkEncQuery word =
      let m := Cslib.Encoding.undelimit word
      let tail := Cslib.Encoding.dropDelimited word
      let b := tail.headD false
      if Cslib.Encoding.delimit m ++ [b] == word then some ⟨m, b⟩ else none := by
  dsimp only
  cases hdec : decodeOHTTPChunkEncQuery word with
  | none =>
    have hfalse : (Cslib.Encoding.delimit (Cslib.Encoding.undelimit word) ++
        [(Cslib.Encoding.dropDelimited word).headD false] == word) = false := by
      refine beq_eq_false_iff_ne.mpr fun heq => ?_
      have hsome : decodeOHTTPChunkEncQuery word = some ⟨_, _⟩ :=
        (decodeOHTTPChunkEncQuery_eq_some_iff word _).mpr
          (by rw [encOHTTPChunkEncQuery_eq]; exact heq)
      exact nomatch hdec.symm.trans hsome
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | some q =>
    have hw : Cslib.Encoding.delimit q.msg ++ [q.isFinal] = word := by
      rw [← encOHTTPChunkEncQuery_eq]
      exact (decodeOHTTPChunkEncQuery_eq_some_iff word q).mp hdec
    rw [← hw]
    simp

/-- Canonical word codec for streaming Chunked OHTTP encryption queries. -/
@[expose] def ohttpChunkEncCodec :
    OracleCodec Unit OHTTPChunkEncQuery (fun _ => Option (List Bool)) where
  encodeQuery q := ((), encOHTTPChunkEncQuery q)
  decodeQuery req := decodeOHTTPChunkEncQuery req.2
  decodeQuery_eq_some_iff := fun ⟨u, w⟩ q => by
    cases u
    simp [decodeOHTTPChunkEncQuery_eq_some_iff]
  encodeReply _ := encSilentOption encBits

/-- Challenger state for the word-level Chunked OHTTP streaming integrity and truncation games. -/
structure OHTTPChunkCIState where
  /-- Whether every encryption query so far was admissible (pre-final, valid, in nonce range). -/
  ok : Bool
  /-- Number of encrypted chunks emitted so far. -/
  ctr : ℕ
  /-- Whether a final chunk (`isFinal = true`) has been emitted. -/
  finished : Bool
  /-- Ciphertexts emitted so far in reverse order (`revStream.reverse` is chunk-index order). -/
  revStream : List (List Bool)
  deriving DecidableEq

/-- Stateful streaming encryption oracle for Chunked OHTTP integrity games. -/
@[expose] def ohttpChunkedEncOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (validMsg : List Bool → Bool) (k baseNonce : List Bool)
    (q : OHTTPChunkEncQuery) : StateT OHTTPChunkCIState ProbComp (Option (List Bool))
  | st =>
    if st.ok && !st.finished && validMsg q.msg && decide (st.ctr < 2 ^ nonceLen) then
      let ct := E.encrypt k q.msg (chunkAADWord q.isFinal)
        (chunkNonceWord nonceLen baseNonce st.ctr)
      pure (some ct, ⟨true, st.ctr + 1, q.isFinal, ct :: st.revStream⟩)
    else
      pure (none, ⟨false, st.ctr, st.finished, st.revStream⟩)

/-- Checks whether a candidate Chunked OHTTP ciphertext stream `cts` is non-empty and every chunk
`cts[i]` decrypts under `E` with counter-XOR nonce `chunkNonceWord nonceLen baseNonce i` and
finality AAD `chunkAADWord (i + 1 == cts.length)`. -/
@[expose] def ohttpChunkedStreamDecrypts
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (cts : List (List Bool)) : Bool :=
  !cts.isEmpty &&
    cts.zipIdx.all fun (ct, i) =>
      (E.decrypt k ct (chunkAADWord (i + 1 == cts.length))
        (chunkNonceWord nonceLen baseNonce i)).isSome

/-- Exact characterization of `ohttpChunkedStreamDecrypts = true`. -/
theorem ohttpChunkedStreamDecrypts_eq_true_iff
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (cts : List (List Bool)) :
    ohttpChunkedStreamDecrypts E nonceLen k baseNonce cts = true ↔
      cts ≠ [] ∧ ∀ i (hi : i < cts.length),
        (E.decrypt k cts[i] (chunkAADWord (i + 1 == cts.length))
          (chunkNonceWord nonceLen baseNonce i)).isSome = true := by
  simp only [ohttpChunkedStreamDecrypts, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨by simpa [List.isEmpty_iff] using hne, fun i hi => ?_⟩
    exact hall cts[i] i (by simp [List.getElem?_eq_getElem hi])
  · rintro ⟨hne, hall⟩
    refine ⟨by simpa [List.isEmpty_iff] using hne, fun ct i hget => ?_⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget)
    exact hall i hi

/-- Winning predicate for general streaming OAE2 ciphertext integrity (`ohttpChunkedCIGame`):
accepts any non-empty decrypting stream `cts` within the nonce cap that is not a verbatim replay of
a completed (`finished = true`) honest stream. -/
@[expose] def ohttpChunkedCIWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (opt : Option (List (List Bool)))
    (st : OHTTPChunkCIState) : Bool :=
  match opt with
  | none => false
  | some cts =>
    st.ok && !cts.isEmpty && decide (cts.length ≤ 2 ^ nonceLen) &&
      !(st.finished && cts == st.revStream.reverse) &&
      ohttpChunkedStreamDecrypts E nonceLen k baseNonce cts

/-- Winning predicate for streaming prefix/final-chunk truncation (`ohttpChunkedTruncationGame`):
accepts any non-empty proper prefix `cts = stream.take m` (`0 < m < stream.length`) of the emitted
ciphertext stream that passes `ohttpChunkedStreamDecrypts`. -/
@[expose] def ohttpChunkedTruncationWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (opt : Option (List (List Bool)))
    (st : OHTTPChunkCIState) : Bool :=
  match opt with
  | none => false
  | some cts =>
    st.ok && !cts.isEmpty && decide (cts.length < st.revStream.length) &&
      (cts == st.revStream.reverse.take cts.length) &&
      ohttpChunkedStreamDecrypts E nonceLen k baseNonce cts

/-- Typed streaming OAE2 ciphertext-integrity experiment for Chunked OHTTP. -/
@[expose] noncomputable def ohttpChunkedCIExperiment
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : ProbOracleComp (fun _ : OHTTPChunkEncQuery => Option (List Bool))
      (Option (List (List Bool)))) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedEncOracle E nonceLen validMsg k baseNonce))
      adversary).run ⟨true, 0, false, []⟩
  return ohttpChunkedCIWins E nonceLen k baseNonce out st

/-- Word-level streaming OAE2 ciphertext-integrity game for Chunked OHTTP. -/
@[expose] noncomputable def ohttpChunkedCIGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) : ProbComp Bool :=
  ohttpChunkedCIExperiment E sampleKey nonceLen validMsg (ohttpChunkEncCodec.adapt adversary)

/-- Typed streaming prefix/final-chunk truncation integrity experiment for Chunked OHTTP. -/
@[expose] noncomputable def ohttpChunkedTruncationExperiment
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : ProbOracleComp (fun _ : OHTTPChunkEncQuery => Option (List Bool))
      (Option (List (List Bool)))) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedEncOracle E nonceLen validMsg k baseNonce))
      adversary).run ⟨true, 0, false, []⟩
  return ohttpChunkedTruncationWins E nonceLen k baseNonce out st

/-- Word-level streaming prefix/final-chunk truncation integrity game for Chunked OHTTP. -/
@[expose] noncomputable def ohttpChunkedTruncationGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) : ProbComp Bool :=
  ohttpChunkedTruncationExperiment E sampleKey nonceLen validMsg (ohttpChunkEncCodec.adapt adversary)

/-- Local state of the Chunked OHTTP streaming-integrity reduction `ohttpChunkedCIRed`. -/
structure OHTTPChunkCIRedState where
  /-- Whether all streaming queries so far were admissible. -/
  ok : Bool
  /-- Next chunk sequence number `ctr`. -/
  ctr : ℕ
  /-- Whether a final chunk (`isFinal = true`) has been emitted. -/
  finished : Bool
  /-- Logged `(ct, ad, nonce)` triples emitted so far (newest at head). -/
  log : List (Forgery (List Bool) (List Bool) (List Bool))
  deriving DecidableEq

/-- Framed list encoding of logged `NonceCipher.Forgery` triples. -/
abbrev encOHTTPForgeryLog :
    List (Forgery (List Bool) (List Bool) (List Bool)) ↪ List Bool :=
  encList (encForgery encBits encBits encBits)

/-- Canonical encoding of `OHTTPChunkCIRedState`. -/
enc_structure encOHTTPChunkCIRedState : OHTTPChunkCIRedState where
  ok : encBool, ctr : encUnary, finished : encBool, log : encOHTTPForgeryLog

/-- Stateful handler forwarding admissible streaming chunk encryption queries to `encQueryCodec`
and logging the resulting `(ct, ad, nonce)` triple. -/
@[expose] noncomputable def ohttpChunkedCIRedHandler
    (nonceLen : ℕ → ℕ) (validMsg : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (baseNonce : List Bool) (req : Unit × List Bool) (st : OHTTPChunkCIRedState) :
    FunctionOracleComp Unit (List Bool × OHTTPChunkCIRedState) :=
  match decodeOHTTPChunkEncQuery req.2 with
  | none => pure ([], st)
  | some q =>
    if st.ok && !st.finished && validMsg n q.msg && decide (st.ctr < 2 ^ nonceLen n) then
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let qWord := encEncQuery encBits encBits encBits ⟨q.msg, ad, nonce⟩
      (fun r => (r, ⟨true, st.ctr + 1, q.isFinal, ⟨r.tail, ad, nonce⟩ :: st.log⟩)) <$>
        (List.take (ctBound n q.msg.length + 1) <$> ProbOracleComp.query ((), qWord))
    else
      pure ([], ⟨false, st.ctr, st.finished, st.log⟩)

/-- Extract the first candidate chunk triple `(cts[i], chunkAADWord (i + 1 == cts.length),
chunkNonceWord w baseNonce i)` not present in `log`. -/
@[expose] def ohttpChunkedExtractForgery (w : ℕ) (baseNonce : List Bool)
    (st : OHTTPChunkCIRedState) (opt : Option (List (List Bool))) :
    Option (Forgery (List Bool) (List Bool) (List Bool)) :=
  match opt with
  | none => none
  | some cts =>
    if st.ok && !cts.isEmpty && decide (cts.length ≤ 2 ^ w) then
      let cands := cts.zipIdx.map fun (ct, i) =>
        Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)
      cands.find? fun f => !(st.log.any fun g => g == f)
    else
      none

/-- Explicit reduction from Chunked OHTTP streaming integrity (`ohttpChunkedCIGame` /
`ohttpChunkedTruncationGame`) to single-forgery `NonceCipher.ciGame`. -/
@[expose] noncomputable def ohttpChunkedCIRed
    (nonceLen : ℕ → ℕ) (validMsg : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool)))) :
    ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let baseNonce ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let (out, st) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce))
        (adversary n [])).run ⟨true, 0, false, []⟩
    return ohttpChunkedExtractForgery (nonceLen n) baseNonce st out

private theorem ohttpChunkedCIRedHandler_eq_ite
    (nonceLen : ℕ → ℕ) (validMsg : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (baseNonce : List Bool) (req : Unit × List Bool) (st : OHTTPChunkCIRedState) :
    ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce req st =
      let m := Cslib.Encoding.undelimit req.2
      let tail := Cslib.Encoding.dropDelimited req.2
      let isFinal := tail.headD false
      if Cslib.Encoding.delimit m ++ [isFinal] == req.2 then
        if st.ok && !st.finished && validMsg n m && decide (st.ctr < 2 ^ nonceLen n) then
          let ad := chunkAADWord isFinal
          let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
          let qWord := encEncQuery encBits encBits encBits ⟨m, ad, nonce⟩
          (fun r => (r, ⟨true, st.ctr + 1, isFinal, ⟨r.tail, ad, nonce⟩ :: st.log⟩)) <$>
            (List.take (ctBound n m.length + 1) <$> ProbOracleComp.query ((), qWord))
        else
          pure ([], ⟨false, st.ctr, st.finished, st.log⟩)
      else
        pure ([], st) := by
  unfold ohttpChunkedCIRedHandler
  rw [decodeOHTTPChunkEncQuery_eq_ite]
  dsimp only
  cases h : (Cslib.Encoding.delimit (Cslib.Encoding.undelimit req.2) ++
      [(Cslib.Encoding.dropDelimited req.2).headD false] == req.2) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_ohttpChunkedExtractForgery
    {nonceLen : ℕ → ℕ} (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × OHTTPChunkCIRedState × Option (List (List Bool)) =>
        ohttpChunkedExtractForgery (nonceLen p.1.1) p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encBits)
        (encProd encOHTTPChunkCIRedState (encSilentOption (encList encBits))))
      (encSilentOption (encForgery encBits encBits encBits)) := by
  let encIn := encProd (encProd encUnary encBits)
    (encProd encOHTTPChunkCIRedState (encSilentOption (encList encBits)))
  let innerEnc := encProd (encProd encUnary encBits)
    (encProd encOHTTPChunkCIRedState (encList encBits))
  have hInner : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × OHTTPChunkCIRedState × List (List Bool) =>
        if p.2.1.ok && !p.2.2.isEmpty && decide (p.2.2.length ≤ 2 ^ nonceLen p.1.1) then
          (p.2.2.zipIdx.map fun (ct, i) =>
            Forgery.mk ct (chunkAADWord (i + 1 == p.2.2.length))
              (chunkNonceWord (nonceLen p.1.1) p.1.2 i)).find?
            fun f => !(p.2.1.log.any fun g => g == f)
        else
          none)
      innerEnc (encSilentOption (encForgery encBits encBits encBits)) := by
    have hle : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × OHTTPChunkCIRedState × List (List Bool) =>
          decide (p.2.2.length ≤ 2 ^ nonceLen p.1.1)) innerEnc encBool :=
      ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [innerEnc]))
        (ComputableInPolyTime.binary_two_pow.comp (by realize_ppt [innerEnc]))
    have hMap : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × OHTTPChunkCIRedState × List (List Bool) =>
          p.2.2.zipIdx.map fun q =>
            Forgery.mk q.1 (chunkAADWord (q.2 + 1 == p.2.2.length))
              (chunkNonceWord (nonceLen p.1.1) p.1.2 q.2))
        innerEnc (encList (encForgery encBits encBits encBits)) := by
      have had : ComputableInPolyTime
          (fun x : ((ℕ × List Bool) × OHTTPChunkCIRedState × List (List Bool)) × (List Bool × ℕ) =>
            chunkAADWord (x.2.2 + 1 == x.1.2.2.length))
          (encProd innerEnc (encProd encBits encUnary)) encBits :=
        computableInPolyTime_chunkAADWord (by realize_ppt [innerEnc])
      have hnonce : ComputableInPolyTime
          (fun x : ((ℕ × List Bool) × OHTTPChunkCIRedState × List (List Bool)) × (List Bool × ℕ) =>
            chunkNonceWord (nonceLen x.1.1.1) x.1.1.2 x.2.2)
          (encProd innerEnc (encProd encBits encUnary)) encBits :=
        computableInPolyTime_chunkNonceWord
          (by realize_ppt [innerEnc]) (by realize_ppt [innerEnc]) (by realize_ppt [innerEnc])
      exact ComputableInPolyTime.mapWithInput
        (by realize_ppt [innerEnc])
        (by realize_ppt [innerEnc])
    realize_ppt [innerEnc]
  have hOpt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × OHTTPChunkCIRedState × Option (List (List Bool)) =>
        if p.2.2.isSome then
          let cts := p.2.2.getD []
          if p.2.1.ok && !cts.isEmpty && decide (cts.length ≤ 2 ^ nonceLen p.1.1) then
            (cts.zipIdx.map fun (ct, i) =>
              Forgery.mk ct (chunkAADWord (i + 1 == cts.length))
                (chunkNonceWord (nonceLen p.1.1) p.1.2 i)).find?
              fun f => !(p.2.1.log.any fun g => g == f)
          else
            none
        else
          none)
      encIn (encSilentOption (encForgery encBits encBits encBits)) := by
    refine ComputableInPolyTime.ite' (by realize_ppt [encIn])
      (hInner.comp (show ComputableInPolyTime
        (fun p : (ℕ × List Bool) × OHTTPChunkCIRedState × Option (List (List Bool)) =>
          (p.1, (p.2.1, p.2.2.getD []))) encIn innerEnc by
        realize_ppt [encIn, innerEnc]))
      (.const none)
  exact hOpt.of_enc_eq fun ⟨⟨n, base⟩, st, opt⟩ => by cases opt <;> rfl

private theorem length_encOHTTPChunkCIRedState (st : OHTTPChunkCIRedState) :
    (encOHTTPChunkCIRedState st).length =
      2 * st.ctr + 7 + (encList (encForgery encBits encBits encBits) st.log).length := by
  change (Cslib.Encoding.delimit [st.ok] ++
    (Cslib.Encoding.delimit (List.replicate st.ctr true) ++
      (Cslib.Encoding.delimit [st.finished] ++
        encList (encForgery encBits encBits encBits) st.log))).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

private theorem length_encForgery_eq (f : Forgery (List Bool) (List Bool) (List Bool)) :
    (encForgery encBits encBits encBits f).length =
      2 * f.ct.length + 1 + (2 * f.ad.length + 1) + f.nonce.length := by
  change (Cslib.Encoding.delimit f.ct ++ (Cslib.Encoding.delimit f.ad ++ f.nonce)).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit]
  omega

/-- Encoding for an optional list of chunk ciphertexts (`Option (List (List Bool))`) output by a
Chunked OHTTP integrity or truncation adversary. -/
abbrev encOHTTPChunkStreamOpt : Option (List (List Bool)) ↪ List Bool :=
  encSilentOption (encList encBits)

/-- `ohttpChunkedCIRed` is a uniform strict oracle-PPT reduction
(`IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))`). -/
theorem isOraclePPT_ohttpChunkedCIRed
    {nonceLen : ℕ → ℕ} {validMsg : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidMsg : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool)))}
    (hAdv : IsOraclePPT encOHTTPChunkStreamOpt adversary) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpChunkedCIRed nonceLen validMsg ctBound adversary) := by
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  have hhandler : IsOraclePPTOn
      (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState)
      (encProd encBits encOHTTPChunkCIRedState)
      (fun ⟨caller, req, st⟩ =>
        ohttpChunkedCIRedHandler nonceLen validMsg ctBound caller.1.1 caller.2 req st) := by
    simp_rw [ohttpChunkedCIRedHandler_eq_ite]
    have hlt : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState =>
          decide (x.2.2.ctr < 2 ^ nonceLen x.1.1.1))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [encHandlerCall, callerEnc]))
        (ComputableInPolyTime.binary_two_pow.comp (by realize_ppt [encHandlerCall, callerEnc]))
    have hval : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState =>
          validMsg x.1.1.1 (Cslib.Encoding.undelimit x.2.1.2))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBool :=
      hValidMsg.comp (show ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState =>
          (x.1.1.1, Cslib.Encoding.undelimit x.2.1.2))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState)
        (encProd encUnary encBits) by
        realize_ppt [encHandlerCall, callerEnc])
    have had : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState =>
          chunkAADWord ((Cslib.Encoding.dropDelimited x.2.1.2).headD false))
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBits :=
      computableInPolyTime_chunkAADWord (by realize_ppt [encHandlerCall, callerEnc])
    have hnonce : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState =>
          chunkNonceWord (nonceLen x.1.1.1) x.1.2 x.2.2.ctr)
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBits :=
      computableInPolyTime_chunkNonceWord
        (by realize_ppt [encHandlerCall, callerEnc])
        (by realize_ppt [encHandlerCall, callerEnc])
        (by realize_ppt [encHandlerCall, callerEnc])
    have hqWord : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState =>
          encEncQuery encBits encBits encBits
            ⟨Cslib.Encoding.undelimit x.2.1.2,
              chunkAADWord ((Cslib.Encoding.dropDelimited x.2.1.2).headD false),
              chunkNonceWord (nonceLen x.1.1.1) x.1.2 x.2.2.ctr⟩)
        (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBits :=
      (ComputableInPolyTime.of_eq (f := encEncQuery encBits encBits encBits)
        (encOut := encBits) fun _ => rfl).comp (by realize_ppt [encHandlerCall, callerEnc])
    have hPost : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState) ×
            List Bool =>
          (p.2, OHTTPChunkCIRedState.mk true (p.1.2.2.ctr + 1)
            ((Cslib.Encoding.dropDelimited p.1.2.1.2).headD false)
            (Forgery.mk p.2.tail
              (chunkAADWord ((Cslib.Encoding.dropDelimited p.1.2.1.2).headD false))
              (chunkNonceWord (nonceLen p.1.1.1.1) p.1.1.2 p.1.2.2.ctr) :: p.1.2.2.log)))
        (encProd (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBits)
        (encProd encBits encOHTTPChunkCIRedState) := by
      have had' : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState) ×
              List Bool =>
            chunkAADWord ((Cslib.Encoding.dropDelimited p.1.2.1.2).headD false))
          (encProd (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBits)
          encBits :=
        had.comp (ComputableInPolyTime.fst _ _)
      have hnonce' : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCIRedState) ×
              List Bool =>
            chunkNonceWord (nonceLen p.1.1.1.1) p.1.1.2 p.1.2.2.ctr)
          (encProd (encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCIRedState) encBits)
          encBits :=
        hnonce.comp (ComputableInPolyTime.fst _ _)
      realize_ppt [encHandlerCall, callerEnc]
    realize_ppt [encHandlerCall, callerEnc]
  obtain ⟨cCt, dCt, hCtPoly⟩ := hCtBound.polyBounded_length.exists_le
  let growth : ((ℕ × List Bool) × List Bool) → List Bool → ℕ :=
    fun caller reqWord =>
      2 + (2 * (2 * (cCt * (2 * caller.1.1 + reqWord.length + 2) ^ dCt) + 1 +
        2 * 40 + 1 + caller.2.length) + 1)
  have hGrowth : PolyBounded
      (fun pair : ((ℕ × List Bool) × List Bool) × List Bool =>
        (encProd callerEnc encBits pair).length)
      (fun ⟨caller, reqWord⟩ => growth caller reqWord) := by
    dsimp only [growth, callerEnc]
    growth_poly
  have hrun := hAdv.run_interpret_preprocess_open_of_bounded_growth
    (input := callerEnc) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encOHTTPChunkCIRedState)
    (handler := fun caller => ohttpChunkedCIRedHandler nonceLen validMsg ctBound caller.1.1 caller.2)
    (prepare := fun caller => (caller.1.1, ([] : List Bool)))
    (initial := fun _ => ⟨true, 0, false, []⟩)
    (by realize_ppt [callerEnc]) hhandler (.const _)
    (fun _ _ => True) (fun _ => trivial) (growth := growth) hGrowth
    (fun caller req st _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [ohttpChunkedCIRedHandler] at hres
      cases hdec : decodeOHTTPChunkEncQuery req.2 with
      | none =>
        simp only [hdec] at hres
        supp_cases hres
        dsimp only; omega
      | some q =>
        simp only [hdec] at hres
        split_ifs at hres with hcond
        · supp_cases hres with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          have hqLen : q.msg.length ≤ req.2.length := by
            have heq := (decodeOHTTPChunkEncQuery_eq_some_iff req.2 q).mp hdec
            rw [encOHTTPChunkEncQuery_eq] at heq
            rw [← heq]
            simp only [List.length_append, Cslib.Encoding.length_delimit, List.length_cons,
              List.length_nil]
            omega
          have hctB := hCtPoly (caller.1.1, q.msg.length)
          simp only [length_encProd, encUnary_apply, List.length_replicate] at hctB
          have hctLe : ctBound caller.1.1 q.msg.length ≤
              cCt * (2 * caller.1.1 + req.2.length + 2) ^ dCt :=
            hctB.trans (Nat.mul_le_mul_left cCt (Nat.pow_le_pow_left (by omega) dCt))
          have htailLe : (List.take (ctBound caller.1.1 q.msg.length + 1) raw).tail.length ≤
              ctBound caller.1.1 q.msg.length := by
            rw [List.length_tail]
            have := List.length_take_le (ctBound caller.1.1 q.msg.length + 1) raw
            omega
          have hadLe := length_chunkAADWord_le q.isFinal
          have hnonceLe := length_chunkNonceWord_le (nonceLen caller.1.1) caller.2 st.ctr
          dsimp only
          simp only [length_encOHTTPChunkCIRedState, encList_cons, List.length_append,
            Cslib.Encoding.length_delimit, length_encForgery_eq, growth]
          omega
        · supp_cases hres
          dsimp only
          simp only [length_encOHTTPChunkCIRedState]
          omega)
  have hExt := computableInPolyTime_ohttpChunkedExtractForgery hNonceLen
  realize_ppt [ohttpChunkedCIRed]

/-- Combinatorial forgery-extraction core: any non-empty candidate stream `cts` of length at most
`2 ^ w` that is not a verbatim replay of a completed honest stream `(finished = true, cts = stream)`
contains at least one chunk triple `(cts[i], chunkAADWord (i + 1 == cts.length),
chunkNonceWord w baseNonce i)` absent from the logged transcript `log`. -/
theorem ohttpChunked_exists_fresh_forgery
    {w ctr : ℕ} {baseNonce : List Bool} {finished : Bool} {stream cts : List (List Bool)}
    {log : List (Forgery (List Bool) (List Bool) (List Bool))}
    (hBase : baseNonce.length = w) (hCtrLe : ctr ≤ 2 ^ w) (hStreamLen : stream.length = ctr)
    (hLog : ∀ f ∈ log, ∃ (j : ℕ) (hj : j < ctr),
      f = Forgery.mk (stream[j]'(hStreamLen ▸ hj))
        (chunkAADWord (finished && decide (j + 1 = ctr)))
        (chunkNonceWord w baseNonce j))
    (hNonEmpty : cts ≠ []) (hCtsLe : cts.length ≤ 2 ^ w)
    (hFresh : ¬ (finished = true ∧ cts = stream)) :
    ∃ f ∈ cts.zipIdx.map (fun (ct, i) =>
        Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)),
      f ∉ log := by
  by_contra hall
  push Not at hall
  have hPos : 0 < cts.length := List.length_pos_of_ne_nil hNonEmpty
  let m := cts.length
  have hm1 : m - 1 < cts.length := Nat.sub_lt hPos Nat.one_pos
  have hLastMem : Forgery.mk cts[m - 1] (chunkAADWord true)
      (chunkNonceWord w baseNonce (m - 1)) ∈
      cts.zipIdx.map (fun (ct, i) =>
        Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)) := by
    refine List.mem_map.mpr ⟨(cts[m - 1], m - 1), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hm1]
    · have : (m - 1 + 1 == m) = true := beq_iff_eq.mpr (Nat.sub_add_cancel hPos)
      simp [m, this]
  obtain ⟨j, hj, hLastEq⟩ := hLog _ (hall _ hLastMem)
  have hNonceEq : chunkNonceWord w baseNonce (m - 1) = chunkNonceWord w baseNonce j :=
    congrArg Forgery.nonce hLastEq
  have hjEq : m - 1 = j :=
    chunkNonceWord_injective hBase (hm1.trans_le hCtsLe) (hj.trans_le hCtrLe) hNonceEq
  have hAADEq : chunkAADWord true = chunkAADWord (finished && decide (j + 1 = ctr)) :=
    congrArg Forgery.ad hLastEq
  have hFinEq : finished && decide (j + 1 = ctr) = true := (chunkAADWord_injective hAADEq).symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFinEq
  have hmEqCtr : cts.length = ctr := by omega
  have hCtsEqStream : cts = stream := by
    apply List.ext_getElem (hmEqCtr.trans hStreamLen.symm)
    intro i hi _
    have hiMem : Forgery.mk cts[i] (chunkAADWord (i + 1 == cts.length))
        (chunkNonceWord w baseNonce i) ∈
        cts.zipIdx.map (fun (ct, idx) =>
          Forgery.mk ct (chunkAADWord (idx + 1 == cts.length)) (chunkNonceWord w baseNonce idx)) :=
      List.mem_map.mpr ⟨(cts[i], i),
        (List.mem_zipIdx_iff_getElem?).mpr (by simp [List.getElem?_eq_getElem hi]), rfl⟩
    obtain ⟨j', hj', hiEq⟩ := hLog _ (hall _ hiMem)
    have hj'Eq : i = j' :=
      chunkNonceWord_injective hBase (hi.trans_le hCtsLe) (hj'.trans_le hCtrLe)
        (congrArg Forgery.nonce hiEq)
    have hctEq := congrArg Forgery.ct hiEq
    subst hj'Eq
    exact hctEq
  exact hFresh ⟨hFinEq.1, hCtsEqStream⟩

private def ChunkCIInv (w : ℕ) (baseNonce : List Bool)
    (st : OHTTPChunkCIState) (redSt : OHTTPChunkCIRedState)
    (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool)) : Prop :=
  redSt.ok = st.ok ∧
  redSt.ctr = st.ctr ∧
  redSt.finished = st.finished ∧
  ciSt.ok = true ∧
  ciSt.log = redSt.log ∧
  st.ctr ≤ 2 ^ w ∧
  st.revStream.length = st.ctr ∧
  (∀ x ∈ ciSt.seen, ∃ i < st.ctr, x = chunkNonceWord w baseNonce i) ∧
  (∀ f ∈ redSt.log, ∃ (j : ℕ) (hj : j < st.revStream.reverse.length),
    f = Forgery.mk st.revStream.reverse[j]
      (chunkAADWord (st.finished && decide (j + 1 = st.ctr)))
      (chunkNonceWord w baseNonce j))

private noncomputable def ohttpChunkedJointOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ → ℕ) (validMsg : ℕ → List Bool → Bool) (n : ℕ) (k baseNonce : List Bool)
    (req : Unit × List Bool)
    (p : OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool)) :
    PMF (List Bool × OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool)) :=
  match decodeOHTTPChunkEncQuery req.2 with
  | none => PMF.pure ([], p)
  | some q =>
    let (st, redSt, ciSt) := p
    if st.ok && !st.finished && validMsg n q.msg && decide (st.ctr < 2 ^ nonceLen n) then
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let ct := E.encrypt k q.msg ad nonce
      PMF.pure (encSilentOption encBits (some ct),
        ⟨true, st.ctr + 1, q.isFinal, ct :: st.revStream⟩,
        ⟨true, st.ctr + 1, q.isFinal, ⟨ct, ad, nonce⟩ :: redSt.log⟩,
        ⟨true, nonce :: ciSt.seen, ⟨ct, ad, nonce⟩ :: ciSt.log⟩)
    else
      PMF.pure ([], ⟨false, st.ctr, st.finished, st.revStream⟩,
        ⟨false, st.ctr, st.finished, redSt.log⟩, ciSt)

private theorem chunkCIInv_joint_step
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ → ℕ) (validMsg validNonce : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (k baseNonce : List Bool)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hCt : ∀ m d nonce, validMsg n m = true → validNonce n nonce = true →
      (E.encrypt k m d nonce).length ≤ ctBound n m.length)
    (hBase : baseNonce.length = nonceLen n)
    (req : Unit × List Bool)
    (p : OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool))
    (hinv : ChunkCIInv (nonceLen n) baseNonce p.1 p.2.1 p.2.2) :
    let oOuter : Unit × List Bool →
        StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
      encQueryCodec.functionOracle (fun q st =>
        ProbComp.eval (E.intCtxtOracle (validMsg n) (validNonce n) k q st))
    let oTarget : Unit × List Bool → StateT OHTTPChunkCIState PMF (List Bool) :=
      ohttpChunkEncCodec.functionOracle (fun q st =>
        ProbComp.eval (ohttpChunkedEncOracle E (nonceLen n) (validMsg n) k baseNonce q st))
    let oJoint := ohttpChunkedJointOracle E nonceLen validMsg n k baseNonce
    ((oJoint req p).map (fun (a, q) => (a, q.1)) = oTarget req p.1 ∧
     (oJoint req p).map (fun (a, q) => (a, q.2)) =
       (ProbOracleComp.runWith oOuter
         (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce req p.2.1) p.2.2).map
           fun ((a, s'), e') => (a, s', e')) ∧
    ∀ res ∈ (oJoint req p).support,
      ChunkCIInv (nonceLen n) baseNonce res.2.1 res.2.2.1 res.2.2.2 := by
  rcases p with ⟨st, redSt, ciSt⟩
  dsimp only at hinv
  rcases hinv with ⟨hOk, hCtr, hFin, hCiOk, hCiLog, hCtrLe, hRevLen, hSeen, hLog⟩
  dsimp only [ohttpChunkedJointOracle, ohttpChunkedCIRedHandler]
  cases hdec : decodeOHTTPChunkEncQuery req.2 with
  | none =>
    have hq : ohttpChunkEncCodec.decodeQuery req = none := hdec
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_none _ hq]
    simp only [runWith_norm, pmf_norm]
    refine ⟨⟨trivial, trivial⟩, fun res hres => ?_⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨hOk, hCtr, hFin, hCiOk, hCiLog, hCtrLe, hRevLen, hSeen, hLog⟩
  | some q =>
    have hqTar : ohttpChunkEncCodec.decodeQuery req = some q := hdec
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_some _ hqTar]
    dsimp only [ohttpChunkedEncOracle]
    rw [hOk, hCtr, hFin]
    split_ifs with hcond
    · have hcond' := hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond'
      rcases hcond' with ⟨⟨⟨hstOk, hnotFin⟩, hval⟩, hlt⟩
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let ct := E.encrypt k q.msg ad nonce
      have hnonceVal : validNonce n nonce = true :=
        hNonceValid nonce (length_chunkNonceWord hBase hlt)
      have hfresh : nonce ∉ ciSt.seen := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := hSeen nonce hmem
        have hlti : i < 2 ^ nonceLen n := hi.trans hlt
        have heqi := chunkNonceWord_injective hBase hlt hlti heq
        omega
      let outerQ : EncQuery (List Bool) (List Bool) (List Bool) := ⟨q.msg, ad, nonce⟩
      have hqOut : encQueryCodec.decodeQuery ((), encEncQuery encBits encBits encBits outerQ) =
          some outerQ := (encQueryCodec.decodeQuery_eq_some_iff _ _).mpr rfl
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rw [encQueryCodec.functionOracle_stateT_of_some _ hqOut]
      have htake : List.take (ctBound n q.msg.length + 1) (encSilentOption encBits (some ct)) =
          encSilentOption encBits (some ct) :=
        take_encSilentOption_some_of_le (hCt q.msg ad nonce hval hnonceVal)
      have htail : (encSilentOption encBits (some ct)).tail = ct := rfl
      simp only [NonceCipher.intCtxtOracle, outerQ, hCiOk, hval, hnonceVal, Bool.true_and,
        Bool.and_true, decide_eq_true_eq, hfresh, not_false_eq_true, ↓reduceIte, pmf_norm,
        Prod.map, id_eq, encQueryCodec_encodeReply, ohttpChunkEncCodec]
      refine ⟨⟨trivial, ?_⟩, fun res hres => ?_⟩
      · have htake' : List.take (ctBound n q.msg.length + 1)
            (encSilentOption encBits (some (E.encrypt k q.msg ad nonce))) =
            encSilentOption encBits (some (E.encrypt k q.msg ad nonce)) := htake
        have htail' : (encSilentOption encBits (some (E.encrypt k q.msg ad nonce))).tail =
            E.encrypt k q.msg ad nonce := htail
        rw [htake', htail']
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres
      refine ⟨rfl, rfl, rfl, rfl, congrArg (List.cons _) hCiLog, by dsimp only; omega,
        by simp [hRevLen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨st.ctr, Nat.lt_succ_self _, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := hSeen x hx
          exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · refine ⟨st.ctr, by simp [hRevLen], ?_⟩
          simp [List.reverse_cons, hRevLen]
        · obtain ⟨j, hj, rfl⟩ := hLog f hf
          have hjCtr : j < st.ctr := by simpa [hRevLen] using hj
          refine ⟨j, by simp [hRevLen]; omega, ?_⟩
          have hne : j ≠ st.ctr := by omega
          dsimp only
          simp [List.reverse_cons, List.getElem_append_left hj, hnotFin, hne]
    · simp only [runWith_norm, pmf_norm, ohttpChunkEncCodec]
      refine ⟨⟨rfl, trivial⟩, fun res hres => ?_⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨rfl, rfl, rfl, hCiOk, hCiLog, hCtrLe, hRevLen, hSeen, hLog⟩

private theorem ohttpChunkedCIWins_imp_intCtxtWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (w : ℕ) (validNonce : List Bool → Bool) (k baseNonce : List Bool)
    (hNonceValid : ∀ x, x.length = w → validNonce x = true)
    (hBase : baseNonce.length = w)
    (out : Option (List (List Bool)))
    (st : OHTTPChunkCIState) (redSt : OHTTPChunkCIRedState)
    (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool))
    (hinv : ChunkCIInv w baseNonce st redSt ciSt)
    (hwin : ohttpChunkedCIWins E w k baseNonce out st = true) :
    E.intCtxtWins validNonce k (ohttpChunkedExtractForgery w baseNonce redSt out) ciSt = true := by
  rcases hinv with ⟨hOk, hCtr, hFin, hCiOk, hCiLog, hCtrLe, hRevLen, _, hLog⟩
  cases out with
  | none => simp [ohttpChunkedCIWins] at hwin
  | some cts =>
    simp only [ohttpChunkedCIWins, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hwin
    rcases hwin with ⟨⟨⟨⟨hstOk, hnotEmpty⟩, hctsLe⟩, hfresh⟩, hdec⟩
    have hNonEmpty : cts ≠ [] := by simpa [List.isEmpty_iff] using hnotEmpty
    have hFreshProp : ¬ (st.finished = true ∧ cts = st.revStream.reverse) := by
      rintro ⟨hf, heq⟩
      rcases hfresh with hf' | hne
      · exact Bool.false_ne_true (hf'.symm.trans hf)
      · exact hne heq
    have hLog' : ∀ f ∈ redSt.log, ∃ (j : ℕ) (hj : j < st.ctr),
        f = Forgery.mk (st.revStream.reverse[j]'(by simp [hRevLen, hj]))
          (chunkAADWord (st.finished && decide (j + 1 = st.ctr)))
          (chunkNonceWord w baseNonce j) := fun f hf => by
      obtain ⟨j, hj, rfl⟩ := hLog f hf
      exact ⟨j, by simpa [hRevLen] using hj, rfl⟩
    obtain ⟨f₀, hf₀Mem, hf₀NotLog⟩ := ohttpChunked_exists_fresh_forgery hBase hCtrLe
      (by simp [hRevLen]) hLog' hNonEmpty hctsLe hFreshProp
    let cands := cts.zipIdx.map fun (ct, i) =>
      Forgery.mk ct (chunkAADWord (i + 1 == cts.length)) (chunkNonceWord w baseNonce i)
    let pred : Forgery (List Bool) (List Bool) (List Bool) → Bool :=
      fun f => !(redSt.log.any fun g => g == f)
    have hex : ∃ f ∈ cands, pred f = true := by
      refine ⟨f₀, hf₀Mem, ?_⟩
      simp only [pred, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro g hg heq
      exact hf₀NotLog (heq ▸ hg)
    obtain ⟨f, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hfMem : f ∈ cands := List.mem_of_find?_eq_some hfind
    have hfPred : pred f = true := List.find?_some hfind
    have hfNotLog : f ∉ ciSt.log := by
      rw [hCiLog]
      intro hmem
      simp only [pred, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hfPred
      exact hfPred f hmem rfl
    have hcond : (redSt.ok && !cts.isEmpty && decide (cts.length ≤ 2 ^ w)) = true := by
      simp [hOk, hstOk, hnotEmpty, hctsLe]
    have hextract : ohttpChunkedExtractForgery w baseNonce redSt (some cts) = some f := by
      simp only [ohttpChunkedExtractForgery, hcond, ↓reduceIte]
      exact hfind
    rw [hextract, NonceCipher.intCtxtWins_some]
    obtain ⟨⟨ct, i⟩, hzi, rfl⟩ := List.mem_map.mp hfMem
    rw [List.mem_zipIdx_iff_getElem?] at hzi
    obtain ⟨hi, hctEq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hzi)
    have hdecAll := ((ohttpChunkedStreamDecrypts_eq_true_iff E w k baseNonce cts).mp hdec).2 i hi
    have hnonceVal : validNonce (chunkNonceWord w baseNonce i) = true :=
      hNonceValid _ (length_chunkNonceWord hBase (hi.trans_le hctsLe))
    rw [hctEq] at hdecAll
    simp [hCiOk, hnonceVal, hfNotLog, hdecAll]

/-- Concrete 1-to-1 winning-probability bound reducing Chunked OHTTP streaming integrity
(`ohttpChunkedCIGame`) to single-forgery `NonceCipher.ciGame` via `ohttpChunkedCIRed`. -/
theorem succProbability_ohttpChunkedCIGame_le_ciGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ → ℕ)
    (validMsg validNonce : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool)))) (n : ℕ)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hCt : E.CiphertextLengthLE sampleKey (validMsg n) (validNonce n) (ctBound n)) :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame E sampleKey (nonceLen n) (validMsg n) (adversary n []))) ≤
    Game.succProbability (ProbComp.eval
      (E.ciGame sampleKey (validMsg n) (validNonce n)
        (ohttpChunkedCIRed nonceLen validMsg ctBound adversary n []))) := by
  apply Game.succProbability_mono
  simp only [ohttpChunkedCIGame, ohttpChunkedCIExperiment, NonceCipher.ciGame,
    NonceCipher.eval_intCtxtExperiment, ohttpChunkedCIRed, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun k hk => ?_
  rw [encQueryCodec.runWith_adapt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun baseNonce hBase => ?_
  have hBaseLen : baseNonce.length = nonceLen n :=
    BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hBase)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ohttpChunkEncCodec.runWith_adapt]
  let oOuter : Unit × List Bool →
      StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    encQueryCodec.functionOracle (fun q st =>
      ProbComp.eval (E.intCtxtOracle (validMsg n) (validNonce n) k q st))
  let oTarget : Unit × List Bool → StateT OHTTPChunkCIState PMF (List Bool) :=
    ohttpChunkEncCodec.functionOracle (fun q st =>
      ProbComp.eval (ohttpChunkedEncOracle E (nonceLen n) (validMsg n) k baseNonce q st))
  let oJoint := ohttpChunkedJointOracle E nonceLen validMsg n k baseNonce
  let initJoint : OHTTPChunkCIState × OHTTPChunkCIRedState ×
      IntCtxtState (List Bool) (List Bool) (List Bool) :=
    (⟨true, 0, false, []⟩, ⟨true, 0, false, []⟩, ⟨true, [], []⟩)
  have hInit : ChunkCIInv (nonceLen n) baseNonce initJoint.1 initJoint.2.1 initJoint.2.2 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl, ?_, ?_⟩
    · intro _ h; simp [initJoint] at h
    · intro _ h; simp [initJoint] at h
  have hPreserve : ∀ req p, ChunkCIInv (nonceLen n) baseNonce p.1 p.2.1 p.2.2 →
      ∀ a p', (a, p') ∈ (oJoint req p).support →
        ChunkCIInv (nonceLen n) baseNonce p'.1 p'.2.1 p'.2.2 :=
    fun req p hinv a p' hres =>
      (chunkCIInv_joint_step E nonceLen validMsg validNonce ctBound n k baseNonce
        hNonceValid (hCt k hk) hBaseLen req p hinv).2 (a, p') hres
  have hSimL := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := oJoint) (oracle' := oTarget) (represent := Prod.fst)
    (invariant := fun p => ChunkCIInv (nonceLen n) baseNonce p.1 p.2.1 p.2.2)
    (preserve := hPreserve)
    (step := fun req p hinv =>
      (chunkCIInv_joint_step E nonceLen validMsg validNonce ctBound n k baseNonce
        hNonceValid (hCt k hk) hBaseLen req p hinv).1.1)
    (program := adversary n []) (s := initJoint) (hs := hInit)
  have hSimR := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := oJoint)
    (oracle' := fun req p =>
      (ProbOracleComp.runWith oOuter
        (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce req p.1) p.2).map
          fun ((a, s'), e') => (a, s', e'))
    (represent := Prod.snd)
    (invariant := fun p => ChunkCIInv (nonceLen n) baseNonce p.1 p.2.1 p.2.2)
    (preserve := hPreserve)
    (step := fun req p hinv =>
      (chunkCIInv_joint_step E nonceLen validMsg validNonce ctBound n k baseNonce
        hNonceValid (hCt k hk) hBaseLen req p hinv).1.2)
    (program := adversary n []) (s := initJoint) (hs := hInit)
  have hInvRun := ProbOracleComp.runWith_invariant oJoint
    (fun p => ChunkCIInv (nonceLen n) baseNonce p.1 p.2.1 p.2.2) hPreserve
    (adversary n []) initJoint hInit
  have hL :
      ((ProbOracleComp.runWith oTarget (adversary n []) ⟨true, 0, false, []⟩).bind
        fun (out, st) => PMF.pure (ohttpChunkedCIWins E (nonceLen n) k baseNonce out st)) =
      (ProbOracleComp.runWith oJoint (adversary n []) initJoint).map
        fun (out, p) => ohttpChunkedCIWins E (nonceLen n) k baseNonce out p.1 := by
    have hmap :
        ((ProbOracleComp.runWith oTarget (adversary n []) ⟨true, 0, false, []⟩).bind
          fun (out, st) => PMF.pure (ohttpChunkedCIWins E (nonceLen n) k baseNonce out st)) =
        (ProbOracleComp.runWith oTarget (adversary n []) ⟨true, 0, false, []⟩).map
          fun (out, st) => ohttpChunkedCIWins E (nonceLen n) k baseNonce out st := rfl
    rw [hmap, ← hSimL, PMF.map_comp]
    rfl
  have hR :
      ((ProbOracleComp.runWith oOuter
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce))
          (adversary n [])).run ⟨true, 0, false, []⟩) ⟨true, [], []⟩).bind
        fun ((out, redSt), ciSt) =>
          (ProbOracleComp.runWith oOuter
            (pure (ohttpChunkedExtractForgery (nonceLen n) baseNonce redSt out)) ciSt).map
              fun (cand, ciSt') => E.intCtxtWins (validNonce n) k cand ciSt') =
      (ProbOracleComp.runWith oJoint (adversary n []) initJoint).map
        fun (out, p) => E.intCtxtWins (validNonce n) k
          (ohttpChunkedExtractForgery (nonceLen n) baseNonce p.2.1 out) p.2.2 := by
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    change (ProbOracleComp.runWith oOuter _ ⟨true, [], []⟩).map
        (fun ((out, redSt), ciSt) => E.intCtxtWins (validNonce n) k
          (ohttpChunkedExtractForgery (nonceLen n) baseNonce redSt out) ciSt) = _
    rw [ProbOracleComp.runWith_run_interpret, PMF.map_comp]
    have hfun : ((fun ((out, redSt), ciSt) => E.intCtxtWins (validNonce n) k
        (ohttpChunkedExtractForgery (nonceLen n) baseNonce redSt out) ciSt) ∘
        fun (out, redSt, ciSt) => ((out, redSt), ciSt)) =
        fun (out, p) => E.intCtxtWins (validNonce n) k
          (ohttpChunkedExtractForgery (nonceLen n) baseNonce p.1 out) p.2 := rfl
    rw [hfun]
    change (ProbOracleComp.runWith
      (fun req p =>
        (ProbOracleComp.runWith oOuter
          (ohttpChunkedCIRedHandler nonceLen validMsg ctBound n baseNonce req p.1) p.2).map
            fun ((a, s'), e') => (a, s', e'))
      (adversary n []) initJoint.2).map _ = _
    rw [← hSimR, PMF.map_comp]
    rfl
  dsimp only [Function.comp_def]
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  rw [hL, hR]
  exact Probability.PMF.map_true_mono _ fun ⟨out, st, redSt, ciSt⟩ hmem hwin =>
    ohttpChunkedCIWins_imp_intCtxtWins E (nonceLen n) (validNonce n) k baseNonce hNonceValid
      hBaseLen out st redSt ciSt (hInvRun out (st, redSt, ciSt) hmem) hwin

/-- Every proper prefix truncation win in `ohttpChunkedTruncationGame` is also a win in
`ohttpChunkedCIGame`. -/
theorem succProbability_ohttpChunkedTruncationGame_le_ciGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame E sampleKey nonceLen validMsg adversary)) ≤
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame E sampleKey nonceLen validMsg adversary)) := by
  apply Game.succProbability_mono
  simp only [ohttpChunkedTruncationGame, ohttpChunkedTruncationExperiment, ohttpChunkedCIGame,
    ohttpChunkedCIExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun k _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ true fun baseNonce _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  let o := fun q st => ProbComp.eval (ohttpChunkedEncOracle E nonceLen validMsg k baseNonce q st)
  have hInv : ∀ out st, (out, st) ∈ (ProbOracleComp.runWith o (ohttpChunkEncCodec.adapt adversary)
      ⟨true, 0, false, []⟩).support →
      st.ctr ≤ 2 ^ nonceLen ∧ st.revStream.length = st.ctr :=
    ProbOracleComp.runWith_invariant o
      (fun st : OHTTPChunkCIState => st.ctr ≤ 2 ^ nonceLen ∧ st.revStream.length = st.ctr)
      (fun q st ⟨hctr, hlen⟩ a st' hres => by
        dsimp only [o, ohttpChunkedEncOracle] at hres
        split_ifs at hres with hcond
        · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
          cases hres
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact ⟨by dsimp only; omega, by simp [hlen]⟩
        · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
          cases hres
          exact ⟨hctr, hlen⟩)
      (ohttpChunkEncCodec.adapt adversary) ⟨true, 0, false, []⟩ ⟨Nat.zero_le _, rfl⟩
  change ((ProbOracleComp.runWith o (ohttpChunkEncCodec.adapt adversary)
      ⟨true, 0, false, []⟩).map
      fun (out, st) => ohttpChunkedTruncationWins E nonceLen k baseNonce out st) true ≤
    ((ProbOracleComp.runWith o (ohttpChunkEncCodec.adapt adversary)
      ⟨true, 0, false, []⟩).map
      fun (out, st) => ohttpChunkedCIWins E nonceLen k baseNonce out st) true
  refine Probability.PMF.map_true_mono _ fun ⟨out, st⟩ hmem hwin => ?_
  obtain ⟨hctrLe, hlenEq⟩ := hInv out st hmem
  cases out with
  | none => simp [ohttpChunkedTruncationWins] at hwin
  | some cts =>
    simp only [ohttpChunkedTruncationWins, Bool.and_eq_true, decide_eq_true_eq] at hwin
    rcases hwin with ⟨⟨⟨⟨hok, hne⟩, hlt⟩, _⟩, hdec⟩
    have hlenNe : cts ≠ st.revStream.reverse := fun heq => by
      have := congrArg List.length heq
      simp only [List.length_reverse] at this
      omega
    have hnotReplay : (!(st.finished && cts == st.revStream.reverse)) = true := by
      simp [beq_eq_false_iff_ne.mpr hlenNe]
    simp only [ohttpChunkedCIWins, hok, hne, hnotReplay, hdec, decide_eq_true (by omega :
      cts.length ≤ 2 ^ nonceLen), Bool.and_true]

/-- Word-level Chunked OHTTP streaming OAE2 ciphertext integrity: `NonceCipher.CiphertextIntegrity`
implies negligible forging probability in `ohttpChunkedCIGame` against all uniform strict
`IsOraclePPT encOHTTPChunkStreamOpt` adversaries. -/
theorem ohttpChunkedCI_negligible_of_ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {validMsg validNonce : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidMsgPoly : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCI : NonceCipher.CiphertextIntegrity E sampleKey validMsg validNonce)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))))
    (hAdv : IsOraclePPT encOHTTPChunkStreamOpt adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n [])))) := by
  have hRed := hCI.negligible (ohttpChunkedCIRed nonceLen validMsg ctBound adversary)
    (isOraclePPT_ohttpChunkedCIRed hNonceLen hValidMsgPoly hCtPoly hAdv)
  have hBound : ∀ n, Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n []))) ≤
      Game.succProbability (ProbComp.eval ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n)
        (ohttpChunkedCIRed nonceLen validMsg ctBound adversary n []))) :=
    fun n => succProbability_ohttpChunkedCIGame_le_ciGame (E n) (sampleKey n) nonceLen validMsg
      validNonce ctBound adversary n (hNonceValid n) (hCt n)
  negligible using hBound

/-- Word-level Chunked OHTTP streaming prefix/final-chunk truncation immunity:
`NonceCipher.CiphertextIntegrity` implies negligible truncation probability in
`ohttpChunkedTruncationGame`. -/
theorem ohttpChunkedTruncation_negligible_of_ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {validMsg validNonce : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidMsgPoly : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCI : NonceCipher.CiphertextIntegrity E sampleKey validMsg validNonce)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))))
    (hAdv : IsOraclePPT encOHTTPChunkStreamOpt adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
        (adversary n [])))) := by
  have hNeg := ohttpChunkedCI_negligible_of_ciphertextIntegrity hNonceLen hValidMsgPoly hCtPoly
    hNonceValid hCt hCI adversary hAdv
  have hBound : ∀ n, Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n []))) ≤
      Game.succProbability (ProbComp.eval
        (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (adversary n []))) :=
    fun n => succProbability_ohttpChunkedTruncationGame_le_ciGame (E n) (sampleKey n) (nonceLen n)
      (validMsg n) (adversary n [])
  negligible using hBound

/-- Unified Chunked OHTTP streaming OAE2 theorem: `NonceCipher.AEAD` (joint `INDCPAAD` and
`CiphertextIntegrity`) implies streaming OAE2 confidentiality, full streaming ciphertext integrity,
and prefix/final-chunk truncation immunity. -/
theorem ohttpChunkedOAE2_of_aead
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {valid : ℕ → List Bool → List Bool → Bool} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidMsgPoly : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ n m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hAEAD : NonceCipher.AEAD E sampleKey valid validMsg validNonce) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) false))
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) true))
      (IsOraclePPT encBool) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedCIGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (A n []))))) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n) (A n []))))) :=
  ⟨ohttpChunkedCPA_indistinguishable_of_indcpaAD hNonceLen hValidPoly hCtPoly hNonceValid
    hValidMsg hCt hAEAD.1,
   fun A hA => ohttpChunkedCI_negligible_of_ciphertextIntegrity hNonceLen hValidMsgPoly hCtPoly
    hNonceValid hCt hAEAD.2 A hA,
   fun A hA => ohttpChunkedTruncation_negligible_of_ciphertextIntegrity hNonceLen hValidMsgPoly
    hCtPoly hNonceValid hCt hAEAD.2 A hA⟩

/-! ### 4. Word-level Defensive Truncation Counterexample (Omitting `"final"` AAD) -/

/-- Weakened Chunked OHTTP streaming encryption oracle omitting the `"final"` AAD check (always
authenticating empty AAD `[]` while keeping the counter-XOR nonce schedule `chunkNonceWord`
intact). -/
@[expose] def ohttpChunkedNoFinalAADOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (validMsg : List Bool → Bool) (k baseNonce : List Bool)
    (q : OHTTPChunkEncQuery) : StateT OHTTPChunkCIState ProbComp (Option (List Bool))
  | st =>
    if st.ok && !st.finished && validMsg q.msg && decide (st.ctr < 2 ^ nonceLen) then
      let ct := E.encrypt k q.msg [] (chunkNonceWord nonceLen baseNonce st.ctr)
      pure (some ct, ⟨true, st.ctr + 1, q.isFinal, ct :: st.revStream⟩)
    else
      pure (none, ⟨false, st.ctr, st.finished, st.revStream⟩)

/-- Weakened stream decryption check omitting the `"final"` AAD tag (authenticating `[]` on every
chunk, including the last). -/
@[expose] def ohttpChunkedNoFinalAADStreamDecrypts
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (cts : List (List Bool)) : Bool :=
  !cts.isEmpty &&
    cts.zipIdx.all fun (ct, i) =>
      (E.decrypt k ct [] (chunkNonceWord nonceLen baseNonce i)).isSome

/-- Truncation winning predicate for the weakened no-`"final"`-AAD scheme. -/
@[expose] def ohttpChunkedNoFinalAADTruncationWins
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (k baseNonce : List Bool) (opt : Option (List (List Bool)))
    (st : OHTTPChunkCIState) : Bool :=
  match opt with
  | none => false
  | some cts =>
    st.ok && !cts.isEmpty && decide (cts.length < st.revStream.length) &&
      (cts == st.revStream.reverse.take cts.length) &&
      ohttpChunkedNoFinalAADStreamDecrypts E nonceLen k baseNonce cts

/-- Weakened word-level Chunked OHTTP truncation game omitting the `"final"` AAD tag. -/
@[expose] noncomputable def ohttpChunkedNoFinalAADTruncationGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (Option (List (List Bool)))) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedNoFinalAADOracle E nonceLen validMsg k baseNonce))
      (ohttpChunkEncCodec.adapt adversary)).run ⟨true, 0, false, []⟩
  return ohttpChunkedNoFinalAADTruncationWins E nonceLen k baseNonce out st

/-- Explicit minimal 2-chunk oracle-PPT truncation adversary against
`ohttpChunkedNoFinalAADTruncationGame`: requests encryption of non-final chunk `m₀ n` and final
chunk `m₁ n`, then outputs the 1-chunk truncated prefix `some [ct₀]`. -/
@[expose] noncomputable def ohttpChunkedNoFinalAADTruncAdv
    (m₀ m₁ : ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ) :
    ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))) :=
  fun n _ => do
    let r₀ ← List.take (ctBound n (m₀ n).length + 1) <$>
      ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨m₀ n, false⟩)
    let _ ← List.take (ctBound n (m₁ n).length + 1) <$>
      ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨m₁ n, true⟩)
    return some [r₀.tail]

/-- `ohttpChunkedNoFinalAADTruncAdv` is a uniform strict oracle-PPT adversary. -/
theorem isOraclePPT_ohttpChunkedNoFinalAADTruncAdv
    {m₀ m₁ : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hCtBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT encOHTTPChunkStreamOpt
      (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound) := by
  realize_ppt [ohttpChunkedNoFinalAADTruncAdv]

/-- Word-level defensive truncation counterexample: when the `"final"` AAD tag is omitted,
`ohttpChunkedNoFinalAADTruncAdv` truncates a 2-chunk stream to its 1-chunk prefix and wins with
exact probability `1` for every correct cipher with `1 ≤ nonceLen n`. -/
theorem ohttpChunkedNoFinalAAD_truncation_succProb_eq_one
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (validMsg validNonce : List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ) (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (hNonceLen : 1 ≤ nonceLen)
    (hNonceValid : ∀ x, x.length = nonceLen → validNonce x = true)
    (hm₀ : validMsg (m₀ n) = true) (hm₁ : validMsg (m₁ n) = true)
    (hCt : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n))
    (hCorr : E.Correct) :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame E sampleKey nonceLen validMsg
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n []))) = 1 := by
  have h1lt : 1 < 2 ^ nonceLen := by
    have : 2 ^ 1 ≤ 2 ^ nonceLen := Nat.pow_le_pow_right (by omega) hNonceLen
    omega
  have h0lt : 0 < 2 ^ nonceLen := by omega
  have heval : ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame E sampleKey nonceLen validMsg
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])) = PMF.pure true := by
    simp only [ohttpChunkedNoFinalAADTruncationGame, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun baseNonce hBase => ?_
    have hBaseLen : baseNonce.length = nonceLen :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hBase)
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, ohttpChunkEncCodec.runWith_adapt]
    dsimp only [ohttpChunkedNoFinalAADTruncAdv]
    have hq₀ : ohttpChunkEncCodec.decodeQuery ((), encOHTTPChunkEncQuery ⟨m₀ n, false⟩) =
        some ⟨m₀ n, false⟩ := (ohttpChunkEncCodec.decodeQuery_eq_some_iff _ _).mpr rfl
    have hq₁ : ohttpChunkEncCodec.decodeQuery ((), encOHTTPChunkEncQuery ⟨m₁ n, true⟩) =
        some ⟨m₁ n, true⟩ := (ohttpChunkEncCodec.decodeQuery_eq_some_iff _ _).mpr rfl
    simp only [runWith_norm, pmf_norm]
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_some _ hq₀]
    simp only [ohttpChunkedNoFinalAADOracle, hm₀, h0lt, Bool.not_false, Bool.and_true,
      decide_true, ↓reduceIte, pmf_norm]
    rw [ohttpChunkEncCodec.functionOracle_stateT_of_some _ hq₁]
    simp only [hm₁, h1lt, Bool.not_false, Bool.and_true, decide_true, ↓reduceIte, pmf_norm,
      ohttpChunkEncCodec]
    have hnv₀ : validNonce (chunkNonceWord nonceLen baseNonce 0) = true :=
      hNonceValid _ (length_chunkNonceWord hBaseLen h0lt)
    have htake₀ : List.take (ctBound n (m₀ n).length + 1)
        (encSilentOption encBits
          (some (E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0)))) =
        encSilentOption encBits
          (some (E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0))) :=
      take_encSilentOption_some_of_le (hCt k hk (m₀ n) [] _ hm₀ hnv₀)
    rw [htake₀]
    have htail₀ : (encSilentOption encBits
        (some (E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0)))).tail =
        E.encrypt k (m₀ n) [] (chunkNonceWord nonceLen baseNonce 0) := rfl
    rw [htail₀]
    simp only [ohttpChunkedNoFinalAADTruncationWins, ohttpChunkedNoFinalAADStreamDecrypts,
      List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_cons, List.length_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.take_succ_cons,
      List.take_zero, beq_self_eq_true, List.zipIdx_cons, List.zipIdx_nil, List.all_cons,
      List.all_nil, Bool.and_true]
    rw [hCorr _ _ _ _]
    rfl
  simp [heval, Game.succProbability]

/-- Asymptotic consequence: omitting the `"final"` AAD check breaks streaming truncation immunity
(`¬ Negligible`) against the explicit uniform strict oracle-PPT adversary
`ohttpChunkedNoFinalAADTruncAdv`. -/
theorem not_ohttpChunkedNoFinalAAD_truncation_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {validMsg validNonce : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    {m₀ m₁ : ℕ → List Bool}
    (hNonceLen : ∀ n, 1 ≤ nonceLen n)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hm₀ : ∀ n, validMsg n (m₀ n) = true) (hm₁ : ∀ n, validMsg n (m₁ n) = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCorr : ∀ n, (E n).Correct) :
    ¬ Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])))) := by
  have heq : (fun n => Game.succProbability (ProbComp.eval
      (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
        (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])))) = fun _ => (1 : ℝ≥0) :=
    funext fun n => ohttpChunkedNoFinalAAD_truncation_succProb_eq_one (E n) (sampleKey n)
      (nonceLen n) (validMsg n) (validNonce n) ctBound m₀ m₁ n (hNonceLen n) (hNonceValid n)
      (hm₀ n) (hm₁ n) (hCt n) (hCorr n)
  rw [heq]
  exact not_negligible_const one_ne_zero

end Cslib.Crypto.Protocols.OHTTP

