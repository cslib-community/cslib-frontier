/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.EqualPlaintexts
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Efficient
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.LanguageReduction.Sound
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Computational equal-plaintexts Sigma protocol, ROM NIZK, and re-encryption security

Lifts `Protocols.SigmaProtocol.equalPlaintexts` ([BonehShoup2023], Example 20.2, pp. 825–826) to a
computational family over `PrimeOrderGroupFamily`, transferring completeness, efficient
verification, efficient special soundness, and computational special HVZK directly from
`PrimeOrderGroupFamily.chaumPedersenProbFamily` via `LanguageReduction.Efficient`, instantiating
`FiatShamirNIZK` in the random-oracle model for both the ideal and fair-coin provers, and proving
word-level re-encryption + honest-proof indistinguishability under `DDH` over a
`DecodablePrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WordElGamalCiphertext`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encWordElGamalCiphertext`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WordEqualPlaintextsStatement`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encWordEqualPlaintextsStatement`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WordEqualPlaintextsProof`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encWordEqualPlaintextsProof`: word-level encodings via
  `enc_structure`.
* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsFamily`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsProbFamily`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsEncoding`: ideal-nonce and fair-coin
  equal-plaintexts Sigma protocol families and statement encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsTripleWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsCommit`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsCommitWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsExtract`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsSimulator`,
  `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsSimulateWord`: word-level algorithms and
  extractor/simulator realizations.
* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsSimCoinSource`: statement-independent
  simulator coin source for `FiatShamirNIZK`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordEqualPlaintextsReencryptGuessInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.encWordEqualPlaintextsReencryptGuessInput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordEqualPlaintextsReencryptAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.equalPlaintextsReencryptRealGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.equalPlaintextsReencryptSimGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.equalPlaintextsReencryptToDDH`: word-level
  re-encryption + honest-proof security experiment and `DDH` reduction.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.equalPlaintextsProbFamily_complete`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientVerifier_equalPlaintextsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientSpecialSoundness_equalPlaintextsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientSpecialHVZK_equalPlaintexts_ideal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computationalSpecialHVZK_equalPlaintexts`: interactive
  completeness, polynomial-time verification/extraction, and `2 / 2 ^ n` / Attack Game 20.4
  computational special HVZK transferred from `chaumPedersenProbFamily`.
* In `Cslib.Crypto.PrimeOrderGroupFamily`:
  * `equalPlaintextsProbFamily_fiatShamirNIZK_complete`,
  * `equalPlaintextsProbFamily_advantage_fiatShamirNIZKRealGame_simGame_le`,
  * `equalPlaintexts_succProbability_fiatShamirNIZKPokGame_le`,
  * `equalPlaintexts_succProbability_fiatShamirNIZKRealExtGameOn_le_of_false`:
  ROM Fiat–Shamir NIZK completeness, adaptive multi-theorem zero knowledge (including the fair-coin
  prover), ROM proof-of-knowledge extraction, and adaptive false-statement soundness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPT_equalPlaintextsReencryptToDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_equalPlaintextsReencrypt_le_ddh`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.equalPlaintextsReencrypt`: under `DDH`, no
  uniform strict-PPT adversary distinguishes a re-encrypted ciphertext paired with an honest
  fair-coin proof from an independent random ciphertext pair paired with a simulated proof.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.4, 19.5.2, 20.2, 20.3.3–20.3.5, and 20.4.2, and
  Example 20.2 (pp. 825–826).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Interactive OracleComp
open scoped ENNReal NNReal

namespace PrimeOrderGroupFamily

/-! ### Word encodings and statement triple reduction -/

/-- Word-level ElGamal ciphertext `(v, e)` consisting of two group-element words. -/
structure WordElGamalCiphertext where
  /-- First ciphertext component `v = β • g`. -/
  v : List Bool
  /-- Second ciphertext component `e = β • pk + m`. -/
  e : List Bool

/-- Word encoding of `WordElGamalCiphertext` via `enc_structure`. -/
enc_structure encWordElGamalCiphertext : WordElGamalCiphertext where
  v : encBits,
  e : encBits

/-- Word-level statement `(pk, ct₀, ct₁)` for ElGamal plaintext equality. -/
structure WordEqualPlaintextsStatement where
  /-- Public key word. -/
  pk : List Bool
  /-- First ciphertext words. -/
  ct₀ : WordElGamalCiphertext
  /-- Second ciphertext words. -/
  ct₁ : WordElGamalCiphertext

/-- Word encoding of `WordEqualPlaintextsStatement` via `enc_structure`. -/
enc_structure encWordEqualPlaintextsStatement : WordEqualPlaintextsStatement where
  pk : encBits,
  ct₀ : encWordElGamalCiphertext,
  ct₁ : encWordElGamalCiphertext

/-- Word-level equal-plaintexts proof `(t₁, t₂, c, z)` with commitment components, binary
challenge, and binary response. -/
structure WordEqualPlaintextsProof where
  /-- First commitment component word `t₁`. -/
  t₁ : List Bool
  /-- Second commitment component word `t₂`. -/
  t₂ : List Bool
  /-- Binary challenge word `c`. -/
  challenge : List Bool
  /-- Binary response word `z`. -/
  response : List Bool

/-- Word encoding of `WordEqualPlaintextsProof` via `enc_structure`. -/
enc_structure encWordEqualPlaintextsProof : WordEqualPlaintextsProof where
  t₁ : encBits,
  t₂ : encBits,
  challenge : encBits,
  response : encBits

variable (F : PrimeOrderGroupFamily)

/-- Word subtraction `x - y = x + (q - 1) • y` over `PrimeOrderGroupFamily`. -/
@[expose] def wordSub (d : F.Desc) (x y : List Bool) : List Bool :=
  F.add (d, x, F.smul (d, F.order d - 1, y))

private theorem wordSub_encode (d : F.Desc) (a b : F.Carrier d) :
    F.wordSub d (F.encode d a) (F.encode d b) = F.encode d (a - b) := by
  have hcast : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    have hpos : 0 < F.order d := (F.prime_order d).pos
    rw [Nat.cast_sub hpos, CharP.cast_eq_zero, zero_sub, Nat.cast_one]
  simp only [wordSub, F.smul_encode, F.add_encode, hcast, neg_smul, one_smul, sub_eq_add_neg]

/-- Word subtraction `wordSub` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_wordSub {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x y : α → List Bool} (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => F.wordSub (d a) (x a) (y a)) enc encBits := by
  have hsub : ComputableInPolyTime (fun a => F.order (d a) - 1) enc encNat :=
    ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp hd) (.const 1)
  unfold wordSub
  fun_prop

/-- Statement embedding for `equalPlaintexts` over `F`, factoring through
`encWordEqualPlaintextsStatement`. -/
def encEqualPlaintextsStatement (d : F.Desc) :
    (F.Carrier d × (F.Carrier d × F.Carrier d) × (F.Carrier d × F.Carrier d)) ↪ List Bool where
  toFun
    | (pk, (v₀, e₀), (v₁, e₁)) => encWordEqualPlaintextsStatement
        ⟨F.encode d pk, ⟨F.encode d v₀, F.encode d e₀⟩, ⟨F.encode d v₁, F.encode d e₁⟩⟩
  inj' := by
    rintro ⟨pk, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩ ⟨pk', ⟨v₀', e₀'⟩, ⟨v₁', e₁'⟩⟩ h
    have hinj := encWordEqualPlaintextsStatement.injective h
    simp only [WordEqualPlaintextsStatement.mk.injEq, WordElGamalCiphertext.mk.injEq,
      (F.encode_injective d).eq_iff] at hinj
    rcases hinj with ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    rfl

/-- Ideal-nonce equal-plaintexts Sigma protocol family over `F`, defined as `comap` of
`chaumPedersenFamily` along `equalPlaintextsTriple`. -/
@[expose] noncomputable def equalPlaintextsFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2)) :=
  (F.chaumPedersenFamily i).comap (fun β _ => β) equalPlaintextsTriple

/-- `F.equalPlaintextsFamily i` agrees definitionally with `SigmaProtocol.equalPlaintexts`. -/
theorem equalPlaintextsFamily_eq (i : ℕ × F.Desc) :
    F.equalPlaintextsFamily i =
      equalPlaintexts (Function.Embedding.refl _) (F.generator i.2) := rfl

/-- Fair-coin equal-plaintexts Sigma protocol family over `F`, defined as `comap` of
`chaumPedersenProbFamily` along `equalPlaintextsTriple`. -/
@[expose] noncomputable def equalPlaintextsProbFamily (i : ℕ × F.Desc) :
    SigmaProtocol (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2)) :=
  (F.chaumPedersenProbFamily i).comap (fun β _ => β) equalPlaintextsTriple

/-- Word encodings of `equalPlaintextsFamily` and `equalPlaintextsProbFamily`, obtained by
replacing the statement encoding of `chaumPedersenEncoding` with `encEqualPlaintextsStatement`. -/
@[expose] def equalPlaintextsEncoding :
    Encoding (ℕ × F.Desc)
      (fun i =>
        F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2)) :=
  F.chaumPedersenEncoding.withStatement fun i => F.encEqualPlaintextsStatement i.2

/-- Polynomial-time statement map on words taking an encoded statement `(pk, (v₀, e₀), (v₁, e₁))`
to the Chaum–Pedersen statement word `(pk, v₀ - v₁, e₀ - e₁)`. -/
def equalPlaintextsTripleWord : (ℕ × F.Desc) × List Bool → List Bool
  | ((_, d), y) =>
    let pkW := undelimit y
    let ct₀W := undelimit (dropDelimited y)
    let ct₁W := dropDelimited (dropDelimited y)
    encProd encBits (encProd encBits encBits)
      (pkW, F.wordSub d (undelimit ct₀W) (undelimit ct₁W),
        F.wordSub d (dropDelimited ct₀W) (dropDelimited ct₁W))

/-- `equalPlaintextsTripleWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_equalPlaintextsTripleWord :
    ComputableInPolyTime F.equalPlaintextsTripleWord
      (encProd F.chaumPedersenEncoding.index encBits) encBits := by
  have heq : F.equalPlaintextsTripleWord = fun p =>
      let d := p.1.2
      let y := p.2
      let pkW := undelimit y
      let ct₀W := undelimit (dropDelimited y)
      let ct₁W := dropDelimited (dropDelimited y)
      encProd encBits (encProd encBits encBits)
        (pkW, F.wordSub d (undelimit ct₀W) (undelimit ct₁W),
          F.wordSub d (dropDelimited ct₀W) (dropDelimited ct₁W)) := by
    funext ⟨⟨_, d⟩, y⟩
    rfl
  rw [heq]
  fun_prop

/-- `equalPlaintextsTripleWord` computes `equalPlaintextsTriple` on encoded statements. -/
theorem equalPlaintextsTripleWord_realized (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
    F.equalPlaintextsTripleWord (i, F.equalPlaintextsEncoding.statement i y) =
      F.chaumPedersenEncoding.statement i (equalPlaintextsTriple y) := by
  rcases y with ⟨pk, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩
  simp only [equalPlaintextsEncoding, Encoding.withStatement, encEqualPlaintextsStatement,
    Function.Embedding.coeFn_mk, encWordEqualPlaintextsStatement_apply,
    encWordElGamalCiphertext_apply, equalPlaintextsTripleWord, undelimit_encProd,
    dropDelimited_encProd, encBits, Function.Embedding.refl_apply, wordSub_encode,
    equalPlaintextsTriple, chaumPedersenEncoding]
  simp only [encProd_apply, Function.Embedding.refl_apply, encodeEmbedding,
    Function.Embedding.coeFn_mk]

/-! ### Interactive completeness, efficient verification, extraction, and simulation -/

/-- Fair-coin completeness for `equalPlaintextsProbFamily` on `equalPlaintextsRelation`. -/
theorem equalPlaintextsProbFamily_complete (i : ℕ × F.Desc) :
    (F.equalPlaintextsProbFamily i).Complete (equalPlaintextsRelation (F.generator i.2)) :=
  (F.chaumPedersenProbFamily_complete i).comap fun _ _ h => h

/-- Ideal-nonce completeness for `equalPlaintextsFamily` on `equalPlaintextsRelation`. -/
theorem equalPlaintextsFamily_complete (i : ℕ × F.Desc) :
    (F.equalPlaintextsFamily i).Complete (equalPlaintextsRelation (F.generator i.2)) :=
  equalPlaintexts_complete

/-- Fair-coin commitment sampler for `equalPlaintextsProbFamily`. -/
@[expose] noncomputable def equalPlaintextsCommit (i : ℕ × F.Desc) (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
    ProbComp ((F.Carrier i.2 × F.Carrier i.2) × ZMod (F.order i.2)) :=
  F.chaumPedersenCommit i β (equalPlaintextsTriple y)

/-- Word-level fair-coin commitment sampler for `equalPlaintextsProbFamily`. -/
noncomputable def equalPlaintextsCommitWord (p : (ℕ × F.Desc) × List Bool) :
    ProbComp (List Bool × List Bool) :=
  F.chaumPedersenCommitWord (p.1, F.equalPlaintextsTripleWord p)

/-- On an encoded statement, `equalPlaintextsCommitWord` computes `equalPlaintextsCommit`. -/
theorem eval_equalPlaintextsCommitWord (i : ℕ × F.Desc) (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) :
    ProbComp.eval (F.equalPlaintextsCommitWord (i, F.equalPlaintextsEncoding.statement i y)) =
      (ProbComp.eval (F.equalPlaintextsCommit i β y)).map
        (Prod.map (F.equalPlaintextsEncoding.commitment i) (F.encScalar i.2)) := by
  rw [equalPlaintextsCommitWord, F.equalPlaintextsTripleWord_realized]
  exact F.eval_chaumPedersenCommitWord i β (equalPlaintextsTriple y)

/-- `equalPlaintextsCommitWord` is uniform strict PPT. -/
theorem isPPTOn_equalPlaintextsCommitWord :
    IsPPTOn (encProd F.equalPlaintextsEncoding.index encBits) (encProd encBits encBits)
      F.equalPlaintextsCommitWord := by
  unfold equalPlaintextsCommitWord
  exact F.isPPTOn_chaumPedersenCommitWord.preprocess (by
    change ComputableInPolyTime (fun p : (ℕ × F.Desc) × List Bool =>
        (p.1, F.equalPlaintextsTripleWord p))
      (encProd F.chaumPedersenEncoding.index encBits)
      (encProd F.chaumPedersenEncoding.index encBits)
    fun_prop)

/-- `schnorrRespondBits` computes the response step of `equalPlaintextsProbFamily` on words. -/
theorem schnorrRespondBits_equalPlaintexts (i : ℕ × F.Desc) (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (r c : ZMod (F.order i.2)) :
    F.schnorrRespondBits
        (i.2, F.encScalar i.2 β, F.encScalar i.2 r, F.equalPlaintextsEncoding.challenge i c) =
      F.equalPlaintextsEncoding.response i ((F.equalPlaintextsProbFamily i).respond β y r c) :=
  F.schnorrRespondBits_chaumPedersen i β (equalPlaintextsTriple y) r c

/-- Deterministic polynomial-time word verifier for `equalPlaintexts`. -/
def equalPlaintextsVerifyWord :
    (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool → Bool
  | (i, stmtW, rest) => F.chaumPedersenVerifyWord (i, F.equalPlaintextsTripleWord (i, stmtW), rest)

/-- `equalPlaintextsVerifyWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_equalPlaintextsVerifyWord :
    ComputableInPolyTime F.equalPlaintextsVerifyWord
      (encProd F.equalPlaintextsEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits)))) encBool := by
  have heq : F.equalPlaintextsVerifyWord = fun p =>
      F.chaumPedersenVerifyWord (p.1, F.equalPlaintextsTripleWord (p.1, p.2.1), p.2.2) := by
    funext ⟨i, stmtW, rest⟩
    rfl
  rw [heq]
  exact F.computableInPolyTime_chaumPedersenVerifyWord.comp (by
    change ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        (p.1, F.equalPlaintextsTripleWord (p.1, p.2.1), p.2.2))
      (encProd F.chaumPedersenEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits))))
      (encProd F.chaumPedersenEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits))))
    fun_prop)

/-- `equalPlaintextsVerifyWord` realizes verification for `equalPlaintextsFamily` on encodings. -/
theorem verifierRealizedBy_equalPlaintextsVerifyWord :
    VerifierRealizedBy F.equalPlaintextsFamily F.equalPlaintextsEncoding
      F.equalPlaintextsVerifyWord := by
  intro i y t c z
  simp only [equalPlaintextsVerifyWord, equalPlaintextsTripleWord_realized]
  exact F.verifierRealizedBy_chaumPedersenVerifyWord i (equalPlaintextsTriple y) t c z

/-- **Efficient verifier for `equalPlaintextsFamily`** via `EfficientVerifier.comap`. -/
theorem efficientVerifier_equalPlaintexts :
    EfficientVerifier F.equalPlaintextsFamily F.equalPlaintextsEncoding :=
  F.efficientVerifier_chaumPedersen.comap (fun _ β _ => β)
    F.computableInPolyTime_equalPlaintextsTripleWord F.equalPlaintextsTripleWord_realized

/-- **Efficient verifier for `equalPlaintextsProbFamily`** via `EfficientVerifier.comap`. -/
theorem efficientVerifier_equalPlaintextsProb :
    EfficientVerifier F.equalPlaintextsProbFamily F.equalPlaintextsEncoding :=
  F.efficientVerifier_chaumPedersenProb.comap (fun _ β _ => β)
    F.computableInPolyTime_equalPlaintextsTripleWord F.equalPlaintextsTripleWord_realized

/-- Witness extractor for `equalPlaintexts`, delegates to `chaumPedersenExtract` on
`equalPlaintextsTriple`. -/
@[expose] def equalPlaintextsExtract (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (t : F.Carrier i.2 × F.Carrier i.2) (c z c' z' : ZMod (F.order i.2)) : ZMod (F.order i.2) :=
  F.chaumPedersenExtract i (equalPlaintextsTriple y) t c z c' z'

/-- **Efficient special soundness for `equalPlaintextsFamily`** via
`EfficientSpecialSoundness.comap`. -/
theorem efficientSpecialSoundness_equalPlaintexts :
    EfficientSpecialSoundness F.equalPlaintextsFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i => F.encScalar i.2) F.equalPlaintextsExtract :=
  F.efficientSpecialSoundness_chaumPedersen.comap (fun _ β _ => β)
    F.computableInPolyTime_equalPlaintextsTripleWord F.equalPlaintextsTripleWord_realized

/-- **Efficient special soundness for `equalPlaintextsProbFamily`** via
`EfficientSpecialSoundness.comap`. -/
theorem efficientSpecialSoundness_equalPlaintextsProb :
    EfficientSpecialSoundness F.equalPlaintextsProbFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i => F.encScalar i.2) F.equalPlaintextsExtract :=
  F.efficientSpecialSoundness_chaumPedersenProb.comap (fun _ β _ => β)
    F.computableInPolyTime_equalPlaintextsTripleWord F.equalPlaintextsTripleWord_realized

/-- Fair-coin simulator for `equalPlaintexts`, running `chaumPedersenSimulator` on
`equalPlaintextsTriple`. -/
noncomputable def equalPlaintextsSimulator :
    Simulator (ℕ × F.Desc)
      (fun i =>
        F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2)) :=
  fun i y c => F.chaumPedersenSimulator i (equalPlaintextsTriple y) c

/-- Word-level simulator for `equalPlaintexts`. -/
noncomputable def equalPlaintextsSimulateWord :
    (ℕ × F.Desc) × List Bool × List Bool → ProbComp (List Bool × List Bool)
  | (i, stmtW, cW) => F.chaumPedersenSimulateWord (i, F.equalPlaintextsTripleWord (i, stmtW), cW)

/-- On encodings, `equalPlaintextsSimulateWord` computes `equalPlaintextsSimulator`. -/
theorem eval_equalPlaintextsSimulateWord (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c : ZMod (F.order i.2)) :
    ProbComp.eval (F.equalPlaintextsSimulateWord
        (i, F.equalPlaintextsEncoding.statement i y, F.equalPlaintextsEncoding.challenge i c)) =
      (ProbComp.eval (F.equalPlaintextsSimulator i y c)).map
        (Prod.map (F.equalPlaintextsEncoding.commitment i)
          (F.equalPlaintextsEncoding.response i)) := by
  rw [equalPlaintextsSimulateWord, F.equalPlaintextsTripleWord_realized]
  exact F.eval_chaumPedersenSimulateWord i (equalPlaintextsTriple y) c

/-- `equalPlaintextsSimulateWord` is uniform strict PPT. -/
theorem isPPTOn_equalPlaintextsSimulateWord :
    IsPPTOn (encProd (encProd encUnary F.encDesc) (encProd encBits encBits))
      (encProd encBits encBits) F.equalPlaintextsSimulateWord := by
  have heq : F.equalPlaintextsSimulateWord = fun p =>
      F.chaumPedersenSimulateWord (p.1, F.equalPlaintextsTripleWord (p.1, p.2.1), p.2.2) := by
    funext ⟨i, stmtW, cW⟩
    rfl
  rw [heq]
  exact F.isPPTOn_chaumPedersenSimulateWord.preprocess (by fun_prop)

/-- `equalPlaintextsSimulator` is uniform strict PPT, certified by `equalPlaintextsSimulateWord`. -/
theorem isPPT_equalPlaintextsSimulator :
    Simulator.IsPPT F.equalPlaintextsEncoding F.equalPlaintextsSimulator :=
  .of_word F.isPPTOn_equalPlaintextsSimulateWord
    fun i y c => (F.eval_equalPlaintextsSimulateWord i y c).symm

/-- `equalPlaintextsSimulator` realizes the perfect Chaum–Pedersen simulator on
`equalPlaintextsTriple` up to `1 / 2 ^ n`. -/
theorem simulatorRealizedBy_equalPlaintextsSimulator :
    SimulatorRealizedBy
      (fun i : ℕ × F.Desc => fun y c =>
        linearSimulate
          (fun s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2 =>
            (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2)).prod
              (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c)
      F.equalPlaintextsSimulator (fun i => 1 / 2 ^ i.1) :=
  fun i y c => F.simulatorRealizedBy_chaumPedersenSimulator i (equalPlaintextsTriple y) c

/-- Ideal-sampling step: **efficient special HVZK** of `equalPlaintextsFamily` transferred via
`EfficientSpecialHVZK.comap`. -/
theorem efficientSpecialHVZK_equalPlaintexts_ideal :
    EfficientSpecialHVZK F.equalPlaintextsFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i y c =>
        linearSimulate
          (fun s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2 =>
            (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) (F.generator i.2)).prod
              (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c)
      (fun i => 1 / 2 ^ i.1) :=
  F.efficientSpecialHVZK_chaumPedersen_ideal.comap (fun _ _ _ h => h)
    F.computableInPolyTime_equalPlaintextsTripleWord F.equalPlaintextsTripleWord_realized

/-- Every output of `equalPlaintextsSimulator` is an accepting conversation (error `0`). -/
theorem accepts_equalPlaintextsSimulator (i : ℕ × F.Desc)
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c : ZMod (F.order i.2)) :
    (ProbComp.eval (F.equalPlaintextsSimulator i y c)).toOuterMeasure
      {tz | (F.equalPlaintextsFamily i).Accepts y tz.1 c tz.2} = 1 :=
  F.accepts_chaumPedersenSimulator i (equalPlaintextsTriple y) c

/-- Ideal-sampling step toward `computationalSpecialHVZK_equalPlaintexts`: computational
special HVZK for the ideal-nonce prover `equalPlaintextsFamily` with zero acceptance error. -/
theorem computationalSpecialHVZK_equalPlaintexts_ideal (setup : ℕ → PMF F.Desc) :
    ComputationalSpecialHVZK F.equalPlaintextsFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i => F.encScalar i.2) (fun n => (setup n).map (n, ·))
      F.equalPlaintextsSimulator (fun _ => 0) :=
  F.simulatorRealizedBy_equalPlaintextsSimulator.computationalSpecialHVZK_of_accepts
    (fun i => (F.efficientSpecialHVZK_equalPlaintexts_ideal.specialHVZK i))
    F.isPPT_equalPlaintextsSimulator
    (fun i y c => by rw [F.accepts_equalPlaintextsSimulator i y c, tsub_zero])
    (exists_negligible_inv_two_pow_map setup)

/-- On valid pairs, honest transcripts of `equalPlaintextsProbFamily` and outputs of
`equalPlaintextsSimulator` are within statistical distance `2 / 2 ^ n`. -/
theorem closeTo_transcript_equalPlaintextsProbFamily_simulator (i : ℕ × F.Desc)
    {β : ZMod (F.order i.2)}
    {y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)}
    (hxy : equalPlaintextsRelation (F.generator i.2) β y) (c : ZMod (F.order i.2)) :
    CloseTo ((F.equalPlaintextsProbFamily i).transcript β y c)
      (ProbComp.eval (F.equalPlaintextsSimulator i y c)) (2 / 2 ^ i.1) :=
  F.closeTo_transcript_chaumPedersenProbFamily_simulator i hxy c

private theorem closeTo_transcript_equalPlaintextsFamily (i : ℕ × F.Desc)
    (β : ZMod (F.order i.2))
    (y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
    (c : ZMod (F.order i.2)) :
    CloseTo ((F.equalPlaintextsFamily i).transcript β y c)
      ((F.equalPlaintextsProbFamily i).transcript β y c) (1 / 2 ^ i.1 : ℝ≥0) := by
  have hlhs : (F.equalPlaintextsFamily i).transcript β y c =
      (PMF.uniformOfFintype (ZMod (F.order i.2))).map
        fun r => ((r • F.generator i.2, r • y.1), r + c • β) := by
    simp only [equalPlaintextsFamily, SigmaProtocol.comap_transcript, chaumPedersenFamily,
      chaumPedersen]
    rw [linear_transcript]
    rfl
  have hrhs : (F.equalPlaintextsProbFamily i).transcript β y c =
      ((ProbComp.eval (F.sampleExp i.1 i.2)).map (Nat.cast : ℕ → ZMod (F.order i.2))).map
        fun r => ((r • F.generator i.2, r • y.1), r + c • β) := by
    simp only [equalPlaintextsProbFamily, SigmaProtocol.transcript, SigmaProtocol.comap,
      chaumPedersenProbFamily, linearProbFamily, linearProbCommit, ProbComp.eval_map,
      PMF.map_comp, Function.comp_def, LinearMap.prod_apply]
    rfl
  rw [hlhs, hrhs]
  exact (F.closeTo_uniform_sampleExp i.1 i.2).map _

/-- Attack Game 20.4 advantage bound `≤ 2 / 2 ^ n` between `equalPlaintextsProbFamily` and
`equalPlaintextsSimulator` against every adversary (including unbounded ones). -/
theorem advantage_chvzkGame_equalPlaintextsProbFamily_le {σ : Type} (setup : ℕ → PMF F.Desc)
    (A : CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
      (fun i =>
        F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (fun i => F.Carrier i.2 × F.Carrier i.2) (fun i => ZMod (F.order i.2))
      (fun i => ZMod (F.order i.2)) σ) (n : ℕ) :
    Game.advantage
      (chvzkRealGame F.equalPlaintextsProbFamily
        (fun i β y => equalPlaintextsRelation (F.generator i.2) β y)
        (fun m => (setup m).map (m, ·)) A n)
      (chvzkSimGame
        (fun i β y => equalPlaintextsRelation (F.generator i.2) β y)
        (fun m => (setup m).map (m, ·)) F.equalPlaintextsSimulator A n) ≤
      2 / 2 ^ n := by
  refine
    (F.simulatorRealizedBy_equalPlaintextsSimulator.advantage_chvzkGame_le_of_closeTo_transcript
      (P' := F.equalPlaintextsProbFamily) (εP := 1 / 2 ^ n) (εS := 1 / 2 ^ n)
      (fun i => F.efficientSpecialHVZK_equalPlaintexts_ideal.specialHVZK i)
      (fun i hi β y _ c => ?_) (fun i hi => ?_) A).trans_eq ?_
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    exact F.closeTo_transcript_equalPlaintextsFamily (n, d) β y c
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
    dsimp only
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  · ext
    push_cast
    ring

/-- **Computational special HVZK of `equalPlaintextsProbFamily`** (Definition 20.6) with exact
zero acceptance error over any setup law. -/
theorem computationalSpecialHVZK_equalPlaintexts (setup : ℕ → PMF F.Desc) :
    ComputationalSpecialHVZK F.equalPlaintextsProbFamily
      (fun i β y => equalPlaintextsRelation (F.generator i.2) β y) F.equalPlaintextsEncoding
      (fun i => F.encScalar i.2) (fun n => (setup n).map (n, ·))
      F.equalPlaintextsSimulator (fun _ => 0) :=
  (F.computationalSpecialHVZK_equalPlaintexts_ideal setup).of_closeTo_transcript
    (fun _ _ _ _ _ h => h)
    ⟨fun n => (1 / 2 : ℝ≥0) ^ n, negligible_geometric (by norm_num), fun n i hi β y _ c => by
      obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
      simpa only [one_div_pow] using
        F.closeTo_transcript_equalPlaintextsFamily (n, d) β y c⟩

/-! ### Fiat–Shamir ROM NIZK completeness, zero-knowledge, extraction, and soundness -/

section FiatShamirROM

open Protocols.ROMSignature

/-- Unpredictability of `equalPlaintexts` commitments: since `r ↦ (r • g, r • pk)` is injective
whenever `g ≠ 0`, every commitment pair has probability at most `1 / q`. -/
theorem equalPlaintexts_unpredictableCommitments {q : ℕ} [Fact q.Prime] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0) :
    (equalPlaintexts ι g).UnpredictableCommitments (equalPlaintextsRelation g) (q : ℝ≥0)⁻¹ := by
  classical
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  intro x y _ t
  have hmap : ((equalPlaintexts ι g).commit x y).map Prod.fst =
      (PMF.uniformOfFintype (ZMod q)).map fun r : ZMod q => (r • g, r • y.1) := by
    simp only [equalPlaintexts, SigmaProtocol.comap, chaumPedersen, linear, PMF.map_comp]
    rfl
  have hinj : Function.Injective fun r : ZMod q => (r • g, r • y.1) := fun r₁ r₂ h =>
    smul_left_injective (ZMod q) hg (Prod.mk.inj h).1
  rw [ENNReal.coe_inv hq, ENNReal.coe_natCast, hmap, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
    ZMod.card]
  calc ((Finset.univ.filter (· ∈ (fun r : ZMod q => (r • g, r • y.1)) ⁻¹' {t})).card : ℝ≥0∞) *
        (q : ℝ≥0∞)⁻¹
      ≤ 1 * (q : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast Finset.card_le_one.mpr fun a ha b hb => hinj (by simp_all)
    _ = (q : ℝ≥0∞)⁻¹ := one_mul _

/-- Statement-independent simulator coin source for `equalPlaintexts`, requiring no finiteness
on the group carrier `G`. -/
@[expose] noncomputable def equalPlaintextsSimCoinSource {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [Fintype C] [Nonempty C]
    (ι : C ↪ ZMod q) (g : G) :
    SimCoinSource (G × (G × G) × (G × G)) (G × G) C (ZMod q)
      (fun y c =>
        linearSimulate
          (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
            (LinearMap.toSpanSingleton (ZMod q) G s.1))
          Prod.snd ι (equalPlaintextsTriple y) c) where
  Coins := C × ZMod q
  coins := PMF.uniformOfFintype (C × ZMod q)
  eval
    | (c, z), (u, (v₀, e₀), (v₁, e₁)) =>
      ((z • g - ι c • (v₀ - v₁), z • u - ι c • (e₀ - e₁)), c, z)
  map_eval y := by
    rcases y with ⟨u, ⟨v₀, e₀⟩, ⟨v₁, e₁⟩⟩
    rw [← Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm, simulateConversation, linearSimulate, equalPlaintextsTriple]
    rfl

/-- Perfect completeness of `equalPlaintexts` Fiat–Shamir NIZK proofs in the lazy ROM. -/
theorem equalPlaintexts_fiatShamirNIZK_complete {q : ℕ} [NeZero q] {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} {β : ZMod q} {y : G × (G × G) × (G × G)}
    (hxy : equalPlaintextsRelation g β y) (cache : List (((G × (G × G) × (G × G)) × (G × G)) × C)) :
    (do
      let coins ← (equalPlaintexts ι g).commit β y
      let (prf, cache') ←
        (interpret (oracle C) (fiatShamirNIZKProve (equalPlaintexts ι g) β y coins)).run cache
      let (acc, _) ←
        (interpret (oracle C) (fiatShamirNIZKVerify (equalPlaintexts ι g) y prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete equalPlaintexts_complete hxy cache

/-- Perfect completeness of fair-coin `equalPlaintextsProbFamily` Fiat–Shamir NIZK proofs in the
lazy ROM. -/
theorem equalPlaintextsProbFamily_fiatShamirNIZK_complete (i : ℕ × F.Desc)
    {β : ZMod (F.order i.2)}
    {y : F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)}
    (hxy : equalPlaintextsRelation (F.generator i.2) β y)
    (cache : List (((F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) ×
      (F.Carrier i.2 × F.Carrier i.2)) × (F.Carrier i.2 × F.Carrier i.2)) × ZMod (F.order i.2))) :
    (do
      let coins ← (F.equalPlaintextsProbFamily i).commit β y
      let (prf, cache') ← (interpret (oracle (ZMod (F.order i.2)))
        (fiatShamirNIZKProve (F.equalPlaintextsProbFamily i) β y coins)).run cache
      let (acc, _) ← (interpret (oracle (ZMod (F.order i.2)))
        (fiatShamirNIZKVerify (F.equalPlaintextsProbFamily i) y prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete (F.equalPlaintextsProbFamily_complete i) hxy cache

/-- Adaptive multi-theorem NIZK zero-knowledge bound `Qp * (Qp + Qro) / q` for `equalPlaintexts`
when `g ≠ 0`. -/
theorem equalPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le {q : ℕ} [Fact q.Prime]
    {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0)
    (valid : ZMod q → G × (G × G) × (G × G) → Bool)
    (hvalid : ∀ β y, valid β y = true → equalPlaintextsRelation g β y)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q) (G × (G × G) × (G × G)) (G × G) C (ZMod q))
      Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (equalPlaintexts ι g) valid D)
      (fiatShamirNIZKSimGame (fun y c =>
        linearSimulate
          (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
            (LinearMap.toSpanSingleton (ZMod q) G s.1))
          Prod.snd ι (equalPlaintextsTriple y) c) valid D) : ℝ) ≤
      Qp * (Qp + Qro) / q := by
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast,
    div_eq_mul_inv] using NNReal.coe_le_coe.mpr
      (advantage_fiatShamirNIZKRealGame_simGame_le hvalid equalPlaintexts_specialHVZK
        (equalPlaintexts_unpredictableCommitments (ι := ι) hg) hD)

private theorem closeTo_fiatShamirNIZKRealGame_equalPlaintextsProbFamily (i : ℕ × F.Desc)
    (valid : ZMod (F.order i.2) →
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) → Bool)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2))) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    CloseTo (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
      (fiatShamirNIZKRealGame (F.equalPlaintextsFamily i) valid D)
      ((Qp * (1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hstep :
      ∀ (q : (ZMod (F.order i.2) ×
          (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))) ⊕
          ((F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) ×
            (F.Carrier i.2 × F.Carrier i.2)))
        (cache : List (((F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) ×
          (F.Carrier i.2 × F.Carrier i.2)) × (F.Carrier i.2 × F.Carrier i.2)) ×
          ZMod (F.order i.2))),
        CloseTo
          (nizkRealHandler (F.equalPlaintextsProbFamily i) valid q cache)
          (nizkRealHandler (F.equalPlaintextsFamily i) valid q cache)
          ((Sum.elim (fun _ => 1) (fun _ => 0) q : ℕ) * ((1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0∞)) := by
    rintro (⟨β, y⟩ | yt) cache
    · simp only [Sum.elim_inl, Nat.cast_one, one_mul]
      by_cases hv : valid β y = true
      · simp only [nizkRealHandler, hv, ↓reduceIte, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure]
        have hc :
            CloseTo ((F.equalPlaintextsProbFamily i).commit β y)
              ((F.equalPlaintextsFamily i).commit β y) ((1 / 2 ^ i.1 : ℝ≥0) : ℝ≥0∞) := by
          have hprob : (F.equalPlaintextsProbFamily i).commit β y =
              ((ProbComp.eval (F.sampleExp i.1 i.2)).map (Nat.cast : ℕ → ZMod (F.order i.2))).map
                fun r => ((r • F.generator i.2, r • y.1), r) := by
            simp only [equalPlaintextsProbFamily, SigmaProtocol.comap, chaumPedersenProbFamily,
              linearProbFamily, linearProbCommit, ProbComp.eval_map, PMF.map_comp,
              Function.comp_def, LinearMap.prod_apply]
            rfl
          have hideal : (F.equalPlaintextsFamily i).commit β y =
              (PMF.uniformOfFintype (ZMod (F.order i.2))).map
                fun r => ((r • F.generator i.2, r • y.1), r) := by
            simp only [equalPlaintextsFamily, SigmaProtocol.comap, chaumPedersenFamily,
              chaumPedersen, linear, LinearMap.prod_apply]
            rfl
          rw [hprob, hideal]
          exact ((F.closeTo_uniform_sampleExp i.1 i.2).symm).map _
        exact hc.bind_left _
      · simp only [nizkRealHandler, hv, Bool.false_eq_true, ↓reduceIte]
        exact (CloseTo.refl _).mono zero_le
    · simp only [Sum.elim_inr, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
  have hcoe : (((1 / 2 ^ i.1 : ℝ≥0)) : ℝ≥0∞) = 1 / 2 ^ i.1 := by
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  simpa only [fiatShamirNIZKRealGame, runWith_eq_run_interpret, ← PMF.bind_pure_comp,
    Function.comp_def, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ENNReal.coe_mul,
    ENNReal.coe_natCast, hcoe] using
    ((hD.1.closeTo_runWith hstep []).map Prod.fst)

/-- Adaptive multi-theorem NIZK zero-knowledge bound `Qp * (Qp + Qro) / q + Qp / 2 ^ n` for the
fair-coin prover `equalPlaintextsProbFamily` over `F`. -/
theorem equalPlaintextsProbFamily_advantage_fiatShamirNIZKRealGame_simGame_le (i : ℕ × F.Desc)
    (valid : ZMod (F.order i.2) →
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2)) → Bool)
    (hvalid : ∀ β y, valid β y = true → equalPlaintextsRelation (F.generator i.2) β y)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod (F.order i.2))
      (F.Carrier i.2 × (F.Carrier i.2 × F.Carrier i.2) × (F.Carrier i.2 × F.Carrier i.2))
      (F.Carrier i.2 × F.Carrier i.2) (ZMod (F.order i.2)) (ZMod (F.order i.2))) Bool}
    {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
      (fiatShamirNIZKSimGame (fun y c =>
        linearSimulate
          (fun s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2 =>
            (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2)
              (F.generator i.2)).prod
              (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
          Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c) valid D) : ℝ) ≤
      Qp * (Qp + Qro) / F.order i.2 + Qp / 2 ^ i.1 := by
  have hprob :
      Game.advantage
        (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
        (fiatShamirNIZKRealGame (F.equalPlaintextsFamily i) valid D) ≤
        (Qp : ℝ≥0) * (1 / 2 ^ i.1 : ℝ≥0) :=
    Game.closeTo_iff_advantage_le.mp
      (F.closeTo_fiatShamirNIZKRealGame_equalPlaintextsProbFamily i valid hD)
  have hideal := equalPlaintexts_advantage_fiatShamirNIZKRealGame_simGame_le
    (ι := Function.Embedding.refl _) (F.generator_ne_zero i.2) valid hvalid hD
  let simFn := fun y (c : ZMod (F.order i.2)) =>
    linearSimulate
      (fun s : F.Carrier i.2 × F.Carrier i.2 × F.Carrier i.2 =>
        (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2)
          (F.generator i.2)).prod
          (LinearMap.toSpanSingleton (ZMod (F.order i.2)) (F.Carrier i.2) s.1))
      Prod.snd (Function.Embedding.refl _) (equalPlaintextsTriple y) c
  have htri :
      (Game.advantage
        (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
        (fiatShamirNIZKSimGame simFn valid D) : ℝ) ≤
        (Qp : ℝ) * (1 / 2 ^ i.1) +
          Game.advantage (fiatShamirNIZKRealGame (F.equalPlaintextsFamily i) valid D)
            (fiatShamirNIZKSimGame simFn valid D) := by
    have ht := Game.advantage_triangle
      (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
      (fiatShamirNIZKRealGame (F.equalPlaintextsFamily i) valid D)
      (fiatShamirNIZKSimGame simFn valid D)
    have htr : ((Game.advantage
        (fiatShamirNIZKRealGame (F.equalPlaintextsProbFamily i) valid D)
        (fiatShamirNIZKSimGame simFn valid D) : ℝ≥0) : ℝ) ≤ _ :=
      NNReal.coe_le_coe.mpr (ht.trans (add_le_add hprob le_rfl))
    simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_one, div_eq_mul_inv] using htr
  rw [F.equalPlaintextsFamily_eq i, mul_one_div] at htri
  linarith

open Classical in
/-- Plain ROM proof-of-knowledge bound for `equalPlaintexts` when `q` is prime. -/
theorem equalPlaintexts_succProbability_fiatShamirNIZKPokGame_le {q : ℕ} [Fact q.Prime]
    {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq C] {ι : C ↪ ZMod q} {g : G}
    (A : NIZKProver (G × (G × G) × (G × G)) (G × G) C (ZMod q)) {Qro : ℕ}
    (y : G × (G × G) × (G × G)) (hQro : ∀ s, IsQueryBounded (A.prove y s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (equalPlaintexts ι g) A y) : ℝ) ≤
      (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (fiatShamirNIZKExtractGame (equalPlaintextsRelation g)
            (fiatShamirNIZKExtract (equalPlaintexts ι g)
              (fun y' => linearExtract ι (equalPlaintextsTriple y')) A Qro y) y)) :=
  succProbability_fiatShamirNIZKPokGame_le equalPlaintexts_specialSoundness A y hQro

/-- Plain ROM soundness bound `(Qro + 1) / |C|` on ciphertexts that do not encrypt the same
plaintext when `q` is prime and `g` generates `G`. -/
theorem equalPlaintexts_succProbability_fiatShamirNIZKPokGame_le_of_false {q : ℕ} [Fact q.Prime]
    {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G}
    (hg : Function.Surjective fun β : ZMod q => β • g)
    (A : NIZKProver (G × (G × G) × (G × G)) (G × G) C (ZMod q)) {Qro : ℕ}
    {u : G} {ct₀ ct₁ : G × G}
    (hneq : ¬ ∃ (m : G) (β₀ β₁ : ZMod q), ct₀ = (β₀ • g, β₀ • u + m) ∧ ct₁ = (β₁ • g, β₁ • u + m))
    (hQro : ∀ s, IsQueryBounded (A.prove (u, ct₀, ct₁) s) Qro) :
    (Game.succProbability
      (fiatShamirNIZKPokGame (equalPlaintexts ι g) A (u, ct₀, ct₁)) : ℝ) ≤
      (Qro + 1) / Fintype.card C :=
  succProbability_fiatShamirNIZKPokGame_le_of_false equalPlaintexts_specialSoundness
    (fun β hrel => hneq ((exists_equalPlaintextsRelation_iff hg u ct₀ ct₁).mp ⟨β, hrel⟩))
    A hQro

open Classical in
/-- Adaptive multi-theorem simulation-extractability bound for `equalPlaintexts` when `q` is
prime and `g ≠ 0` (requiring no finiteness on `G`). -/
theorem equalPlaintexts_succProbability_fiatShamirNIZKRealExtGameOn_le {q : ℕ} [Fact q.Prime]
    {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype C] [Nonempty C]
    [DecidableEq C] {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0)
    (valid : ZMod q → G × (G × G) × (G × G) → Bool)
    (hvalid : ∀ β y, valid β y = true → equalPlaintextsRelation g β y)
    (admissible : G × (G × G) × (G × G) → Bool)
    {A : NIZKSimProver (ZMod q) (G × (G × G) × (G × G)) (G × G) C (ZMod q)} {Qp Qro : ℕ}
    (hA : A.CallBounded Qp Qro) :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn admissible (equalPlaintexts ι g) valid A) : ℝ) ≤
      Qp * (Qp + Qro) / q + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (fiatShamirNIZKSimExtractGame (equalPlaintextsRelation g) admissible
            (fiatShamirNIZKSimExtractWith (equalPlaintexts ι g)
              (equalPlaintextsSimCoinSource ι g)
              (fun y => linearExtract ι (equalPlaintextsTriple y))
              valid admissible A Qp Qro))) := by
  simpa only [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv] using
    succProbability_fiatShamirNIZKRealExtGameOn_le hvalid equalPlaintexts_specialSoundness
      equalPlaintexts_specialHVZK (equalPlaintexts_unpredictableCommitments (ι := ι) hg)
      (equalPlaintextsSimCoinSource ι g) admissible hA

/-- Adaptive multi-theorem false-statement ROM soundness bound
`Qp * (Qp + Qro) / q + (Qro + 1) / |C|` for `equalPlaintexts` when `q` is prime, `g ≠ 0`, and
`g` generates `G`. -/
theorem equalPlaintexts_succProbability_fiatShamirNIZKRealExtGameOn_le_of_false {q : ℕ}
    [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    [Fintype C] [Nonempty C] {ι : C ↪ ZMod q} {g : G} (hgne : g ≠ 0)
    (hg : Function.Surjective fun β : ZMod q => β • g)
    (valid : ZMod q → G × (G × G) × (G × G) → Bool)
    (hvalid : ∀ β y, valid β y = true → equalPlaintextsRelation g β y)
    {admissible : G × (G × G) × (G × G) → Bool}
    (hfalse : ∀ u ct₀ ct₁, admissible (u, ct₀, ct₁) = true →
      ¬ ∃ (m : G) (β₀ β₁ : ZMod q),
        ct₀ = (β₀ • g, β₀ • u + m) ∧ ct₁ = (β₁ • g, β₁ • u + m))
    {A : NIZKSimProver (ZMod q) (G × (G × G) × (G × G)) (G × G) C (ZMod q)} {Qp Qro : ℕ}
    (hA : A.CallBounded Qp Qro) :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn admissible (equalPlaintexts ι g) valid A) : ℝ) ≤
      Qp * (Qp + Qro) / q + (Qro + 1) / Fintype.card C := by
  simpa only [NNReal.coe_inv, NNReal.coe_natCast, div_eq_mul_inv] using
    succProbability_fiatShamirNIZKRealExtGameOn_le_of_false hvalid equalPlaintexts_specialSoundness
      equalPlaintexts_specialHVZK (equalPlaintexts_unpredictableCommitments (ι := ι) hgne)
      (equalPlaintextsSimCoinSource ι g)
      (fun ⟨u, ct₀, ct₁⟩ hadm β hrel =>
        hfalse u ct₀ ct₁ hadm ((exists_equalPlaintextsRelation_iff hg u ct₀ ct₁).mp ⟨β, hrel⟩))
      hA

end FiatShamirROM

end PrimeOrderGroupFamily

/-! ### Word-level re-encryption and honest-proof indistinguishability under DDH -/

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Guessing-stage input for `WordEqualPlaintextsReencryptAdversary`: the saved state word, group
parameters, public key word, both ciphertext words, and the equal-plaintexts proof words. -/
structure WordEqualPlaintextsReencryptGuessInput where
  /-- Saved state word from stage 1. -/
  state : List Bool
  /-- Group parameters. -/
  desc : F.Desc
  /-- Public key word. -/
  pk : List Bool
  /-- First ciphertext words. -/
  ct₀ : WordElGamalCiphertext
  /-- Challenge/re-encrypted ciphertext words. -/
  ct₁ : WordElGamalCiphertext
  /-- Equal-plaintexts proof words. -/
  proof : WordEqualPlaintextsProof

/-- Word encoding of `WordEqualPlaintextsReencryptGuessInput` via `enc_structure`. -/
enc_structure encWordEqualPlaintextsReencryptGuessInput (F : DecodablePrimeOrderGroupFamily) :
    WordEqualPlaintextsReencryptGuessInput F where
  state : encBits,
  desc : F.encDesc,
  pk : encBits,
  ct₀ : encWordElGamalCiphertext,
  ct₁ : encWordElGamalCiphertext,
  proof : encWordEqualPlaintextsProof

/-- A two-stage uniform adversary distinguishing an honest ElGamal re-encryption plus an honest
fair-coin `equalPlaintexts` proof from an independent random ciphertext pair plus a simulated
proof. -/
structure WordEqualPlaintextsReencryptAdversary where
  /-- Stage 1: given `(n, d, pkW)`, choose a ciphertext word pair `ct₀` and saved state. -/
  choose : ℕ → F.Desc × List Bool → ProbComp (WordElGamalCiphertext × List Bool)
  /-- Stage 2: given `(n, input)`, output a distinguishing bit. -/
  guess : ℕ → WordEqualPlaintextsReencryptGuessInput F → ProbComp Bool

variable {F} in
/-- Uniform strict-PPT admissibility for `WordEqualPlaintextsReencryptAdversary`. -/
@[expose] def WordEqualPlaintextsReencryptAdversary.IsPPT
    (A : WordEqualPlaintextsReencryptAdversary F) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encBits))
      (encProd encWordElGamalCiphertext encBits) (fun x => A.choose x.1 x.2) ∧
    IsPPTOn (encProd encUnary (encWordEqualPlaintextsReencryptGuessInput F)) encBool
      (fun x => A.guess x.1 x.2)

/-- Honest fair-coin `equalPlaintexts` proof on words from witness scalar `βNat`. -/
@[expose] noncomputable def reencryptHonestProof (n : ℕ) (d : F.Desc)
    (stmt : WordEqualPlaintextsStatement) (βNat : ℕ) :
    ProbComp WordEqualPlaintextsProof := do
  let com ← F.equalPlaintextsCommitWord ((n, d), encWordEqualPlaintextsStatement stmt)
  let c ← F.sampleExp n d
  let cW := (c % F.order d).bits
  let zW := F.schnorrRespondBits (d, (βNat % F.order d).bits, com.2, cW)
  return ⟨undelimit com.1, dropDelimited com.1, cW, zW⟩

/-- Witness-free simulated `equalPlaintexts` proof on words using `equalPlaintextsSimulateWord`. -/
@[expose] noncomputable def reencryptSimProof (n : ℕ) (d : F.Desc)
    (stmt : WordEqualPlaintextsStatement) : ProbComp WordEqualPlaintextsProof := do
  let c ← F.sampleExp n d
  let cW := (c % F.order d).bits
  let tz ← F.equalPlaintextsSimulateWord ((n, d), encWordEqualPlaintextsStatement stmt, cW)
  return ⟨undelimit tz.1, dropDelimited tz.1, cW, tz.2⟩

/-- Word-level ElGamal ciphertext re-encryption experiment (real world): draws `α ← sampleExp`,
lets `A.choose` pick `ct₀`, aborts with `false` if `ct₀` has non-canonical components, re-encrypts
`ct₀` with `β ← sampleExp`, runs the fair-coin prover on witness `-β`, and passes
`(ct₀, ct₁, proof)` to `A.guess`. -/
@[expose] noncomputable def equalPlaintextsReencryptRealGame (setup : ℕ → PMF F.Desc)
    (A : WordEqualPlaintextsReencryptAdversary F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let α ← F.sampleExp n d
    let pk := (α : ZMod (F.order d)) • F.generator d
    let pkW := F.encode d pk
    let (ct₀, state) ← A.choose n (d, pkW)
    if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
      let β ← F.sampleExp n d
      let ct₁ : WordElGamalCiphertext :=
        ⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
          F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) • pk))⟩
      let proof ←
        reencryptHonestProof F n d ⟨pkW, ct₀, ct₁⟩ (F.order d - β % F.order d)
      A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩
    else
      return false

/-- Word-level ElGamal ciphertext re-encryption experiment (ideal/simulated world): draws `α`, lets
`A.choose` pick `ct₀`, checks canonical membership, samples an independent random ciphertext pair
`ct₁ = (v₁ • g, e₁ • g)` via `sampleExp`, runs the witness-free simulator `reencryptSimProof`, and
passes `(ct₀, ct₁, proof)` to `A.guess`. -/
@[expose] noncomputable def equalPlaintextsReencryptSimGame (setup : ℕ → PMF F.Desc)
    (A : WordEqualPlaintextsReencryptAdversary F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let α ← F.sampleExp n d
    let pkW := F.encode d ((α : ZMod (F.order d)) • F.generator d)
    let (ct₀, state) ← A.choose n (d, pkW)
    if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
      let v₁ ← F.sampleExp n d
      let e₁ ← F.sampleExp n d
      let ct₁ : WordElGamalCiphertext :=
        ⟨F.encode d ((v₁ : ZMod (F.order d)) • F.generator d),
          F.encode d ((e₁ : ZMod (F.order d)) • F.generator d)⟩
      let proof ← reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩
      A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩
    else
      return false

/-- Typed `DDH` distinguisher built from `WordEqualPlaintextsReencryptAdversary`: shifts `ct₀` by
`(u₁, u₂)` and simulates the equality proof without a witness. -/
noncomputable def equalPlaintextsReencryptToDDH (A : WordEqualPlaintextsReencryptAdversary F) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher := fun n d pk u₁ u₂ => do
  let pkW := F.encode d pk
  let (ct₀, state) ← A.choose n (d, pkW)
  if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
    let ct₁ : WordElGamalCiphertext :=
      ⟨F.add (d, ct₀.v, F.encode d u₁), F.add (d, ct₀.e, F.encode d u₂)⟩
    let proof ← reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩
    A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩
  else
    return false

private theorem computableInPolyTime_reencryptChallengeMod {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {c : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => (c a % F.order (d a)).bits) enc encBits :=
  (ComputableInPolyTime.binary_mod' hc
    (F.toPrimeOrderGroupFamily.computableInPolyTime_order_comp hd)).encoding_comp

private theorem computableInPolyTime_reencryptSimInput :
    ComputableInPolyTime
      (fun q : ((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ =>
        (q.1.1, encWordEqualPlaintextsStatement q.1.2, (q.2 % F.order q.1.1.2).bits))
      (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
      (encProd (encProd encUnary F.encDesc) (encProd encBits encBits)) := by
  have hmod := computableInPolyTime_reencryptChallengeMod F
    (enc := encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
    (d := fun q : ((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ => q.1.1.2)
    (c := fun q => q.2) (by fun_prop) (by fun_prop)
  have hstmt : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ =>
        encWordEqualPlaintextsStatement q.1.2)
      (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
      encBits := by
    fun_prop
  exact (ComputableInPolyTime.fst _ _ |>.fst').prod (hstmt.prod hmod)

private theorem computableInPolyTime_reencryptProofPost :
    ComputableInPolyTime
      (fun p : (((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ) × (List Bool × List Bool) =>
        ({ t₁ := undelimit p.2.1, t₂ := dropDelimited p.2.1,
           challenge := (p.1.2 % F.order p.1.1.1.2).bits,
           response := p.2.2 } : WordEqualPlaintextsProof))
      (encProd
        (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
        (encProd encBits encBits))
      encWordEqualPlaintextsProof := by
  have ht₁ : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ) × (List Bool × List Bool) =>
        undelimit p.2.1)
      (encProd
        (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
        (encProd encBits encBits)) encBits := by
    exact ComputableInPolyTime.undelimit.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have ht₂ : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ) × (List Bool × List Bool) =>
        dropDelimited p.2.1)
      (encProd
        (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
        (encProd encBits encBits)) encBits := by
    exact ComputableInPolyTime.dropDelimited.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcW : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ) × (List Bool × List Bool) =>
        (p.1.2 % F.order p.1.1.1.2).bits)
      (encProd
        (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
        (encProd encBits encBits)) encBits :=
    computableInPolyTime_reencryptChallengeMod F
      (enc := encProd
        (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
        (encProd encBits encBits))
      (d := fun p => p.1.1.1.2) (c := fun p => p.1.2) (by fun_prop) (by fun_prop)
  have hzW : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc) × WordEqualPlaintextsStatement) × ℕ) × (List Bool × List Bool) =>
        p.2.2)
      (encProd
        (encProd (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat)
        (encProd encBits encBits)) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact encWordEqualPlaintextsProof_mk_polyTime ht₁ ht₂ hcW hzW

private theorem isPPTOn_reencryptSimProof :
    IsPPTOn (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement)
      encWordEqualPlaintextsProof
      (fun x : (ℕ × F.Desc) × WordEqualPlaintextsStatement =>
        reencryptSimProof F x.1.1 x.1.2 x.2) := by
  have hs : IsPPTOn (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) encNat
      (fun x => F.sampleExp x.1.1 x.1.2) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  have hsim := F.toPrimeOrderGroupFamily.isPPTOn_equalPlaintextsSimulateWord.preprocess
    (computableInPolyTime_reencryptSimInput F)
  have hpost := (computableInPolyTime_reencryptProofPost F).isPPTOn
  exact (hs.bind_with (hsim.bind_with hpost)).congr fun _ => rfl

private def reencryptStepStmt
    (p : F.toPrimeOrderGroupFamily.DDHInput × (WordElGamalCiphertext × List Bool)) :
    WordEqualPlaintextsStatement :=
  ⟨F.encode p.1.groupParameters p.1.leftPublic, p.2.1,
    ⟨F.add (p.1.groupParameters, p.2.1.v, F.encode p.1.groupParameters p.1.rightPublic),
      F.add (p.1.groupParameters, p.2.1.e, F.encode p.1.groupParameters p.1.candidateShared)⟩⟩

private theorem computableInPolyTime_reencryptStepStmt :
    ComputableInPolyTime (reencryptStepStmt F)
      (encProd F.toPrimeOrderGroupFamily.encDDHInput (encProd encWordElGamalCiphertext encBits))
      encWordEqualPlaintextsStatement := by
  unfold reencryptStepStmt
  fun_prop

private def reencryptStepGuessInput
    (q : (F.toPrimeOrderGroupFamily.DDHInput × (WordElGamalCiphertext × List Bool)) ×
      WordEqualPlaintextsProof) :
    ℕ × WordEqualPlaintextsReencryptGuessInput F :=
  let stmt := reencryptStepStmt F q.1
  (q.1.1.secParam, ⟨q.1.2.2, q.1.1.groupParameters, stmt.pk, stmt.ct₀, stmt.ct₁, q.2⟩)

private theorem computableInPolyTime_reencryptStepGuessInput :
    ComputableInPolyTime (reencryptStepGuessInput F)
      (encProd
        (encProd F.toPrimeOrderGroupFamily.encDDHInput (encProd encWordElGamalCiphertext encBits))
        encWordEqualPlaintextsProof)
      (encProd encUnary (encWordEqualPlaintextsReencryptGuessInput F)) := by
  have hstmt : ComputableInPolyTime
      (fun q : (F.toPrimeOrderGroupFamily.DDHInput × (WordElGamalCiphertext × List Bool)) ×
        WordEqualPlaintextsProof => reencryptStepStmt F q.1)
      (encProd
        (encProd F.toPrimeOrderGroupFamily.encDDHInput (encProd encWordElGamalCiphertext encBits))
        encWordEqualPlaintextsProof)
      encWordEqualPlaintextsStatement :=
    (computableInPolyTime_reencryptStepStmt F).comp (ComputableInPolyTime.fst _ _)
  unfold reencryptStepGuessInput
  fun_prop

private theorem computableInPolyTime_reencryptSimPrepare :
    ComputableInPolyTime
      (fun p : F.toPrimeOrderGroupFamily.DDHInput × (WordElGamalCiphertext × List Bool) =>
        ((p.1.secParam, p.1.groupParameters), reencryptStepStmt F p))
      (encProd F.toPrimeOrderGroupFamily.encDDHInput (encProd encWordElGamalCiphertext encBits))
      (encProd (encProd encUnary F.encDesc) encWordEqualPlaintextsStatement) := by
  have hstmt := computableInPolyTime_reencryptStepStmt F
  fun_prop

private theorem isPPTOn_reencryptToDDHGuessBranch
    {A : WordEqualPlaintextsReencryptAdversary F} (hA : A.IsPPT) :
    IsPPTOn
      (encProd F.toPrimeOrderGroupFamily.encDDHInput (encProd encWordElGamalCiphertext encBits))
      encBool (fun p => do
        let stmt := reencryptStepStmt F p
        let proof ← reencryptSimProof F p.1.secParam p.1.groupParameters stmt
        A.guess p.1.secParam ⟨p.2.2, p.1.groupParameters, stmt.pk, stmt.ct₀, stmt.ct₁, proof⟩) := by
  have hprf := (isPPTOn_reencryptSimProof F).preprocess (computableInPolyTime_reencryptSimPrepare F)
  have hguess : IsPPTOn
      (encProd
        (encProd F.toPrimeOrderGroupFamily.encDDHInput (encProd encWordElGamalCiphertext encBits))
        encWordEqualPlaintextsProof)
      encBool
      (fun q => A.guess (reencryptStepGuessInput F q).1 (reencryptStepGuessInput F q).2) :=
    hA.2.preprocess (computableInPolyTime_reencryptStepGuessInput F)
  exact (hprf.bind_with hguess).congr fun _ => rfl

/-- `equalPlaintextsReencryptToDDH` preserves uniform strict PPT. -/
theorem isPPT_equalPlaintextsReencryptToDDH {A : WordEqualPlaintextsReencryptAdversary F}
    (hA : A.IsPPT) : (F.equalPlaintextsReencryptToDDH A).IsPPT := by
  have hcho : IsPPTOn F.toPrimeOrderGroupFamily.encDDHInput
      (encProd encWordElGamalCiphertext encBits)
      (fun x => A.choose x.secParam (x.groupParameters, F.encode _ x.leftPublic)) :=
    hA.1.preprocess
      (prepare := fun x : F.toPrimeOrderGroupFamily.DDHInput =>
        (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic))
      (by fun_prop)
  exact hcho.bind_with (.ite (by fun_prop) (isPPTOn_reencryptToDDHGuessBranch F hA)
    (ComputableInPolyTime.const false).isPPTOn)

private theorem encScalar_sub_val_mod (d : F.Desc) (β : ZMod (F.order d)) :
    ((F.order d - β.val) % F.order d).bits = F.encScalar d (-β) := by
  simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply]
  congr 1
  by_cases h0 : β.val = 0
  · have hβ : β = 0 := by rw [← ZMod.natCast_zmod_val β, h0, Nat.cast_zero]
    simp [hβ]
  · have hlt := Nat.sub_lt (F.prime_order d).pos (Nat.pos_of_ne_zero h0)
    have hβ : β ≠ 0 := fun h => h0 (by simp [h])
    have : NeZero β := ⟨hβ⟩
    rw [Nat.mod_eq_of_lt hlt, ← ZMod.val_neg_of_ne_zero β]

private theorem reencryptProof_commitWord_eq (n : ℕ) (d : F.Desc)
    (pk : F.Carrier d) (ct₀ : F.Carrier d × F.Carrier d) (β : ZMod (F.order d)) (c : ℕ) :
    let ct₁ : F.Carrier d × F.Carrier d := (ct₀.1 + β • F.generator d, ct₀.2 + β • pk)
    (ProbComp.eval (F.equalPlaintextsCommitWord
        ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁)))).map (fun com =>
      WordEqualPlaintextsProof.mk (undelimit com.1) (dropDelimited com.1)
        (c % F.order d).bits
        (F.schnorrRespondBits (d, ((F.order d - β.val) % F.order d).bits, com.2,
          (c % F.order d).bits))) =
      ((F.equalPlaintextsProbFamily (n, d)).transcript (-β) (pk, ct₀, ct₁)
        (c : ZMod (F.order d))).map fun tz =>
          WordEqualPlaintextsProof.mk (F.encode d tz.1.1) (F.encode d tz.1.2)
            (c % F.order d).bits (F.encScalar d tz.2) := by
  intro ct₁
  have hc : F.equalPlaintextsEncoding.challenge (n, d) (c : ZMod (F.order d)) =
      (c % F.order d).bits := by
    simp [equalPlaintextsEncoding, Encoding.withStatement, chaumPedersenEncoding, encScalar,
      ZMod.val_natCast]
  rw [F.eval_equalPlaintextsCommitWord (n, d) (-β) (pk, ct₀, ct₁), PMF.map_comp]
  simp only [equalPlaintextsCommit, equalPlaintextsProbFamily, linearProbFamily,
    SigmaProtocol.transcript, SigmaProtocol.comap, chaumPedersenProbFamily, PMF.map_comp,
    Function.comp_def, equalPlaintextsEncoding, Encoding.withStatement,
    chaumPedersenEncoding, encodeEmbedding]
  refine congrArg (PMF.map · _) (funext fun ⟨⟨t₁, t₂⟩, r⟩ => ?_)
  simp only [Prod.map_apply, Function.Embedding.coeFn_mk, undelimit_encProd,
    dropDelimited_encProd, encScalar_sub_val_mod, ← hc]
  rw [F.schnorrRespondBits_equalPlaintexts (n, d) (-β) (pk, ct₀, ct₁) r (c : ZMod (F.order d))]
  rfl

private theorem reencryptProof_closeTo_at (n : ℕ) (d : F.Desc)
    (pk : F.Carrier d) (ct₀ : F.Carrier d × F.Carrier d) (β : ZMod (F.order d)) (c : ℕ) :
    let ct₁ : F.Carrier d × F.Carrier d := (ct₀.1 + β • F.generator d, ct₀.2 + β • pk)
    CloseTo
      ((ProbComp.eval (F.equalPlaintextsCommitWord
          ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁)))).map fun com =>
        WordEqualPlaintextsProof.mk (undelimit com.1) (dropDelimited com.1)
          (c % F.order d).bits
          (F.schnorrRespondBits (d, ((F.order d - β.val) % F.order d).bits, com.2,
            (c % F.order d).bits)))
      ((ProbComp.eval (F.equalPlaintextsSimulateWord
          ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁),
            (c % F.order d).bits))).map fun tz =>
        WordEqualPlaintextsProof.mk (undelimit tz.1) (dropDelimited tz.1)
          (c % F.order d).bits tz.2)
      (2 / 2 ^ n) := by
  intro ct₁
  have hrel : equalPlaintextsRelation (F.generator d) (-β) (pk, ct₀, ct₁) :=
    equalPlaintextsRelation_reencrypt (F.generator d) pk ct₀ β
  have hc : F.equalPlaintextsEncoding.challenge (n, d) (c : ZMod (F.order d)) =
      (c % F.order d).bits := by
    simp [equalPlaintextsEncoding, Encoding.withStatement, chaumPedersenEncoding, encScalar,
      ZMod.val_natCast]
  have hclose := (F.closeTo_transcript_equalPlaintextsProbFamily_simulator (n, d) hrel
    (c : ZMod (F.order d))).map
      (fun tz => WordEqualPlaintextsProof.mk (F.encode d tz.1.1) (F.encode d tz.1.2)
        (c % F.order d).bits (F.encScalar d tz.2))
  have hrhs :
      (ProbComp.eval (F.equalPlaintextsSimulateWord
          ((n, d), F.equalPlaintextsEncoding.statement (n, d) (pk, ct₀, ct₁),
            (c % F.order d).bits))).map (fun tz =>
          WordEqualPlaintextsProof.mk (undelimit tz.1) (dropDelimited tz.1)
            (c % F.order d).bits tz.2) =
        (ProbComp.eval (F.equalPlaintextsSimulator (n, d) (pk, ct₀, ct₁)
          (c : ZMod (F.order d)))).map fun tz =>
            WordEqualPlaintextsProof.mk (F.encode d tz.1.1) (F.encode d tz.1.2)
              (c % F.order d).bits (F.encScalar d tz.2) := by
    rw [← hc, F.eval_equalPlaintextsSimulateWord, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ⟨⟨t₁, t₂⟩, z⟩ => ?_)
    simp only [Function.comp_def, Prod.map_apply, equalPlaintextsEncoding,
      Encoding.withStatement, chaumPedersenEncoding, encodeEmbedding, Function.Embedding.coeFn_mk,
      undelimit_encProd, dropDelimited_encProd]
  rw [reencryptProof_commitWord_eq, hrhs]
  exact hclose

private theorem reencryptProof_closeTo (n : ℕ) (d : F.Desc)
    (pk : F.Carrier d) (ct₀ : F.Carrier d × F.Carrier d) (β : ZMod (F.order d)) :
    let pkW := F.encode d pk
    let ct₀W : WordElGamalCiphertext := ⟨F.encode d ct₀.1, F.encode d ct₀.2⟩
    let ct₁ : F.Carrier d × F.Carrier d := (ct₀.1 + β • F.generator d, ct₀.2 + β • pk)
    let ct₁W : WordElGamalCiphertext := ⟨F.encode d ct₁.1, F.encode d ct₁.2⟩
    CloseTo
      (ProbComp.eval (reencryptHonestProof F n d ⟨pkW, ct₀W, ct₁W⟩ (F.order d - β.val)))
      (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀W, ct₁W⟩))
      (2 / 2 ^ n) := by
  intro pkW ct₀W ct₁ ct₁W
  simp only [reencryptHonestProof, reencryptSimProof, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  exact CloseTo.bind_right _ fun c _ => reencryptProof_closeTo_at F n d pk ct₀ β c

private noncomputable def reencryptSimBody (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) (pk : F.Carrier d) (u₁ u₂ : F.Carrier d) : Game :=
  let pkW := F.encode d pk
  (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
    if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
      let ct₁ : WordElGamalCiphertext :=
        ⟨F.add (d, ct₀.v, F.encode d u₁), F.add (d, ct₀.e, F.encode d u₂)⟩
      (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩)).bind fun proof =>
        ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)
    else
      PMF.pure false

private theorem advantage_bind_sampleExp_dec_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → Game) :
    Game.advantage ((ProbComp.eval (F.sampleExp n d)).bind fun x => k x)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) ≤
      1 / 2 ^ n := by
  simpa using F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d k

private theorem reencryptReal_simHop_le (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        let pk := (α : ZMod (F.order d)) • F.generator d
        let pkW := F.encode d pk
        (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
          if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
            (ProbComp.eval (F.sampleExp n d)).bind fun β =>
              let ct₁ : WordElGamalCiphertext :=
                ⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
                  F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) • pk))⟩
              (ProbComp.eval (reencryptHonestProof F n d ⟨pkW, ct₀, ct₁⟩
                (F.order d - β % F.order d))).bind fun proof =>
                  ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)
          else
            PMF.pure false)
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleExp n d)).bind fun β =>
          reencryptSimBody F A n d ((α : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • ((α : ZMod (F.order d)) • F.generator d))) ≤
      2 / 2 ^ n := by
  have h1 :
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleExp n d)).bind fun β =>
          reencryptSimBody F A n d ((α : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • ((α : ZMod (F.order d)) • F.generator d))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun α =>
        let pk := (α : ZMod (F.order d)) • F.generator d
        let pkW := F.encode d pk
        (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
          if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
            (ProbComp.eval (F.sampleExp n d)).bind fun β =>
              let ct₁ : WordElGamalCiphertext :=
                ⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
                  F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) • pk))⟩
              (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩)).bind fun proof =>
                ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)
          else
            PMF.pure false := by
    refine congrArg (ProbComp.eval (F.sampleExp n d)).bind (funext fun α => ?_)
    dsimp only [reencryptSimBody]
    rw [PMF.bind_comm]
    refine congrArg (ProbComp.eval (A.choose n _)).bind (funext fun ⟨ct₀, state⟩ => ?_)
    by_cases hv : (F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e)) = true <;>
      simp [hv, PMF.bind_const]
  rw [h1]
  refine Game.closeTo_iff_advantage_le.mp (CloseTo.bind_right _ fun α _ =>
    CloseTo.bind_right _ fun ⟨ct₀, state⟩ _ => ?_)
  by_cases hv : (F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e)) = true
  · simp only [hv, ↓reduceIte]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨v₀, _, hv₀⟩ := F.exists_decode_eq_some_of_isElem hv.1
    obtain ⟨e₀, _, he₀⟩ := F.exists_decode_eq_some_of_isElem hv.2
    refine CloseTo.bind_right _ fun β _ => ?_
    have hct₀ : ct₀ = ⟨F.encode d v₀, F.encode d e₀⟩ := by
      cases ct₀; exact congrArg₂ WordElGamalCiphertext.mk hv₀.symm he₀.symm
    have hsub := reencryptProof_closeTo F n d ((α : ZMod (F.order d)) • F.generator d)
      (v₀, e₀) (β : ZMod (F.order d))
    dsimp only at hsub
    have hct₁ :
        (⟨F.add (d, ct₀.v, F.encode d ((β : ZMod (F.order d)) • F.generator d)),
            F.add (d, ct₀.e, F.encode d ((β : ZMod (F.order d)) •
              ((α : ZMod (F.order d)) • F.generator d)))⟩ : WordElGamalCiphertext) =
          ⟨F.encode d (v₀ + (β : ZMod (F.order d)) • F.generator d),
            F.encode d (e₀ + (β : ZMod (F.order d)) •
              ((α : ZMod (F.order d)) • F.generator d))⟩ := by
      simp [← hv₀, ← he₀, F.add_encode]
    have hval : (β : ZMod (F.order d)).val = β % F.order d := ZMod.val_natCast (n := F.order d) β
    rw [hct₀] at hct₁ ⊢
    rw [hct₁, ← hval]
    have hcoe : (((2 / 2 ^ n : ℝ≥0)) : ℝ≥0∞) = (2 : ℝ≥0∞) / 2 ^ n := by
      simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow]
    exact hcoe ▸ hsub.bind_left _
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem eval_ddhReal_reencryptSimBody (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    ProbComp.eval
      (ddhRealExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β : ZMod (F.order d) =>
        reencryptSimBody F A n d (α • F.generator d) (β • F.generator d)
          (β • (α • F.generator d)) := by
  rw [eval_ddhRealExperiment]
  refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun α =>
    congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun β => ?_))
  simp only [equalPlaintextsReencryptToDDH, reencryptSimBody, ProbComp.eval_bind,
    apply_ite ProbComp.eval, ProbComp.eval_pure, smul_smul, mul_comm]

private theorem reencryptReal_sampleExp_le (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        (ProbComp.eval (F.sampleExp n d)).bind fun β =>
          reencryptSimBody F A n d ((α : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • F.generator d)
            ((β : ZMod (F.order d)) • ((α : ZMod (F.order d)) • F.generator d)))
      (ProbComp.eval
        (ddhRealExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d))) ≤
      2 / 2 ^ n := by
  rw [eval_ddhReal_reencryptSimBody]
  have hα := F.advantage_bind_sampleExp_dec_le n d fun α =>
    (ProbComp.eval (F.sampleExp n d)).bind fun β =>
      reencryptSimBody F A n d (α • F.generator d) ((β : ZMod (F.order d)) • F.generator d)
        ((β : ZMod (F.order d)) • (α • F.generator d))
  have hβ :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
          (ProbComp.eval (F.sampleExp n d)).bind fun β =>
            reencryptSimBody F A n d (α • F.generator d) ((β : ZMod (F.order d)) • F.generator d)
              ((β : ZMod (F.order d)) • (α • F.generator d)))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β : ZMod (F.order d) =>
            reencryptSimBody F A n d (α • F.generator d) (β • F.generator d)
              (β • (α • F.generator d))) ≤
        1 / 2 ^ n :=
    Game.advantage_bind_le_nnreal _ _ _ fun α =>
      F.advantage_bind_sampleExp_dec_le n d fun β =>
        reencryptSimBody F A n d (α • F.generator d) (β • F.generator d) (β • (α • F.generator d))
  calc
    _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n :=
      (Game.advantage_triangle _ _ _).trans (add_le_add hα hβ)
    _ = 2 / 2 ^ n := by ring

private noncomputable def reencryptGuessTail (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) (pkW : List Bool) (ct₀ : WordElGamalCiphertext) (state : List Bool)
    (v₁ e₁ : ZMod (F.order d)) : Game :=
  let ct₁ : WordElGamalCiphertext :=
    ⟨F.encode d (v₁ • F.generator d), F.encode d (e₁ • F.generator d)⟩
  (ProbComp.eval (reencryptSimProof F n d ⟨pkW, ct₀, ct₁⟩)).bind fun proof =>
    ProbComp.eval (A.guess n ⟨state, d, pkW, ct₀, ct₁, proof⟩)

private theorem eval_ddhRandom_reencryptSimBody (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    ProbComp.eval
      (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
          reencryptSimBody F A n d (α • F.generator d) (v₁ • F.generator d)
            (e₁ • F.generator d) := by
  rw [eval_ddhRandomExperiment]
  refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun α =>
    congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun v₁ =>
      congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun e₁ => ?_)))
  simp only [equalPlaintextsReencryptToDDH, reencryptSimBody, ProbComp.eval_bind,
    apply_ite ProbComp.eval, ProbComp.eval_pure]

private theorem reencryptSim_ddhRandom_eq (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    ProbComp.eval
      (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
      let pkW := F.encode d (α • F.generator d)
      (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
        if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ : ZMod (F.order d) =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ : ZMod (F.order d) =>
              reencryptGuessTail F A n d pkW ct₀ state v₁ e₁
        else
          PMF.pure false := by
  rw [eval_ddhRandom_reencryptSimBody]
  refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun α => ?_)
  simp_rw [reencryptSimBody]
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))
    (ProbComp.eval (A.choose n (d, F.encode d (α • F.generator d))))]
  refine congrArg (ProbComp.eval (A.choose n _)).bind (funext fun ⟨ct₀, state⟩ => ?_)
  by_cases hv : (F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e)) = true
  · simp only [hv, ↓reduceIte]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨v₀, _, hv₀⟩ := F.exists_decode_eq_some_of_isElem hv.1
    obtain ⟨e₀, _, he₀⟩ := F.exists_decode_eq_some_of_isElem hv.2
    have hmask₁ :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
            let ct₁ : WordElGamalCiphertext :=
              ⟨F.add (d, ct₀.v, F.encode d (v₁ • F.generator d)),
                F.add (d, ct₀.e, F.encode d (e₁ • F.generator d))⟩
            (ProbComp.eval (reencryptSimProof F n d
              ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind fun proof =>
              ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
                ct₀, ct₁, proof⟩)) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
            let ct₁ : WordElGamalCiphertext :=
              ⟨F.encode d (v₁ • F.generator d),
                F.add (d, ct₀.e, F.encode d (e₁ • F.generator d))⟩
            (ProbComp.eval (reencryptSimProof F n d
              ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind fun proof =>
              ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
                ct₀, ct₁, proof⟩) := by
      refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun e₁ => ?_)
      simpa only [← hv₀, F.add_encode, add_comm v₀] using
        F.toPrimeOrderGroupFamily.uniform_smul_generator_add d v₀ fun gv =>
          let ct₁ : WordElGamalCiphertext :=
            ⟨F.encode d gv, F.add (d, ct₀.e, F.encode d (e₁ • F.generator d))⟩
          (ProbComp.eval (reencryptSimProof F n d ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind
            fun proof => ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
              ct₀, ct₁, proof⟩)
    rw [PMF.bind_comm]
    rw [hmask₁, PMF.bind_comm]
    refine congrArg (PMF.uniformOfFintype (ZMod (F.order d))).bind (funext fun v₁ => ?_)
    dsimp only [reencryptGuessTail]
    simpa only [← he₀, F.add_encode, add_comm e₀] using
      F.toPrimeOrderGroupFamily.uniform_smul_generator_add d e₀ fun ge =>
        let ct₁ : WordElGamalCiphertext := ⟨F.encode d (v₁ • F.generator d), F.encode d ge⟩
        (ProbComp.eval (reencryptSimProof F n d ⟨F.encode d (α • F.generator d), ct₀, ct₁⟩)).bind
          fun proof => ProbComp.eval (A.guess n ⟨state, d, F.encode d (α • F.generator d),
            ct₀, ct₁, proof⟩)
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

private theorem reencryptSim_sampleExp_le (A : WordEqualPlaintextsReencryptAdversary F)
    (n : ℕ) (d : F.Desc) :
    Game.advantage
      (ProbComp.eval
        (ddhRandomExperiment (F.order d) (F.generator d) (F.equalPlaintextsReencryptToDDH A n d)))
      ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        let pkW := F.encode d ((α : ZMod (F.order d)) • F.generator d)
        (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
          if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then
            (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
              (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
                reencryptGuessTail F A n d pkW ct₀ state (v₁ : ZMod (F.order d))
                  (e₁ : ZMod (F.order d))
          else
            PMF.pure false) ≤
      3 / 2 ^ n := by
  rw [F.reencryptSim_ddhRandom_eq A n d, Game.advantage_comm]
  let branchProb (pkW : List Bool) (ct₀ : WordElGamalCiphertext) (state : List Bool) : Game :=
    (ProbComp.eval (F.sampleExp n d)).bind fun v₁ =>
      (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
        reencryptGuessTail F A n d pkW ct₀ state (v₁ : ZMod (F.order d)) (e₁ : ZMod (F.order d))
  let branchUnif (pkW : List Bool) (ct₀ : WordElGamalCiphertext) (state : List Bool) : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun e₁ =>
        reencryptGuessTail F A n d pkW ct₀ state v₁ e₁
  have hα := F.advantage_bind_sampleExp_dec_le n d fun α =>
    let pkW := F.encode d (α • F.generator d)
    (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
      if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then branchProb pkW ct₀ state
      else PMF.pure false
  have hv₁e₁ :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
          let pkW := F.encode d (α • F.generator d)
          (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
            if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then branchProb pkW ct₀ state
            else PMF.pure false)
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α : ZMod (F.order d) =>
          let pkW := F.encode d (α • F.generator d)
          (ProbComp.eval (A.choose n (d, pkW))).bind fun (ct₀, state) =>
            if F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e) then branchUnif pkW ct₀ state
            else PMF.pure false) ≤
        2 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun α =>
      Game.advantage_bind_le_nnreal _ _ _ fun ⟨ct₀, state⟩ => ?_
    by_cases hv : (F.isElem (d, ct₀.v) && F.isElem (d, ct₀.e)) = true
    · simp only [hv, ↓reduceIte]
      have hv₁ := F.advantage_bind_sampleExp_dec_le n d fun v₁ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
          reencryptGuessTail F A n d (F.encode d (α • F.generator d)) ct₀ state v₁
            (e₁ : ZMod (F.order d))
      have he₁ :
          Game.advantage
            ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun v₁ =>
              (ProbComp.eval (F.sampleExp n d)).bind fun e₁ =>
                reencryptGuessTail F A n d (F.encode d (α • F.generator d)) ct₀ state v₁
                  (e₁ : ZMod (F.order d)))
            (branchUnif (F.encode d (α • F.generator d)) ct₀ state) ≤ 1 / 2 ^ n :=
        Game.advantage_bind_le_nnreal _ _ _ fun v₁ =>
          F.advantage_bind_sampleExp_dec_le n d fun e₁ =>
            reencryptGuessTail F A n d (F.encode d (α • F.generator d)) ct₀ state v₁ e₁
      exact ((Game.advantage_triangle _ _ _).trans (add_le_add hv₁ he₁)).trans_eq (by ring)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]
  calc
    _ ≤ (1 : ℝ≥0) / 2 ^ n + 2 / 2 ^ n := (Game.advantage_triangle _ _ _).trans (add_le_add hα hv₁e₁)
    _ = 3 / 2 ^ n := by ring

/-- Concrete `DDH` reduction bound for word-level ElGamal ciphertext re-encryption accompanied by
an honest fair-coin `equalPlaintexts` proof: distinguishing real re-encryption + honest proof from
an independent random ciphertext pair + simulated proof exceeds the `DDH` advantage of
`equalPlaintextsReencryptToDDH A` by at most `7 / 2 ^ n`. -/
theorem advantage_equalPlaintextsReencrypt_le_ddh (setup : ℕ → PMF F.Desc)
    (A : WordEqualPlaintextsReencryptAdversary F) (n : ℕ) :
    Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
        (F.equalPlaintextsReencryptSimGame setup A n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.equalPlaintextsReencryptToDDH A) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.equalPlaintextsReencryptToDDH A) n) +
        7 / 2 ^ n := by
  have hr :
      Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
        (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.equalPlaintextsReencryptToDDH A) n) ≤
        4 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
    exact (Game.advantage_triangle _ _ _).trans
      ((add_le_add (F.reencryptReal_simHop_le A n d) (F.reencryptReal_sampleExp_le A n d)).trans_eq
        (by ring))
  have hs :
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.equalPlaintextsReencryptToDDH A) n)
        (F.equalPlaintextsReencryptSimGame setup A n) ≤
        3 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
    exact F.reencryptSim_sampleExp_le A n d
  calc
    _ ≤ Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
          (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.equalPlaintextsReencryptToDDH A) n) +
        (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup
            (F.equalPlaintextsReencryptToDDH A) n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.equalPlaintextsReencryptToDDH A) n) +
         Game.advantage (F.toPrimeOrderGroupFamily.ddhRandomGame setup
            (F.equalPlaintextsReencryptToDDH A) n)
          (F.equalPlaintextsReencryptSimGame setup A n)) :=
      (Game.advantage_triangle _ _ _).trans
        (add_le_add le_rfl (Game.advantage_triangle _ _ _))
    _ ≤ 4 / 2 ^ n + (Game.advantage _ _ + 3 / 2 ^ n) :=
      add_le_add hr (add_le_add le_rfl hs)
    _ = _ := by ring

/-- **Re-encryption + honest-proof witness security under `DDH`:** for any decodable prime-order
group family satisfying `DDH setup`, no uniform strict-PPT adversary distinguishes a re-encrypted
ElGamal ciphertext paired with an honest fair-coin `equalPlaintexts` proof from an independent
random ciphertext pair paired with a simulated proof. -/
theorem DDH.equalPlaintextsReencrypt {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {A : WordEqualPlaintextsReencryptAdversary F} (hA : A.IsPPT) :
    Negligible fun n =>
      Game.advantage (F.equalPlaintextsReencryptRealGame setup A n)
        (F.equalPlaintextsReencryptSimGame setup A n) := by
  have hgeom : Negligible fun n : ℕ => (7 : ℝ≥0) / 2 ^ n := by
    simpa only [one_mul, div_eq_mul_inv, inv_pow, mul_comm] using
      (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).const_mul 7
  exact negligible_of_le ((hDDH _ (F.isPPT_equalPlaintextsReencryptToDDH hA)).add hgeom)
    (F.advantage_equalPlaintextsReencrypt_le_ddh setup A)

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
