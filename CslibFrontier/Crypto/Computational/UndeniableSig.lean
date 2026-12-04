/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Verifier
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
public import CslibFrontier.Crypto.Protocols.UndeniableSig
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Word-level Chaum–van Antwerpen undeniable signatures and computational security

This module lifts the fixed-group algebraic and `PMF` core of Chaum–van Antwerpen undeniable
signatures (`CslibFrontier/Crypto/Protocols/UndeniableSig.lean`) to uniform strict-PPT word-level
algorithms and asymptotic computational security over a `DecodablePrimeOrderGroupFamily`.

It is an **unregistered intermediate step** modeled after Chaum and van Antwerpen (CRYPTO 1989) and
Chaum (CRYPTO 1990), bridging the existing algebraic definitions to `PrimeOrderGroupFamily`
assumptions (`CDH`, `DDH`) and `ChaumPedersenProtocol.lean`. No primary-source section or theorem
locators were verified against either paper, no entries in `references.bib` or
`CslibFrontierResults/` are claimed, and the scope boundaries documented in
`CslibFrontier/Crypto/Protocols/UndeniableSig.lean` apply except where strengthened below:

* **Word-level algorithms:** Reuses `PrimeOrderGroupFamily.schnorrSigKeyGen` for secret/public
  keys `(pkW, skW)` and certifies `undeniableSampleElem`, `undeniableSignWord`,
  `undeniableConfirmChallenge`, `undeniableConfirmCheck`, and `undeniableDisavowCheck`.
* **Chaum–Pedersen confirmation bridge:** Instantiates `chaumPedersenProbFamily` directly on
  `(m, pk, z)` (`undeniableChaumPedersen_complete`, `undeniableChaumPedersen_sound`,
  `undeniableChaumPedersen_computationalHVZK`, and `undeniableChaumPedersen_acceptanceGame_le`).
* **Confirmation soundness & interactive unforgeability (`CDH`):** Proves 1-round
  (`≤ 1 / q + 2 / 2 ^ n`) and stateful `k`-round (`≤ (1 / q + 2 / 2 ^ n) ^ k`, unconditionally
  negligible for `k = n`) cheating-signer soundness bounds, plus random-message universal
  unforgeability `CDH.undeniableUUF` and interactive confirmation unforgeability
  `CDH.undeniableConfirmForge`.
* **Disavowal completeness and false-disavowal soundness:** Proves `0` false disavowals by an
  honest signer on valid signatures, failure probability at most `2 / q + 2 / 2 ^ n` on canonical
  forgeries, and false-disavowal soundness `≤ 1 / q + 4 / 2 ^ n` (and `(1 / q + 4 / 2 ^ n) ^ k`
  across `k` repetitions) against arbitrary two-challenge cheating signers.
* **Signature invisibility (`DDH`):** Proves single-message random-message invisibility
  (`DDH.undeniableInvis`) and poly-time batch invisibility (`DDH.undeniableBatchInvis`) directly
  under `F.toPrimeOrderGroupFamily.DDH setup` via fixed-secret `MultiDDH` rerandomization.
* **Homomorphic malleability boundary (without random-oracle hashing):** Explicitly formalizes
  additive homomorphism (`undeniableSignWord_malleable_add`) and key-multiple malleability
  (`undeniable_key_malleable`), explaining why adaptive chosen-message unforgeability and adaptive
  chosen-message invisibility fail for raw group-element messages without hashing.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordChallenge`, `WordConfirmInput`,
  `WordDisavowInput`, `WordInvisInput`, `WordBatchInvisInput`: encoded records via `enc_structure`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableSampleElem`, `undeniableSignWord`,
  `undeniableConfirmChallenge`, `undeniableConfirmCheck`, `undeniableDisavowCheck`: word-level
  algorithms.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableUUFGame`, `WordConfirmForger`,
  `WordConfirmForger.toWordCDH`, `undeniableConfirmForgeGame`, `undeniableConfirmSoundGame`,
  `undeniableConfirmMultiRun`, `undeniableDisavowHonestGame`, `undeniableDisavowSoundGame`,
  `undeniableDisavowMultiRun`, `WordInvisDistinguisher`, `undeniableInvisRealGame`,
  `undeniableInvisRandGame`, `undeniableInvisToDDH`, `WordBatchInvisDistinguisher`,
  `undeniableBatchInvisRealGame`, `undeniableBatchInvisRandGame`,
  `undeniableBatchInvisToDDH`: security games and reductions.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_undeniableSampleElem`,
  `computableInPolyTime_undeniableSignWord`, `isPPTOn_undeniableConfirmChallenge`,
  `computableInPolyTime_undeniableConfirmCheck`, `computableInPolyTime_undeniableDisavowCheck`:
  efficiency certificates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableConfirm_complete`,
  `undeniableChaumPedersen_complete`, `undeniableChaumPedersen_sound`,
  `undeniableChaumPedersen_computationalHVZK`, `undeniableChaumPedersen_acceptanceGame_le`:
  confirmation completeness, soundness, and zero knowledge.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_undeniableConfirmSound_le`,
  `succProbability_undeniableConfirmMultiSound_le`, `negligible_undeniableConfirmMultiSound`,
  `closeTo_undeniableConfirmChallenge`: confirmation soundness and challenge hiding.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.undeniableUUF`,
  `CDH.undeniableConfirmForge`: unforgeability under `CDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableDisavowHonest_valid_eq_zero`,
  `undeniableDisavowHonest_forgery_fail_le`, `succProbability_undeniableDisavowSound_le`,
  `negligible_undeniableDisavowMultiSound`: disavowal completeness and false-disavowal soundness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.undeniableInvis`,
  `DDH.undeniableBatchInvis`: single-message and batch signature invisibility under `DDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableSignWord_malleable_add`,
  `undeniable_key_malleable`: algebraic chosen-message malleability boundaries.

## References

* D. Chaum and H. van Antwerpen, "Undeniable Signatures", CRYPTO 1989.
* D. Chaum, "Zero-Knowledge Undeniable Signatures", CRYPTO 1990.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (`CDH`/`DDH`) and Section 19.5.2 (Chaum–Pedersen).
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Interactive
open Cslib.Crypto.Protocols.UndeniableSig
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Protocol structures and `enc_structure` encodings -/

/-- A Chaum–van Antwerpen verifier confirmation challenge: binary scalar blinding values
`(aBits, bBits)` modulo `q` together with the encoded group-element challenge `a • m + b • g`. -/
structure WordChallenge where
  /-- Binary scalar `a` modulo `q`. -/
  aBits : List Bool
  /-- Binary scalar `b` modulo `q`. -/
  bBits : List Bool
  /-- Encoded challenge group element `a • m + b • g`. -/
  challengeWord : List Bool
  deriving DecidableEq

/-- `enc_structure` encoding of `WordChallenge`. -/
enc_structure encWordChallenge : WordChallenge where
  aBits : encBits, bBits : encBits, challengeWord : encBits

/-- Input to the word-level Chaum–van Antwerpen confirmation verifier check. -/
structure WordConfirmInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- Encoded candidate signature `z`. -/
  sigWord : List Bool
  /-- Binary challenge scalar `a`. -/
  aBits : List Bool
  /-- Binary challenge scalar `b`. -/
  bBits : List Bool
  /-- Signer's encoded response word. -/
  respWord : List Bool

/-- `enc_structure` encoding of `WordConfirmInput`. -/
enc_structure encWordConfirmInput (F : DecodablePrimeOrderGroupFamily) : WordConfirmInput F where
  groupParameters : F.encDesc, pkWord : encBits, sigWord : encBits,
  aBits : encBits, bBits : encBits, respWord : encBits

/-- Input to the word-level Chaum–van Antwerpen 2-challenge disavowal verifier check. -/
structure WordDisavowInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- Encoded candidate signature `z`. -/
  sigWord : List Bool
  /-- First challenge scalar `a₁` in binary. -/
  ch₁aBits : List Bool
  /-- First challenge scalar `b₁` in binary. -/
  ch₁bBits : List Bool
  /-- Signer's encoded first response `d₁`. -/
  resp₁Word : List Bool
  /-- Second challenge scalar `a₂` in binary. -/
  ch₂aBits : List Bool
  /-- Second challenge scalar `b₂` in binary. -/
  ch₂bBits : List Bool
  /-- Signer's encoded second response `d₂`. -/
  resp₂Word : List Bool

/-- `enc_structure` encoding of `WordDisavowInput`. -/
enc_structure encWordDisavowInput (F : DecodablePrimeOrderGroupFamily) : WordDisavowInput F where
  groupParameters : F.encDesc, pkWord : encBits, sigWord : encBits,
  ch₁aBits : encBits, ch₁bBits : encBits, resp₁Word : encBits,
  ch₂aBits : encBits, ch₂bBits : encBits, resp₂Word : encBits

/-- Input to a word-level Chaum–van Antwerpen signature invisibility distinguisher. -/
structure WordInvisInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- Encoded challenge message `m`. -/
  msgWord : List Bool
  /-- Encoded candidate signature or random element `z`. -/
  sigWord : List Bool

/-- `enc_structure` encoding of `WordInvisInput`. -/
enc_structure encWordInvisInput (F : DecodablePrimeOrderGroupFamily) : WordInvisInput F where
  secParam : encUnary, groupParameters : F.encDesc,
  pkWord : encBits, msgWord : encBits, sigWord : encBits

/-- Input to a word-level batch invisibility distinguisher. -/
structure WordBatchInvisInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- List of encoded `(msgWord, sigWord)` pairs. -/
  pairs : List (List Bool × List Bool)

/-- `enc_structure` encoding of `WordBatchInvisInput`. -/
enc_structure encWordBatchInvisInput (F : DecodablePrimeOrderGroupFamily) :
    WordBatchInvisInput F where
  secParam : encUnary, groupParameters : F.encDesc,
  pkWord : encBits, pairs : (encList (encProd encBits encBits))

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Word-level algorithms and polynomial-time / PPT certificates -/

/-- Sample an approximately uniform encoded group element `y • g` using `sampleExp n d`. -/
@[expose] noncomputable def undeniableSampleElem (n : ℕ) (d : F.Desc) : ProbComp (List Bool) := do
  let y ← F.sampleExp n d
  return F.smul (d, y, F.encode d (F.generator d))

/-- `undeniableSampleElem` is uniform strict PPT in `(n, d)`. -/
theorem isPPTOn_undeniableSampleElem :
    IsPPTOn (encProd encUnary F.encDesc) encBits
      (fun x : ℕ × F.Desc => F.undeniableSampleElem x.1 x.2) := by
  ppt [undeniableSampleElem]

/-- Output distribution of `undeniableSampleElem n d` in terms of `(sampleExp n d : ZMod q)`. -/
theorem eval_undeniableSampleElem (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.undeniableSampleElem n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        fun y => F.encode d (y • F.generator d) := by
  rw [undeniableSampleElem, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  simp only [ProbComp.eval_pure, Function.comp_apply, F.smul_encode]

/-- Word-level Chaum–van Antwerpen signing: validates canonical group-element encoding on `mW` and
returns `some (x • m)` (`none` on malformed message words, avoiding collision with `encode d 0`). -/
@[expose] def undeniableSignWord (d : F.Desc) (skW mW : List Bool) : Option (List Bool) :=
  if F.isElem (d, mW) then some (F.smul (d, ofBits skW, mW)) else none

/-- `undeniableSignWord` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_undeniableSignWord :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.undeniableSignWord p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd encBits encBits)) (encSilentOption encBits) := by
  unfold undeniableSignWord
  have h1 : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.1)
      (encProd F.encDesc (encProd encBits encBits)) F.encDesc := by fun_prop
  have h2 : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.2.1)
      (encProd F.encDesc (encProd encBits encBits)) encBits := by fun_prop
  have h3 : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.2.2)
      (encProd F.encDesc (encProd encBits encBits)) encBits := by fun_prop
  exact (F.computableInPolyTime_isElem.comp (h1.prod h3)).ite
    ((ComputableInPolyTime.optionSome encBits).comp
      (F.toPrimeOrderGroupFamily.computableInPolyTime_smul_comp h1
        (Decoder.nat.computableInPolyTime.comp h2) h3))
    (ComputableInPolyTime.const none)

/-- On a canonical scalar `x` and canonical message `m`, `undeniableSignWord` computes the encoded
Chaum–van Antwerpen signature `sign x m = x • m`. -/
@[simp] theorem undeniableSignWord_encode (d : F.Desc) (x : ZMod (F.order d)) (m : F.Carrier d) :
    F.undeniableSignWord d (F.encScalar d x) (F.encode d m) =
      some (F.encode d (sign x m)) := by
  simp only [undeniableSignWord, F.isElem_encode, ↓reduceIte, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, Turing.MultiTapeTM.encNat_apply, ofBits_bits, F.smul_encode,
    ZMod.natCast_zmod_val, sign]

/-- Sample a Chaum–van Antwerpen confirmation/disavowal challenge `(aBits, bBits, a • m + b • g)`
using `sampleExp n d`. -/
@[expose] noncomputable def undeniableConfirmChallenge (n : ℕ) (d : F.Desc) (mW : List Bool) :
    ProbComp WordChallenge := do
  let a ← F.sampleExp n d
  let b ← F.sampleExp n d
  return ⟨(a % F.order d).bits, (b % F.order d).bits,
    F.add (d, F.smul (d, a, mW), F.smul (d, b, F.encode d (F.generator d)))⟩

/-- `undeniableConfirmChallenge` is uniform strict PPT in `(n, d, mW)`. -/
theorem isPPTOn_undeniableConfirmChallenge :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encWordChallenge
      (fun p : ℕ × F.Desc × List Bool => F.undeniableConfirmChallenge p.1 p.2.1 p.2.2) := by
  ppt [undeniableConfirmChallenge]

/-- Word-level Chaum–van Antwerpen confirmation check: validates canonical encodings for `pk`, `z`,
and `resp`, and checks `resp = a • z + b • pk`. -/
@[expose] def undeniableConfirmCheck (input : WordConfirmInput F) : Bool :=
  F.isElem (input.groupParameters, input.pkWord) &&
    F.isElem (input.groupParameters, input.sigWord) &&
    F.isElem (input.groupParameters, input.respWord) &&
    (input.respWord == F.add (input.groupParameters,
      F.smul (input.groupParameters, ofBits input.aBits, input.sigWord),
      F.smul (input.groupParameters, ofBits input.bBits, input.pkWord)))

/-- `undeniableConfirmCheck` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_undeniableConfirmCheck :
    ComputableInPolyTime F.undeniableConfirmCheck F.encWordConfirmInput encBool := by
  unfold undeniableConfirmCheck
  fun_prop

/-- Characterization of `undeniableConfirmCheck` on canonical encodings. -/
@[simp] theorem undeniableConfirmCheck_encode (d : F.Desc) (pk z resp : F.Carrier d)
    (a b : ZMod (F.order d)) :
    F.undeniableConfirmCheck ⟨d, F.encode d pk, F.encode d z, F.encScalar d a,
        F.encScalar d b, F.encode d resp⟩ =
      decide (resp = Protocols.UndeniableSig.challenge pk z a b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [undeniableConfirmCheck, F.isElem_encode, Bool.true_and,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, Turing.MultiTapeTM.encNat_apply,
    ofBits_bits, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val,
    Protocols.UndeniableSig.challenge, beq_iff_eq, (F.encode_injective d).eq_iff]

/-- Word-level Chaum–van Antwerpen disavowal check: checks canonical encodings for `pk`, `z`, `d₁`,
`d₂`, rejects expected confirmation responses `dᵢ ≠ aᵢ • z + bᵢ • pk`, and checks consistency
`a₂ • d₁ + (a₁ * b₂) • pk = a₁ • d₂ + (a₂ * b₁) • pk`. -/
@[expose] def undeniableDisavowCheck (input : WordDisavowInput F) : Bool :=
  let d := input.groupParameters
  let a₁ := ofBits input.ch₁aBits
  let b₁ := ofBits input.ch₁bBits
  let a₂ := ofBits input.ch₂aBits
  let b₂ := ofBits input.ch₂bBits
  F.isElem (d, input.pkWord) && F.isElem (d, input.sigWord) &&
    F.isElem (d, input.resp₁Word) && F.isElem (d, input.resp₂Word) &&
    (input.resp₁Word != F.add (d, F.smul (d, a₁, input.sigWord), F.smul (d, b₁, input.pkWord))) &&
    (input.resp₂Word != F.add (d, F.smul (d, a₂, input.sigWord), F.smul (d, b₂, input.pkWord))) &&
    (F.add (d, F.smul (d, a₂, input.resp₁Word), F.smul (d, a₁ * b₂, input.pkWord)) ==
      F.add (d, F.smul (d, a₁, input.resp₂Word), F.smul (d, a₂ * b₁, input.pkWord)))

/-- `undeniableDisavowCheck` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_undeniableDisavowCheck :
    ComputableInPolyTime F.undeniableDisavowCheck F.encWordDisavowInput encBool := by
  unfold undeniableDisavowCheck
  fun_prop

/-- Characterization of `undeniableDisavowCheck` on canonical encodings via `Disavows`. -/
@[simp] theorem undeniableDisavowCheck_encode (d : F.Desc) (pk z d₁ d₂ : F.Carrier d)
    (a₁ b₁ a₂ b₂ : ZMod (F.order d)) :
    F.undeniableDisavowCheck ⟨d, F.encode d pk, F.encode d z, F.encScalar d a₁,
        F.encScalar d b₁, F.encode d d₁, F.encScalar d a₂, F.encScalar d b₂, F.encode d d₂⟩ =
      decide (Disavows pk z a₁ b₁ a₂ b₂ d₁ d₂) := by
  have hcons :
      a₂ • d₁ + (a₁ * b₂) • pk = a₁ • d₂ + (a₂ * b₁) • pk ↔
        Consistent pk a₁ b₁ a₂ b₂ d₁ d₂ := by
    rw [Consistent, ← sub_eq_zero (b := a₁ • d₂ + (a₂ * b₁) • pk)]
    have halg :
        (a₂ • d₁ + (a₁ * b₂) • pk) - (a₁ • d₂ + (a₂ * b₁) • pk) =
          a₂ • (d₁ - b₁ • pk) - a₁ • (d₂ - b₂ • pk) := by
      module
    rw [halg]
    exact sub_eq_zero
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [undeniableDisavowCheck, F.isElem_encode, Bool.true_and, Bool.and_eq_true,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, Turing.MultiTapeTM.encNat_apply,
    ofBits_bits, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, Nat.cast_mul,
    Protocols.UndeniableSig.challenge, bne_iff_ne, beq_iff_eq, ne_eq,
    (F.encode_injective d).eq_iff, Disavows, hcons, and_assoc]

private theorem encScalar_natCast_eq_bits (d : F.Desc) (a : ℕ) :
    (a % F.order d).bits = F.encScalar d (a : ZMod (F.order d)) := by
  simp [PrimeOrderGroupFamily.encScalar, ZMod.val_natCast]

/-- Completeness of Chaum–van Antwerpen challenge-response confirmation on supported keys from
`schnorrSigKeyGen`, canonical messages, and honest `undeniableSignWord` signatures and replies. -/
theorem undeniableConfirm_complete (n : ℕ) (d : F.Desc) {pkW skW : List Bool}
    (hkey : (pkW, skW) ∈ (ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).support)
    (m : F.Carrier d) :
    ((ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))).bind fun ch =>
      PMF.pure <|
        match F.undeniableSignWord d skW (F.encode d m),
            F.undeniableSignWord d skW ch.challengeWord with
        | some zW, some respW =>
            F.undeniableConfirmCheck ⟨d, pkW, zW, ch.aBits, ch.bBits, respW⟩
        | _, _ => false) true = 1 := by
  simp only [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkey
  obtain ⟨α, _, hα⟩ := hkey
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hα
  have hcongr :
      (ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))).bind (fun ch =>
        PMF.pure <|
          match F.undeniableSignWord d (F.encScalar d α) (F.encode d m),
              F.undeniableSignWord d (F.encScalar d α) ch.challengeWord with
          | some zW, some respW =>
              F.undeniableConfirmCheck ⟨d, F.encode d (α • F.generator d), zW,
                ch.aBits, ch.bBits, respW⟩
          | _, _ => false) =
      (ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))).bind fun _ =>
        PMF.pure true := by
    refine PMF.bind_congr_on_support _ _ _ fun ch hch => ?_
    simp only [undeniableConfirmChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hch
    obtain ⟨a, _, b, _, rfl⟩ := hch
    have hchW : F.add (d, F.smul (d, a, F.encode d m), F.smul (d, b, F.encode d (F.generator d))) =
        F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m (a : ZMod (F.order d))
          (b : ZMod (F.order d))) := by
      simp only [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
    rw [undeniableSignWord_encode, hchW, undeniableSignWord_encode]
    dsimp only
    rw [F.encScalar_natCast_eq_bits d a, F.encScalar_natCast_eq_bits d b,
      undeniableConfirmCheck_encode, decide_eq_true (by
        simp only [Protocols.UndeniableSig.challenge, sign]; module)]
  exact (congrArg (fun p : PMF Bool => p true)
    (hcongr.trans (PMF.bind_const _ _))).trans (PMF.pure_apply_self true)

/-! ### Chaum–Pedersen interactive confirmation bridge -/

/-- The Chaum–Pedersen relation on `(m, pk, z)` with witness `x` matches `IsValid`. -/
theorem chaumPedersen_relation_iff_isValid (d : F.Desc) (pk m z : F.Carrier d) :
    (∃ x : ZMod (F.order d), x • F.generator d = pk ∧ x • m = z) ↔
      IsValid (F.order d) (F.generator d) pk m z :=
  Iff.rfl

/-- Honest Chaum–Pedersen confirmation for a valid undeniable signature `sign x m` always accepts
every supported transcript under the fair-coin prover `chaumPedersenProbFamily`. -/
theorem undeniableChaumPedersen_complete (n : ℕ) (d : F.Desc) (x : ZMod (F.order d))
    (m : F.Carrier d) (c : ZMod (F.order d)) :
    ∀ tz ∈ ((F.toPrimeOrderGroupFamily.chaumPedersenProbFamily (n, d)).transcript x
        (m, x • F.generator d, sign x m) c).support,
      (F.toPrimeOrderGroupFamily.chaumPedersenProbFamily (n, d)).Accepts
        (m, x • F.generator d, sign x m) tz.1 c tz.2 :=
  fun _ htz => F.toPrimeOrderGroupFamily.chaumPedersenProbFamily_complete (n, d) x
    (m, x • F.generator d, sign x m) ⟨rfl, rfl⟩ c _ htz

/-- Plain-model interactive soundness for Chaum–Pedersen confirmation of an undeniable signature:
any (even unbounded) cheating prover convinces the verifier on statements outside `IsValid` with
probability at most `(F.order d : ℝ≥0∞)⁻¹`. -/
theorem undeniableChaumPedersen_sound (n : ℕ) (d : F.Desc) :
    ((F.toPrimeOrderGroupFamily.chaumPedersenProbFamily (n, d)).toInteractiveVerifier).Sound
      World.plain {y : F.Carrier d × F.Carrier d × F.Carrier d |
        let (m, pk, z) := y
        IsValid (F.order d) (F.generator d) pk m z}
      Set.univ (F.order d : ℝ≥0∞)⁻¹ := by
  have hsound :=
    (F.toPrimeOrderGroupFamily.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
      (n, d)).sound Set.univ
  simpa only [ZMod.card, one_div, language, Function.swap, IsValid] using hsound

/-- Computational special HVZK for fair-coin Chaum–Pedersen confirmation of Chaum–van Antwerpen
undeniable signatures (Attack Game 20.4 / Definition 20.6) with zero acceptance error. -/
theorem undeniableChaumPedersen_computationalHVZK (setup : ℕ → PMF F.Desc) :
    ComputationalSpecialHVZK F.toPrimeOrderGroupFamily.chaumPedersenProbFamily
      (fun i x (m, pk, z) => x • F.generator i.2 = pk ∧ x • m = z)
      F.toPrimeOrderGroupFamily.chaumPedersenEncoding
      (fun i => F.encScalar i.2) (fun n => (setup n).map (n, ·))
      F.toPrimeOrderGroupFamily.chaumPedersenSimulator (fun _ => 0) :=
  F.toPrimeOrderGroupFamily.computationalSpecialHVZK_chaumPedersen setup

/-- Two-stage cheating prover soundness for fair-coin Chaum–Pedersen confirmation: on any invalid
signature `(m, pk, z)` with `¬ IsValid (F.order d) (F.generator d) pk m z`, every two-stage
`MaliciousProver` convinces the uniform Chaum–Pedersen verifier with probability at most
`(F.order d : ℝ)⁻¹ + 2 * (1 / 2 ^ n)`. -/
theorem undeniableChaumPedersen_acceptanceGame_le (n : ℕ) (d : F.Desc)
    {pk m z : F.Carrier d} (hnot : ¬ IsValid (F.order d) (F.generator d) pk m z)
    (A : MaliciousProver (ℕ × F.Desc)) :
    (Game.succProbability (acceptanceGame F.toPrimeOrderGroupFamily.chaumPedersenProbFamily
        F.toPrimeOrderGroupFamily.chaumPedersenEncoding A (n, d) (m, pk, z)
        (PMF.uniformOfFintype (ZMod (F.order d)))) : ℝ) ≤
      1 / (F.order d : ℝ) + 2 * (1 / 2 ^ n : ℝ) := by
  obtain ⟨extractWord, -, hreal⟩ :=
    F.toPrimeOrderGroupFamily.efficientSpecialSoundness_chaumPedersenProb.polyTime
  have hextr0 :
      Game.succProbability (extractionGame F.toPrimeOrderGroupFamily.chaumPedersenEncoding
        (fun i => F.encScalar i.2)
        (fun i x (u, v, w) => x • F.generator i.2 = v ∧ x • u = w)
        (knowledgeExtractor F.toPrimeOrderGroupFamily.chaumPedersenEncoding
          F.toPrimeOrderGroupFamily.schnorrSampleChallenge
          extractWord A) (n, d) (m, pk, z)) = 0 := by
    rw [Game.succProbability, extractionGame, ENNReal.toNNReal_eq_zero_iff]
    left
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro w
    have hnone : ¬ ∃ x : ZMod (F.order d), F.encScalar d x = w ∧ x • F.generator d = pk ∧
        x • m = z := fun ⟨x, _, h1, h2⟩ => hnot ⟨x, h1, h2⟩
    simp [hnone]
  have hle := le_add_sqrt_extractionGame
    F.toPrimeOrderGroupFamily.efficientSpecialSoundness_chaumPedersenProb.specialSoundness
    hreal A (n, d) (m, pk, z) (F.toPrimeOrderGroupFamily.closeTo_schnorrSampleChallenge (n, d))
  rw [hextr0] at hle
  simpa only [ZMod.card, NNReal.coe_zero, Real.sqrt_zero, add_zero,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using hle

/-! ### Confirmation soundness against arbitrary cheating signers -/

/-- One-round Chaum–van Antwerpen confirmation game against a cheating signer `D` on `(m, x, zW)`:
the verifier samples `ch ← undeniableConfirmChallenge n d (encode d m)` and tests whether `D`'s
response satisfies `undeniableConfirmCheck`. -/
@[expose] noncomputable def undeniableConfirmSoundGame (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (zW : List Bool) (D : F.Desc × List Bool → ProbComp (List Bool)) :
    Game := do
  let ch ← ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))
  let respW ← ProbComp.eval (D (d, ch.challengeWord))
  return F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
    ch.aBits, ch.bBits, respW⟩

private theorem undeniableConfirmCheck_fixed_a_le (d : F.Desc) (μ x : ZMod (F.order d))
    {z : F.Carrier d} (hz : z ≠ sign x (μ • F.generator d)) (u : ZMod (F.order d))
    (respW : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      PMF.pure (F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d z,
        F.encScalar d a, F.encScalar d (u - a * μ), respW⟩)) true ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  by_cases hresp : F.isElem (d, respW) = true
  · obtain ⟨r, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hresp
    have hδ : z - sign x (μ • F.generator d) ≠ 0 := sub_ne_zero.mpr hz
    have hinj : ∀ (a : ZMod (F.order d)) (_ : F.undeniableConfirmCheck ⟨d,
          F.encode d (x • F.generator d), F.encode d z, F.encScalar d a, F.encScalar d (u - a * μ),
          F.encode d r⟩ = true)
        (a' : ZMod (F.order d)) (_ : F.undeniableConfirmCheck ⟨d,
          F.encode d (x • F.generator d), F.encode d z,
          F.encScalar d a', F.encScalar d (u - a' * μ), F.encode d r⟩ = true),
        a = a' := by
      intro a h1 a' h2
      simp only [undeniableConfirmCheck_encode, decide_eq_true_eq] at h1 h2
      have hdecomp (t : ZMod (F.order d)) :
          Protocols.UndeniableSig.challenge (x • F.generator d) z t (u - t * μ) =
            t • (z - sign x (μ • F.generator d)) + (u * x) • F.generator d := by
        simp only [Protocols.UndeniableSig.challenge, sign]
        module
      rw [hdecomp a] at h1
      rw [hdecomp a'] at h2
      exact smul_left_injective (ZMod (F.order d)) hδ (add_right_cancel (h1.symm.trans h2))
    simpa only [ZMod.card] using PMF.uniformOfFintype_bind_pure_apply_true_le
      (E := fun a : ZMod (F.order d) => F.undeniableConfirmCheck ⟨d,
        F.encode d (x • F.generator d), F.encode d z, F.encScalar d a, F.encScalar d (u - a * μ),
        F.encode d r⟩)
      hinj
  · have hfalse : F.isElem (d, respW) = false := Bool.eq_false_iff.mpr hresp
    simp [undeniableConfirmCheck, hfalse]

private theorem undeniableConfirmSound_ideal_le (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (hz : zW ≠ F.encode d (sign x m))
    (D : F.Desc × List Bool → ProbComp (List Bool)) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (ProbComp.eval (D (d, F.encode d
          (Protocols.UndeniableSig.challenge (F.generator d) m a b)))).map fun respW =>
          F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
            F.encScalar d a, F.encScalar d b, respW⟩) true ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  by_cases helem : F.isElem (d, zW) = true
  · obtain ⟨z, _, rfl⟩ := F.exists_decode_eq_some_of_isElem helem
    have hz' : z ≠ sign x m := fun h => hz (congrArg (F.encode d) h)
    obtain ⟨μ, rfl⟩ := F.smul_generator_surjective d m
    have hshift :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
            (ProbComp.eval (D (d, F.encode d
              (Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a b)))).map
                fun respW =>
              F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d z,
                F.encScalar d a, F.encScalar d b, respW⟩) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
          (ProbComp.eval (D (d, F.encode d (u • F.generator d)))).bind fun respW =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
              PMF.pure (F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d z,
                F.encScalar d a, F.encScalar d (u - a * μ), respW⟩) := by
      have hsub (a : ZMod (F.order d)) :
          (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun b =>
            (ProbComp.eval (D (d, F.encode d
              (Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a b)))).map
                fun respW =>
              F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d z,
                F.encScalar d a, F.encScalar d b, respW⟩) =
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
            (ProbComp.eval (D (d, F.encode d (u • F.generator d)))).map fun respW =>
              F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d z,
                F.encScalar d a, F.encScalar d (u - a * μ), respW⟩ := by
        rw [← Probability.PMF.uniformOfFintype_bind_sub_right (a * μ)]
        refine congrArg _ (funext fun u => ?_)
        have hchal : Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d)
            a (u - a * μ) = u • F.generator d := by
          simp only [Protocols.UndeniableSig.challenge]
          module
        rw [hchal]
      simp_rw [hsub]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun u => ?_)
      rw [PMF.bind_comm]
      rfl
    rw [hshift]
    exact PMF.bind_apply_le_on_support _ fun u _ =>
      PMF.bind_apply_le_on_support _ fun respW _ =>
        F.undeniableConfirmCheck_fixed_a_le d μ x hz' u respW
  · have hfalse : F.isElem (d, zW) = false := Bool.eq_false_iff.mpr helem
    simp [undeniableConfirmCheck, hfalse]

private theorem undeniableConfirmSoundGame_eq_sampleExp (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (zW : List Bool) (D : F.Desc × List Bool → ProbComp (List Bool)) :
    F.undeniableConfirmSoundGame n d m x zW D =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          (ProbComp.eval (D (d, F.encode d
            (Protocols.UndeniableSig.challenge (F.generator d) m
              (a : ZMod (F.order d)) (b : ZMod (F.order d)))))).map fun respW =>
            F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
              F.encScalar d (a : ZMod (F.order d)), F.encScalar d (b : ZMod (F.order d)),
              respW⟩ := by
  simp only [undeniableConfirmSoundGame, undeniableConfirmChallenge, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [F.encScalar_natCast_eq_bits d a, F.encScalar_natCast_eq_bits d b]
  have hchW : F.add (d, F.smul (d, a, F.encode d m),
      F.smul (d, b, F.encode d (F.generator d))) =
      F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
        (a : ZMod (F.order d)) (b : ZMod (F.order d))) := by
    simp only [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
  rw [hchW]
  rfl

/-- For any canonical message `m`, key `x`, forged candidate `zW ≠ encode d (sign x m)`, and any
(even computationally unbounded) signer `D`, one Chaum–van Antwerpen confirmation round accepts with
probability at most `(F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n`. -/
theorem succProbability_undeniableConfirmSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (hz : zW ≠ F.encode d (sign x m))
    (D : F.Desc × List Bool → ProbComp (List Bool)) :
    Game.succProbability (F.undeniableConfirmSoundGame n d m x zW D) ≤
      (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  let exactGame : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        (ProbComp.eval (D (d, F.encode d
          (Protocols.UndeniableSig.challenge (F.generator d) m a b)))).map fun respW =>
          F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
            F.encScalar d a, F.encScalar d b, respW⟩
  have hadv : Game.advantage (F.undeniableConfirmSoundGame n d m x zW D) exactGame ≤ 2 / 2 ^ n := by
    rw [F.undeniableConfirmSoundGame_eq_sampleExp]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d
      (fun a b => (ProbComp.eval (D (d, F.encode d
        (Protocols.UndeniableSig.challenge (F.generator d) m a b)))).map fun respW =>
        F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
          F.encScalar d a, F.encScalar d b, respW⟩)
  have hexact : Game.succProbability exactGame ≤ (F.order d : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv]
    refine ENNReal.toNNReal_mono
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) ?_
    exact F.undeniableConfirmSound_ideal_le d m x hz D
  exact (Game.succProbability_le_add_of_advantage_le hadv).trans (add_le_add hexact le_rfl)

/-- Sequential `k`-round adaptive stateful confirmation protocol against a cheating signer `D`
returning `(respW, nextState)`. Stops with `false` on the first rejected exchange. -/
@[expose] noncomputable def undeniableConfirmMultiRun (n : ℕ) (d : F.Desc) (pkW mW zW : List Bool)
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    ℕ → List Bool → ProbComp Bool
  | 0, _ => pure true
  | k + 1, st => do
      let ch ← F.undeniableConfirmChallenge n d mW
      let res ← D (d, st, ch.challengeWord)
      if F.undeniableConfirmCheck ⟨d, pkW, zW, ch.aBits, ch.bBits, res.1⟩ then
        undeniableConfirmMultiRun n d pkW mW zW D k res.2
      else
        pure false

/-- Against any stateful cheating signer `D` (even computationally unbounded), passing `k`
sequential confirmation exchanges on a forged `zW ≠ encode d (sign x m)` occurs with probability at
most `((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ k`. -/
theorem succProbability_undeniableConfirmMultiSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (hz : zW ≠ F.encode d (sign x m))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (k : ℕ) (st : List Bool) :
    Game.succProbability
        (ProbComp.eval (F.undeniableConfirmMultiRun n d
          (F.encode d (x • F.generator d)) (F.encode d m) zW D k st)) ≤
      ((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ k := by
  induction k generalizing st with
  | zero =>
      simp [undeniableConfirmMultiRun, ProbComp.eval_pure, Game.succProbability]
  | succ k ih =>
      let p : ℝ≥0 := (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n
      have hstep :
          Game.succProbability (F.undeniableConfirmSoundGame n d m x zW
              fun (d', cW) => Prod.fst <$> D (d', st, cW)) ≤ p :=
        F.succProbability_undeniableConfirmSound_le n d m x hz _
      have htrue_le :
          (ProbComp.eval (F.undeniableConfirmMultiRun n d
            (F.encode d (x • F.generator d)) (F.encode d m) zW D (k + 1) st)) true ≤
            (F.undeniableConfirmSoundGame n d m x zW
              fun (d', cW) => Prod.fst <$> D (d', st, cW)) true * (p : ℝ≥0∞) ^ k := by
        simp only [undeniableConfirmMultiRun, undeniableConfirmSoundGame, ProbComp.eval_bind,
          ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
          Function.comp_def]
        simp only [PMF.bind_apply]
        conv_rhs => rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun ch => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        conv_rhs => rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun res => ?_
        by_cases hchk : F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
            ch.aBits, ch.bBits, res.1⟩ = true
        · simp only [hchk, ↓reduceIte, PMF.pure_apply_self, mul_one]
          have hih := ENNReal.coe_le_coe.mpr (ih res.2)
          rw [Game.coe_succProbability_ennreal, ENNReal.coe_pow] at hih
          exact mul_le_mul_of_nonneg_left hih zero_le
        · have hf : F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
              ch.aBits, ch.bBits, res.1⟩ = false := Bool.eq_false_iff.mpr hchk
          simp [hf, ProbComp.eval_pure]
      have hres := (ENNReal.toNNReal_mono (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) htrue_le).trans_eq
        (by rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe])
      exact hres.trans (by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hstep (pow_nonneg p.coe_nonneg _))

/-- Over `n` sequential confirmation exchanges, every stateful cheating signer fails with
unconditionally negligible probability (at most `(3 / 4) ^ n` for all `n ≥ 3`). -/
theorem negligible_undeniableConfirmMultiSound (d : ℕ → F.Desc)
    (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (zW : ℕ → List Bool) (hz : ∀ n, zW n ≠ F.encode (d n) (sign (x n) (m n)))
    (D : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (st : ℕ → List Bool) :
    Negligible fun n => Game.succProbability (ProbComp.eval
      (F.undeniableConfirmMultiRun n (d n) (F.encode (d n) (x n • F.generator (d n)))
        (F.encode (d n) (m n)) (zW n) (D n) n (st n))) := by
  have hgeom : Negligible fun n => ((3 / 4 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num)
  refine negligible_of_eventually_le hgeom ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hle := F.succProbability_undeniableConfirmMultiSound_le n (d n) (m n) (x n) (hz n)
    (D n) n (st n)
  refine hle.trans (pow_le_pow_left' ?_ n)
  have hq : (2 : ℝ≥0) ≤ F.order (d n) := by exact_mod_cast (F.prime_order (d n)).two_le
  have hinv : (F.order (d n) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hq
  have h2n : (2 : ℝ≥0) / 2 ^ n ≤ 1 / 4 := by
    have hpowN : (8 : ℕ) ≤ 2 ^ n :=
      (by norm_num : (8 : ℕ) = 2 ^ 3) ▸ Nat.pow_le_pow_right (by norm_num) hn
    have hpow : (8 : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast hpowN
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 : ℝ≥0) * 4 = 8 := by ext; norm_num
      _ ≤ 1 * 2 ^ n := by simpa using hpow
  exact (add_le_add hinv h2n).trans_eq (by ext; norm_num)

/-! ### Challenge hiding -/

/-- The challenge word generated by `undeniableConfirmChallenge n d (encode d m)` is within
statistical distance `2 / 2 ^ n` of a uniform group element `u • g`, independent of `a`. -/
theorem closeTo_undeniableConfirmChallenge (n : ℕ) (d : F.Desc) (m : F.Carrier d) :
    CloseTo ((ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))).map
        WordChallenge.challengeWord)
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun u => F.encode d (u • F.generator d))
      (2 / 2 ^ n : ℝ≥0) := by
  obtain ⟨μ, rfl⟩ := F.smul_generator_surjective d m
  have hev :
      (ProbComp.eval (F.undeniableConfirmChallenge n d
          (F.encode d (μ • F.generator d)))).map WordChallenge.challengeWord =
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun a =>
          ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
            fun b => F.encode d (Protocols.UndeniableSig.challenge (F.generator d)
              (μ • F.generator d) a b) := by
    simp only [undeniableConfirmChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def,
      F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
    refine congrArg _ (funext fun a => ?_)
    rw [← PMF.bind_pure_comp, PMF.bind_map]
    rfl
  rw [hev]
  have hone :
      CloseTo ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
        (PMF.uniformOfFintype (ZMod (F.order d))) (1 / 2 ^ n : ℝ≥0) :=
    (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp n d).symm
  have hbind := CloseTo.bind hone fun a _ => hone.map
    (fun b => F.encode d (Protocols.UndeniableSig.challenge (F.generator d)
      (μ • F.generator d) a b))
  have hideal :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun b =>
          F.encode d (Protocols.UndeniableSig.challenge (F.generator d)
            (μ • F.generator d) a b)) =
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun u => F.encode d (u • F.generator d) := by
    have hconst (a : ZMod (F.order d)) :
        ((PMF.uniformOfFintype (ZMod (F.order d))).map fun b =>
          F.encode d (Protocols.UndeniableSig.challenge (F.generator d)
            (μ • F.generator d) a b)) =
          (PMF.uniformOfFintype (ZMod (F.order d))).map
            fun u => F.encode d (u • F.generator d) := by
      have hcomp :
          (PMF.uniformOfFintype (ZMod (F.order d))).map (fun b =>
            F.encode d (Protocols.UndeniableSig.challenge (F.generator d)
              (μ • F.generator d) a b)) =
          ((PMF.uniformOfFintype (ZMod (F.order d))).map fun b =>
            Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a b).map
              (F.encode d) := by
        rw [PMF.map_comp]
        rfl
      rw [hcomp, Protocols.UndeniableSig.map_challenge, PMF.map_comp]
      rfl
    simp_rw [hconst, PMF.bind_const]
  rw [hideal] at hbind
  refine hbind.mono (le_of_eq ?_)
  rw [← ENNReal.coe_add, ENNReal.coe_inj, one_div, ← two_mul, div_eq_mul_inv]

/-! ### Unforgeability under `CDH` (`UUF-NMA` and interactive confirmation unforgeability) -/

private theorem isElem_and_some_beq_sign (d : F.Desc) (x : ZMod (F.order d))
    (m : F.Carrier d) (zW : List Bool) :
    (F.isElem (d, zW) && (some zW == F.undeniableSignWord d (F.encScalar d x) (F.encode d m))) =
      decide (zW = F.encode d (sign x m)) := by
  rw [undeniableSignWord_encode]
  by_cases he : zW = F.encode d (sign x m)
  · rw [he, F.isElem_encode]; simp
  · simp [Bool.beq_eq_decide_eq, he]

/-- Random-message universal unforgeability game (`UUF-NMA`) for word-level Chaum–van Antwerpen
signatures: draw `d ← setup n`, keypair `(pkW, skW) ← schnorrSigKeyGen n d`, and random target
message `mW ← undeniableSampleElem n d`, run `A n (d, pkW, mW)`, and accept iff `zW` is a canonical
group element matching `undeniableSignWord d skW mW`. -/
@[expose] noncomputable def undeniableUUFGame (setup : ℕ → PMF F.Desc)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let mW ← ProbComp.eval (F.undeniableSampleElem n d)
    let zW ← ProbComp.eval (A n (d, key.1, mW))
    return F.isElem (d, zW) && (some zW == F.undeniableSignWord d key.2 mW)

/-- Concrete `2 / 2 ^ n` closeness bound reducing `undeniableUUFGame` to `cdhWordGame`. -/
theorem succProbability_undeniableUUFGame_le (setup : ℕ → PMF F.Desc)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (F.undeniableUUFGame setup A n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A n) + 2 / 2 ^ n := by
  have hrew (d : F.Desc) :
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
        (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
          (ProbComp.eval (A n (d, key.1, mW))).bind fun zW =>
            PMF.pure (F.isElem (d, zW) && (some zW == F.undeniableSignWord d key.2 mW))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (F.sampleExp n d)).bind fun y =>
          (ProbComp.eval (A n (d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
            F.encode d ((y : ZMod (F.order d)) • F.generator d)))).bind fun zW =>
            PMF.pure (decide (zW = F.encode d
              (((x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d))) := by
    simp only [PrimeOrderGroupFamily.schnorrSigKeyGen, undeniableSampleElem, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, F.smul_encode]
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
    refine congrArg _ (funext fun zW => ?_)
    rw [F.encScalar_natCast_eq_bits d x, F.isElem_and_some_beq_sign, sign, smul_smul]
  have hadv : Game.advantage (F.undeniableUUFGame setup A n)
      (F.toPrimeOrderGroupFamily.cdhWordGame setup A n) ≤ 2 / 2 ^ n := by
    unfold undeniableUUFGame PrimeOrderGroupFamily.cdhWordGame Game.withSetup
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pmf_norm]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    rw [hrew d]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun α β =>
      (ProbComp.eval (A n (d, F.encode d (α • F.generator d),
        F.encode d (β • F.generator d)))).bind
        fun zW => PMF.pure (decide (zW = F.encode d ((α * β) • F.generator d)))
  exact Game.succProbability_le_add_of_advantage_le hadv

/-- **Random-message universal unforgeability (`UUF-NMA`) under `CDH`:** for every setup law
satisfying `F.toPrimeOrderGroupFamily.CDH setup`, every uniform strict PPT adversary succeeds in
`undeniableUUFGame` with negligible probability. -/
theorem CDH.undeniableUUF {setup : ℕ → PMF F.Desc} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool))
    (hA : IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits (fun x => A x.1 x.2)) :
    Negligible fun n => Game.succProbability (F.undeniableUUFGame setup A n) := by
  have hword : Negligible fun n =>
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A n) :=
    (F.cdh_iff_encoded setup).mp hCDH A hA
  negligible using F.succProbability_undeniableUUFGame_le setup A

/-- Two-stage PPT forger against interactive Chaum–van Antwerpen confirmation: first outputs a
candidate signature and state `(zW, stW)` given `(pkW, mW)`, then answers a confirmation challenge
`cW` from `stW`. -/
structure WordConfirmForger (F : DecodablePrimeOrderGroupFamily) where
  /-- Stage 1: output candidate `(sigWord, stateWord)`. -/
  forge : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)
  /-- Stage 2: respond to a confirmation challenge `cW` using `stateWord`. -/
  respond : ℕ → List Bool × List Bool → ProbComp (List Bool)

/-- A `WordConfirmForger` is PPT when both stages are uniform strict PPT. -/
@[expose] def WordConfirmForger.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (A : WordConfirmForger F) : Prop :=
  IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput (encProd encBits encBits)
      (fun x => A.forge x.1 x.2) ∧
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun x => A.respond x.1 x.2)

/-- Extract the stage-1 candidate signature as a standalone word-level CDH adversary. -/
@[expose] noncomputable def WordConfirmForger.toWordCDH {F : DecodablePrimeOrderGroupFamily}
    (A : WordConfirmForger F) : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun n x => Prod.fst <$> A.forge n x

/-- `WordConfirmForger.toWordCDH` is uniform strict PPT whenever `A` is PPT. -/
theorem WordConfirmForger.isPPT_toWordCDH {F : DecodablePrimeOrderGroupFamily}
    {A : WordConfirmForger F} (hA : A.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => A.toWordCDH x.1 x.2) :=
  hA.1.map (ComputableInPolyTime.fst encBits encBits)

/-- Interactive confirmation unforgeability game: `A` gets `(pkW, mW)` sampled from
`schnorrSigKeyGen` and `undeniableSampleElem`, outputs `(zW, stW)`, and passes one Chaum–van
Antwerpen confirmation challenge. -/
@[expose] noncomputable def undeniableConfirmForgeGame (setup : ℕ → PMF F.Desc)
    (A : WordConfirmForger F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let mW ← ProbComp.eval (F.undeniableSampleElem n d)
    let fs ← ProbComp.eval (A.forge n (d, key.1, mW))
    let ch ← ProbComp.eval (F.undeniableConfirmChallenge n d mW)
    let respW ← ProbComp.eval (A.respond n (fs.2, ch.challengeWord))
    return F.undeniableConfirmCheck ⟨d, key.1, fs.1, ch.aBits, ch.bBits, respW⟩

private theorem bind_apply_le_add_const {α : Type} (μ : PMF α) (f g : α → Game) (c : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + c) :
    (μ.bind f) true ≤ (μ.bind g) true + c := by
  simp only [PMF.bind_apply]
  calc ∑' a, μ a * f a true
      ≤ ∑' a, (μ a * g a true + μ a * c) := by
          refine tsum_le_tsum fun a => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (h a) zero_le
    _ = (∑' a, μ a * g a true) + (∑' a, μ a * c) := tsum_add
    _ = (∑' a, μ a * g a true) + c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem bind_apply_le_bind_add_err {α : Type} (μ : PMF α) (f g : α → Game)
    (c : α → ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + c a) :
    (μ.bind f) true ≤ (μ.bind g) true + ∑' a, μ a * c a := by
  simp only [PMF.bind_apply]
  calc ∑' a, μ a * f a true
      ≤ ∑' a, (μ a * g a true + μ a * c a) := by
          refine tsum_le_tsum fun a => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (h a) zero_le
    _ = (∑' a, μ a * g a true) + ∑' a, μ a * c a := tsum_add

private theorem undeniableConfirmForgeGame_pointwise_le (n : ℕ) (d : F.Desc)
    (A : WordConfirmForger F) (x y : ℕ) (fs : List Bool × List Bool) :
    ((ProbComp.eval (F.undeniableConfirmChallenge n d
      (F.encode d ((y : ZMod (F.order d)) • F.generator d)))).bind fun ch =>
        (ProbComp.eval (A.respond n (fs.2, ch.challengeWord))).map fun respW =>
          F.undeniableConfirmCheck ⟨d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
            fs.1, ch.aBits, ch.bBits, respW⟩) true ≤
      PMF.pure (decide (fs.1 = F.encode d (sign (x : ZMod (F.order d))
        ((y : ZMod (F.order d)) • F.generator d)))) true +
        ((F.order d : ℝ≥0∞)⁻¹ + (2 / 2 ^ n : ℝ≥0)) := by
  by_cases heq : fs.1 = F.encode d (sign (x : ZMod (F.order d))
      ((y : ZMod (F.order d)) • F.generator d))
  · simp only [heq, decide_true, PMF.pure_apply_self]
    exact (PMF.coe_le_one _ _).trans le_self_add
  · simp only [heq, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
    have hsound := ENNReal.coe_le_coe.mpr (F.succProbability_undeniableConfirmSound_le n d
      ((y : ZMod (F.order d)) • F.generator d) (x : ZMod (F.order d)) heq
      fun p => A.respond n (fs.2, p.2))
    rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_inv
      (by exact_mod_cast (F.prime_order d).ne_zero), ENNReal.coe_natCast] at hsound
    unfold undeniableConfirmSoundGame at hsound
    simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
      Function.comp_def] using hsound

private theorem undeniableConfirmForgeGame_fixed_true_le (n : ℕ) (d : F.Desc)
    (A : WordConfirmForger F) :
    ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
      (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
        (ProbComp.eval (A.forge n (d, key.1, mW))).bind fun fs =>
          (ProbComp.eval (F.undeniableConfirmChallenge n d mW)).bind fun ch =>
            (ProbComp.eval (A.respond n (fs.2, ch.challengeWord))).map fun respW =>
              F.undeniableConfirmCheck ⟨d, key.1, fs.1, ch.aBits, ch.bBits, respW⟩) true ≤
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
        (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
          (ProbComp.eval (A.toWordCDH n (d, key.1, mW))).map fun zW =>
            F.isElem (d, zW) && (some zW == F.undeniableSignWord d key.2 mW)) true +
        ((F.order d : ℝ≥0∞)⁻¹ + (2 / 2 ^ n : ℝ≥0)) := by
  have hrew1 :
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
        (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
          (ProbComp.eval (A.forge n (d, key.1, mW))).bind fun fs =>
            (ProbComp.eval (F.undeniableConfirmChallenge n d mW)).bind fun ch =>
              (ProbComp.eval (A.respond n (fs.2, ch.challengeWord))).map fun respW =>
                F.undeniableConfirmCheck ⟨d, key.1, fs.1, ch.aBits, ch.bBits, respW⟩) =
      (ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (F.sampleExp n d)).bind fun y =>
          (ProbComp.eval (A.forge n (d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
            F.encode d ((y : ZMod (F.order d)) • F.generator d)))).bind fun fs =>
            (ProbComp.eval (F.undeniableConfirmChallenge n d
              (F.encode d ((y : ZMod (F.order d)) • F.generator d)))).bind fun ch =>
              (ProbComp.eval (A.respond n (fs.2, ch.challengeWord))).map fun respW =>
                F.undeniableConfirmCheck ⟨d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
                  fs.1, ch.aBits, ch.bBits, respW⟩ := by
    simp only [PrimeOrderGroupFamily.schnorrSigKeyGen, undeniableSampleElem, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, F.smul_encode]
  have hrew2 :
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
        (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
          (ProbComp.eval (A.toWordCDH n (d, key.1, mW))).map fun zW =>
            F.isElem (d, zW) && (some zW == F.undeniableSignWord d key.2 mW)) =
      (ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (F.sampleExp n d)).bind fun y =>
          (ProbComp.eval (A.forge n (d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
            F.encode d ((y : ZMod (F.order d)) • F.generator d)))).bind fun fs =>
            PMF.pure (decide (fs.1 = F.encode d (sign (x : ZMod (F.order d))
              ((y : ZMod (F.order d)) • F.generator d)))) := by
    simp only [WordConfirmForger.toWordCDH, PrimeOrderGroupFamily.schnorrSigKeyGen,
      undeniableSampleElem, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def, F.smul_encode]
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
    refine congrArg _ (funext fun fs => ?_)
    rw [F.encScalar_natCast_eq_bits d x, F.isElem_and_some_beq_sign]
  rw [hrew1, hrew2]
  exact bind_apply_le_add_const _ _ _ _ fun x =>
    bind_apply_le_add_const _ _ _ _ fun y =>
      bind_apply_le_add_const _ _ _ _ fun fs =>
        F.undeniableConfirmForgeGame_pointwise_le n d A x y fs

/-- Concrete bound reducing interactive confirmation unforgeability to `cdhWordGame`. -/
theorem succProbability_undeniableConfirmForgeGame_le (setup : ℕ → PMF F.Desc)
    (A : WordConfirmForger F) (n : ℕ) :
    Game.succProbability (F.undeniableConfirmForgeGame setup A n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n := by
  have hsum :
      (F.undeniableConfirmForgeGame setup A n) true ≤
        (F.undeniableUUFGame setup A.toWordCDH n) true +
          ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹) + (2 / 2 ^ n : ℝ≥0)) := by
    have hle := bind_apply_le_bind_add_err (setup n) _ _
      (fun d => (F.order d : ℝ≥0∞)⁻¹ + (2 / 2 ^ n : ℝ≥0))
      fun d => by
        simpa only [undeniableConfirmForgeGame, undeniableUUFGame, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, PMF.bind_pure_comp] using
          F.undeniableConfirmForgeGame_fixed_true_le n d A
    refine hle.trans_eq ?_
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rfl
  have hord_top : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
        ≤ ∑' d, setup n d * 1 := tsum_le_tsum fun d =>
            mul_le_mul_of_nonneg_left (ENNReal.inv_le_one.mpr
              (by exact_mod_cast (F.prime_order d).one_lt.le)) zero_le
      _ = 1 := by simp
  have hnn := (ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
    ENNReal.add_ne_top.mpr ⟨hord_top, ENNReal.coe_ne_top⟩⟩) hsum).trans_eq
    (by
      rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨hord_top, ENNReal.coe_ne_top⟩),
        ENNReal.toNNReal_add hord_top ENNReal.coe_ne_top, ENNReal.toNNReal_coe])
  have huuf := F.succProbability_undeniableUUFGame_le setup A.toWordCDH n
  calc Game.succProbability (F.undeniableConfirmForgeGame setup A n)
      ≤ Game.succProbability (F.undeniableUUFGame setup A.toWordCDH n) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n := by
          simpa [Game.succProbability, add_assoc] using hnn
    _ ≤ (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
          2 / 2 ^ n) + (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n := by
          gcongr
    _ = Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n := by
          ring

/-- **Interactive confirmation unforgeability under `CDH`:** under `CDH setup`, no uniform strict
PPT two-stage forger `WordConfirmForger` can output a candidate signature on a random message and
pass Chaum–van Antwerpen confirmation. -/
theorem CDH.undeniableConfirmForge {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (A : WordConfirmForger F) (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.undeniableConfirmForgeGame setup A n) := by
  have hword : Negligible fun n =>
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) :=
    (F.cdh_iff_encoded setup).mp hCDH A.toWordCDH (WordConfirmForger.isPPT_toWordCDH hA)
  have hord := hCDH.negligible_expected_inv_order
  negligible using F.succProbability_undeniableConfirmForgeGame_le setup A

/-! ### Disavowal completeness and false-disavowal soundness -/

/-- Honest two-challenge disavowal experiment on `(d, m, x, zW)`: the verifier samples two
independent challenges via `undeniableConfirmChallenge`, the honest signer answers with
`undeniableSignWord`, and the verifier runs `undeniableDisavowCheck`. -/
@[expose] noncomputable def undeniableDisavowHonestGame (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (zW : List Bool) : Game := do
  let ch₁ ← ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))
  let ch₂ ← ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))
  match F.undeniableSignWord d (F.encScalar d x) ch₁.challengeWord,
      F.undeniableSignWord d (F.encScalar d x) ch₂.challengeWord with
  | some d₁W, some d₂W =>
      return F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d), zW,
        ch₁.aBits, ch₁.bBits, d₁W, ch₂.aBits, ch₂.bBits, d₂W⟩
  | _, _ => return false

/-- An honest signer never disavows a valid signature `encode d (sign x m)`. -/
theorem undeniableDisavowHonest_valid_eq_zero (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) :
    Game.succProbability (F.undeniableDisavowHonestGame n d m x (F.encode d (sign x m))) = 0 := by
  rw [Game.succProbability, ENNReal.toNNReal_eq_zero_iff]
  left
  rw [undeniableDisavowHonestGame]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro ch₁
  rcases eq_or_ne (ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m)) ch₁) 0 with
      h0 | hne
  · simp [h0]
  · refine mul_eq_zero_of_right _ ?_
    rw [← PMF.mem_support_iff] at hne
    simp only [undeniableConfirmChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hne
    obtain ⟨a₁, _, b₁, _, rfl⟩ := hne
    have hch₁ : F.add (d, F.smul (d, a₁, F.encode d m),
        F.smul (d, b₁, F.encode d (F.generator d))) =
        F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
          (a₁ : ZMod (F.order d)) (b₁ : ZMod (F.order d))) := by
      simp [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro ch₂
    rcases eq_or_ne (ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m)) ch₂) 0 with
        h0' | hne'
    · simp [h0']
    · refine mul_eq_zero_of_right _ ?_
      rw [← PMF.mem_support_iff] at hne'
      simp only [undeniableConfirmChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hne'
      obtain ⟨a₂, _, b₂, _, rfl⟩ := hne'
      have hch₂ : F.add (d, F.smul (d, a₂, F.encode d m),
          F.smul (d, b₂, F.encode d (F.generator d))) =
          F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
            (a₂ : ZMod (F.order d)) (b₂ : ZMod (F.order d))) := by
        simp [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
      rw [hch₁, hch₂, undeniableSignWord_encode, undeniableSignWord_encode]
      dsimp only
      simp [F.encScalar_natCast_eq_bits, undeniableDisavowCheck_encode, disavows_sign_iff]

private theorem undeniableDisavowHonest_eq_sampleExp (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {z : F.Carrier d} (hz : z ≠ sign x m) :
    F.undeniableDisavowHonestGame n d m x (F.encode d z) =
      (ProbComp.eval (F.sampleExp n d)).bind fun a₁ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun _ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
            (ProbComp.eval (F.sampleExp n d)).bind fun _ =>
              PMF.pure (decide ((a₁ : ZMod (F.order d)) ≠ 0 ∧
                (a₂ : ZMod (F.order d)) ≠ 0)) := by
  simp only [undeniableDisavowHonestGame, undeniableConfirmChallenge, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg _ (funext fun a₁ => congrArg _ (funext fun b₁ =>
    congrArg _ (funext fun a₂ => congrArg _ (funext fun b₂ => ?_))))
  have hch₁ : F.add (d, F.smul (d, a₁, F.encode d m),
      F.smul (d, b₁, F.encode d (F.generator d))) =
      F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
        (a₁ : ZMod (F.order d)) (b₁ : ZMod (F.order d))) := by
    simp [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
  have hch₂ : F.add (d, F.smul (d, a₂, F.encode d m),
      F.smul (d, b₂, F.encode d (F.generator d))) =
      F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
        (a₂ : ZMod (F.order d)) (b₂ : ZMod (F.order d))) := by
    simp [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
  rw [hch₁, hch₂, undeniableSignWord_encode, undeniableSignWord_encode]
  dsimp only
  rw [F.encScalar_natCast_eq_bits d a₁, F.encScalar_natCast_eq_bits d b₁,
    F.encScalar_natCast_eq_bits d a₂, F.encScalar_natCast_eq_bits d b₂,
    undeniableDisavowCheck_encode]
  congr 1
  rw [decide_eq_decide, disavows_sign_iff]
  simp [hz]

private theorem undeniableDisavowHonest_adv_exact (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {z : F.Carrier d} (hz : z ≠ sign x m) :
    Game.advantage (F.undeniableDisavowHonestGame n d m x (F.encode d z))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
          PMF.pure (decide (a₁ ≠ 0 ∧ a₂ ≠ 0))) ≤ 2 / 2 ^ n := by
  rw [F.undeniableDisavowHonest_eq_sampleExp n d m x hz]
  simp_rw [PMF.bind_const]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
      (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
        PMF.pure (decide (a₁ ≠ 0 ∧ (a₂ : ZMod (F.order d)) ≠ 0))) _).trans ?_
  have h1 := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun a₁ =>
    (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
      PMF.pure (decide (a₁ ≠ 0 ∧ (a₂ : ZMod (F.order d)) ≠ 0))
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun a₁ =>
    F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun a₂ =>
      PMF.pure (decide (a₁ ≠ 0 ∧ a₂ ≠ 0))
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n := add_le_add h1 h2
    _ = 2 / 2 ^ n := by ring

private theorem exact_disavow_fail_le (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun a₂ =>
        PMF.pure (decide (a₁ ≠ 0 ∧ a₂ ≠ 0))) false ≤
      2 * (q : ℝ≥0∞)⁻¹ := by
  have hneg :
      ((PMF.uniformOfFintype (ZMod q)).bind fun a₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun a₂ =>
          PMF.pure (decide (a₁ ≠ 0 ∧ a₂ ≠ 0))) false =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun a₂ =>
          PMF.pure (decide (a₁ = 0) || decide (a₂ = 0))) true := by
    simp only [PMF.bind_apply, PMF.pure_apply]
    refine tsum_congr fun a₁ => congrArg _ (tsum_congr fun a₂ => ?_)
    by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0 <;> simp [h1, h2]
  rw [hneg, PMF.bind_apply]
  have hsum :
      ∑' a₁, PMF.uniformOfFintype (ZMod q) a₁ *
        ((PMF.uniformOfFintype (ZMod q)).bind fun a₂ =>
          PMF.pure (decide (a₁ = 0) || decide (a₂ = 0))) true ≤
      ((PMF.uniformOfFintype (ZMod q)).bind fun a₁ => PMF.pure (decide (a₁ = 0))) true +
        ((PMF.uniformOfFintype (ZMod q)).bind fun a₂ => PMF.pure (decide (a₂ = 0))) true := by
    calc _ ≤ ∑' a₁, PMF.uniformOfFintype (ZMod q) a₁ *
          ((PMF.pure (decide (a₁ = 0))) true +
            ((PMF.uniformOfFintype (ZMod q)).bind fun a₂ => PMF.pure (decide (a₂ = 0))) true) := by
            refine tsum_le_tsum fun a₁ => mul_le_mul_of_nonneg_left ?_ zero_le
            by_cases h1 : a₁ = 0
            · simp [h1, PMF.bind_const]
            · simp [h1]
      _ = _ := by
            simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe,
              one_mul, PMF.bind_apply]
  refine hsum.trans_eq ?_
  have hz0 : ((PMF.uniformOfFintype (ZMod q)).bind fun a : ZMod q =>
      PMF.pure (decide (a = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    simpa only [eq_comm, ZMod.card] using
      PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  rw [hz0, two_mul]

/-- Completeness of honest disavowal on canonical forgeries `zW = encode d z` with
`z ≠ sign x m`: `1 ≤ succProbability + 2 / q + 2 / 2 ^ n`. -/
theorem undeniableDisavowHonest_forgery_fail_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (helem : F.isElem (d, zW) = true)
    (hz : zW ≠ F.encode d (sign x m)) :
    1 ≤ (Game.succProbability (F.undeniableDisavowHonestGame n d m x zW) : ℝ) +
      2 * (F.order d : ℝ)⁻¹ + 2 / 2 ^ n := by
  obtain ⟨z, _, rfl⟩ := F.exists_decode_eq_some_of_isElem helem
  have hz' : z ≠ sign x m := fun h => hz (congrArg (F.encode d) h)
  let exactGame : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
        PMF.pure (decide (a₁ ≠ 0 ∧ a₂ ≠ 0))
  have hadv := F.undeniableDisavowHonest_adv_exact n d m x hz'
  have hexact := exact_disavow_fail_le (F.order d)
  have h1' := (Game.apply_true_le_of_advantage_le hadv).2
  have hsum_exact : (exactGame true).toReal + (exactGame false).toReal = 1 := by
    have hsum := Probability.PMF.apply_true_add_apply_false exactGame
    have ht := ENNReal.toReal_add (PMF.apply_ne_top exactGame true)
      (PMF.apply_ne_top exactGame false)
    rw [hsum, ENNReal.toReal_one] at ht
    exact ht.symm
  have h1_real : (exactGame true).toReal ≤
      (F.undeniableDisavowHonestGame n d m x (F.encode d z) true).toReal + 2 / 2 ^ n := by
    have ht := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ true, ENNReal.coe_ne_top⟩) h1'
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) ENNReal.coe_ne_top, ENNReal.coe_toReal,
      NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow] at ht
    exact ht
  have hexact_real : (exactGame false).toReal ≤ 2 * (F.order d : ℝ)⁻¹ := by
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)))
      hexact
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_natCast] at ht
    exact ht
  rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  linarith

/-- Two-challenge false-disavowal game against an arbitrary cheating signer `D` on a valid
signature `(pk = x • g, z = sign x m)`. -/
@[expose] noncomputable def undeniableDisavowSoundGame (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    Game := do
  let ch₁ ← ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))
  let ch₂ ← ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))
  let res ← ProbComp.eval (D (d, ch₁.challengeWord, ch₂.challengeWord))
  return F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d), F.encode d (sign x m),
    ch₁.aBits, ch₁.bBits, res.1, ch₂.aBits, ch₂.bBits, res.2⟩

private theorem undeniableDisavowCheck_fixed_a₂_le (d : F.Desc) (μ x : ZMod (F.order d))
    (u₁ u₂ a₁ : ZMod (F.order d)) (d₁W d₂W : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
      PMF.pure (F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
        F.encode d (sign x (μ • F.generator d)),
        F.encScalar d a₁, F.encScalar d (u₁ - a₁ * μ), d₁W,
        F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), d₂W⟩)) true ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  by_cases he : F.isElem (d, d₁W) = true ∧ F.isElem (d, d₂W) = true
  · obtain ⟨d₁, _, rfl⟩ := F.exists_decode_eq_some_of_isElem he.1
    obtain ⟨d₂, _, rfl⟩ := F.exists_decode_eq_some_of_isElem he.2
    let δ₁ := d₁ - sign x (u₁ • F.generator d)
    by_cases hδ₁ : δ₁ = 0
    · have hall : ∀ a₂ : ZMod (F.order d),
          F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
            F.encode d (sign x (μ • F.generator d)),
            F.encScalar d a₁, F.encScalar d (u₁ - a₁ * μ), F.encode d d₁,
            F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), F.encode d d₂⟩ = false := by
        intro a₂
        rw [undeniableDisavowCheck_encode, decide_eq_false_iff_not, disavows_iff_of_valid]
        have hc₁ : Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d)
            a₁ (u₁ - a₁ * μ) = u₁ • F.generator d := by
          simp only [Protocols.UndeniableSig.challenge]; module
        rintro ⟨hne, -⟩
        exact hne (sub_eq_zero.mp (by rwa [hc₁]))
      simp [hall]
    · have hinj : ∀ (a₂ : ZMod (F.order d)) (_ : F.undeniableDisavowCheck ⟨d,
            F.encode d (x • F.generator d), F.encode d (sign x (μ • F.generator d)),
            F.encScalar d a₁, F.encScalar d (u₁ - a₁ * μ), F.encode d d₁,
            F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), F.encode d d₂⟩ = true)
          (a₂' : ZMod (F.order d)) (_ : F.undeniableDisavowCheck ⟨d,
            F.encode d (x • F.generator d), F.encode d (sign x (μ • F.generator d)),
            F.encScalar d a₁, F.encScalar d (u₁ - a₁ * μ), F.encode d d₁,
            F.encScalar d a₂', F.encScalar d (u₂ - a₂' * μ), F.encode d d₂⟩ = true),
          a₂ = a₂' := by
        intro a₂ h1 a₂' h2
        rw [undeniableDisavowCheck_encode, decide_eq_true_eq, disavows_iff_of_valid] at h1 h2
        have hc₁ : Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d)
            a₁ (u₁ - a₁ * μ) = u₁ • F.generator d := by
          simp only [Protocols.UndeniableSig.challenge]; module
        have hc₂ (t : ZMod (F.order d)) :
            Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d)
              t (u₂ - t * μ) = u₂ • F.generator d := by
          simp only [Protocols.UndeniableSig.challenge]; module
        rw [hc₁, hc₂ a₂] at h1
        rw [hc₁, hc₂ a₂'] at h2
        exact smul_left_injective (ZMod (F.order d)) hδ₁ (h1.2.2.trans h2.2.2.symm)
      simpa only [ZMod.card] using PMF.uniformOfFintype_bind_pure_apply_true_le
        (E := fun a₂ : ZMod (F.order d) => F.undeniableDisavowCheck ⟨d,
          F.encode d (x • F.generator d), F.encode d (sign x (μ • F.generator d)),
          F.encScalar d a₁, F.encScalar d (u₁ - a₁ * μ), F.encode d d₁,
          F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), F.encode d d₂⟩)
        hinj
  · have hfalse : ∀ a₂ : ZMod (F.order d),
        F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
          F.encode d (sign x (μ • F.generator d)),
          F.encScalar d a₁, F.encScalar d (u₁ - a₁ * μ), d₁W,
          F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), d₂W⟩ = false := by
      intro a₂
      rcases Bool.eq_false_or_eq_true (F.isElem (d, d₁W)) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (F.isElem (d, d₂W)) with h2 | h2
      · exfalso; exact he ⟨h1, h2⟩
      · simp [undeniableDisavowCheck, h1, h2]
      · simp [undeniableDisavowCheck, h1, h2]
      · simp [undeniableDisavowCheck, h1, h2]
    simp [hfalse]

private theorem undeniableDisavowSound_ideal_shift2 (d : F.Desc) (μ x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (a₁ b₁ a₂ : ZMod (F.order d)) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₂ =>
      (ProbComp.eval (D (d,
        F.encode d (Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a₁ b₁),
        F.encode d (Protocols.UndeniableSig.challenge (F.generator d)
          (μ • F.generator d) a₂ b₂)))).map fun res =>
        F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
          F.encode d (sign x (μ • F.generator d)), F.encScalar d a₁, F.encScalar d b₁, res.1,
          F.encScalar d a₂, F.encScalar d b₂, res.2⟩) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₂ =>
      (ProbComp.eval (D (d,
        F.encode d (Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a₁ b₁),
        F.encode d (u₂ • F.generator d)))).map fun res =>
        F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
          F.encode d (sign x (μ • F.generator d)), F.encScalar d a₁, F.encScalar d b₁, res.1,
          F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), res.2⟩ := by
  rw [← Probability.PMF.uniformOfFintype_bind_sub_right (a₂ * μ)]
  refine congrArg _ (funext fun u₂ => ?_)
  have hc₂ : Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d)
      a₂ (u₂ - a₂ * μ) = u₂ • F.generator d := by
    simp only [Protocols.UndeniableSig.challenge]; module
  rw [hc₂]

private theorem undeniableDisavowSound_ideal_shift1 (d : F.Desc) (μ x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (a₁ : ZMod (F.order d)) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₂ =>
          (ProbComp.eval (D (d,
            F.encode d (Protocols.UndeniableSig.challenge (F.generator d)
              (μ • F.generator d) a₁ b₁),
            F.encode d (u₂ • F.generator d)))).map fun res =>
            F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
              F.encode d (sign x (μ • F.generator d)), F.encScalar d a₁, F.encScalar d b₁, res.1,
              F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), res.2⟩) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₂ =>
        (ProbComp.eval (D (d, F.encode d (u₁ • F.generator d),
          F.encode d (u₂ • F.generator d)))).bind fun res =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
            PMF.pure (F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
              F.encode d (sign x (μ • F.generator d)),
              F.encScalar d a₁, F.encScalar d (u₁ - a₁ * μ), res.1,
              F.encScalar d a₂, F.encScalar d (u₂ - a₂ * μ), res.2⟩) := by
  rw [← Probability.PMF.uniformOfFintype_bind_sub_right (a₁ * μ)]
  refine congrArg _ (funext fun u₁ => ?_)
  have hc₁ : Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d)
      a₁ (u₁ - a₁ * μ) = u₁ • F.generator d := by
    simp only [Protocols.UndeniableSig.challenge]; module
  rw [hc₁, PMF.bind_comm]
  refine congrArg _ (funext fun u₂ => ?_)
  rw [PMF.bind_comm]
  rfl

private theorem undeniableDisavowSound_ideal_le (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₂ =>
            (ProbComp.eval (D (d,
              F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m a₁ b₁),
              F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m a₂ b₂)))).map
                fun res =>
              F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
                F.encode d (sign x m), F.encScalar d a₁, F.encScalar d b₁, res.1,
                F.encScalar d a₂, F.encScalar d b₂, res.2⟩) true ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  obtain ⟨μ, rfl⟩ := F.smul_generator_surjective d m
  simp_rw [F.undeniableDisavowSound_ideal_shift2 d μ x D,
    F.undeniableDisavowSound_ideal_shift1 d μ x D]
  exact PMF.bind_apply_le_on_support _ fun a₁ _ =>
    PMF.bind_apply_le_on_support _ fun u₁ _ =>
      PMF.bind_apply_le_on_support _ fun u₂ _ =>
        PMF.bind_apply_le_on_support _ fun res _ =>
          F.undeniableDisavowCheck_fixed_a₂_le d μ x u₁ u₂ a₁ res.1 res.2

private noncomputable def undeniableDisavowStep (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (a₁ b₁ a₂ b₂ : ZMod (F.order d)) : Game :=
  (ProbComp.eval (D (d,
    F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m a₁ b₁),
    F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m a₂ b₂)))).map
      fun res =>
    F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
      F.encode d (sign x m), F.encScalar d a₁, F.encScalar d b₁, res.1,
      F.encScalar d a₂, F.encScalar d b₂, res.2⟩

private theorem undeniableDisavowSoundGame_eq_sampleExp (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    F.undeniableDisavowSoundGame n d m x D =
      (ProbComp.eval (F.sampleExp n d)).bind fun a₁ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun b₁ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
            (ProbComp.eval (F.sampleExp n d)).bind fun b₂ =>
              F.undeniableDisavowStep d m x D a₁ b₁ a₂ b₂ := by
  simp only [undeniableDisavowSoundGame, undeniableDisavowStep, undeniableConfirmChallenge,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun a₁ => congrArg _ (funext fun b₁ =>
    congrArg _ (funext fun a₂ => congrArg _ (funext fun b₂ => ?_))))
  have hc₁ : F.add (d, F.smul (d, a₁, F.encode d m),
      F.smul (d, b₁, F.encode d (F.generator d))) =
      F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
        (a₁ : ZMod (F.order d)) (b₁ : ZMod (F.order d))) := by
    simp [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
  have hc₂ : F.add (d, F.smul (d, a₂, F.encode d m),
      F.smul (d, b₂, F.encode d (F.generator d))) =
      F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
        (a₂ : ZMod (F.order d)) (b₂ : ZMod (F.order d))) := by
    simp [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]
  rw [hc₁, hc₂, F.encScalar_natCast_eq_bits d a₁, F.encScalar_natCast_eq_bits d b₁,
    F.encScalar_natCast_eq_bits d a₂, F.encScalar_natCast_eq_bits d b₂]
  rfl

private theorem undeniableDisavowSoundGame_adv_ideal (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    Game.advantage (F.undeniableDisavowSoundGame n d m x D)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₂ =>
              F.undeniableDisavowStep d m x D a₁ b₁ a₂ b₂) ≤ 4 / 2 ^ n := by
  rw [F.undeniableDisavowSoundGame_eq_sampleExp]
  let mid : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₁ =>
        (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b₂ =>
            F.undeniableDisavowStep d m x D a₁ b₁ a₂ b₂
  have h1 := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d (fun a₁ b₁ =>
    (ProbComp.eval (F.sampleExp n d)).bind fun a₂ =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b₂ =>
        F.undeniableDisavowStep d m x D a₁ b₁ a₂ b₂)
  have h2 : Game.advantage mid
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₂ =>
              F.undeniableDisavowStep d m x D a₁ b₁ a₂ b₂) ≤ 2 / 2 ^ n :=
    Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun a₁ =>
      Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun b₁ =>
        F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d
          (fun a₂ b₂ => F.undeniableDisavowStep d m x D a₁ b₁ a₂ b₂)
  calc _ ≤ (2 : ℝ≥0) / 2 ^ n + 2 / 2 ^ n :=
      (Game.advantage_triangle _ mid _).trans (add_le_add h1 h2)
    _ = 4 / 2 ^ n := by ring

/-- For any valid signature `sign x m` and any (even computationally unbounded) cheating signer `D`,
false disavowal succeeds with probability at most `(F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n`. -/
theorem succProbability_undeniableDisavowSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    Game.succProbability (F.undeniableDisavowSoundGame n d m x D) ≤
      (F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n := by
  have hadv := F.undeniableDisavowSoundGame_adv_ideal n d m x D
  have hexact : Game.succProbability
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₁ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₂ =>
              F.undeniableDisavowStep d m x D a₁ b₁ a₂ b₂) ≤ (F.order d : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv]
    refine ENNReal.toNNReal_mono
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) ?_
    exact F.undeniableDisavowSound_ideal_le d m x D
  exact (Game.succProbability_le_add_of_advantage_le hadv).trans (add_le_add hexact le_rfl)

/-- Repeated `k`-round adaptive stateful disavowal against a cheating signer `D` on valid
`sign x m`. -/
@[expose] noncomputable def undeniableDisavowMultiRun (n : ℕ) (d : F.Desc) (pkW mW zW : List Bool)
    (D : F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool)) :
    ℕ → List Bool → ProbComp Bool
  | 0, _ => pure true
  | k + 1, st => do
      let ch₁ ← F.undeniableConfirmChallenge n d mW
      let ch₂ ← F.undeniableConfirmChallenge n d mW
      let ((d₁W, d₂W), st') ← D (d, st, ch₁.challengeWord, ch₂.challengeWord)
      if F.undeniableDisavowCheck ⟨d, pkW, zW, ch₁.aBits, ch₁.bBits, d₁W,
          ch₂.aBits, ch₂.bBits, d₂W⟩ then
        undeniableDisavowMultiRun n d pkW mW zW D k st'
      else
        pure false

/-- False-disavowal probability over `k` sequential adaptive repetitions is at most
`((F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ k`. -/
theorem succProbability_undeniableDisavowMultiSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool))
    (k : ℕ) (st : List Bool) :
    Game.succProbability
        (ProbComp.eval (F.undeniableDisavowMultiRun n d
          (F.encode d (x • F.generator d)) (F.encode d m) (F.encode d (sign x m)) D k st)) ≤
      ((F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ k := by
  induction k generalizing st with
  | zero =>
      simp [undeniableDisavowMultiRun, ProbComp.eval_pure, Game.succProbability]
  | succ k ih =>
      let p : ℝ≥0 := (F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n
      have hstep :
          Game.succProbability (F.undeniableDisavowSoundGame n d m x
              fun (d', c₁, c₂) => Prod.fst <$> D (d', st, c₁, c₂)) ≤ p :=
        F.succProbability_undeniableDisavowSound_le n d m x _
      have htrue_le :
          (ProbComp.eval (F.undeniableDisavowMultiRun n d
            (F.encode d (x • F.generator d)) (F.encode d m) (F.encode d (sign x m)) D
            (k + 1) st)) true ≤
            (F.undeniableDisavowSoundGame n d m x
              fun (d', c₁, c₂) => Prod.fst <$> D (d', st, c₁, c₂)) true * (p : ℝ≥0∞) ^ k := by
        simp only [undeniableDisavowMultiRun, undeniableDisavowSoundGame, ProbComp.eval_bind,
          ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
          Function.comp_def]
        simp only [PMF.bind_apply]
        conv_rhs => rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun ch₁ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        conv_rhs => rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun ch₂ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        conv_rhs => rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun ⟨⟨d₁W, d₂W⟩, st'⟩ => ?_
        by_cases hchk : F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
            F.encode d (sign x m), ch₁.aBits, ch₁.bBits, d₁W,
            ch₂.aBits, ch₂.bBits, d₂W⟩ = true
        · simp only [hchk, ↓reduceIte, PMF.pure_apply_self, mul_one]
          have hih := ENNReal.coe_le_coe.mpr (ih st')
          rw [Game.coe_succProbability_ennreal, ENNReal.coe_pow] at hih
          exact mul_le_mul_of_nonneg_left hih zero_le
        · have hf : F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
              F.encode d (sign x m), ch₁.aBits, ch₁.bBits, d₁W,
              ch₂.aBits, ch₂.bBits, d₂W⟩ = false := Bool.eq_false_iff.mpr hchk
          simp [hf, ProbComp.eval_pure]
      have hres := (ENNReal.toNNReal_mono (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) htrue_le).trans_eq
        (by rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe])
      exact hres.trans (by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hstep (pow_nonneg p.coe_nonneg _))

/-- Over `n` sequential repetitions, false-disavowal probability against any cheating signer is
unconditionally negligible (at most `(3 / 4) ^ n` for all `n ≥ 4`). -/
theorem negligible_undeniableDisavowMultiSound (d : ℕ → F.Desc)
    (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (D : ℕ → F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool))
    (st : ℕ → List Bool) :
    Negligible fun n => Game.succProbability (ProbComp.eval
      (F.undeniableDisavowMultiRun n (d n) (F.encode (d n) (x n • F.generator (d n)))
        (F.encode (d n) (m n)) (F.encode (d n) (sign (x n) (m n))) (D n) n (st n))) := by
  have hgeom : Negligible fun n => ((3 / 4 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num)
  refine negligible_of_eventually_le hgeom ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hle := F.succProbability_undeniableDisavowMultiSound_le n (d n) (m n) (x n) (D n) n (st n)
  refine hle.trans (pow_le_pow_left' ?_ n)
  have hq : (2 : ℝ≥0) ≤ F.order (d n) := by exact_mod_cast (F.prime_order (d n)).two_le
  have hinv : (F.order (d n) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hq
  have h4n : (4 : ℝ≥0) / 2 ^ n ≤ 1 / 4 := by
    have hpowN : (16 : ℕ) ≤ 2 ^ n :=
      (by norm_num : (16 : ℕ) = 2 ^ 4) ▸ Nat.pow_le_pow_right (by norm_num) hn
    have hpow : (16 : ℝ≥0) ≤ 2 ^ n := by exact_mod_cast hpowN
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (4 : ℝ≥0) * 4 = 16 := by ext; norm_num
      _ ≤ 1 * 2 ^ n := by simpa using hpow
  exact (add_le_add hinv h4n).trans_eq (by ext; norm_num)

/-! ### Signature invisibility under `DDH` -/

/-- A word-level distinguisher for random-message Chaum–van Antwerpen signature invisibility. -/
abbrev WordInvisDistinguisher (F : DecodablePrimeOrderGroupFamily) : Type :=
  ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool

/-- A `WordInvisDistinguisher` is PPT when one uniform strict PPT machine reads
`encWordInvisInput`. -/
@[expose] def WordInvisDistinguisher.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (D : WordInvisDistinguisher F) : Prop :=
  IsPPTOn F.encWordInvisInput encBool fun x =>
    D x.secParam (x.groupParameters, x.pkWord, x.msgWord, x.sigWord)

/-- Real signature-invisibility game: `D` receives `(d, pk, m, sign x m)` for random `m`. -/
@[expose] noncomputable def undeniableInvisRealGame (setup : ℕ → PMF F.Desc)
    (D : WordInvisDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let mW ← ProbComp.eval (F.undeniableSampleElem n d)
    ProbComp.eval (D n (d, key.1, mW, (F.undeniableSignWord d key.2 mW).getD []))

/-- Random signature-invisibility game: `D` receives `(d, pk, m, z)` for independent random
`m, z`. -/
@[expose] noncomputable def undeniableInvisRandGame (setup : ℕ → PMF F.Desc)
    (D : WordInvisDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let mW ← ProbComp.eval (F.undeniableSampleElem n d)
    let zW ← ProbComp.eval (F.undeniableSampleElem n d)
    ProbComp.eval (D n (d, key.1, mW, zW))

/-- Reduction turning a word-level invisibility distinguisher `D` into a typed
`DDHDistinguisher`. -/
@[expose] noncomputable def undeniableInvisToDDH (D : WordInvisDistinguisher F) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun n d u v w => D n (d, F.encode d u, F.encode d v, F.encode d w)

/-- `undeniableInvisToDDH` preserves uniform strict PPT. -/
theorem isPPT_undeniableInvisToDDH {D : WordInvisDistinguisher F} (hD : D.IsPPT) :
    (F.undeniableInvisToDDH D).IsPPT := by
  obtain ⟨k, State, hfin, m, c, d, hm⟩ := hD
  refine ⟨k, State, hfin, m, c, d, fun x => ?_⟩
  have heq : F.toPrimeOrderGroupFamily.encDDHInput x =
      F.encWordInvisInput ⟨x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
        F.encode x.groupParameters x.rightPublic,
        F.encode x.groupParameters x.candidateShared⟩ := by
    simp [PrimeOrderGroupFamily.encDDHInput_apply, encWordInvisInput_apply]
  simpa only [heq, undeniableInvisToDDH] using
    hm ⟨x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
      F.encode x.groupParameters x.rightPublic, F.encode x.groupParameters x.candidateShared⟩

private theorem undeniableInvisReal_adv_ddh (setup : ℕ → PMF F.Desc)
    (D : WordInvisDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableInvisRealGame setup D n)
      (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableInvisToDDH D) n) ≤ 2 / 2 ^ n := by
  unfold undeniableInvisRealGame PrimeOrderGroupFamily.ddhRealGame Game.withSetup
    ddhRealExperiment
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.monad_bind_eq_bind, pmf_norm]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hrew :
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
        (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
          ProbComp.eval (D n (d, key.1, mW, (F.undeniableSignWord d key.2 mW).getD []))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (F.sampleExp n d)).bind fun y =>
          ProbComp.eval (F.undeniableInvisToDDH D n d
            ((x : ZMod (F.order d)) • F.generator d)
            ((y : ZMod (F.order d)) • F.generator d)
            (((x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d)) := by
    simp only [PrimeOrderGroupFamily.schnorrSigKeyGen, undeniableSampleElem,
      undeniableInvisToDDH, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      F.smul_encode]
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
    rw [F.encScalar_natCast_eq_bits d x, undeniableSignWord_encode]
    dsimp only [Option.getD]
    rw [sign, smul_smul]
  rw [hrew]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun α β =>
    ProbComp.eval (F.undeniableInvisToDDH D n d (α • F.generator d) (β • F.generator d)
      ((α * β) • F.generator d))

private theorem undeniableInvisRand_adv_ddh (setup : ℕ → PMF F.Desc)
    (D : WordInvisDistinguisher F) (n : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.undeniableInvisToDDH D) n)
      (F.undeniableInvisRandGame setup D n) ≤ 3 / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold undeniableInvisRandGame PrimeOrderGroupFamily.ddhRandomGame Game.withSetup
    ddhRandomExperiment
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.monad_bind_eq_bind, pmf_norm]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hrew :
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
        (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
          (ProbComp.eval (F.undeniableSampleElem n d)).bind fun zW =>
            ProbComp.eval (D n (d, key.1, mW, zW))) =
      (ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (F.sampleExp n d)).bind fun y =>
          (ProbComp.eval (F.sampleExp n d)).bind fun u =>
            ProbComp.eval (F.undeniableInvisToDDH D n d
              ((x : ZMod (F.order d)) • F.generator d)
              ((y : ZMod (F.order d)) • F.generator d)
              ((u : ZMod (F.order d)) • F.generator d)) := by
    simp only [PrimeOrderGroupFamily.schnorrSigKeyGen, undeniableSampleElem,
      undeniableInvisToDDH, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      F.smul_encode]
  rw [hrew]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_triple_le n d fun α β γ =>
    ProbComp.eval (F.undeniableInvisToDDH D n d (α • F.generator d) (β • F.generator d)
      (γ • F.generator d))

/-- Concrete `DDH` reduction bound for single-message signature invisibility. -/
theorem advantage_undeniableInvis_le_ddh (setup : ℕ → PMF F.Desc)
    (D : WordInvisDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableInvisRealGame setup D n)
        (F.undeniableInvisRandGame setup D n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableInvisToDDH D) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.undeniableInvisToDDH D) n) +
        5 / 2 ^ n := by
  have hreal := F.undeniableInvisReal_adv_ddh setup D n
  have hrand := F.undeniableInvisRand_adv_ddh setup D n
  calc Game.advantage (F.undeniableInvisRealGame setup D n) (F.undeniableInvisRandGame setup D n)
      ≤ 2 / 2 ^ n + (Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableInvisToDDH D) n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.undeniableInvisToDDH D) n) +
          3 / 2 ^ n) := by
          game_trans [F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableInvisToDDH D) n,
            F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.undeniableInvisToDDH D) n]
            using [hreal, le_rfl, hrand]
    _ = _ := by ring

/-- **Random-message signature invisibility under `DDH`:** under `DDH setup`, every uniform
strict PPT distinguisher has negligible advantage distinguishing genuine Chaum–van Antwerpen
signatures from independent uniform group elements. -/
theorem DDH.undeniableInvis {setup : ℕ → PMF F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (D : WordInvisDistinguisher F) (hD : D.IsPPT) :
    Negligible fun n => Game.advantage (F.undeniableInvisRealGame setup D n)
      (F.undeniableInvisRandGame setup D n) := by
  have hddh := hDDH (F.undeniableInvisToDDH D) (F.isPPT_undeniableInvisToDDH hD)
  negligible using F.advantage_undeniableInvis_le_ddh setup D

/-! ### Multi-message batch invisibility under `DDH` -/

/-- A word-level batch distinguisher receiving `(pkW, [(m₁, z₁), ..., (m_k, z_k)])`. -/
abbrev WordBatchInvisDistinguisher (F : DecodablePrimeOrderGroupFamily) : Type :=
  ℕ → F.Desc × List Bool × List (List Bool × List Bool) → ProbComp Bool

/-- A `WordBatchInvisDistinguisher` is PPT when one uniform strict PPT machine reads
`encWordBatchInvisInput`. -/
@[expose] def WordBatchInvisDistinguisher.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (D : WordBatchInvisDistinguisher F) : Prop :=
  IsPPTOn F.encWordBatchInvisInput encBool fun x =>
    D x.secParam (x.groupParameters, x.pkWord, x.pairs)

/-- Batch signature-invisibility real game with `count n` signed random messages. -/
@[expose] noncomputable def undeniableBatchInvisRealGame (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let msgs ← ProbComp.eval (OracleComp.replicate (count n) (F.undeniableSampleElem n d))
    let pairs := msgs.map fun mW => (mW, (F.undeniableSignWord d key.2 mW).getD [])
    ProbComp.eval (D n (d, key.1, pairs))

/-- Batch signature-invisibility random game with `count n` independent random `(mᵢ, zᵢ)` pairs. -/
@[expose] noncomputable def undeniableBatchInvisRandGame (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let pairs ← ProbComp.eval (OracleComp.replicate (count n) do
      let mW ← F.undeniableSampleElem n d
      let zW ← F.undeniableSampleElem n d
      return (mW, zW))
    ProbComp.eval (D n (d, key.1, pairs))

/-- Reduction turning a word-level batch invisibility distinguisher into a typed
`DDHDistinguisher` via fixed-secret `MultiDDH` rerandomization. -/
@[expose] noncomputable def undeniableBatchInvisToDDH (count : ℕ → ℕ)
    (D : WordBatchInvisDistinguisher F) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun n d u v w => do
    let pairs ← OracleComp.replicate (count n)
      (F.toPrimeOrderGroupFamily.ddhFixedURerandomizeComp n d u v w)
    D n (d, F.encode d u, pairs.map fun p => (F.encode d p.1, F.encode d p.2))

/-- `undeniableBatchInvisToDDH` preserves uniform strict PPT. -/
theorem isPPT_undeniableBatchInvisToDDH {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    {D : WordBatchInvisDistinguisher F} (hD : D.IsPPT) :
    (F.undeniableBatchInvisToDDH count D).IsPPT := by
  change IsPPTOn F.encWordBatchInvisInput encBool _ at hD
  obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor F.encWordBatchInvisInput_apply
  have hid : ComputableInPolyTime (fun x : F.toPrimeOrderGroupFamily.DDHInput => x)
      F.toPrimeOrderGroupFamily.encDDHInput F.toPrimeOrderGroupFamily.encDDHInput := .id'
  have hstep : IsPPTOn F.toPrimeOrderGroupFamily.encDDHInput (encProd encBits encBits) fun x =>
      (fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
        F.toPrimeOrderGroupFamily.ddhFixedURerandomizeComp x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared :=
    F.toPrimeOrderGroupFamily.isPPTOn_encode_ddhFixedURerandomizeComp
      (F.toPrimeOrderGroupFamily.encDDHInput_secParam_polyTime hid)
      (F.toPrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime hid)
      (F.toPrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime hid)
      (F.toPrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime hid)
      (F.toPrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime hid)
  have hrep := hstep.replicate
    (hcount.comp (F.toPrimeOrderGroupFamily.encDDHInput_secParam_polyTime hid))
  let E := encProd F.toPrimeOrderGroupFamily.encDDHInput (encList (encProd encBits encBits))
  have hx : ComputableInPolyTime (fun q : F.toPrimeOrderGroupFamily.DDHInput ×
      List (List Bool × List Bool) => q.1) E F.toPrimeOrderGroupFamily.encDDHInput :=
    ComputableInPolyTime.fst _ _
  have hpost : IsPPTOn E encBool fun q =>
        W (q.1.secParam, q.1.groupParameters, F.encode q.1.groupParameters q.1.leftPublic, q.2) :=
    hW.preprocess
      ((F.toPrimeOrderGroupFamily.encDDHInput_secParam_polyTime hx).prod
        ((F.toPrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime hx).prod
          ((F.toPrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime hx).prod
            (ComputableInPolyTime.snd _ _))))
  refine (hrep.bind_pair hpost).congr fun x => ?_
  have hfun (pairs : List (F.Carrier x.groupParameters × F.Carrier x.groupParameters)) :
      D x.secParam (x.groupParameters, F.encode x.groupParameters x.leftPublic,
          pairs.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) =
        W (x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
          pairs.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) :=
    hWD ⟨x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic,
      pairs.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)⟩
  unfold undeniableBatchInvisToDDH
  simp only [OracleComp.replicate_map, bind_map_left, hfun, Function.comp_apply]

private theorem advantage_replicate_singleSample_le (n : ℕ) (d : F.Desc) (m : ℕ)
    (k : List (ZMod (F.order d)) → Game) :
    Game.advantage
      ((ProbComp.eval (OracleComp.replicate m
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind k)
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun tuple =>
        k (List.ofFn tuple)) ≤
      (m : ℝ≥0) / 2 ^ n := by
  induction m generalizing k with
  | zero =>
      simp [OracleComp.replicate_zero, List.ofFn_zero, PMF.bind_const]
  | succ m ih =>
      rw [OracleComp.replicate_succ, ← Probability.PMF.pi_uniformOfFintype,
        Probability.PMF.pi_fin_succ, Probability.PMF.pi_uniformOfFintype]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_bind,
        List.ofFn_succ, PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
      refine (Game.advantage_triangle _
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
          (ProbComp.eval (OracleComp.replicate m
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind fun xs =>
            k (x :: xs)) _).trans ?_
      have hhead := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun x =>
        (ProbComp.eval (OracleComp.replicate m
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind fun xs => k (x :: xs)
      have htail := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _
        fun x => ih (fun xs => k (x :: xs))
      exact (add_le_add hhead htail).trans_eq (by push_cast; ring)

private theorem advantage_replicate_pairSample_le (n : ℕ) (d : F.Desc) (m : ℕ)
    (k : List (ZMod (F.order d) × ZMod (F.order d)) → Game) :
    Game.advantage
      ((ProbComp.eval (OracleComp.replicate m (do
        let a ← F.sampleExp n d
        let b ← F.sampleExp n d
        return ((a : ZMod (F.order d)), (b : ZMod (F.order d)))))).bind k)
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d) × ZMod (F.order d))).bind fun tuple =>
        k (List.ofFn tuple)) ≤
      (2 * m : ℝ≥0) / 2 ^ n := by
  induction m generalizing k with
  | zero =>
      simp [OracleComp.replicate_zero, List.ofFn_zero, PMF.bind_const]
  | succ m ih =>
      rw [OracleComp.replicate_succ, ← Probability.PMF.pi_uniformOfFintype,
        Probability.PMF.pi_fin_succ, Probability.PMF.pi_uniformOfFintype]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, List.ofFn_succ, PMF.bind_map, Function.comp_def, Fin.cons_zero,
        Fin.cons_succ]
      refine (Game.advantage_triangle _
        ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun x =>
          (ProbComp.eval (OracleComp.replicate m (do
            let a ← F.sampleExp n d
            let b ← F.sampleExp n d
            return ((a : ZMod (F.order d)), (b : ZMod (F.order d)))))).bind fun xs =>
            k (x :: xs)) _).trans ?_
      have hhead :
          Game.advantage
            ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
              (ProbComp.eval (F.sampleExp n d)).bind fun b =>
                (ProbComp.eval (OracleComp.replicate m (do
                  let a' ← F.sampleExp n d
                  let b' ← F.sampleExp n d
                  return ((a' : ZMod (F.order d)), (b' : ZMod (F.order d)))))).bind fun xs =>
                  k (((a : ZMod (F.order d)), (b : ZMod (F.order d))) :: xs))
            ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun x =>
              (ProbComp.eval (OracleComp.replicate m (do
                let a' ← F.sampleExp n d
                let b' ← F.sampleExp n d
                return ((a' : ZMod (F.order d)), (b' : ZMod (F.order d)))))).bind fun xs =>
                k (x :: xs)) ≤
            2 / 2 ^ n := by
        rw [← PMF.uniformOfFintype_prod]
        simp only [PMF.bind_bind, PMF.bind_map]
        exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun α β =>
          (ProbComp.eval (OracleComp.replicate m (do
            let a' ← F.sampleExp n d
            let b' ← F.sampleExp n d
            return ((a' : ZMod (F.order d)), (b' : ZMod (F.order d)))))).bind fun xs =>
            k ((α, β) :: xs)
      have htail := Game.advantage_bind_le_nnreal
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))) _ _
        fun x => ih (fun xs => k (x :: xs))
      exact (add_le_add hhead htail).trans_eq (by push_cast; ring)

private noncomputable def undeniableBatchTest (n : ℕ) (count : ℕ → ℕ)
    (D : WordBatchInvisDistinguisher F) (d : F.Desc) (u : F.Carrier d)
    (tuple : Fin (count n) → F.Carrier d × F.Carrier d) : Game :=
  ProbComp.eval (D n (d, F.encode d u,
    (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)))

private theorem undeniableBatchInvisReal_game_eq (count : ℕ → ℕ)
    (D : WordBatchInvisDistinguisher F) (n : ℕ) (d : F.Desc) :
    ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
      (ProbComp.eval (OracleComp.replicate (count n) (F.undeniableSampleElem n d))).bind
        fun msgs =>
          ProbComp.eval (D n (d, key.1,
            msgs.map fun mW => (mW, (F.undeniableSignWord d key.2 mW).getD [])))) =
    (ProbComp.eval (F.sampleExp n d)).bind fun x =>
      (ProbComp.eval (OracleComp.replicate (count n)
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind fun ys =>
        ProbComp.eval (D n (d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
          ys.map fun y =>
            (F.encode d (y • F.generator d),
              F.encode d (((x : ZMod (F.order d)) * y) • F.generator d)))) := by
  have hmsgs :
      OracleComp.replicate (count n) (F.undeniableSampleElem n d) =
        (List.map fun y : ZMod (F.order d) => F.encode d (y • F.generator d)) <$>
          OracleComp.replicate (count n)
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) := by
    rw [← OracleComp.replicate_map]
    congr 1
    simp [undeniableSampleElem, F.smul_encode]
  rw [hmsgs]
  simp only [PrimeOrderGroupFamily.schnorrSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, ProbComp.eval_map, PMF.bind_map, List.map_map,
    Function.comp_def, F.smul_encode]
  refine congrArg _ (funext fun x => congrArg _ (funext fun ys => ?_))
  have hmap : (ys.map fun y =>
      (F.encode d (y • F.generator d),
        (F.undeniableSignWord d (x % F.order d).bits
          (F.encode d (y • F.generator d))).getD [])) =
      (ys.map fun y =>
        (F.encode d (y • F.generator d),
          F.encode d (((x : ZMod (F.order d)) * y) • F.generator d))) := by
    refine List.map_congr_left fun y _ => ?_
    rw [F.encScalar_natCast_eq_bits d x, undeniableSignWord_encode]
    dsimp only [Option.getD]
    rw [sign, smul_smul]
  rw [hmap]

private theorem undeniableBatchInvisReal_adv_exact (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableBatchInvisRealGame setup count D n)
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.toPrimeOrderGroupFamily.multiDDHRealTupleLaw d (Fin (count n)) α).bind
            (F.undeniableBatchTest n count D d (α • F.generator d))) ≤
      (1 + count n : ℝ≥0) / 2 ^ n := by
  unfold undeniableBatchInvisRealGame
  simp only [PMF.monad_bind_eq_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hideal_eq :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.toPrimeOrderGroupFamily.multiDDHRealTupleLaw d (Fin (count n)) α).bind
          (F.undeniableBatchTest n count D d (α • F.generator d))) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin (count n) → ZMod (F.order d))).bind fun tuple =>
          ProbComp.eval (D n (d, F.encode d (α • F.generator d),
            (List.ofFn tuple).map fun y =>
              (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d)))) := by
    simp only [PrimeOrderGroupFamily.multiDDHRealTupleLaw, undeniableBatchTest, PMF.bind_map,
      Function.comp_def, List.map_ofFn]
  rw [F.undeniableBatchInvisReal_game_eq count D n d, hideal_eq]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (ProbComp.eval (OracleComp.replicate (count n)
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind fun ys =>
        ProbComp.eval (D n (d, F.encode d (α • F.generator d),
          ys.map fun y =>
            (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d))))) _).trans ?_
  have h1 := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun α =>
    (ProbComp.eval (OracleComp.replicate (count n)
      ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind fun ys =>
      ProbComp.eval (D n (d, F.encode d (α • F.generator d),
        ys.map fun y =>
          (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d))))
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _
    fun α => F.advantage_replicate_singleSample_le n d (count n) fun ys =>
      ProbComp.eval (D n (d, F.encode d (α • F.generator d),
        ys.map fun y =>
          (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d))))
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + (count n : ℝ≥0) / 2 ^ n := add_le_add h1 h2
    _ = (1 + count n : ℝ≥0) / 2 ^ n := by rw [← add_div]

private theorem undeniableBatchInvisRand_step1 (count : ℕ → ℕ)
    (D : WordBatchInvisDistinguisher F) (n : ℕ) (d : F.Desc) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (OracleComp.replicate (count n) do
          let a ← F.sampleExp n d
          let b ← F.sampleExp n d
          return ((a : ZMod (F.order d)), (b : ZMod (F.order d))))).bind fun ps =>
          ProbComp.eval (D n (d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
            ps.map fun p =>
              (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d)))))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (ProbComp.eval (OracleComp.replicate (count n) do
          let a ← F.sampleExp n d
          let b ← F.sampleExp n d
          return ((a : ZMod (F.order d)), (b : ZMod (F.order d))))).bind fun ps =>
          ProbComp.eval (D n (d, F.encode d (α • F.generator d),
            ps.map fun p =>
              (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))))) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  have h1 := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun α =>
    (ProbComp.eval (OracleComp.replicate (count n) do
      let a ← F.sampleExp n d
      let b ← F.sampleExp n d
      return ((a : ZMod (F.order d)), (b : ZMod (F.order d))))).bind fun ps =>
      ProbComp.eval (D n (d, F.encode d (α • F.generator d),
        ps.map fun p =>
          (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))))
  exact h1

private theorem undeniableBatchInvisRand_step2 (count : ℕ → ℕ)
    (D : WordBatchInvisDistinguisher F) (n : ℕ) (d : F.Desc) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (ProbComp.eval (OracleComp.replicate (count n) do
          let a ← F.sampleExp n d
          let b ← F.sampleExp n d
          return ((a : ZMod (F.order d)), (b : ZMod (F.order d))))).bind fun ps =>
          ProbComp.eval (D n (d, F.encode d (α • F.generator d),
            ps.map fun p =>
              (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d)))))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin (count n) → ZMod (F.order d) × ZMod (F.order d))).bind
          fun tuple =>
            ProbComp.eval (D n (d, F.encode d (α • F.generator d),
              (List.ofFn tuple).map fun p =>
                (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))))) ≤
      (2 * count n : ℝ≥0) / 2 ^ n := by
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun α => ?_
  have h2 := F.advantage_replicate_pairSample_le n d (count n) fun ps =>
    ProbComp.eval (D n (d, F.encode d (α • F.generator d),
      ps.map fun p =>
        (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))))
  exact h2

private theorem undeniableBatchInvisRand_game_eq (count : ℕ → ℕ)
    (D : WordBatchInvisDistinguisher F) (n : ℕ) (d : F.Desc) :
    ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
      (ProbComp.eval (OracleComp.replicate (count n) do
        let mW ← F.undeniableSampleElem n d
        let zW ← F.undeniableSampleElem n d
        return (mW, zW))).bind fun pairs =>
          ProbComp.eval (D n (d, key.1, pairs))) =
    (ProbComp.eval (F.sampleExp n d)).bind fun x =>
      (ProbComp.eval (OracleComp.replicate (count n) do
        let a ← F.sampleExp n d
        let b ← F.sampleExp n d
        return ((a : ZMod (F.order d)), (b : ZMod (F.order d))))).bind fun ps =>
        ProbComp.eval (D n (d, F.encode d ((x : ZMod (F.order d)) • F.generator d),
          ps.map fun p =>
            (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d)))) := by
  have hsub :
      (OracleComp.replicate (count n) do
        let mW ← F.undeniableSampleElem n d
        let zW ← F.undeniableSampleElem n d
        return (mW, zW)) =
      (List.map fun p : ZMod (F.order d) × ZMod (F.order d) =>
        (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))) <$>
        OracleComp.replicate (count n) do
          let a ← F.sampleExp n d
          let b ← F.sampleExp n d
          return ((a : ZMod (F.order d)), (b : ZMod (F.order d))) := by
    rw [← OracleComp.replicate_map]
    congr 1
    simp [undeniableSampleElem, F.smul_encode]
  rw [hsub]
  simp only [PrimeOrderGroupFamily.schnorrSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def,
    F.smul_encode]

private theorem undeniableBatchInvisRand_adv_exact (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisDistinguisher F) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.toPrimeOrderGroupFamily.multiDDHRandomTupleLaw d (Fin (count n))).bind
            (F.undeniableBatchTest n count D d (α • F.generator d)))
      (F.undeniableBatchInvisRandGame setup count D n) ≤ (1 + 2 * count n : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold undeniableBatchInvisRandGame
  simp only [PMF.monad_bind_eq_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hideal_eq :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.toPrimeOrderGroupFamily.multiDDHRandomTupleLaw d (Fin (count n))).bind
          (F.undeniableBatchTest n count D d (α • F.generator d))) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin (count n) → ZMod (F.order d) × ZMod (F.order d))).bind
          fun tuple =>
            ProbComp.eval (D n (d, F.encode d (α • F.generator d),
              (List.ofFn tuple).map fun p =>
                (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d)))) := by
    simp only [PrimeOrderGroupFamily.multiDDHRandomTupleLaw, undeniableBatchTest, PMF.bind_map,
      Function.comp_def, List.map_ofFn]
  rw [F.undeniableBatchInvisRand_game_eq count D n d, hideal_eq]
  let mid : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (ProbComp.eval (OracleComp.replicate (count n) do
        let a ← F.sampleExp n d
        let b ← F.sampleExp n d
        return ((a : ZMod (F.order d)), (b : ZMod (F.order d))))).bind fun ps =>
        ProbComp.eval (D n (d, F.encode d (α • F.generator d),
          ps.map fun p =>
            (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))))
  have hsum := add_le_add (F.undeniableBatchInvisRand_step1 count D n d)
    (F.undeniableBatchInvisRand_step2 count D n d)
  refine ((Game.advantage_triangle _ mid _).trans hsum).trans_eq ?_
  rw [← add_div]

private theorem undeniableBatchInvis_rerandomize_le (count : ℕ → ℕ)
    (D : WordBatchInvisDistinguisher F) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    Game.advantage
      ((F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
        (F.undeniableBatchTest n count D d u))
      (ProbComp.eval (F.undeniableBatchInvisToDDH count D n d u v w)) ≤
      (2 * count n : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold undeniableBatchInvisToDDH undeniableBatchTest
  simpa only [ProbComp.eval_bind, PMF.monad_bind_eq_bind] using
    F.toPrimeOrderGroupFamily.advantage_replicate_ddhFixedURerandomizeComp_le
      (count n) n d u v w
      (fun pairs => ProbComp.eval (D n (d, F.encode d u,
        pairs.map fun p => (F.encode d p.1, F.encode d p.2))))

/-- Concrete `DDH` reduction bound for multi-message batch signature invisibility. -/
private theorem undeniableBatchInvis_rerand_ddhReal_le (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisDistinguisher F) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d =>
        (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d).bind fun (u, v, w) =>
          (F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
            (F.undeniableBatchTest n count D d u))
      (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableBatchInvisToDDH count D) n) ≤
      (2 * count n : ℝ≥0) / 2 ^ n := by
  have hddh : F.toPrimeOrderGroupFamily.ddhRealGame setup
      (F.undeniableBatchInvisToDDH count D) n =
      (setup n).bind fun d => (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d).bind
        fun (u, v, w) => ProbComp.eval (F.undeniableBatchInvisToDDH count D n d u v w) := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, ddhRealExperiment,
      PrimeOrderGroupFamily.ddhRealTupleLaw, ProbComp.eval_uniform, pmf_norm]
  rw [hddh]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
    Game.advantage_bind_le_nnreal (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d) _ _
      fun ⟨u, v, w⟩ => F.undeniableBatchInvis_rerandomize_le count D n d u v w

private theorem undeniableBatchInvis_ddhRand_rerand_le (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisDistinguisher F) (n : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.undeniableBatchInvisToDDH count D) n)
      ((setup n).bind fun d =>
        (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d).bind fun (u, v, w) =>
          (F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
            (F.undeniableBatchTest n count D d u)) ≤
      (2 * count n : ℝ≥0) / 2 ^ n := by
  have hddh : F.toPrimeOrderGroupFamily.ddhRandomGame setup
      (F.undeniableBatchInvisToDDH count D) n =
      (setup n).bind fun d => (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d).bind
        fun (u, v, w) => ProbComp.eval (F.undeniableBatchInvisToDDH count D n d u v w) := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, ddhRandomExperiment,
      PrimeOrderGroupFamily.ddhRandomTupleLaw, ProbComp.eval_uniform, pmf_norm]
  rw [hddh, Game.advantage_comm]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
    Game.advantage_bind_le_nnreal (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d) _ _
      fun ⟨u, v, w⟩ => F.undeniableBatchInvis_rerandomize_le count D n d u v w

/-- Concrete `DDH` reduction bound for multi-message batch signature invisibility. -/
theorem advantage_undeniableBatchInvis_le_ddh (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableBatchInvisRealGame setup count D n)
        (F.undeniableBatchInvisRandGame setup count D n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableBatchInvisToDDH count D) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.undeniableBatchInvisToDDH count D) n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 + 7 * count n : ℝ≥0) / 2 ^ n := by
  let exactReal : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.toPrimeOrderGroupFamily.multiDDHRealTupleLaw d (Fin (count n)) α).bind
        (F.undeniableBatchTest n count D d (α • F.generator d))
  let rerandReal : Game := (setup n).bind fun d =>
    (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d).bind fun (u, v, w) =>
      (F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
        (F.undeniableBatchTest n count D d u)
  let rerandRand : Game := (setup n).bind fun d =>
    (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d).bind fun (u, v, w) =>
      (F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
        (F.undeniableBatchTest n count D d u)
  let exactRand : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.toPrimeOrderGroupFamily.multiDDHRandomTupleLaw d (Fin (count n))).bind
        (F.undeniableBatchTest n count D d (α • F.generator d))
  have h1 := F.undeniableBatchInvisReal_adv_exact setup count D n
  have h2 : exactReal = rerandReal := by
    dsimp only [exactReal, rerandReal]
    congr 1
    funext d
    exact (F.toPrimeOrderGroupFamily.ddhRealTupleLaw_bind_multiDDHRerandomizeLaw d
      (Fin (count n)) (F.undeniableBatchTest n count D d)).symm
  have h1' : Game.advantage (F.undeniableBatchInvisRealGame setup count D n) rerandReal ≤
      (1 + count n : ℝ≥0) / 2 ^ n := by
    rw [← h2]
    exact h1
  have h3 := F.undeniableBatchInvis_rerand_ddhReal_le setup count D n
  have h4 := F.undeniableBatchInvis_ddhRand_rerand_le setup count D n
  have h5 : Game.advantage rerandRand exactRand ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    F.toPrimeOrderGroupFamily.advantage_bind_le_expected_inv_order (setup n) _ _ fun d =>
      F.toPrimeOrderGroupFamily.advantage_ddhRandomTupleLaw_multiDDHRerandomizeLaw_le d
        (Fin (count n)) (F.undeniableBatchTest n count D d)
  have h6 := F.undeniableBatchInvisRand_adv_exact setup count D n
  calc Game.advantage (F.undeniableBatchInvisRealGame setup count D n)
        (F.undeniableBatchInvisRandGame setup count D n)
      ≤ (1 + count n : ℝ≥0) / 2 ^ n + ((2 * count n : ℝ≥0) / 2 ^ n +
          (Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableBatchInvisToDDH count D) n)
            (F.toPrimeOrderGroupFamily.ddhRandomGame setup
              (F.undeniableBatchInvisToDDH count D) n) +
            ((2 * count n : ℝ≥0) / 2 ^ n +
              ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
                (1 + 2 * count n : ℝ≥0) / 2 ^ n)))) := by
          game_trans [rerandReal,
            F.toPrimeOrderGroupFamily.ddhRealGame setup (F.undeniableBatchInvisToDDH count D) n,
            F.toPrimeOrderGroupFamily.ddhRandomGame setup (F.undeniableBatchInvisToDDH count D) n,
            rerandRand, exactRand]
            using [h1', h3, le_rfl, h4, h5, h6]
    _ = _ := by ring

/-- **Multi-message batch signature invisibility under `DDH`:** for any polynomial-time batch
count `count : ℕ → ℕ`, under `F.toPrimeOrderGroupFamily.DDH setup` every uniform strict PPT
distinguisher has negligible advantage over a batch of `count n` signed random messages. -/
theorem DDH.undeniableBatchInvis {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup) {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (D : WordBatchInvisDistinguisher F) (hD : D.IsPPT) :
    Negligible fun n => Game.advantage (F.undeniableBatchInvisRealGame setup count D n)
      (F.undeniableBatchInvisRandGame setup count D n) := by
  have hddh := hDDH (F.undeniableBatchInvisToDDH count D)
    (F.isPPT_undeniableBatchInvisToDDH hcount hD)
  have hord := hDDH.negligible_expected_inv_order
  negligible using F.advantage_undeniableBatchInvis_le_ddh setup count D

/-! ### Homomorphic chosen-message malleability boundary (without random-oracle hashing) -/

/-- Additive malleability of raw word-level Chaum–van Antwerpen signing on canonical messages:
combining genuine signatures on `m₁` and `m₂` produces a genuine signature on `m₁ + m₂`, so
existential unforgeability and adaptive chosen-message invisibility require hashing `m` before
signing. -/
theorem undeniableSignWord_malleable_add (d : F.Desc) (x : ZMod (F.order d))
    (m₁ m₂ : F.Carrier d) :
    ∃ z₁ z₂,
      F.undeniableSignWord d (F.encScalar d x) (F.encode d m₁) = some z₁ ∧
      F.undeniableSignWord d (F.encScalar d x) (F.encode d m₂) = some z₂ ∧
      F.undeniableSignWord d (F.encScalar d x) (F.add (d, F.encode d m₁, F.encode d m₂)) =
        some (F.add (d, z₁, z₂)) := by
  refine ⟨F.encode d (sign x m₁), F.encode d (sign x m₂),
    F.undeniableSignWord_encode d x m₁, F.undeniableSignWord_encode d x m₂, ?_⟩
  rw [F.add_encode, F.undeniableSignWord_encode, F.add_encode]
  congr 2
  simp only [sign, smul_add]

/-- Key-multiple existential malleability: anyone holding only `pk = x • g` can compute a valid
Chaum–van Antwerpen signature `c • pk = sign x (c • g)` on any chosen scalar multiple `c • g`. -/
theorem undeniable_key_malleable (d : F.Desc) (x c : ZMod (F.order d)) :
    IsValid (F.order d) (F.generator d) (x • F.generator d)
      (c • F.generator d) (c • (x • F.generator d)) :=
  ⟨x, rfl, smul_comm x c (F.generator d)⟩

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
