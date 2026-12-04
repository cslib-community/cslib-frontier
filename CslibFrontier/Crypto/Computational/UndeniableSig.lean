/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Game.Repeat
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
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Word-level undeniable signatures: interactive soundness and no-oracle batch invisibility

An original computational word-level formalization lifting the fixed-group algebraic and `PMF`
core (`CslibFrontier/Crypto/Protocols/UndeniableSig.lean`) to uniform strict-PPT algorithms over
a `DecodablePrimeOrderGroupFamily`, with cheating-signer confirmation/disavowal soundness and
single-key, random-message, no-oracle `CDH`/`DDH` security bounds.

Every signing, confirmation, and disavowal algorithm validates canonical group-element encodings via
`F.isElem`; consequently, a non-canonical signature word can be neither confirmed nor disavowed
(`undeniableDisavowHonest_forgery_fail_le` requires `F.isElem (d, zW) = true`). In every `CDH`
and `DDH` game below, the adversary runs against a single public key on random group-element
messages sampled with `undeniableSampleElem` and has **no** signing, confirmation, or disavowal
oracle:

* **Word-level algorithms:** Reuses `PrimeOrderGroupFamily.schnorrSigKeyGen` for secret/public
  keys `(pkW, skW)` and certifies `undeniableSampleElem`, `undeniableSignWord`,
  `undeniableConfirmChallenge`, `undeniableConfirmCheck`, and `undeniableDisavowCheck`.
* **Confirmation completeness and cheating-signer soundness:** Proves acceptance probability `1`
  for honest confirmation (`undeniableConfirm_complete`), 1-round cheating-signer soundness
  `≤ 1 / q + 2 / 2 ^ n` (`succProbability_undeniableConfirmSound_le`), and `k`-round adaptive
  soundness `≤ (1 / q + 2 / 2 ^ n) ^ k` (unconditionally negligible for `k = n`).
* **Disavowal completeness and false-disavowal soundness:** Proves `0` false disavowals by an
  honest signer on valid signatures, failure probability at most `2 / q + 2 / 2 ^ n` on canonical
  forgeries, and false-disavowal soundness `≤ 1 / q + 4 / 2 ^ n` (and `(1 / q + 4 / 2 ^ n) ^ k`
  across `k` repetitions) against arbitrary two-challenge cheating signers.
* **No-oracle random-message confirmation unforgeability (`CDH`) and single-key batch
  invisibility (`DDH`):** Proves no-oracle random-message interactive confirmation unforgeability
  (`CDH.undeniableConfirmForge_randMsg_noOracle`), and `count n`-message single-key no-oracle
  random-message batch invisibility (`DDH.undeniableBatchInvis_singleKey_randMsg_noOracle`) via
  fixed-secret `MultiDDH` rerandomization. (`undeniableUUFNoOracleGame` is the auxiliary
  non-interactive single-message no-oracle game used inside the confirmation-unforgeability bound.)

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordChallenge`, `WordConfirmInput`,
  `WordDisavowInput`, `WordBatchInvisNoOracleInput`: encoded records via `enc_structure`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableSampleElem`, `undeniableSignWord`,
  `undeniableConfirmChallenge`, `undeniableConfirmCheck`, `undeniableDisavowCheck`: word-level
  algorithms.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableUUFNoOracleGame`,
  `WordConfirmNoOracleForger`, `WordConfirmNoOracleForger.toWordCDH`,
  `undeniableConfirmForgeNoOracleGame`, `undeniableConfirmSoundGame`, `undeniableConfirmMultiRun`,
  `undeniableDisavowHonestGame`, `undeniableDisavowSoundGame`, `undeniableDisavowMultiRun`,
  `WordBatchInvisNoOracleDistinguisher`, `undeniableBatchInvisSingleKeyNoOracleRealGame`,
  `undeniableBatchInvisSingleKeyNoOracleRandGame`, `undeniableBatchInvisSingleKeyNoOracleToDDH`:
  security games and reductions.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_undeniableSampleElem`,
  `computableInPolyTime_undeniableSignWord`, `isPPTOn_undeniableConfirmChallenge`,
  `computableInPolyTime_undeniableConfirmCheck`, `computableInPolyTime_undeniableDisavowCheck`:
  efficiency certificates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableConfirm_complete`,
  `succProbability_undeniableConfirmSound_le`,
  `succProbability_undeniableConfirmMultiSound_le`, `negligible_undeniableConfirmMultiSound`:
  confirmation completeness and unconditional adaptive cheating-signer soundness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.undeniableConfirmForge_randMsg_noOracle`:
  no-oracle random-message interactive confirmation unforgeability under `CDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableDisavowHonest_valid_eq_zero`,
  `undeniableDisavowHonest_forgery_fail_le`, `succProbability_undeniableDisavowSound_le`,
  `succProbability_undeniableDisavowMultiSound_le`, `negligible_undeniableDisavowMultiSound`:
  disavowal completeness and unconditional adaptive false-disavowal soundness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.undeniableBatchInvis_singleKey_randMsg_noOracle`:
  single-key, no-oracle, random-message batch invisibility under `DDH`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (`CDH`/`DDH`).
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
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

/-- Input to a word-level single-key, no-oracle, random-message batch invisibility distinguisher. -/
structure WordBatchInvisNoOracleInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- List of encoded `(msgWord, sigWord)` pairs. -/
  pairs : List (List Bool × List Bool)

/-- `enc_structure` encoding of `WordBatchInvisNoOracleInput`. -/
enc_structure encWordBatchInvisNoOracleInput (F : DecodablePrimeOrderGroupFamily) :
    WordBatchInvisNoOracleInput F where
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

/-- Word-level undeniable signing: validates canonical group-element encoding on `mW` and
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

/-- Word-level confirmation check: validates canonical encodings for `pk`, `z`, and `resp`, and
checks `resp = a • z + b • pk` (so non-canonical `sigWord` cannot be confirmed). -/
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

/-- Word-level disavowal check: validates canonical encodings for `pk`, `z`, `d₁`, `d₂` (so
non-canonical `sigWord` cannot be disavowed), rejects expected confirmation responses
`dᵢ ≠ aᵢ • z + bᵢ • pk`, and checks consistency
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

private theorem encode_challenge_eq (d : F.Desc) (m : F.Carrier d) (a b : ℕ) :
    F.add (d, F.smul (d, a, F.encode d m), F.smul (d, b, F.encode d (F.generator d))) =
      F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
        (a : ZMod (F.order d)) (b : ZMod (F.order d))) := by
  simp only [F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge]

/-- Completeness of challenge-response confirmation on supported keys from `schnorrSigKeyGen`,
canonical messages, and honest `undeniableSignWord` signatures and replies. -/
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
    rw [undeniableSignWord_encode, F.encode_challenge_eq d m a b, undeniableSignWord_encode]
    dsimp only
    rw [F.encScalar_natCast_eq_bits d a, F.encScalar_natCast_eq_bits d b,
      undeniableConfirmCheck_encode, decide_eq_true (by
        simp only [Protocols.UndeniableSig.challenge, sign]; module)]
  exact (congrArg (fun p : PMF Bool => p true)
    (hcongr.trans (PMF.bind_const _ _))).trans (PMF.pure_apply_self true)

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
    have hcongr (a b : ZMod (F.order d)) (respW : List Bool) :
        F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), F.encode d z,
            F.encScalar d a, F.encScalar d b, respW⟩ =
          match F.decode d respW with
          | some y => decide (y = Protocols.UndeniableSig.challenge (x • F.generator d) z a b)
          | none => false := by
      cases hdec : F.decode d respW with
      | none =>
          simp [undeniableConfirmCheck, DecodablePrimeOrderGroupFamily.isElem, hdec]
      | some y =>
          rw [F.encode_eq_of_decode_eq_some hdec, undeniableConfirmCheck_encode]
    have hstep (a b : ZMod (F.order d)) :
        (ProbComp.eval (D (d, F.encode d
          (Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a b)))).map
            (fun respW => F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d),
              F.encode d z, F.encScalar d a, F.encScalar d b, respW⟩) =
        ((ProbComp.eval (D (d, F.encode d
          (Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a b)))).map
            (F.decode d)).map fun r =>
          match r with
          | some y => decide (y = Protocols.UndeniableSig.challenge (x • F.generator d) z a b)
          | none => false := by
      rw [PMF.map_comp]
      exact congrArg (fun f => PMF.map f _) (funext (hcongr a b))
    simp only [hstep]
    refine le_trans (le_of_eq ?_)
      (Protocols.UndeniableSig.bind_decide_challenge_pmf_le (F.generator d) μ x hz'
        fun c => (ProbComp.eval (D (d, F.encode d c))).map (F.decode d))
    congr 1; congr 1; funext a; congr 1; funext b; congr 1; funext r
    cases r <;> simp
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
  rw [F.encScalar_natCast_eq_bits d a, F.encScalar_natCast_eq_bits d b,
    F.encode_challenge_eq d m a b]
  rfl

/-- For any canonical message `m`, key `x`, forged candidate `zW ≠ encode d (sign x m)`, and any
(even computationally unbounded) signer `D`, one confirmation round accepts with probability at most
`(F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n`. -/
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
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (k : ℕ) (st : List Bool) : ProbComp Bool :=
  Game.seqMultiRun (fun st' => do
    let ch ← F.undeniableConfirmChallenge n d mW
    let res ← D (d, st', ch.challengeWord)
    return (F.undeniableConfirmCheck ⟨d, pkW, zW, ch.aBits, ch.bBits, res.1⟩, res.2)) k st

private theorem negligible_inv_order_add_div_pow_two_pow (d : ℕ → F.Desc) {c N : ℕ}
    (hc : 4 * c ≤ 2 ^ N) (f : ℕ → ℝ≥0)
    (hf : ∀ n, f n ≤ ((F.order (d n) : ℝ≥0)⁻¹ + (c : ℝ≥0) / 2 ^ n) ^ n) :
    Negligible f := by
  refine negligible_of_eventually_le
    (negligible_geometric (by norm_num : (3 / 4 : ℝ≥0) < 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  refine (hf n).trans (pow_le_pow_left' ?_ n)
  have hq : (2 : ℝ≥0) ≤ F.order (d n) := by exact_mod_cast (F.prime_order (d n)).two_le
  have hinv : (F.order (d n) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hq
  have hcn : (c : ℝ≥0) / 2 ^ n ≤ 1 / 4 := by
    have hpow : (4 * c : ℝ≥0) ≤ 2 ^ n := by
      exact_mod_cast hc.trans (Nat.pow_le_pow_right (by norm_num) hn)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa [mul_comm] using hpow
  exact (add_le_add hinv hcn).trans_eq (by ext; norm_num)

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
      ((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ k :=
  Game.succProbability_seqMultiRun_le _ (fun st' => by
    simpa only [undeniableConfirmSoundGame, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_map, Function.comp_def, Prod.fst_comp_mk] using
      F.succProbability_undeniableConfirmSound_le n d m x hz
        fun p => Prod.fst <$> D (p.1, st', p.2)) k st

/-- Over `n` sequential confirmation exchanges, every stateful cheating signer succeeds in
confirming a forgery with unconditionally negligible probability (at most `(3 / 4) ^ n` for all
`n ≥ 3`). -/
theorem negligible_undeniableConfirmMultiSound (d : ℕ → F.Desc)
    (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (zW : ℕ → List Bool) (hz : ∀ n, zW n ≠ F.encode (d n) (sign (x n) (m n)))
    (D : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (st : ℕ → List Bool) :
    Negligible fun n => Game.succProbability (ProbComp.eval
      (F.undeniableConfirmMultiRun n (d n) (F.encode (d n) (x n • F.generator (d n)))
        (F.encode (d n) (m n)) (zW n) (D n) n (st n))) :=
  F.negligible_inv_order_add_div_pow_two_pow d (by norm_num : 4 * 2 ≤ 2 ^ 3) _ fun n =>
    F.succProbability_undeniableConfirmMultiSound_le n (d n) (m n) (x n) (hz n) (D n) n (st n)

/-! ### No-oracle random-message unforgeability under `CDH` -/

private theorem isElem_and_some_beq_sign (d : F.Desc) (x : ZMod (F.order d))
    (m : F.Carrier d) (zW : List Bool) :
    (F.isElem (d, zW) && (some zW == F.undeniableSignWord d (F.encScalar d x) (F.encode d m))) =
      decide (zW = F.encode d (sign x m)) := by
  rw [undeniableSignWord_encode]
  by_cases he : zW = F.encode d (sign x m)
  · rw [he, F.isElem_encode]; simp
  · simp [Bool.beq_eq_decide_eq, he]

/-- No-oracle, random-message, single-key universal unforgeability game (`UUF-NMA`) for word-level
undeniable signatures: draw `d ← setup n`, keypair `(pkW, skW) ← schnorrSigKeyGen n d`, and random
target message `mW ← undeniableSampleElem n d`, run `A n (d, pkW, mW)` with no signing,
confirmation, or disavowal oracle, and accept iff `zW` is a canonical group element matching
`undeniableSignWord d skW mW`. -/
@[expose] noncomputable def undeniableUUFNoOracleGame (setup : ℕ → PMF F.Desc)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let mW ← ProbComp.eval (F.undeniableSampleElem n d)
    let zW ← ProbComp.eval (A n (d, key.1, mW))
    return F.isElem (d, zW) && (some zW == F.undeniableSignWord d key.2 mW)

/-- Concrete `2 / 2 ^ n` closeness bound reducing `undeniableUUFNoOracleGame` to `cdhWordGame`. -/
theorem succProbability_undeniableUUFNoOracleGame_le (setup : ℕ → PMF F.Desc)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (F.undeniableUUFNoOracleGame setup A n) ≤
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
  have hadv : Game.advantage (F.undeniableUUFNoOracleGame setup A n)
      (F.toPrimeOrderGroupFamily.cdhWordGame setup A n) ≤ 2 / 2 ^ n := by
    unfold undeniableUUFNoOracleGame PrimeOrderGroupFamily.cdhWordGame Game.withSetup
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, pmf_norm]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    rw [hrew d]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun α β =>
      (ProbComp.eval (A n (d, F.encode d (α • F.generator d),
        F.encode d (β • F.generator d)))).bind
        fun zW => PMF.pure (decide (zW = F.encode d ((α * β) • F.generator d)))
  exact Game.succProbability_le_add_of_advantage_le hadv

/-- Two-stage PPT forger in the no-oracle, random-message, single-key interactive confirmation
unforgeability game: given `(pkW, mW)` with no signing, confirmation, or disavowal oracle, stage 1
outputs `(zW, stW)` and stage 2 answers one confirmation challenge `cW` from `stW`. -/
structure WordConfirmNoOracleForger (F : DecodablePrimeOrderGroupFamily) where
  /-- Stage 1: output candidate `(sigWord, stateWord)`. -/
  forge : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)
  /-- Stage 2: respond to a confirmation challenge `cW` using `stateWord`. -/
  respond : ℕ → List Bool × List Bool → ProbComp (List Bool)

/-- A `WordConfirmNoOracleForger` is PPT when both stages are uniform strict PPT. -/
@[expose] def WordConfirmNoOracleForger.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (A : WordConfirmNoOracleForger F) : Prop :=
  IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput (encProd encBits encBits)
      (fun x => A.forge x.1 x.2) ∧
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun x => A.respond x.1 x.2)

/-- Extract the stage-1 candidate signature as a standalone word-level CDH adversary. -/
@[expose] noncomputable def WordConfirmNoOracleForger.toWordCDH
    {F : DecodablePrimeOrderGroupFamily} (A : WordConfirmNoOracleForger F) :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun n x => Prod.fst <$> A.forge n x

/-- `WordConfirmNoOracleForger.toWordCDH` is uniform strict PPT whenever `A` is PPT. -/
theorem WordConfirmNoOracleForger.isPPT_toWordCDH {F : DecodablePrimeOrderGroupFamily}
    {A : WordConfirmNoOracleForger F} (hA : A.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => A.toWordCDH x.1 x.2) :=
  hA.1.map (ComputableInPolyTime.fst encBits encBits)

/-- No-oracle, random-message, single-key interactive confirmation unforgeability game: `A` gets
`(pkW, mW)` sampled from `schnorrSigKeyGen` and `undeniableSampleElem` with no signing,
confirmation, or disavowal oracle, outputs `(zW, stW)`, and passes one confirmation challenge. -/
@[expose] noncomputable def undeniableConfirmForgeNoOracleGame (setup : ℕ → PMF F.Desc)
    (A : WordConfirmNoOracleForger F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let mW ← ProbComp.eval (F.undeniableSampleElem n d)
    let fs ← ProbComp.eval (A.forge n (d, key.1, mW))
    let ch ← ProbComp.eval (F.undeniableConfirmChallenge n d mW)
    let respW ← ProbComp.eval (A.respond n (fs.2, ch.challengeWord))
    return F.undeniableConfirmCheck ⟨d, key.1, fs.1, ch.aBits, ch.bBits, respW⟩

private theorem undeniableConfirmForgeNoOracleGame_pointwise_le (n : ℕ) (d : F.Desc)
    (A : WordConfirmNoOracleForger F) (x y : ℕ) (fs : List Bool × List Bool) :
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

private theorem undeniableConfirmForgeNoOracleGame_fixed_true_le (n : ℕ) (d : F.Desc)
    (A : WordConfirmNoOracleForger F) :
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
    simp only [WordConfirmNoOracleForger.toWordCDH, PrimeOrderGroupFamily.schnorrSigKeyGen,
      undeniableSampleElem, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def, F.smul_encode]
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
    refine congrArg _ (funext fun fs => ?_)
    rw [F.encScalar_natCast_eq_bits d x, F.isElem_and_some_beq_sign]
  rw [hrew1, hrew2]
  exact Probability.PMF.bind_apply_le_add_const_on_support _ true fun x _ =>
    Probability.PMF.bind_apply_le_add_const_on_support _ true fun y _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun fs _ =>
        F.undeniableConfirmForgeNoOracleGame_pointwise_le n d A x y fs

/-- Concrete bound reducing no-oracle, random-message interactive confirmation unforgeability to
`cdhWordGame`. -/
theorem succProbability_undeniableConfirmForgeNoOracleGame_le (setup : ℕ → PMF F.Desc)
    (A : WordConfirmNoOracleForger F) (n : ℕ) :
    Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n := by
  have hsum :
      (F.undeniableConfirmForgeNoOracleGame setup A n) true ≤
        (F.undeniableUUFNoOracleGame setup A.toWordCDH n) true +
          ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹) + (2 / 2 ^ n : ℝ≥0)) := by
    simp only [undeniableConfirmForgeNoOracleGame, undeniableUUFNoOracleGame,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply]
    calc ∑' d, setup n d *
          ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
            (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
              (ProbComp.eval (A.forge n (d, key.1, mW))).bind fun fs =>
                (ProbComp.eval (F.undeniableConfirmChallenge n d mW)).bind fun ch =>
                  (ProbComp.eval (A.respond n (fs.2, ch.challengeWord))).map fun respW =>
                    F.undeniableConfirmCheck ⟨d, key.1, fs.1, ch.aBits, ch.bBits, respW⟩) true
        ≤ ∑' d, (setup n d *
            ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
              (ProbComp.eval (F.undeniableSampleElem n d)).bind fun mW =>
                (ProbComp.eval (A.toWordCDH n (d, key.1, mW))).map fun zW =>
                  F.isElem (d, zW) && (some zW == F.undeniableSignWord d key.2 mW)) true +
            setup n d * ((F.order d : ℝ≥0∞)⁻¹ + (2 / 2 ^ n : ℝ≥0))) := by
            refine tsum_le_tsum fun d => ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left
              (F.undeniableConfirmForgeNoOracleGame_fixed_true_le n d A) zero_le
      _ = _ := by
            simp only [tsum_add, mul_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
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
  have huuf := F.succProbability_undeniableUUFNoOracleGame_le setup A.toWordCDH n
  calc Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n)
      ≤ Game.succProbability (F.undeniableUUFNoOracleGame setup A.toWordCDH n) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n := by
          simpa [Game.succProbability, add_assoc] using hnn
    _ ≤ (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
          2 / 2 ^ n) + (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n := by
          gcongr
    _ = Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n := by
          ring

/-- **No-oracle, random-message, single-key interactive confirmation unforgeability under `CDH`:**
against a single public key with no signing, confirmation, or disavowal oracle, under `CDH setup`
no uniform strict PPT two-stage forger `WordConfirmNoOracleForger` outputs a candidate signature on
a random message and passes confirmation. -/
theorem CDH.undeniableConfirmForge_randMsg_noOracle {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (A : WordConfirmNoOracleForger F) (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n) := by
  have hword : Negligible fun n =>
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) :=
    (F.cdh_iff_encoded setup).mp hCDH A.toWordCDH (WordConfirmNoOracleForger.isPPT_toWordCDH hA)
  have hord := hCDH.negligible_expected_inv_order
  negligible using F.succProbability_undeniableConfirmForgeNoOracleGame_le setup A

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
  have hfalse :
      F.undeniableDisavowHonestGame n d m x (F.encode d (sign x m)) = PMF.pure false := by
    simp only [undeniableDisavowHonestGame, undeniableConfirmChallenge, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
    simp only [F.encode_challenge_eq, undeniableSignWord_encode, F.encScalar_natCast_eq_bits,
      undeniableDisavowCheck_encode, disavows_sign_iff, ne_eq, not_true_eq_false, and_false,
      decide_false, PMF.bind_const]
  simp [hfalse]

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
  rw [F.encode_challenge_eq d m a₁ b₁, F.encode_challenge_eq d m a₂ b₂,
    undeniableSignWord_encode, undeniableSignWord_encode]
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

/-- Completeness of honest disavowal on canonical forgeries `zW = encode d z` with
`z ≠ sign x m`: failure probability is at most `2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n`.
Non-canonical `zW` fail `helem`, so non-canonical signature words can be neither confirmed nor
disavowed. -/
theorem undeniableDisavowHonest_forgery_fail_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (helem : F.isElem (d, zW) = true)
    (hz : zW ≠ F.encode d (sign x m)) :
    Game.failProbability (F.undeniableDisavowHonestGame n d m x zW) ≤
      2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  obtain ⟨z, _, rfl⟩ := F.exists_decode_eq_some_of_isElem helem
  have hz' : z ≠ sign x m := fun h => hz (congrArg (F.encode d) h)
  let exactGame : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a₂ =>
        PMF.pure (decide (a₁ ≠ 0 ∧ a₂ ≠ 0))
  have hadv := F.undeniableDisavowHonest_adv_exact n d m x hz'
  have hprod : exactGame =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).map fun p =>
        decide (p.1 ≠ 0 ∧ p.2 ≠ 0) := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [exactGame, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      ← PMF.bind_pure_comp]
  have hexact : exactGame false ≤ 2 * (F.order d : ℝ≥0∞)⁻¹ := by
    have hfalse : exactGame false =
        ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).map fun p =>
          !(decide (p.1 ≠ 0 ∧ p.2 ≠ 0))) true := by
      rw [hprod, PMF.map_apply, PMF.map_apply]
      congr 1 with p
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0 <;> simp [h]
    rw [hfalse]
    refine (Probability.PMF.map_true_le_add
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d)))
      (A := fun p => decide (p.1 = 0)) (B := fun p => decide (p.2 = 0))
      fun p _ hp => by simpa [not_and_or] using hp).trans_eq ?_
    have hA : ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).map
        fun p => decide (p.1 = 0)) true = (F.order d : ℝ≥0∞)⁻¹ := by
      rw [show (fun p : ZMod (F.order d) × ZMod (F.order d) => decide (p.1 = 0)) =
          (fun a => decide (a = 0)) ∘ Prod.fst from rfl, ← PMF.map_comp,
        Probability.PMF.uniformOfFintype_prod_map_fst,
        PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]
    have hB : ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).map
        fun p => decide (p.2 = 0)) true = (F.order d : ℝ≥0∞)⁻¹ := by
      rw [show (fun p : ZMod (F.order d) × ZMod (F.order d) => decide (p.2 = 0)) =
          (fun a => decide (a = 0)) ∘ Prod.snd from rfl, ← PMF.map_comp,
        Probability.PMF.uniformOfFintype_prod_map_snd,
        PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]
    rw [hA, hB, two_mul]
  have hexact_nn : Game.failProbability exactGame ≤ 2 * (F.order d : ℝ≥0)⁻¹ := by
    rw [Game.failProbability, ← ENNReal.toNNReal_ofNat, ← ENNReal.toNNReal_natCast,
      ← ENNReal.toNNReal_inv, ← ENNReal.toNNReal_mul]
    exact ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))) hexact
  have hfail : Game.failProbability (F.undeniableDisavowHonestGame n d m x (F.encode d z)) ≤
      Game.failProbability exactGame + 2 / 2 ^ n := by
    have hsucc := Game.succProbability_le_add_of_advantage_le (Game.advantage_comm _ _ ▸ hadv)
    refine le_of_add_le_add_left
      (a := Game.succProbability (F.undeniableDisavowHonestGame n d m x (F.encode d z))) ?_
    calc _ = 1 := Game.succProbability_add_failProbability _
      _ = Game.succProbability exactGame + Game.failProbability exactGame :=
            (Game.succProbability_add_failProbability exactGame).symm
      _ ≤ (Game.succProbability (F.undeniableDisavowHonestGame n d m x (F.encode d z)) +
            2 / 2 ^ n) + Game.failProbability exactGame := add_le_add hsucc le_rfl
      _ = _ := by ring
  exact hfail.trans (add_le_add hexact_nn le_rfl)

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

private theorem undeniableDisavowSound_ideal_le (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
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
  let decPair (res : List Bool × List Bool) : Option (F.Carrier d × F.Carrier d) :=
    match F.decode d res.1, F.decode d res.2 with
    | some d₁, some d₂ => some (d₁, d₂)
    | _, _ => none
  have hcongr (a₁ b₁ a₂ b₂ : ZMod (F.order d)) (res : List Bool × List Bool) :
      F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
          F.encode d (sign x (μ • F.generator d)), F.encScalar d a₁, F.encScalar d b₁, res.1,
          F.encScalar d a₂, F.encScalar d b₂, res.2⟩ =
        match decPair res with
        | some (d₁, d₂) =>
            decide (Disavows (x • F.generator d) (sign x (μ • F.generator d)) a₁ b₁ a₂ b₂ d₁ d₂)
        | none => false := by
    cases h1 : F.decode d res.1 <;> cases h2 : F.decode d res.2
    · simp [decPair, undeniableDisavowCheck, DecodablePrimeOrderGroupFamily.isElem, h1]
    · simp [decPair, undeniableDisavowCheck, DecodablePrimeOrderGroupFamily.isElem, h1]
    · simp [decPair, undeniableDisavowCheck, DecodablePrimeOrderGroupFamily.isElem, h2]
    · simp only [decPair, h1, h2]
      rw [F.encode_eq_of_decode_eq_some h1, F.encode_eq_of_decode_eq_some h2,
        undeniableDisavowCheck_encode]
  have hstep (a₁ b₁ a₂ b₂ : ZMod (F.order d)) :
      let c₁ := Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a₁ b₁
      let c₂ := Protocols.UndeniableSig.challenge (F.generator d) (μ • F.generator d) a₂ b₂
      (ProbComp.eval (D (d, F.encode d c₁, F.encode d c₂))).map
          (fun res => F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d),
            F.encode d (sign x (μ • F.generator d)), F.encScalar d a₁, F.encScalar d b₁, res.1,
            F.encScalar d a₂, F.encScalar d b₂, res.2⟩) =
      ((ProbComp.eval (D (d, F.encode d c₁, F.encode d c₂))).map decPair).map fun r =>
        match r with
        | some (d₁, d₂) =>
            decide (Disavows (x • F.generator d) (sign x (μ • F.generator d)) a₁ b₁ a₂ b₂ d₁ d₂)
        | none => false := by
    dsimp only
    rw [PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext (hcongr a₁ b₁ a₂ b₂))
  simp only [hstep]
  refine le_trans (le_of_eq ?_)
    (Protocols.UndeniableSig.bind_decide_disavows_pmf_le (F.generator d) μ x
      fun c₁ c₂ => (ProbComp.eval (D (d, F.encode d c₁, F.encode d c₂))).map decPair)
  congr 1; congr 1; funext a₁; congr 1; funext b₁; congr 1; funext a₂; congr 1; funext b₂
  congr 1; funext r
  cases r <;> simp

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
  rw [F.encode_challenge_eq d m a₁ b₁, F.encode_challenge_eq d m a₂ b₂,
    F.encScalar_natCast_eq_bits d a₁, F.encScalar_natCast_eq_bits d b₁,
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
      ProbComp ((List Bool × List Bool) × List Bool))
    (k : ℕ) (st : List Bool) : ProbComp Bool :=
  Game.seqMultiRun (fun st' => do
    let ch₁ ← F.undeniableConfirmChallenge n d mW
    let ch₂ ← F.undeniableConfirmChallenge n d mW
    let ((d₁W, d₂W), st'') ← D (d, st', ch₁.challengeWord, ch₂.challengeWord)
    return (F.undeniableDisavowCheck ⟨d, pkW, zW, ch₁.aBits, ch₁.bBits, d₁W,
      ch₂.aBits, ch₂.bBits, d₂W⟩, st'')) k st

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
      ((F.order d : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ k :=
  Game.succProbability_seqMultiRun_le _ (fun st' => by
    simpa only [undeniableDisavowSoundGame, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_map, Function.comp_def, Prod.fst_comp_mk] using
      F.succProbability_undeniableDisavowSound_le n d m x fun p =>
        Prod.fst <$> D (p.1, st', p.2.1, p.2.2)) k st

/-- Over `n` sequential repetitions, false-disavowal probability against any cheating signer is
unconditionally negligible (at most `(3 / 4) ^ n` for all `n ≥ 4`). -/
theorem negligible_undeniableDisavowMultiSound (d : ℕ → F.Desc)
    (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (D : ℕ → F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool))
    (st : ℕ → List Bool) :
    Negligible fun n => Game.succProbability (ProbComp.eval
      (F.undeniableDisavowMultiRun n (d n) (F.encode (d n) (x n • F.generator (d n)))
        (F.encode (d n) (m n)) (F.encode (d n) (sign (x n) (m n))) (D n) n (st n))) :=
  F.negligible_inv_order_add_div_pow_two_pow d (by norm_num : 4 * 4 ≤ 2 ^ 4) _ fun n =>
    F.succProbability_undeniableDisavowMultiSound_le n (d n) (m n) (x n) (D n) n (st n)

/-! ### Single-key, no-oracle, random-message batch invisibility under `DDH` -/

/-- Word-level distinguisher receiving `(pkW, [(m₁, z₁), ..., (m_k, z_k)])` for a single public key
with random messages and no signing, confirmation, or disavowal oracle. -/
abbrev WordBatchInvisNoOracleDistinguisher (F : DecodablePrimeOrderGroupFamily) : Type :=
  ℕ → F.Desc × List Bool × List (List Bool × List Bool) → ProbComp Bool

/-- A `WordBatchInvisNoOracleDistinguisher` is PPT when one uniform strict PPT machine reads
`encWordBatchInvisNoOracleInput`. -/
@[expose] def WordBatchInvisNoOracleDistinguisher.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (D : WordBatchInvisNoOracleDistinguisher F) : Prop :=
  IsPPTOn F.encWordBatchInvisNoOracleInput encBool fun x =>
    D x.secParam (x.groupParameters, x.pkWord, x.pairs)

/-- Single-key, no-oracle, random-message batch invisibility real game with `count n` signed
random messages under one key. -/
@[expose] noncomputable def undeniableBatchInvisSingleKeyNoOracleRealGame
    (setup : ℕ → PMF F.Desc) (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let msgs ← ProbComp.eval (OracleComp.replicate (count n) (F.undeniableSampleElem n d))
    let pairs := msgs.map fun mW => (mW, (F.undeniableSignWord d key.2 mW).getD [])
    ProbComp.eval (D n (d, key.1, pairs))

/-- Single-key, no-oracle, random-message batch invisibility random game with `count n`
independent random `(mᵢ, zᵢ)` pairs under one key. -/
@[expose] noncomputable def undeniableBatchInvisSingleKeyNoOracleRandGame
    (setup : ℕ → PMF F.Desc) (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let key ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
    let pairs ← ProbComp.eval (OracleComp.replicate (count n) do
      let mW ← F.undeniableSampleElem n d
      let zW ← F.undeniableSampleElem n d
      return (mW, zW))
    ProbComp.eval (D n (d, key.1, pairs))

/-- Reduction turning a `WordBatchInvisNoOracleDistinguisher` into a typed `DDHDistinguisher` via
fixed-secret `MultiDDH` rerandomization. -/
@[expose] noncomputable def undeniableBatchInvisSingleKeyNoOracleToDDH (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun n d u v w => do
    let pairs ← OracleComp.replicate (count n)
      (F.toPrimeOrderGroupFamily.ddhFixedURerandomizeComp n d u v w)
    D n (d, F.encode d u, pairs.map fun p => (F.encode d p.1, F.encode d p.2))

/-- `undeniableBatchInvisSingleKeyNoOracleToDDH` preserves uniform strict PPT. -/
theorem isPPT_undeniableBatchInvisSingleKeyNoOracleToDDH {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    {D : WordBatchInvisNoOracleDistinguisher F} (hD : D.IsPPT) :
    (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D).IsPPT := by
  change IsPPTOn F.encWordBatchInvisNoOracleInput encBool _ at hD
  obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor F.encWordBatchInvisNoOracleInput_apply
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
  unfold undeniableBatchInvisSingleKeyNoOracleToDDH
  simp only [OracleComp.replicate_map, bind_map_left, hfun, Function.comp_apply]

private noncomputable def undeniableBatchTest (n : ℕ) (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (d : F.Desc) (u : F.Carrier d)
    (tuple : Fin (count n) → F.Carrier d × F.Carrier d) : Game :=
  ProbComp.eval (D n (d, F.encode d u,
    (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)))

private theorem undeniableBatchInvisSingleKeyNoOracleReal_game_eq (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) (d : F.Desc) :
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

private theorem undeniableBatchInvisSingleKeyNoOracleReal_adv_exact (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.toPrimeOrderGroupFamily.multiDDHRealTupleLaw d (Fin (count n)) α).bind
            (F.undeniableBatchTest n count D d (α • F.generator d))) ≤
      (1 + count n : ℝ≥0) / 2 ^ n := by
  unfold undeniableBatchInvisSingleKeyNoOracleRealGame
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
  rw [F.undeniableBatchInvisSingleKeyNoOracleReal_game_eq count D n d, hideal_eq]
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
  have h2 :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (ProbComp.eval (OracleComp.replicate (count n)
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind fun ys =>
            ProbComp.eval (D n (d, F.encode d (α • F.generator d),
              ys.map fun y =>
                (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d)))))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin (count n) → ZMod (F.order d))).bind fun tuple =>
            ProbComp.eval (D n (d, F.encode d (α • F.generator d),
              (List.ofFn tuple).map fun y =>
                (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d))))) ≤
        (count n : ℝ≥0) * (1 / 2 ^ n) :=
    Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun α =>
      Game.advantage_replicate_uniform_le (count n)
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)
        (fun k => by
          simpa only [ProbComp.eval_map, PMF.bind_map, Function.comp_def] using
            F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d k)
        fun ys => ProbComp.eval (D n (d, F.encode d (α • F.generator d),
          ys.map fun y =>
            (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d))))
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + (count n : ℝ≥0) * (1 / 2 ^ n) := add_le_add h1 h2
    _ = (1 + count n : ℝ≥0) / 2 ^ n := by ring

private noncomputable def undeniablePairSample (n : ℕ) (d : F.Desc) :
    ProbComp (ZMod (F.order d) × ZMod (F.order d)) := do
  let a ← F.sampleExp n d
  let b ← F.sampleExp n d
  return ((a : ZMod (F.order d)), (b : ZMod (F.order d)))

private noncomputable def undeniableBatchPairCont
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) (d : F.Desc) (α : ZMod (F.order d))
    (ps : List (ZMod (F.order d) × ZMod (F.order d))) : Game :=
  ProbComp.eval (D n (d, F.encode d (α • F.generator d),
    ps.map fun p => (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))))

private theorem undeniableBatchInvisSingleKeyNoOracleRand_game_eq (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) (d : F.Desc) :
    ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
      (ProbComp.eval (OracleComp.replicate (count n) do
        let mW ← F.undeniableSampleElem n d
        let zW ← F.undeniableSampleElem n d
        return (mW, zW))).bind fun pairs =>
          ProbComp.eval (D n (d, key.1, pairs))) =
    (ProbComp.eval (F.sampleExp n d)).bind fun x =>
      (ProbComp.eval (OracleComp.replicate (count n) (F.undeniablePairSample n d))).bind
        (F.undeniableBatchPairCont D n d x) := by
  have hsub :
      (OracleComp.replicate (count n) do
        let mW ← F.undeniableSampleElem n d
        let zW ← F.undeniableSampleElem n d
        return (mW, zW)) =
      (List.map fun p : ZMod (F.order d) × ZMod (F.order d) =>
        (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))) <$>
        OracleComp.replicate (count n) (F.undeniablePairSample n d) := by
    rw [← OracleComp.replicate_map]
    congr 1
    simp [undeniableSampleElem, undeniablePairSample, F.smul_encode]
  rw [hsub]
  simp only [PrimeOrderGroupFamily.schnorrSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def,
    F.smul_encode]
  rfl

private theorem advantage_bind_pairSampleExp_le (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) × ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.undeniablePairSample n d)).bind k)
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind k) ≤
      2 / 2 ^ n := by
  rw [← PMF.uniformOfFintype_prod]
  simpa only [undeniablePairSample, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
    Function.comp_def] using
    F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun a b => k (a, b)

private theorem undeniableBatchInvisSingleKeyNoOracleRand_fixed_adv_le
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) (d : F.Desc) :
    Game.advantage
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).bind fun key =>
        (ProbComp.eval (OracleComp.replicate (count n) do
          let mW ← F.undeniableSampleElem n d
          let zW ← F.undeniableSampleElem n d
          return (mW, zW))).bind fun pairs =>
            ProbComp.eval (D n (d, key.1, pairs)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.toPrimeOrderGroupFamily.multiDDHRandomTupleLaw d (Fin (count n))).bind
          (F.undeniableBatchTest n count D d (α • F.generator d))) ≤
      (1 + 2 * count n : ℝ≥0) / 2 ^ n := by
  have hideal_eq :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (F.toPrimeOrderGroupFamily.multiDDHRandomTupleLaw d (Fin (count n))).bind
          (F.undeniableBatchTest n count D d (α • F.generator d))) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin (count n) → ZMod (F.order d) × ZMod (F.order d))).bind
          fun tuple => F.undeniableBatchPairCont D n d α (List.ofFn tuple) := by
    simp only [PrimeOrderGroupFamily.multiDDHRandomTupleLaw, undeniableBatchTest,
      undeniableBatchPairCont, PMF.bind_map, Function.comp_def, List.map_ofFn]
  rw [F.undeniableBatchInvisSingleKeyNoOracleRand_game_eq count D n d, hideal_eq]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (ProbComp.eval (OracleComp.replicate (count n) (F.undeniablePairSample n d))).bind
        (F.undeniableBatchPairCont D n d α)) _).trans ?_
  have h1 := F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun α =>
    (ProbComp.eval (OracleComp.replicate (count n) (F.undeniablePairSample n d))).bind
      (F.undeniableBatchPairCont D n d α)
  have h2 :
      Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (ProbComp.eval (OracleComp.replicate (count n) (F.undeniablePairSample n d))).bind
            (F.undeniableBatchPairCont D n d α))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin (count n) → ZMod (F.order d) × ZMod (F.order d))).bind
            fun tuple => F.undeniableBatchPairCont D n d α (List.ofFn tuple)) ≤
        (count n : ℝ≥0) * (2 / 2 ^ n) :=
    Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun α =>
      Game.advantage_replicate_uniform_le (count n)
        (F.undeniablePairSample n d) (F.advantage_bind_pairSampleExp_le n d)
        (F.undeniableBatchPairCont D n d α)
  calc
    _ ≤ (1 : ℝ≥0) / 2 ^ n + (count n : ℝ≥0) * (2 / 2 ^ n) := add_le_add h1 h2
    _ = (1 + 2 * count n : ℝ≥0) / 2 ^ n := by ring

private theorem undeniableBatchInvisSingleKeyNoOracleRand_adv_exact (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (F.toPrimeOrderGroupFamily.multiDDHRandomTupleLaw d (Fin (count n))).bind
            (F.undeniableBatchTest n count D d (α • F.generator d)))
      (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) ≤
        (1 + 2 * count n : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold undeniableBatchInvisSingleKeyNoOracleRandGame
  simp only [PMF.monad_bind_eq_bind]
  exact Game.advantage_bind_le_nnreal (setup n) _ _
    (F.undeniableBatchInvisSingleKeyNoOracleRand_fixed_adv_le count D n)

private theorem undeniableBatchInvisSingleKeyNoOracle_rerandomize_le (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    Game.advantage
      ((F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
        (F.undeniableBatchTest n count D d u))
      (ProbComp.eval (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D n d u v w)) ≤
      (2 * count n : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold undeniableBatchInvisSingleKeyNoOracleToDDH undeniableBatchTest
  simpa only [ProbComp.eval_bind, PMF.monad_bind_eq_bind] using
    F.toPrimeOrderGroupFamily.advantage_replicate_ddhFixedURerandomizeComp_le
      (count n) n d u v w
      (fun pairs => ProbComp.eval (D n (d, F.encode d u,
        pairs.map fun p => (F.encode d p.1, F.encode d p.2))))

private theorem undeniableBatchInvisSingleKeyNoOracle_rerand_ddhReal_le (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage
      ((setup n).bind fun d =>
        (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d).bind fun (u, v, w) =>
          (F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
            (F.undeniableBatchTest n count D d u))
      (F.toPrimeOrderGroupFamily.ddhRealGame setup
        (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n) ≤
      (2 * count n : ℝ≥0) / 2 ^ n := by
  have hddh : F.toPrimeOrderGroupFamily.ddhRealGame setup
      (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n =
      (setup n).bind fun d => (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d).bind
        fun (u, v, w) => ProbComp.eval
          (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D n d u v w) := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, ddhRealExperiment,
      PrimeOrderGroupFamily.ddhRealTupleLaw, ProbComp.eval_uniform, pmf_norm]
  rw [hddh]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
    Game.advantage_bind_le_nnreal (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d) _ _
      fun ⟨u, v, w⟩ =>
        F.undeniableBatchInvisSingleKeyNoOracle_rerandomize_le count D n d u v w

private theorem undeniableBatchInvisSingleKeyNoOracle_ddhRand_rerand_le (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup
        (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n)
      ((setup n).bind fun d =>
        (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d).bind fun (u, v, w) =>
          (F.toPrimeOrderGroupFamily.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind
            (F.undeniableBatchTest n count D d u)) ≤
      (2 * count n : ℝ≥0) / 2 ^ n := by
  have hddh : F.toPrimeOrderGroupFamily.ddhRandomGame setup
      (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n =
      (setup n).bind fun d => (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d).bind
        fun (u, v, w) => ProbComp.eval
          (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D n d u v w) := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, ddhRandomExperiment,
      PrimeOrderGroupFamily.ddhRandomTupleLaw, ProbComp.eval_uniform, pmf_norm]
  rw [hddh, Game.advantage_comm]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
    Game.advantage_bind_le_nnreal (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d) _ _
      fun ⟨u, v, w⟩ =>
        F.undeniableBatchInvisSingleKeyNoOracle_rerandomize_le count D n d u v w

/-- Concrete `DDH` reduction bound for single-key, no-oracle, random-message batch signature
invisibility. -/
theorem advantage_undeniableBatchInvisSingleKeyNoOracle_le_ddh (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup
          (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup
          (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n) +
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
  have h1 := F.undeniableBatchInvisSingleKeyNoOracleReal_adv_exact setup count D n
  have h2 : exactReal = rerandReal := by
    dsimp only [exactReal, rerandReal]
    congr 1
    funext d
    exact (F.toPrimeOrderGroupFamily.ddhRealTupleLaw_bind_multiDDHRerandomizeLaw d
      (Fin (count n)) (F.undeniableBatchTest n count D d)).symm
  have h1' : Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
      rerandReal ≤ (1 + count n : ℝ≥0) / 2 ^ n := by
    rw [← h2]
    exact h1
  have h3 := F.undeniableBatchInvisSingleKeyNoOracle_rerand_ddhReal_le setup count D n
  have h4 := F.undeniableBatchInvisSingleKeyNoOracle_ddhRand_rerand_le setup count D n
  have h5 : Game.advantage rerandRand exactRand ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    F.toPrimeOrderGroupFamily.advantage_bind_le_expected_inv_order (setup n) _ _ fun d =>
      F.toPrimeOrderGroupFamily.advantage_ddhRandomTupleLaw_multiDDHRerandomizeLaw_le d
        (Fin (count n)) (F.undeniableBatchTest n count D d)
  have h6 := F.undeniableBatchInvisSingleKeyNoOracleRand_adv_exact setup count D n
  calc Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n)
      ≤ (1 + count n : ℝ≥0) / 2 ^ n + ((2 * count n : ℝ≥0) / 2 ^ n +
          (Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame setup
              (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n)
            (F.toPrimeOrderGroupFamily.ddhRandomGame setup
              (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n) +
            ((2 * count n : ℝ≥0) / 2 ^ n +
              ((∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
                (1 + 2 * count n : ℝ≥0) / 2 ^ n)))) := by
          game_trans [rerandReal,
            F.toPrimeOrderGroupFamily.ddhRealGame setup
              (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n,
            F.toPrimeOrderGroupFamily.ddhRandomGame setup
              (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D) n,
            rerandRand, exactRand]
            using [h1', h3, le_rfl, h4, h5, h6]
    _ = _ := by ring

/-- **Single-key, no-oracle, random-message batch signature invisibility under `DDH`:** for any
polynomial-time batch count `count : ℕ → ℕ`, under `F.toPrimeOrderGroupFamily.DDH setup` every
uniform strict PPT distinguisher has negligible advantage distinguishing `count n` signed random
messages under a single public key from independent random pairs (without signing, confirmation,
or disavowal oracles). -/
theorem DDH.undeniableBatchInvis_singleKey_randMsg_noOracle {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup) {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (D : WordBatchInvisNoOracleDistinguisher F) (hD : D.IsPPT) :
    Negligible fun n =>
      Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) := by
  have hddh := hDDH (F.undeniableBatchInvisSingleKeyNoOracleToDDH count D)
    (F.isPPT_undeniableBatchInvisSingleKeyNoOracleToDDH hcount hD)
  have hord := hDDH.negligible_expected_inv_order
  negligible using F.advantage_undeniableBatchInvisSingleKeyNoOracle_le_ddh setup count D

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
