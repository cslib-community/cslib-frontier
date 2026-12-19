/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CompositeSig.Combiner
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# BUFF Security Properties (`CEO`, `DEO`, `MBS`, `NR`) for Composite Signatures

Formalizes the public-key-bound BUFF transform (Cremers, Düzlü, Fiedler, Fischlin, and Janson,
IEEE S&P 2021) applied on top of our LAMPS Composite ML-DSA combiner
([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), Section 9.3), together with a defensive
counterexample proving that omitting public-key binding breaks exclusive ownership (`CEO`/`DEO`):

* **Public-key-bound composite transcript (`buffInput`, `buffKeyGen`, `buffSign`, `buffVerify`):**
  encodes `buffInput pk msg := encProd encBits encBits (pk, msg)`, hashes `h = H hk (buffInput pk
  msg)`, signs `tag ++ h` with both `S₁` and `S₂`, and outputs `encBuffSig ⟨compSig, h⟩`.
  Verification checks canonical serialization, `transcriptTag == H hk (buffInput pk msg)`, and
  both component verifications.
* **Exclusive Ownership (`BuffCEO`, `BuffDEO`) and Message-Bound Signatures (`BuffMBS`):**
  tight loss-1 concrete and asymptotic reductions to `CollisionResistant H` (`buff_ceo_of_crhf`,
  `buff_deo_of_crhf`, `buff_mbs_of_crhf`) via explicit uniform strict PPT collision finders
  (`ceoToCollisionFinder`, `deoToCollisionFinder`, `mbsToCollisionFinder`), plus the exact
  CEO-to-DEO game equivalence `eval_ceoGame_eq_deoGame`.
* **Non-Resignability in the Random Oracle Model (`BuffNRROM`):** exact concrete query-bounded
  upper bound `((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)` (`succProbability_nrRomGame_le`) via an
  `OracleComp.IdenticalUntilBad` decoupling hop and
  `BitString.toOuterMeasure_uniformList_finset_le`, yielding unconditional asymptotic `BuffNRROM`
  against all uniform strict oracle-PPT adversaries (`buff_nr_rom`).
* **Defensive counterexample (`not_plainCeo_of_altKey`):** omitting public-key binding from the
  pre-hash (`plainCeoGame`, hashing only `msg`) lets a 1-query oracle-PPT attacker
  (`unpkBoundCeoAttacker`) break `CEO` with exact probability `1` whenever a component admits an
  efficient alternate accepting public key `altPK₁ pk₁ ≠ pk₁`.

## Main definitions

* `Cslib.Crypto.CompositeSig.BuffPK`, `BuffSK`, `BuffSigVal`, `buffInput`: BUFF composite keys,
  signatures, and injective public-key-bound hash input.
* `Cslib.Crypto.CompositeSig.buffKeyGen`, `buffSign`, `buffVerifyWithDigest`, `buffVerify`:
  BUFF-transformed composite signature algorithms.
* `Cslib.Crypto.CompositeSig.ceoGame`, `BuffCEO`, `deoGame`, `BuffDEO`, `mbsGame`, `BuffMBS`,
  `nrRomGame`, `BuffNRROM`: canonical BUFF security games and definitions.
* `Cslib.Crypto.CompositeSig.ceoToCollisionFinder`, `deoToCollisionFinder`,
  `mbsToCollisionFinder`: explicit PPT collision-finding reductions.
* `Cslib.Crypto.CompositeSig.plainCeoGame`, `unpkBoundCeoAttacker`: un-key-bound CEO game and
  1-query counterexample attacker.

## Main results

* `Cslib.Crypto.CompositeSig.verify_sign_buff`: completeness of the BUFF composite transform.
* `Cslib.Crypto.CompositeSig.succProbability_ceoGame_le`, `buff_ceo_of_crhf`: Conservative
  Exclusive Ownership under `CollisionResistant H`.
* `Cslib.Crypto.CompositeSig.succProbability_deoGame_le`, `buff_deo_of_crhf`,
  `eval_ceoGame_eq_deoGame`: Destructive Exclusive Ownership under `CollisionResistant H` and exact
  CEO-to-DEO game equivalence.
* `Cslib.Crypto.CompositeSig.succProbability_mbsGame_le`, `buff_mbs_of_crhf`: malicious-key
  Message-Bound Signatures under `CollisionResistant H`.
* `Cslib.Crypto.CompositeSig.succProbability_nrRomGame_le`, `buff_nr_rom`: Non-Resignability in
  the Random Oracle Model with concrete bound `(Q + 1) / 2 ^ n`.
* `Cslib.Crypto.CompositeSig.succProbability_plainCeoGame_unpkBound_eq_one`,
  `not_plainCeo_of_altKey`: missing-PK-binding CEO counterexample.

## References

* C. Cremers, S. Düzlü, R. Fiedler, M. Fischlin, C. Janson, *BUFFing Signature Schemes Beyond
  Unforgeability and the Case of Post-Quantum Signatures*, IEEE S&P 2021, Section III
  (BUFF transform and Theorem 3.1).
* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Section 9.3.
-/

@[expose] public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### BUFF composite domain records and codecs -/

/-- BUFF composite public key (excluding the shared hash-function key `hk`). -/
structure BuffPK where
  /-- Post-quantum component public key. -/
  pqPK : List Bool
  /-- Traditional component public key. -/
  tradPK : List Bool
  deriving DecidableEq, Repr

/-- BUFF composite secret key storing both component signing keys and their public keys so signing
can bind `encBuffPK ⟨pqPK, tradPK⟩` into the transcript hash. -/
structure BuffSK where
  /-- Post-quantum component secret key. -/
  pqSK : List Bool
  /-- Traditional component secret key. -/
  tradSK : List Bool
  /-- Post-quantum component public key. -/
  pqPK : List Bool
  /-- Traditional component public key. -/
  tradPK : List Bool
  deriving DecidableEq, Repr

/-- BUFF composite signature pairing the serialized composite signature with the public-key-bound
transcript digest `h = H(pk, msg)`. -/
structure BuffSigVal where
  /-- Serialized composite signature `encCompositeSig ⟨σ₁, σ₂⟩`. -/
  compSig : List Bool
  /-- Public-key-bound transcript digest `h`. -/
  transcriptTag : List Bool
  deriving DecidableEq, Repr

/-- Output tuple for the Conservative Exclusive Ownership (`CEO`) game. -/
structure BuffCeoOutput where
  /-- Shared message verifying under both `pk₁` and `altPK`. -/
  msg : List Bool
  /-- Shared BUFF signature. -/
  sig : List Bool
  /-- Alternate public key `altPK ≠ pk₁`. -/
  altPK : List Bool
  deriving DecidableEq, Repr

/-- Output tuple for the Destructive Exclusive Ownership (`DEO`) game. -/
structure BuffDeoOutput where
  /-- Message verifying under the honest key `pk₁`. -/
  msg₁ : List Bool
  /-- Message verifying under the alternate key `altPK`. -/
  msg₂ : List Bool
  /-- Shared BUFF signature. -/
  sig : List Bool
  /-- Alternate public key `altPK ≠ pk₁`. -/
  altPK : List Bool
  deriving DecidableEq, Repr

/-- Output tuple for the strong malicious-key Message-Bound Signatures (`MBS`) game. -/
structure BuffMbsOutput where
  /-- First (adversary-chosen) public key. -/
  pk₁ : List Bool
  /-- Second (adversary-chosen) public key. -/
  pk₂ : List Bool
  /-- First message. -/
  msg₁ : List Bool
  /-- Second message (`msg₁ ≠ msg₂`). -/
  msg₂ : List Bool
  /-- Shared BUFF signature. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `BuffPK`. -/
dec_structure encBuffPK buffPKDecoder : BuffPK where
  pqPK : Decoder.bits,
  tradPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffSK`. -/
dec_structure encBuffSK buffSKDecoder : BuffSK where
  pqSK : Decoder.bits,
  tradSK : Decoder.bits,
  pqPK : Decoder.bits,
  tradPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffSigVal`. -/
dec_structure encBuffSig buffSigDecoder : BuffSigVal where
  compSig : Decoder.bits,
  transcriptTag : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffCeoOutput`. -/
dec_structure encBuffCeoOutput buffCeoOutputDecoder : BuffCeoOutput where
  msg : Decoder.bits,
  sig : Decoder.bits,
  altPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffDeoOutput`. -/
dec_structure encBuffDeoOutput buffDeoOutputDecoder : BuffDeoOutput where
  msg₁ : Decoder.bits,
  msg₂ : Decoder.bits,
  sig : Decoder.bits,
  altPK : Decoder.bits

/-- Encoding and total polynomial-time decoder for `BuffMbsOutput`. -/
dec_structure encBuffMbsOutput buffMbsOutputDecoder : BuffMbsOutput where
  pk₁ : Decoder.bits,
  pk₂ : Decoder.bits,
  msg₁ : Decoder.bits,
  msg₂ : Decoder.bits,
  sig : Decoder.bits

/-! ### Injective public-key-bound hash input -/

/-- Canonical injective encoding of `(pk, msg)` fed into the BUFF transcript hash. -/
def buffInput (pkBits msg : List Bool) : List Bool :=
  encProd encBits encBits (pkBits, msg)

@[simp, scoped grind =] theorem undelimit_buffInput (pkBits msg : List Bool) :
    undelimit (buffInput pkBits msg) = pkBits := by
  simp [buffInput]

@[simp, scoped grind =] theorem dropDelimited_buffInput (pkBits msg : List Bool) :
    dropDelimited (buffInput pkBits msg) = msg := by
  simp [buffInput]

/-- `buffInput` is injective in both the public key and the message. -/
theorem buffInput_injective {pk₁ pk₂ m₁ m₂ : List Bool}
    (h : buffInput pk₁ m₁ = buffInput pk₂ m₂) : pk₁ = pk₂ ∧ m₁ = m₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg undelimit h
  · simpa using congrArg dropDelimited h

/-! ### BUFF-transformed composite signature algorithms -/

section BuffAlgorithms

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- BUFF composite key generation: independently generate `(pk₁, sk₁) ← S₁.keyGen n` and
`(pk₂, sk₂) ← S₂.keyGen n`, storing the public keys inside `BuffSK`. -/
noncomputable def buffKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let (pk₁, sk₁) ← S₁.keyGen n
  let (pk₂, sk₂) ← S₂.keyGen n
  return (encBuffPK ⟨pk₁, pk₂⟩, encBuffSK ⟨sk₁, sk₂, pk₁, pk₂⟩)

/-- BUFF composite signing with pre-hash key `hk`: compute `h = H hk (buffInput pk msg)`, sign
`tag ++ h` under both `S₁` and `S₂`, and return `encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, h⟩`. -/
def buffSign (hk sk msg : List Bool) : ProbComp (List Bool) := do
  let skRec := buffSKDecoder.decode sk
  let pkBits := encBuffPK ⟨skRec.pqPK, skRec.tradPK⟩
  let h := H hk (buffInput pkBits msg)
  let m' := tag ++ h
  let σ₁ ← S₁.sign skRec.pqSK m'
  let σ₂ ← S₂.sign skRec.tradSK m'
  return encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, h⟩

/-- BUFF composite verification given an already-computed transcript digest `h` (used by both the
standard-model verifier `buffVerify` and the random-oracle verifier in `nrRomGame`). -/
def buffVerifyWithDigest (pk h sig : List Bool) : Bool :=
  let pkRec := buffPKDecoder.decode pk
  let sigRec := buffSigDecoder.decode sig
  let compRec := compositeSigDecoder.decode sigRec.compSig
  let m' := tag ++ h
  (sig == encBuffSig sigRec) && (sigRec.transcriptTag == h) &&
    (sigRec.compSig == encCompositeSig compRec) &&
    S₁.verify pkRec.pqPK m' compRec.pqSig && S₂.verify pkRec.tradPK m' compRec.tradSig

/-- Standard-model BUFF composite verification under hash key `hk`. -/
def buffVerify (hk pk msg sig : List Bool) : Bool :=
  buffVerifyWithDigest S₁ S₂ tag pk (H hk (buffInput pk msg)) sig

/-- If `buffVerifyWithDigest` accepts, then the signature's embedded `transcriptTag` equals `h`. -/
theorem transcriptTag_eq_of_buffVerifyWithDigest {pk h sig : List Bool}
    (hver : buffVerifyWithDigest S₁ S₂ tag pk h sig = true) :
    (buffSigDecoder.decode sig).transcriptTag = h := by
  unfold buffVerifyWithDigest at hver
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  exact hver.1.1.1.2

/-- If `buffVerify` accepts `(pk, msg, sig)` under `hk`, then
`(buffSigDecoder.decode sig).transcriptTag` equals `H hk (buffInput pk msg)`. -/
theorem transcriptTag_eq_of_buffVerify {hk pk msg sig : List Bool}
    (hver : buffVerify S₁ S₂ H tag hk pk msg sig = true) :
    (buffSigDecoder.decode sig).transcriptTag = H hk (buffInput pk msg) :=
  transcriptTag_eq_of_buffVerifyWithDigest S₁ S₂ tag hver

/-- Completeness of `buffKeyGen` / `buffSign` / `buffVerify`. -/
theorem verify_sign_buff (n : ℕ) (hk pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (buffKeyGen S₁ S₂ n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (buffSign S₁ S₂ H tag hk sk msg)).support) :
    buffVerify S₁ S₂ H tag hk pk msg sig = true := by
  supp_cases hkeys [buffKeyGen] with ⟨⟨pk₁, sk₁⟩, h₁, ⟨pk₂, sk₂⟩, h₂, hpair⟩
  obtain ⟨rfl, rfl⟩ := hpair
  simp only [buffSign, buffSKDecoder.decode_enc] at hsig
  supp_cases hsig with ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
  unfold buffVerify buffVerifyWithDigest
  rw [buffPKDecoder.decode_enc, buffSigDecoder.decode_enc]
  dsimp only
  rw [compositeSigDecoder.decode_enc]
  simp only [beq_self_eq_true, Bool.true_and]
  rw [S₁.verify_sign n pk₁ sk₁ h₁ _ σ₁ hσ₁, S₂.verify_sign n pk₂ sk₂ h₂ _ σ₂ hσ₂]
  rfl

@[program_certificate]
theorem isPPTOn_buffKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) (buffKeyGen S₁ S₂) := by
  have _ := S₁.keyGen_ppt
  have _ := S₂.keyGen_ppt
  realize_ppt [buffKeyGen]

/-- Named encoding for the triple `(hk, sk, msg)` passed to `buffSign`. -/
abbrev encBuffSignInput : (List Bool × (List Bool × List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Named encoding for the quadruple `(hk, pk, msg, sig)` passed to `buffVerify`. -/
abbrev encBuffVerifyInput : (List Bool × (List Bool × (List Bool × List Bool))) ↪ List Bool :=
  encProd encBits encBuffSignInput

@[program_certificate]
theorem isPPTOn_buffSign
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn encBuffSignInput encBits
      (fun ⟨hk, sk, msg⟩ => buffSign S₁ S₂ H tag hk sk msg) := by
  have _ := S₁.sign_ppt
  have _ := S₂.sign_ppt
  realize_ppt [buffSign, buffInput]

@[fun_prop]
theorem computableInPolyTime_buffVerify
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun ⟨hk, pk, msg, sig⟩ => buffVerify S₁ S₂ H tag hk pk msg sig)
      encBuffVerifyInput encBool := by
  have _ := S₁.verify_polyTime
  have _ := S₂.verify_polyTime
  realize_ppt [buffVerify, buffVerifyWithDigest, buffInput]

/-- Stateful BUFF signing oracle under hash key `hk` and secret key `sk` (logs queried messages). -/
def buffSigningOracle (hk sk : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queried => do
    let sig ← buffSign S₁ S₂ H tag hk sk request.2
    return (sig, request.2 :: queried)

/-- Running an oracle-PPT adversary against `buffSigningOracle` is uniformly strict PPT in
`(n, hk, pk, sk)`. -/
private theorem isPPTOn_run_buffSigningOracle {β : Type} {outEnc : β ↪ List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit β}
    (hadversary : IsOraclePPT outEnc adversary) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits)))
      (encProd outEnc (encList encBits))
      (fun caller : ℕ × (List Bool × (List Bool × List Bool)) =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
            (buffSigningOracle S₁ S₂ H tag caller.2.1 caller.2.2.2))
          (adversary caller.1 (encProd encBits encBits (caller.2.2.1, caller.2.1)))).run []) := by
  have hsign := isPPTOn_buffSign S₁ S₂ H tag hH
  obtain ⟨c, d, hlen⟩ := hsign.length_le
  apply hadversary.run_interpret_preprocess
    (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × (List Bool × (List Bool × List Bool)) =>
      (caller.1, encProd encBits encBits (caller.2.2.1, caller.2.1)))
    (initial := fun _ => ([] : List (List Bool)))
    (resources := fun caller query =>
      4 * (c * (4 * (caller.2.1.length + caller.2.2.2.length + query.length) + 8) ^ d) +
        8 * query.length + 12)
    (by realize_ppt)
    (by
      simp only [buffSigningOracle]
      realize_ppt)
    (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by fun_prop)
  intro caller request queried _ result hresult
  dsimp only [buffSigningOracle] at hresult
  supp_cases hresult with ⟨sig, hsig, rfl⟩
  have hsigLen := hlen (caller.2.1, (caller.2.2.2, request.2)) sig hsig
  have hdom : (encProd encBits (encProd encBits encBits)
      (caller.2.1, (caller.2.2.2, request.2))).length + 1 ≤
      4 * (caller.2.1.length + caller.2.2.2.length + request.2.length) + 8 := by
    enc_len
  have hsig_le : sig.length ≤
      c * (4 * (caller.2.1.length + caller.2.2.2.length + request.2.length) + 8) ^ d :=
    hsigLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hdom d))
  refine ⟨trivial, by dsimp only; omega, ?_⟩
  enc_len

end BuffAlgorithms

/-! ### `CEO`, `DEO`, and `MBS` games and CRHF reductions -/

section CRHFProperties

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- Adaptive oracle adversary for the `CEO` game. -/
abbrev BuffCeoAdversary := ℕ → List Bool → FunctionOracleComp Unit BuffCeoOutput

/-- Adaptive oracle adversary for the `DEO` game. -/
abbrev BuffDeoAdversary := ℕ → List Bool → FunctionOracleComp Unit BuffDeoOutput

/-- Non-oracle PPT adversary for the strong malicious-key `MBS` game. -/
abbrev BuffMbsAdversary := ℕ → List Bool → ProbComp BuffMbsOutput

/-- **Conservative Exclusive Ownership (`CEO`) game** (Cremers et al., IEEE S&P 2021): sample
`hk ← {0, 1}^n` and honest `(pk₁, sk₁) ← buffKeyGen n`, give `adversary` `(pk₁, hk)` and oracle
access to `buffSigningOracle hk sk₁`, and accept iff `altPK ≠ pk₁` and `sig` verifies `msg` under
both `pk₁` and `altPK`. -/
noncomputable def ceoGame (adversary : BuffCeoAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
  let (out, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (buffSigningOracle S₁ S₂ H tag hk sk₁))
    (adversary n (encProd encBits encBits (pk₁, hk)))).run []
  return (out.altPK != pk₁) &&
    buffVerify S₁ S₂ H tag hk pk₁ out.msg out.sig &&
    buffVerify S₁ S₂ H tag hk out.altPK out.msg out.sig

/-- Conservative Exclusive Ownership (`BuffCEO`) security predicate against all uniform strict
oracle-PPT adversaries. -/
def BuffCEO : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (ceoGame S₁ S₂ H tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBuffCeoOutput)

/-- **Destructive Exclusive Ownership (`DEO`) game** (Cremers et al., IEEE S&P 2021): sample
`hk ← {0, 1}^n` and honest `(pk₁, sk₁) ← buffKeyGen n`, give `adversary` `(pk₁, hk)` and signing
oracle access, and accept iff `altPK ≠ pk₁` and `sig` verifies `msg₁` under `pk₁` and `msg₂`
under `altPK` (allowing `msg₁ ≠ msg₂`). -/
noncomputable def deoGame (adversary : BuffDeoAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
  let (out, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      (buffSigningOracle S₁ S₂ H tag hk sk₁))
    (adversary n (encProd encBits encBits (pk₁, hk)))).run []
  return (out.altPK != pk₁) &&
    buffVerify S₁ S₂ H tag hk pk₁ out.msg₁ out.sig &&
    buffVerify S₁ S₂ H tag hk out.altPK out.msg₂ out.sig

/-- Destructive Exclusive Ownership (`BuffDEO`) security predicate. -/
def BuffDEO : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (deoGame S₁ S₂ H tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBuffDeoOutput)

/-- **Strong malicious-key Message-Bound Signatures (`MBS`) game** (Cremers et al., IEEE S&P 2021):
sample `hk ← {0, 1}^n`, run `adversary n hk`, and accept iff `msg₁ ≠ msg₂` and `sig` verifies both
`(pk₁, msg₁)` and `(pk₂, msg₂)` under `hk` (even for adversary-chosen keys `pk₁, pk₂`). -/
noncomputable def mbsGame (adversary : BuffMbsAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let out ← adversary n hk
  return (out.msg₁ != out.msg₂) &&
    buffVerify S₁ S₂ H tag hk out.pk₁ out.msg₁ out.sig &&
    buffVerify S₁ S₂ H tag hk out.pk₂ out.msg₂ out.sig

/-- Message-Bound Signatures (`BuffMBS`) security predicate against all uniform strict PPT
adversaries. -/
def BuffMBS : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (mbsGame S₁ S₂ H tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsPPT encBuffMbsOutput)

/-- Explicit collision-finding reduction from `BuffCEO` to `CollisionResistant H`. -/
noncomputable def ceoToCollisionFinder (adversary : BuffCeoAdversary) : CollisionFinder :=
  fun n hk => do
    let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (buffSigningOracle S₁ S₂ H tag hk sk₁))
      (adversary n (encProd encBits encBits (pk₁, hk)))).run []
    return (buffInput pk₁ out.msg, buffInput out.altPK out.msg)

/-- Explicit collision-finding reduction from `BuffDEO` to `CollisionResistant H`. -/
noncomputable def deoToCollisionFinder (adversary : BuffDeoAdversary) : CollisionFinder :=
  fun n hk => do
    let (pk₁, sk₁) ← buffKeyGen S₁ S₂ n
    let (out, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (buffSigningOracle S₁ S₂ H tag hk sk₁))
      (adversary n (encProd encBits encBits (pk₁, hk)))).run []
    return (buffInput pk₁ out.msg₁, buffInput out.altPK out.msg₂)

/-- Explicit collision-finding reduction from `BuffMBS` to `CollisionResistant H`. -/
def mbsToCollisionFinder (adversary : BuffMbsAdversary) : CollisionFinder :=
  fun n hk => do
    let out ← adversary n hk
    return (buffInput out.pk₁ out.msg₁, buffInput out.pk₂ out.msg₂)

/-- `ceoToCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle-PPT. -/
@[program_certificate]
theorem isPPT_ceoToCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : BuffCeoAdversary}
    (hadversary : IsOraclePPT encBuffCeoOutput adversary) :
    IsPPT (encProd encBits encBits) (ceoToCollisionFinder S₁ S₂ H tag adversary) := by
  have _ := isPPTOn_buffKeyGen S₁ S₂
  have _ := isPPTOn_run_buffSigningOracle S₁ S₂ H tag hH hadversary
  realize_ppt [ceoToCollisionFinder, buffInput]

/-- `deoToCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle-PPT. -/
@[program_certificate]
theorem isPPT_deoToCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : BuffDeoAdversary}
    (hadversary : IsOraclePPT encBuffDeoOutput adversary) :
    IsPPT (encProd encBits encBits) (deoToCollisionFinder S₁ S₂ H tag adversary) := by
  have _ := isPPTOn_buffKeyGen S₁ S₂
  have _ := isPPTOn_run_buffSigningOracle S₁ S₂ H tag hH hadversary
  realize_ppt [deoToCollisionFinder, buffInput]

/-- `mbsToCollisionFinder` is uniformly strict PPT whenever `adversary` is PPT. -/
@[program_certificate]
theorem isPPT_mbsToCollisionFinder {adversary : BuffMbsAdversary}
    (hadversary : IsPPT encBuffMbsOutput adversary) :
    IsPPT (encProd encBits encBits) (mbsToCollisionFinder adversary) := by
  have _ := hadversary.on
  realize_ppt [mbsToCollisionFinder, buffInput]

/-- Shared pointwise collision extraction helper for `CEO`, `DEO`, and `MBS`: whenever two
distinct `(pk, msg)` pairs verify the same BUFF signature under `hk`, their `buffInput` encodings
form a hash collision for `H`. -/
private theorem buff_collision_pointwise_le {n : ℕ} {hk pk₁ msg₁ pk₂ msg₂ sig : List Bool}
    {distinguish : Bool} (hne : distinguish = true → buffInput pk₁ msg₁ ≠ buffInput pk₂ msg₂) :
    Game.succProbability (PMF.pure (distinguish &&
        buffVerify S₁ S₂ H tag hk pk₁ msg₁ sig &&
        buffVerify S₁ S₂ H tag hk pk₂ msg₂ sig)) ≤
      Game.succProbability (PMF.pure
        (isCollision H (fun _ _ => true) n hk (buffInput pk₁ msg₁) (buffInput pk₂ msg₂))) := by
  cases hwin : (distinguish &&
      buffVerify S₁ S₂ H tag hk pk₁ msg₁ sig &&
      buffVerify S₁ S₂ H tag hk pk₂ msg₂ sig)
  · simp [Game.succProbability]
  · simp only [Bool.and_eq_true] at hwin
    obtain ⟨⟨hd, hv₁⟩, hv₂⟩ := hwin
    have hH₁ := transcriptTag_eq_of_buffVerify S₁ S₂ H tag hv₁
    have hH₂ := transcriptTag_eq_of_buffVerify S₁ S₂ H tag hv₂
    have hcol : isCollision H (fun _ _ => true) n hk
        (buffInput pk₁ msg₁) (buffInput pk₂ msg₂) = true := by
      simp [isCollision, hne hd, hH₁.symm.trans hH₂]
    rw [hcol]

/-- **Concrete `CEO` reduction (loss 1):** winning `ceoGame` directly yields a collision for `H`
via `ceoToCollisionFinder`. -/
theorem succProbability_ceoGame_le (adversary : BuffCeoAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (ceoGame S₁ S₂ H tag adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (ceoToCollisionFinder S₁ S₂ H tag adversary) n)) := by
  simp only [ceoGame, collisionGame, ceoToCollisionFinder, BitString.eval_sampleList, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun hk _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨pk₁, _⟩ _ =>
      Game.succProbability_bind_mono_on_support _ fun ⟨out, _⟩ _ =>
        buff_collision_pointwise_le S₁ S₂ H tag fun hd heq =>
          bne_iff_ne.mp hd (buffInput_injective heq).1.symm

/-- **Asymptotic `BuffCEO` theorem:** the BUFF composite transform achieves Conservative Exclusive
Ownership whenever `H` is collision-resistant (Cremers et al., IEEE S&P 2021, Theorem 3.1). -/
theorem buff_ceo_of_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H) :
    BuffCEO S₁ S₂ H tag := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hcol := hCR.negligible (ceoToCollisionFinder S₁ S₂ H tag adversary)
    (isPPT_ceoToCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n => succProbability_ceoGame_le S₁ S₂ H tag adversary n

/-- **Concrete `DEO` reduction (loss 1):** winning `deoGame` directly yields a collision for `H`
via `deoToCollisionFinder`. -/
theorem succProbability_deoGame_le (adversary : BuffDeoAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (deoGame S₁ S₂ H tag adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (deoToCollisionFinder S₁ S₂ H tag adversary) n)) := by
  simp only [deoGame, collisionGame, deoToCollisionFinder, BitString.eval_sampleList, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun hk _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨pk₁, _⟩ _ =>
      Game.succProbability_bind_mono_on_support _ fun ⟨out, _⟩ _ =>
        buff_collision_pointwise_le S₁ S₂ H tag fun hd heq =>
          bne_iff_ne.mp hd (buffInput_injective heq).1.symm

/-- **Asymptotic `BuffDEO` theorem:** the BUFF composite transform achieves Destructive Exclusive
Ownership whenever `H` is collision-resistant (Cremers et al., IEEE S&P 2021, Theorem 3.1). -/
theorem buff_deo_of_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCR : CollisionResistant H) :
    BuffDEO S₁ S₂ H tag := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hcol := hCR.negligible (deoToCollisionFinder S₁ S₂ H tag adversary)
    (isPPT_deoToCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n => succProbability_deoGame_le S₁ S₂ H tag adversary n

/-- Embed a `CEO` adversary into a `DEO` adversary by duplicating `msg` into `(msg, msg)`. -/
def ceoToDeoAdversary (adversary : BuffCeoAdversary) : BuffDeoAdversary :=
  fun n aux => do
    let out ← adversary n aux
    return ⟨out.msg, out.msg, out.sig, out.altPK⟩

/-- `ceoToDeoAdversary` preserves `IsOraclePPT`. -/
theorem isOraclePPT_ceoToDeoAdversary {adversary : BuffCeoAdversary}
    (hadversary : IsOraclePPT encBuffCeoOutput adversary) :
    IsOraclePPT encBuffDeoOutput (ceoToDeoAdversary adversary) := by
  realize_ppt [ceoToDeoAdversary]

/-- Exact game equivalence embedding `ceoGame` into `deoGame` via `ceoToDeoAdversary`: together
with `isOraclePPT_ceoToDeoAdversary`, any `BuffDEO`-secure scheme is `BuffCEO`-secure. -/
theorem eval_ceoGame_eq_deoGame (adversary : BuffCeoAdversary) (n : ℕ) :
    ProbComp.eval (ceoGame S₁ S₂ H tag adversary n) =
      ProbComp.eval (deoGame S₁ S₂ H tag (ceoToDeoAdversary adversary) n) := by
  simp only [ceoGame, deoGame, ceoToDeoAdversary, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, pmf_norm]

/-- **Concrete `MBS` reduction (loss 1):** winning the malicious-key `mbsGame` directly yields a
collision for `H` via `mbsToCollisionFinder`. -/
theorem succProbability_mbsGame_le (adversary : BuffMbsAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (mbsGame S₁ S₂ H tag adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true) (mbsToCollisionFinder adversary) n)) := by
  simp only [mbsGame, collisionGame, mbsToCollisionFinder, BitString.eval_sampleList, pmf_norm]
  refine Game.succProbability_bind_mono_on_support _ fun hk _ =>
    Game.succProbability_bind_mono_on_support _ fun out _ =>
      buff_collision_pointwise_le S₁ S₂ H tag fun hd heq =>
        bne_iff_ne.mp hd (buffInput_injective heq).2

/-- **Asymptotic `BuffMBS` theorem:** the BUFF composite transform achieves malicious-key
Message-Bound Signatures whenever `H` is collision-resistant (Cremers et al., IEEE S&P 2021,
Theorem 3.1). -/
theorem buff_mbs_of_crhf (hCR : CollisionResistant H) : BuffMBS S₁ S₂ H tag := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hcol := hCR.negligible (mbsToCollisionFinder adversary)
    (isPPT_mbsToCollisionFinder hadversary)
  negligible using fun n => succProbability_mbsGame_le S₁ S₂ H tag adversary n

end CRHFProperties

/-! ### Non-Resignability (`NR`) in the Random Oracle Model -/

section NonResignabilityROM

/-- Adaptive random-oracle adversary for the BUFF Non-Resignability (`NR`) game: given `(pk, sig)`
for a hidden uniform `n`-bit message `mStar` and oracle access to the `n`-bit random oracle,
outputs `(pk', sig')`. -/
abbrev NRAdversary := ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)

/-- Lazy `n`-bit random oracle over `ProbComp` backed by an association list. -/
noncomputable def nrRoOracle (n : ℕ) (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    match cache.lookup request.2 with
    | some digest => pure (digest, cache)
    | none => do
      let digest ← BitString.sampleList n
      return (digest, (request.2, digest) :: cache)

/-- **BUFF Non-Resignability (`NR`) game in the Random Oracle Model** (Cremers et al., IEEE S&P
2021): sample `(pk, sk) ← buffKeyGen n`, hidden uniform message `mStar ← {0, 1}^n`, and random
oracle value `hStar ← {0, 1}^n` at `qStar = buffInput pk mStar`; sign `tag ++ hStar` with both
components to form `sigStar`; run `adversary` on `(pk, sigStar)` with RO access initialized to
`[(qStar, hStar)]`; and accept iff `pk' ≠ pk` and `buffVerifyWithDigest` accepts `(pk', h', sig')`
where `h'` is returned by the same RO on `buffInput pk' mStar`. -/
noncomputable def nrRomGame (S₁ S₂ : WordSignatureScheme) (tag : List Bool)
    (adversary : NRAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← buffKeyGen S₁ S₂ n
  let skRec := buffSKDecoder.decode sk
  let mStar ← BitString.sampleList n
  let hStar ← BitString.sampleList n
  let σ₁ ← S₁.sign skRec.pqSK (tag ++ hStar)
  let σ₂ ← S₂.sign skRec.tradSK (tag ++ hStar)
  let sigStar := encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩
  let qStar := buffInput pk mStar
  let ((pk', sig'), cache) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j)) (nrRoOracle n))
    (adversary n (encProd encBits encBits (pk, sigStar)))).run [(qStar, hStar)]
  let (h', _) ← (nrRoOracle n ((), buffInput pk' mStar)).run cache
  return (pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig'

/-- Random-Oracle BUFF Non-Resignability (`BuffNRROM`) against all uniform strict oracle-PPT
adversaries. -/
def BuffNRROM (S₁ S₂ : WordSignatureScheme) (tag : List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (nrRomGame S₁ S₂ tag adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Semantic PMF random-oracle step equal to `ProbComp.eval (nrRoOracle n q cache)`. -/
private noncomputable def nrRoPMF (n : ℕ) (q : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  memoize (fun _ : List Bool => BitString.uniformList n) q.2

private theorem eval_nrRoOracle (n : ℕ) (q : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (nrRoOracle n q cache) = nrRoPMF n q cache := by
  unfold nrRoOracle nrRoPMF memoize
  cases h : cache.lookup q.2 <;> simp [BitString.eval_sampleList, pmf_norm, PMF.map]

/-- Planted RO handler tracking whether `qStar` was queried without mutating `cache` on `qStar`. -/
private noncomputable def plantedRoPMF (n : ℕ) (qStar hStar : List Bool) (q : Unit × List Bool) :
    StateT (List (List Bool × List Bool) × Bool) PMF (List Bool) :=
  fun ⟨cache, hit⟩ =>
    if q.2 = qStar then PMF.pure (hStar, (cache, true))
    else (nrRoPMF n q cache).map fun ⟨d, cache'⟩ => (d, (cache', hit))

/-- Unplanted RO handler independent of `hStar` that latches `hit := true` whenever `q = qStar`. -/
private noncomputable def unplantedRoPMF (n : ℕ) (qStar : List Bool) (q : Unit × List Bool) :
    StateT (List (List Bool × List Bool) × Bool) PMF (List Bool) :=
  fun ⟨cache, hit⟩ =>
    (nrRoPMF n q cache).map fun ⟨d, cache'⟩ => (d, (cache', hit || decide (q.2 = qStar)))

private theorem lookup_append_singleton {V : Type} (cache : List (List Bool × V))
    (qStar : List Bool) (v : V) (q : List Bool) :
    (cache ++ [(qStar, v)]).lookup q =
      match cache.lookup q with
      | some a => some a
      | none => if q = qStar then some v else none := by
  induction cache with
  | nil =>
    by_cases h : q = qStar
    · subst h; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne h, h]
  | cons entry tl ih =>
    by_cases h : q = entry.1
    · simp [List.lookup, h]
    · simp [List.lookup, beq_false_of_ne h, ih]

/-- `plantedRoPMF` starting at `([], false)` simulates `nrRoPMF` starting at `[(qStar, hStar)]`
via `represent (cache, _) = cache ++ [(qStar, hStar)]`. -/
private theorem run_plantedRoPMF_map_eq_nrRoPMF (n : ℕ) (qStar hStar : List Bool)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (plantedRoPMF n qStar hStar)) program).run ([], false)).map
      (fun ⟨a, cache, _⟩ => (a, cache ++ [(qStar, hStar)])) =
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (nrRoPMF n)) program).run [(qStar, hStar)] := by
  have hsim := ProbOracleComp.run_interpret_map_state_of_invariant
    (oracle := plantedRoPMF n qStar hStar)
    (oracle' := nrRoPMF n)
    (invariant := fun st : List (List Bool × List Bool) × Bool => st.1.lookup qStar = none)
    (represent := fun st => st.1 ++ [(qStar, hStar)])
    (preserve := by
      rintro ⟨⟨⟩, q⟩ ⟨cache, hit⟩ hnone a ⟨cache', hit'⟩ hmem
      unfold plantedRoPMF at hmem
      split_ifs at hmem with hq
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hmem.2.1 ▸ hnone
      · simp only [PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨d, c'⟩, hc', heq⟩ := hmem
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj heq
        rcases (RandomOracle.mem_support_memoize_iff _ q cache (d, c')).mp hc' with
          ⟨_, hce⟩ | ⟨_, _, hce⟩
        · exact hce ▸ hnone
        · rw [hce]
          simp [List.lookup, beq_false_of_ne (Ne.symm hq), hnone])
    (step := by
      rintro ⟨⟨⟩, q⟩ ⟨cache, hit⟩ hnone
      unfold plantedRoPMF nrRoPMF memoize
      rw [lookup_append_singleton]
      split_ifs with hq
      · subst hq
        simp [hnone, pmf_norm]
      · cases hlook : cache.lookup q with
        | some d => simp [hlook, pmf_norm]
        | none =>
          simp only [hlook, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
            PMF.pure_map, List.cons_append])
    program ([], false) rfl
  exact hsim

/-- `plantedRoPMF` and `unplantedRoPMF` are identical until `hit = true`. -/
private theorem identicalUntilBad_planted_unplanted (n : ℕ) (qStar hStar : List Bool) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (plantedRoPMF n qStar hStar))
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (unplantedRoPMF n qStar))
      (fun st => st.2 = true) where
  agree := by
    rintro (j | ⟨⟨⟩, q⟩) ⟨cache, hit⟩ hgood a ⟨cache', hit'⟩ hgood'
    · rfl
    · have hhit : hit = false := Bool.eq_false_iff.mpr hgood
      have hhit' : hit' = false := Bool.eq_false_iff.mpr hgood'
      subst hhit
      subst hhit'
      simp only [OracleComp.sumHandler, plantedRoPMF, unplantedRoPMF]
      by_cases hq : q = qStar
      · subst hq
        simp [PMF.pure_apply, PMF.map_apply]
      · simp [hq]
  absorb_first := by
    rintro (j | ⟨⟨⟩, q⟩) ⟨cache, hit⟩ hbad ⟨a, cache', hit'⟩ hmem
    · change (a, cache', hit') ∈ ((ProbComp.unifOracle j).map (·, (cache, hit))).support at hmem
      have heq := Cslib.Probability.PMF.snd_eq_of_mem_support_map_pair hmem
      exact (congrArg Prod.snd heq).symm ▸ hbad
    · simp only [OracleComp.sumHandler, plantedRoPMF] at hmem
      split_ifs at hmem with hq
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hmem.2.2
      · simp only [PMF.mem_support_map_iff] at hmem
        obtain ⟨⟨_, _⟩, _, heq⟩ := hmem
        obtain ⟨_, _, rfl⟩ := Prod.mk.inj heq
        exact hbad
  absorb_second := by
    rintro (j | ⟨⟨⟩, q⟩) ⟨cache, hit⟩ hbad ⟨a, cache', hit'⟩ hmem
    · change (a, cache', hit') ∈ ((ProbComp.unifOracle j).map (·, (cache, hit))).support at hmem
      have heq := Cslib.Probability.PMF.snd_eq_of_mem_support_map_pair hmem
      exact (congrArg Prod.snd heq).symm ▸ hbad
    · simp only [OracleComp.sumHandler, unplantedRoPMF, PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨_, _⟩, _, heq⟩ := hmem
      obtain ⟨_, _, rfl⟩ := Prod.mk.inj heq
      dsimp only at hbad ⊢
      simp [hbad]

/-- `unplantedRoPMF` produces the exact same `(output, cache)` distribution as `nrRoPMF` from `[]`,
with `hit = true` iff `(cache.lookup qStar).isSome = true`. -/
private theorem run_unplantedRoPMF_eq_map_nrRoPMF (n : ℕ) (qStar : List Bool)
    {α : Type} (program : FunctionOracleComp Unit α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (unplantedRoPMF n qStar)) program).run ([], false) =
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (nrRoPMF n)) program).run []).map
      (fun ⟨a, cache⟩ => (a, cache, (cache.lookup qStar).isSome)) := by
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := nrRoPMF n)
    (oracle' := unplantedRoPMF n qStar)
    (represent := fun cache : List (List Bool × List Bool) =>
      (cache, (cache.lookup qStar).isSome))
    (step := by
      rintro ⟨⟨⟩, q⟩ cache
      unfold unplantedRoPMF nrRoPMF memoize
      cases hlook : cache.lookup q with
      | some d =>
        have hhit : ((cache.lookup qStar).isSome || decide (q = qStar)) =
            (cache.lookup qStar).isSome := by
          by_cases hq : q = qStar
          · subst hq; simp [hlook]
          · simp [hq]
        simp [hlook, hhit, pmf_norm]
      | none =>
        simp only [hlook, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
          PMF.pure_map]
        refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
        have hhit : (((q, d) :: cache).lookup qStar).isSome =
            ((cache.lookup qStar).isSome || decide (q = qStar)) := by
          by_cases hq : q = qStar
          · subst hq; simp [List.lookup]
          · simp [List.lookup, beq_false_of_ne (Ne.symm hq), hq]
        rw [hhit])
    program []
  simpa using hsim.symm

/-- Any `Q`-query program interpreted against `nrRoPMF n` grows the cache by at most `Q`. -/
private theorem cache_length_le_of_isQueryBounded (n : ℕ) {α : Type}
    (program : FunctionOracleComp Unit α) :
    ∀ (Q : ℕ), program.IsQueryBounded Q →
      ∀ (cache : List (List Bool × List Bool)) (res : α) (cache' : List (List Bool × List Bool)),
        (res, cache') ∈ ((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
            (nrRoPMF n)) program).run cache).support →
        cache'.length ≤ cache.length + Q := by
  induction program using ProbOracleComp.induction with
  | pure a =>
    intro Q _ cache res cache' hmem
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [hmem.2]
    omega
  | sample_bind k cont ih =>
    intro Q hQ cache res cache' hmem
    rw [ProbOracleComp.sample_unifFin] at hQ
    have hQ' : ∀ i, (cont i).IsQueryBounded Q := by
      simpa using (OracleComp.IsCostBounded.liftBind_iff.mp hQ).2
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      ProbOracleComp.sample_unifFin, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨i, c₁⟩, hi, hcont⟩ := hmem
    change (i, c₁) ∈ ((ProbComp.unifOracle k).map (·, cache)).support at hi
    have hc₁ : c₁ = cache := Cslib.Probability.PMF.snd_eq_of_mem_support_map_pair hi
    subst hc₁
    exact ih i Q (hQ' i) c₁ res cache' hcont
  | query_bind q cont ih =>
    intro Q hQ cache res cache' hmem
    rcases OracleComp.IsCostBounded.liftBind_iff.mp hQ with ⟨h1Q, hcontQ⟩
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (by simpa using h1Q)
    have ht' : ∀ d, (cont d).IsQueryBounded t' := by simpa using hcontQ
    simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨d, c₁⟩, hd, hcont⟩ := hmem
    have hd' : (d, c₁) ∈
        (memoize (fun _ : List Bool => BitString.uniformList n) q.2 cache).support := hd
    have hstep : c₁.length ≤ cache.length + 1 :=
      RandomOracle.length_le_of_mem_support_memoize _ q.2 cache hd'
    have hrest := ih d t' (ht' d) c₁ res cache' hcont
    omega

/-- Pointwise inner probability bound after decoupling `mStar` from the adversary's RO cache:
averaging over uniform `mStar ← {0, 1}^n`, the combined bad-or-win probability is at most
`(cache.length + 1) / 2 ^ n`. -/
private theorem nr_decoupled_inner_bound (S₁ S₂ : WordSignatureScheme) (tag : List Bool)
    (n : ℕ) (pk pk' sig' hStar : List Bool) (cache : List (List Bool × List Bool)) :
    ((BitString.uniformList n).bind fun mStar =>
      let qStar := buffInput pk mStar
      let winPMF : PMF Bool :=
        (nrRoPMF n ((), buffInput pk' mStar) (cache ++ [(qStar, hStar)])).bind fun ⟨h', _⟩ =>
          PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')
      PMF.pure ((cache.lookup qStar).isSome) >>= fun b =>
        if b then PMF.pure true else winPMF) true ≤
    ((cache.length + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
  classical
  let candMsgs : Finset (List Bool) := (cache.map fun e => dropDelimited e.1).toFinset
  have hcand_card : (candMsgs.card : ℝ≥0∞) ≤ (cache.length : ℝ≥0∞) := by
    exact_mod_cast (List.toFinset_card_le _).trans (by simp)
  have hlookup_mem : ∀ (k m : List Bool), (cache.lookup (buffInput k m)).isSome = true →
      m ∈ candMsgs := by
    intro k m hsome
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hmem : (buffInput k m, v) ∈ cache := by
      obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hv
      simp [hlist]
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨(buffInput k m, v), hmem, dropDelimited_buffInput k m⟩
  simp only [PMF.bind_apply, PMF.monad_bind_eq_bind, PMF.pure_bind]
  calc ∑' mStar, BitString.uniformList n mStar *
        (if (cache.lookup (buffInput pk mStar)).isSome = true then PMF.pure true
          else (nrRoPMF n ((), buffInput pk' mStar)
            (cache ++ [(buffInput pk mStar, hStar)])).bind fun ⟨h', _⟩ =>
              PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')) true
      ≤ ∑' mStar, (Set.indicator (candMsgs : Set (List Bool)) (BitString.uniformList n) mStar +
          BitString.uniformList n mStar * ((1 : ℝ≥0∞) / 2 ^ n)) := by
        refine tsum_le_tsum fun mStar => ?_
        by_cases hm : mStar ∈ candMsgs
        · rw [Set.indicator_of_mem hm]
          calc BitString.uniformList n mStar * _ ≤ BitString.uniformList n mStar * 1 :=
                mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
            _ = BitString.uniformList n mStar := mul_one _
            _ ≤ _ := le_self_add
        · rw [Set.indicator_of_notMem hm, zero_add]
          gcongr
          have hqStar : cache.lookup (buffInput pk mStar) = none := by
            cases h : cache.lookup (buffInput pk mStar) with
            | none => rfl
            | some v => exact absurd (hlookup_mem pk mStar (by simp [h])) hm
          have hq' : cache.lookup (buffInput pk' mStar) = none := by
            cases h : cache.lookup (buffInput pk' mStar) with
            | none => rfl
            | some v => exact absurd (hlookup_mem pk' mStar (by simp [h])) hm
          simp only [hqStar, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          by_cases hpk : pk' = pk
          · subst hpk; simp
          · have hqNe : buffInput pk' mStar ≠ buffInput pk mStar := fun heq =>
              hpk (buffInput_injective heq).1
            have hlook : (cache ++ [(buffInput pk mStar, hStar)]).lookup (buffInput pk' mStar) =
                none := by
              simp [lookup_append_singleton, hq', hqNe]
            simp only [nrRoPMF, memoize_of_none _ _ _ hlook,
              PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
            calc ((BitString.uniformList n).bind fun h' =>
                    PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')) true
                ≤ ((BitString.uniformList n).bind fun h' =>
                    PMF.pure (decide ((buffSigDecoder.decode sig').transcriptTag = h'))) true := by
                  simp only [PMF.bind_apply]
                  refine tsum_le_tsum fun h' => ?_
                  gcongr
                  cases hv : ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')
                  · simp
                  · obtain ⟨_, hbv⟩ := Bool.and_eq_true_iff.mp hv
                    simp [transcriptTag_eq_of_buffVerifyWithDigest S₁ S₂ tag hbv]
              _ = BitString.uniformList n (buffSigDecoder.decode sig').transcriptTag := by
                  simp only [PMF.bind_apply, PMF.pure_apply]
                  rw [tsum_eq_single (buffSigDecoder.decode sig').transcriptTag]
                  · simp
                  · intro b hb; simp [Ne.symm hb]
              _ ≤ (1 : ℝ≥0∞) / 2 ^ n := BitString.uniformList_apply_le n _
    _ = (BitString.uniformList n).toOuterMeasure (candMsgs : Set (List Bool)) +
          ((1 : ℝ≥0∞) / 2 ^ n) := by
        rw [tsum_add, PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ (candMsgs.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) + 1 * ((1 : ℝ≥0∞) / 2 ^ n) := by
        rw [one_mul]
        gcongr
        exact BitString.toOuterMeasure_uniformList_finset_le n candMsgs
    _ ≤ ((cache.length + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul]
        gcongr

/-- Combined good-branch / bad-event difference bound from `IdenticalUntilBad`: avoids
double-counting the bad event against the good continuation. -/
private theorem identicalUntilBad_bind_le_ite {ι σ α : Type} {spec : ι → Type}
    {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop} [DecidablePred bad]
    (h : OracleComp.IdenticalUntilBad first second bad) (program : OracleComp spec α)
    (s : σ) (next : α × σ → PMF Bool) :
    ((OracleComp.interpret first program).run s).bind next true ≤
      ((OracleComp.interpret second program).run s).bind
        (fun x => if bad x.2 then PMF.pure true else next x) true := by
  simp only [PMF.bind_apply]
  calc ∑' x, (OracleComp.interpret first program).run s x * next x true
      ≤ ∑' x, (Set.indicator {y : α × σ | bad y.2}
          ((OracleComp.interpret first program).run s) x +
          Set.indicator {y : α × σ | ¬bad y.2}
          (fun y => (OracleComp.interpret first program).run s y * next y true) x) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : bad x.2
        · have hx₁ : x ∈ {y : α × σ | bad y.2} := hx
          have hx₂ : x ∉ {y : α × σ | ¬bad y.2} := not_not.mpr hx
          rw [Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂, add_zero]
          exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
        · have hx₁ : x ∉ {y : α × σ | bad y.2} := hx
          have hx₂ : x ∈ {y : α × σ | ¬bad y.2} := hx
          rw [Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂, zero_add]
    _ = ((OracleComp.interpret first program).run s).toOuterMeasure {y | bad y.2} +
          ∑' x, Set.indicator {y : α × σ | ¬bad y.2}
            (fun y => (OracleComp.interpret second program).run s y * next y true) x := by
        rw [tsum_add, PMF.toOuterMeasure_apply]
        congr 1
        refine tsum_congr fun x => ?_
        by_cases hx : bad x.2
        · simp [hx]
        · have hx₂ : x ∈ {y : α × σ | ¬bad y.2} := hx
          rw [Set.indicator_of_mem hx₂, Set.indicator_of_mem hx₂, show x = (x.1, x.2) from rfl,
            h.run_apply program s x.1 x.2 hx]
    _ = ∑' x, (OracleComp.interpret second program).run s x *
          (if bad x.2 then PMF.pure true else next x) true := by
        rw [h.bad_eq program s, PMF.toOuterMeasure_apply, ← tsum_add]
        refine tsum_congr fun x => ?_
        by_cases hx : bad x.2 <;> simp [hx]

/-- **Concrete BUFF Non-Resignability bound in the ROM:** for every adversary whose calls on
supported `(pk, sigStar)` inputs are `Q`-query-bounded, `nrRomGame` succeeds with probability at
most `((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)`. -/
theorem succProbability_nrRomGame_le (S₁ S₂ : WordSignatureScheme) (tag : List Bool)
    (adversary : NRAdversary) (n Q : ℕ)
    (hQ : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (buffKeyGen S₁ S₂ n)).support →
      ∀ hStar, hStar.length = n →
        ∀ σ₁, σ₁ ∈
          (ProbComp.eval (S₁.sign (buffSKDecoder.decode sk).pqSK (tag ++ hStar))).support →
        ∀ σ₂, σ₂ ∈
          (ProbComp.eval (S₂.sign (buffSKDecoder.decode sk).tradSK (tag ++ hStar))).support →
          (adversary n (encProd encBits encBits
            (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩))).IsQueryBounded Q) :
    Game.succProbability (ProbComp.eval (nrRomGame S₁ S₂ tag adversary n)) ≤
      ((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n) := by
  rw [Game.succProbability_le_iff_apply_true_le]
  have hcast : (((((Q + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) : ℝ≥0) : ℝ≥0∞) =
      ((Q + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
    simp [ENNReal.coe_mul, ENNReal.coe_pow, one_div]
  rw [hcast]
  simp only [nrRomGame, ProbOracleComp.eval_run_interpret, BitString.eval_sampleList, pmf_norm]
  simp only [StateT.run, eval_nrRoOracle]
  have hconst_bind {α : Type} (μ : PMF α) (f : α → Game) (c : ℝ≥0∞)
      (h : ∀ a ∈ μ.support, f a true ≤ c) : (μ.bind f) true ≤ c := by
    calc (μ.bind f) true = ∑' a, μ a * f a true := PMF.bind_apply _ _ _
      _ ≤ ∑' a, μ a * c := tsum_le_tsum fun a => by
          by_cases ha : μ a = 0
          · simp [ha]
          · gcongr
            exact h a ((PMF.mem_support_iff μ a).mpr ha)
      _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine hconst_bind _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [PMF.bind_comm]
  refine hconst_bind _ _ _ fun hStar hhStar => ?_
  rw [PMF.bind_comm]
  refine hconst_bind _ _ _ fun σ₁ hσ₁ => ?_
  rw [PMF.bind_comm]
  refine hconst_bind _ _ _ fun σ₂ hσ₂ => ?_
  set sigStar := encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩
  set prog := adversary n (encProd encBits encBits (pk, sigStar))
  have hprogQ : prog.IsQueryBounded Q :=
    hQ pk sk hkeys hStar (BitString.length_of_mem_support_uniformList hhStar) σ₁ hσ₁ σ₂ hσ₂
  have hstep : ∀ mStar,
      (((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j)) (nrRoPMF n))
          prog).run [(buffInput pk mStar, hStar)]).bind fun ⟨⟨pk', sig'⟩, cache⟩ =>
        (nrRoPMF n ((), buffInput pk' mStar) cache).bind fun ⟨h', _⟩ =>
          PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')) true ≤
      (((OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j)) (nrRoPMF n))
          prog).run []).bind fun ⟨⟨pk', sig'⟩, cache⟩ =>
        let qStar := buffInput pk mStar
        let winPMF : PMF Bool :=
          (nrRoPMF n ((), buffInput pk' mStar) (cache ++ [(qStar, hStar)])).bind fun ⟨h', _⟩ =>
            PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')
        PMF.pure ((cache.lookup qStar).isSome) >>= fun b =>
          if b then PMF.pure true else winPMF) true := by
    intro mStar
    set qStar := buffInput pk mStar
    rw [← run_plantedRoPMF_map_eq_nrRoPMF n qStar hStar prog, PMF.bind_map]
    let next : ((List Bool × List Bool) × (List (List Bool × List Bool) × Bool)) → PMF Bool :=
      fun ⟨⟨pk', sig'⟩, cache, _⟩ =>
        (nrRoPMF n ((), buffInput pk' mStar) (cache ++ [(qStar, hStar)])).bind fun ⟨h', _⟩ =>
          PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')
    have hdiff := identicalUntilBad_bind_le_ite (identicalUntilBad_planted_unplanted n qStar hStar)
      prog ([], false) next
    rw [run_unplantedRoPMF_eq_map_nrRoPMF n qStar prog, PMF.bind_map] at hdiff
    simpa only [Function.comp_def, PMF.monad_bind_eq_bind, PMF.pure_bind] using hdiff
  calc ((BitString.uniformList n).bind fun mStar =>
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j)) (nrRoPMF n))
            prog).run [(buffInput pk mStar, hStar)]).bind fun ⟨⟨pk', sig'⟩, cache⟩ =>
          (nrRoPMF n ((), buffInput pk' mStar) cache).bind fun ⟨h', _⟩ =>
            PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')) true
      ≤ ((BitString.uniformList n).bind fun mStar =>
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j)) (nrRoPMF n))
            prog).run []).bind fun ⟨⟨pk', sig'⟩, cache⟩ =>
          let qStar := buffInput pk mStar
          let winPMF : PMF Bool :=
            (nrRoPMF n ((), buffInput pk' mStar) (cache ++ [(qStar, hStar)])).bind fun ⟨h', _⟩ =>
              PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')
          PMF.pure ((cache.lookup qStar).isSome) >>= fun b =>
            if b then PMF.pure true else winPMF) true := by
        simp only [PMF.bind_apply]
        exact tsum_le_tsum fun mStar => mul_le_mul_of_nonneg_left (hstep mStar) zero_le
    _ = (((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j)) (nrRoPMF n))
            prog).run []).bind fun ⟨⟨pk', sig'⟩, cache⟩ =>
          (BitString.uniformList n).bind fun mStar =>
            let qStar := buffInput pk mStar
            let winPMF : PMF Bool :=
              (nrRoPMF n ((), buffInput pk' mStar) (cache ++ [(qStar, hStar)])).bind fun ⟨h', _⟩ =>
                PMF.pure ((pk' != pk) && buffVerifyWithDigest S₁ S₂ tag pk' h' sig')
            PMF.pure ((cache.lookup qStar).isSome) >>= fun b =>
              if b then PMF.pure true else winPMF) true := by
        rw [PMF.bind_comm]
    _ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
        refine hconst_bind _ _ _ fun ⟨⟨pk', sig'⟩, cache⟩ hmem => ?_
        have hlen : cache.length ≤ Q := by
          simpa using cache_length_le_of_isQueryBounded n prog Q hprogQ [] (pk', sig') cache hmem
        exact (nr_decoupled_inner_bound S₁ S₂ tag n pk pk' sig' hStar cache).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hlen 1) zero_le)

/-- Polynomial length bound on the auxiliary input `(pk, sigStar)` handed to `NRAdversary`. -/
private theorem exists_nr_aux_length_bound (S₁ S₂ : WordSignatureScheme) (tag : List Bool) :
    ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧
      ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (buffKeyGen S₁ S₂ n)).support →
        ∀ hStar, hStar.length = n →
          ∀ σ₁, σ₁ ∈
            (ProbComp.eval (S₁.sign (buffSKDecoder.decode sk).pqSK (tag ++ hStar))).support →
          ∀ σ₂, σ₂ ∈
            (ProbComp.eval (S₂.sign (buffSKDecoder.decode sk).tradSK (tag ++ hStar))).support →
            (encProd encBits encBits
              (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩)).length ≤ L n := by
  obtain ⟨cK, dK, hK⟩ := (isPPTOn_buffKeyGen S₁ S₂).length_le
  obtain ⟨c₁, d₁, h₁⟩ := S₁.sign_ppt.length_le
  obtain ⟨c₂, d₂, h₂⟩ := S₂.sign_ppt.length_le
  let skCap (n : ℕ) : ℕ := cK * (n + 1) ^ dK
  let s₁Cap (n : ℕ) : ℕ := c₁ * (2 * skCap n + tag.length + n + 4) ^ d₁
  let s₂Cap (n : ℕ) : ℕ := c₂ * (2 * skCap n + tag.length + n + 4) ^ d₂
  let L (n : ℕ) : ℕ := 2 * skCap n + 4 * s₁Cap n + 2 * s₂Cap n + 2 * n + 16
  refine ⟨L, by dsimp only [L, s₁Cap, s₂Cap, skCap]; fun_prop, ?_⟩
  intro n pk sk hkeys hStar hhStar σ₁ hσ₁ σ₂ hσ₂
  have hkeysLen := hK n (pk, sk) hkeys
  have hpkLen : pk.length ≤ skCap n := by
    have : pk.length ≤ (encProd encBits encBits (pk, sk)).length := by enc_len
    exact this.trans (by simpa [skCap] using hkeysLen)
  have hskLen : sk.length ≤ skCap n := by
    have : sk.length ≤ (encProd encBits encBits (pk, sk)).length := by enc_len
    exact this.trans (by simpa [skCap] using hkeysLen)
  have hpqSK : (buffSKDecoder.decode sk).pqSK.length ≤ skCap n := by
    have : (buffSKDecoder.decode sk).pqSK.length ≤ sk.length := by
      supp_cases hkeys [buffKeyGen] with ⟨⟨pk₁, sk₁⟩, _, ⟨pk₂, sk₂⟩, _, hpair⟩
      obtain ⟨rfl, rfl⟩ := hpair
      rw [buffSKDecoder.decode_enc]
      enc_len [encBuffSK_apply]
    exact this.trans hskLen
  have htradSK : (buffSKDecoder.decode sk).tradSK.length ≤ skCap n := by
    have : (buffSKDecoder.decode sk).tradSK.length ≤ sk.length := by
      supp_cases hkeys [buffKeyGen] with ⟨⟨pk₁, sk₁⟩, _, ⟨pk₂, sk₂⟩, _, hpair⟩
      obtain ⟨rfl, rfl⟩ := hpair
      rw [buffSKDecoder.decode_enc]
      enc_len [encBuffSK_apply]
    exact this.trans hskLen
  have hσ₁Len : σ₁.length ≤ s₁Cap n := by
    have hraw := h₁ ((buffSKDecoder.decode sk).pqSK, tag ++ hStar) σ₁ hσ₁
    have hdom :
        (encProd encBits encBits ((buffSKDecoder.decode sk).pqSK, tag ++ hStar)).length + 1 ≤
        2 * skCap n + tag.length + n + 4 := by
      have : (tag ++ hStar).length = tag.length + n := by simp [hhStar]
      enc_len
    exact hraw.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hdom d₁))
  have hσ₂Len : σ₂.length ≤ s₂Cap n := by
    have hraw := h₂ ((buffSKDecoder.decode sk).tradSK, tag ++ hStar) σ₂ hσ₂
    have hdom :
        (encProd encBits encBits ((buffSKDecoder.decode sk).tradSK, tag ++ hStar)).length + 1 ≤
        2 * skCap n + tag.length + n + 4 := by
      have : (tag ++ hStar).length = tag.length + n := by simp [hhStar]
      enc_len
    exact hraw.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hdom d₂))
  dsimp only [L]
  enc_len [encBuffSig_apply, encCompositeSig_apply]

/-- **Asymptotic BUFF Non-Resignability (`BuffNRROM`):** in the Random Oracle Model, the BUFF
composite signature transform is non-resignable against all uniform strict oracle-PPT
adversaries. -/
theorem buff_nr_rom (S₁ S₂ : WordSignatureScheme) (tag : List Bool) :
    BuffNRROM S₁ S₂ tag := by
  obtain ⟨L, hLpoly, hL⟩ := exists_nr_aux_length_bound S₁ S₂ tag
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  obtain ⟨cQ, dQ, hQb⟩ := hadversary.on.query_bounds
  let Q (n : ℕ) : ℕ := cQ * (2 * n + L n + 4) ^ dQ
  have hQpoly : PolynomiallyBounded (fun n => Q n + 1) := by
    dsimp only [Q]
    fun_prop
  have hneg : Negligible (fun n => ((Q n + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) :=
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).polynomiallyBounded_mul hQpoly
  have hbound (n : ℕ) :
      Game.succProbability (ProbComp.eval (nrRomGame S₁ S₂ tag adversary n)) ≤
        ((Q n + 1 : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n) := by
    refine succProbability_nrRomGame_le S₁ S₂ tag adversary n (Q n) ?_
    intro pk sk hkeys hStar hhStar σ₁ hσ₁ σ₂ hσ₂
    have hlen := hL n pk sk hkeys hStar hhStar σ₁ hσ₁ σ₂ hσ₂
    have hin : (encProd encUnary encBits
        (n, encProd encBits encBits
          (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩))).length + 1 ≤
        2 * n + L n + 4 := by
      have hlen' : 2 * pk.length + 1 +
          (encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩).length ≤ L n := by
        simpa only [length_encProd, encBits_apply] using hlen
      enc_len
    exact (hQb (n, encProd encBits encBits
        (pk, encBuffSig ⟨encCompositeSig ⟨σ₁, σ₂⟩, hStar⟩))).1.mono
      (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left hin dQ))
  negligible using hbound

end NonResignabilityROM

/-! ### Defensive Counterexample: Omitting Public-Key Binding Breaks `CEO` -/

section MissingPKBindingCounterexample

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- **Plain (un-key-bound) `CEO` game:** the honest composite scheme hashes only `msg` (omitting
`pk`), and the adversary wins by producing `(msg, sig, altPK)` with `altPK ≠ pk₁` verifying under
both `pk₁` and `altPK` with the same `hk`. -/
noncomputable def plainCeoGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : BuffCeoAdversary) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (pk₁, sk₁) ← S₁.keyGen n
  let (pk₂, sk₂) ← S₂.keyGen n
  let pkCore := encBuffPK ⟨pk₁, pk₂⟩
  let (out, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩)))
    (adversary n (encProd encBits encBits (pkCore, hk)))).run []
  let altRec := buffPKDecoder.decode out.altPK
  return (out.altPK != pkCore) &&
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) out.msg out.sig &&
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨altRec.pqPK, altRec.tradPK, hk⟩) out.msg out.sig

/-- Exclusive Ownership predicate for plain (un-key-bound) composite signatures. -/
def PlainCompositeCEO
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (plainCeoGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBuffCeoOutput)

/-- One-query `CEO` attacker exploiting omitted public-key binding whenever `S₁` admits an
efficient alternate accepting public key `altPK₁ pk₁ ≠ pk₁`. -/
def unpkBoundCeoAttacker (replyBound : ℕ → ℕ) (altPK₁ : List Bool → List Bool) :
    BuffCeoAdversary :=
  fun n aux => do
    let pkCore := undelimit aux
    let pkRec := buffPKDecoder.decode pkCore
    let compSig ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
    return ⟨[], compSig, encBuffPK ⟨altPK₁ pkRec.pqPK, pkRec.tradPK⟩⟩

/-- `unpkBoundCeoAttacker` is uniformly strict oracle-PPT whenever `replyBound` and `altPK₁` are
polynomial-time computable. -/
theorem isOraclePPT_unpkBoundCeoAttacker {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary)
    {altPK₁ : List Bool → List Bool}
    (halt : ComputableInPolyTime altPK₁ encBits encBits) :
    IsOraclePPT encBuffCeoOutput (unpkBoundCeoAttacker replyBound altPK₁) := by
  realize_ppt [unpkBoundCeoAttacker]

/-- **Defensive missing-PK-binding counterexample:** when public-key binding is omitted, if `S₁`
admits a distinct alternate accepting key `altPK₁`, `unpkBoundCeoAttacker` breaks `plainCeoGame`
with exact probability `1`, even if both `S₁` and `S₂` are `EUFCMA` and `H` is
`CollisionResistant`. -/
theorem succProbability_plainCeoGame_unpkBound_eq_one
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {replyBound : ℕ → ℕ} {altPK₁ : List Bool → List Bool}
    (halt_spec : ∀ n pk₁ sk₁, (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support →
      altPK₁ pk₁ ≠ pk₁ ∧
      ∀ msg σ₁, S₁.verify pk₁ msg σ₁ = true → S₁.verify (altPK₁ pk₁) msg σ₁ = true)
    (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      (plainCeoGame S₁ S₂ H tag hH (unpkBoundCeoAttacker replyBound altPK₁) n)) = 1 := by
  have hbind_pure {α β : Type} (μ : PMF α) (f : α → PMF β) (b : β)
      (h : ∀ a ∈ μ.support, f a = PMF.pure b) : μ.bind f = PMF.pure b := by
    rw [PMF.bind_congr_on_support μ f (fun _ => PMF.pure b) h, PMF.bind_const]
  have heval : ProbComp.eval
      (plainCeoGame S₁ S₂ H tag hH (unpkBoundCeoAttacker replyBound altPK₁) n) = PMF.pure true := by
    simp only [plainCeoGame, unpkBoundCeoAttacker, compositeScheme, OracleComp.interpret_bind,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, compositeSign_enc, undelimit_encProd_encBits,
      buffPKDecoder.decode_enc, ↓reduceIte, BitString.eval_sampleList, pmf_norm]
    refine hbind_pure _ _ _ fun hk hhk => ?_
    refine hbind_pure _ _ _ fun ⟨pk₁, sk₁⟩ hk₁ => ?_
    refine hbind_pure _ _ _ fun ⟨pk₂, sk₂⟩ hk₂ => ?_
    have hkeys : (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩) ∈
        (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).keyGen n)).support := by
      simp only [compositeScheme, compositeKeyGen, BitString.eval_sampleList, pmf_norm,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨(pk₁, sk₁), hk₁, (pk₂, sk₂), hk₂, hk, hhk, rfl⟩
    refine hbind_pure _ _ _ fun σ₁ hσ₁ => ?_
    refine hbind_pure _ _ _ fun σ₂ hσ₂ => ?_
    have hsig : encCompositeSig ⟨σ₁, σ₂⟩ ∈
        (ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).sign
          (encCompositeSK ⟨sk₁, sk₂, hk⟩) [])).support := by
      simp only [compositeScheme, compositeSign_enc, pmf_norm, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      exact ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
    rw [List.take_of_length_le (hreply _ hkeys _ hsig), compositeVerify_enc_sig,
      compositeVerify_enc_sig]
    obtain ⟨hne₁, halt_ver⟩ := halt_spec n pk₁ sk₁ hk₁
    have hv₁ : S₁.verify pk₁ (framedRep tag H hk []) σ₁ = true :=
      S₁.verify_sign n pk₁ sk₁ hk₁ _ σ₁ hσ₁
    have hv₁' : S₁.verify (altPK₁ pk₁) (framedRep tag H hk []) σ₁ = true := halt_ver _ _ hv₁
    have hv₂ : S₂.verify pk₂ (framedRep tag H hk []) σ₂ = true :=
      S₂.verify_sign n pk₂ sk₂ hk₂ _ σ₂ hσ₂
    have hpkNe : encBuffPK ⟨altPK₁ pk₁, pk₂⟩ ≠ encBuffPK ⟨pk₁, pk₂⟩ := fun heq => by
      have hd := congrArg (fun x => (buffPKDecoder.decode x).pqPK) heq
      rw [buffPKDecoder.decode_enc, buffPKDecoder.decode_enc] at hd
      exact hne₁ hd
    rw [bne_iff_ne.mpr hpkNe]
    simp [hv₁, hv₁', hv₂]
  rw [heval]
  simp [Game.succProbability]

/-- **Omitting public-key binding breaks `CEO` unconditionally** whenever `S₁` admits a distinct
alternate accepting public key (even if `S₁`, `S₂` are `EUFCMA` and `H` is `CollisionResistant`). -/
theorem not_plainCeo_of_altKey
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {altPK₁ : List Bool → List Bool}
    (halt_ppt : ComputableInPolyTime altPK₁ encBits encBits)
    (halt_spec : ∀ n pk₁ sk₁, (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support →
      altPK₁ pk₁ ≠ pk₁ ∧
      ∀ msg σ₁, S₁.verify pk₁ msg σ₁ = true → S₁.verify (altPK₁ pk₁) msg σ₁ = true) :
    ¬ PlainCompositeCEO S₁ S₂ H tag hH := by
  intro hCEO
  obtain ⟨bound, hboundPoly, hbound⟩ :=
    (compositeScheme S₁ S₂ H tag hH).toSignatureScheme.exists_sign_length_bound
  have hreplyPoly : ComputableInPolyTime (fun n => bound n 0) encUnary encUnary := by
    realize_ppt
  have hneg := hCEO.negligible_succProbability
    (unpkBoundCeoAttacker (fun n => bound n 0) altPK₁)
    (isOraclePPT_unpkBoundCeoAttacker hreplyPoly halt_ppt)
  have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
    negligible using fun n =>
      (succProbability_plainCeoGame_unpkBound_eq_one S₁ S₂ H tag hH
        (replyBound := fun n => bound n 0) halt_spec n
        (fun keys hk sig hs => hbound n keys hk [] sig hs)).ge
  exact not_negligible_const one_ne_zero hconst

end MissingPKBindingCounterexample

end Cslib.Crypto.CompositeSig
