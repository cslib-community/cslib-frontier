/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.MultiKeyPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhatD32PolyTime.Derive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time reduction witnesses for degree-32 `VOLE-IHAT`

This module re-exports `CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhatD32PolyTime.Derive`
(which certifies `toFiniteDeriveDist` via `toFiniteDeriveDistWord`) and certifies a uniform strict
oracle-PPT word-level realization `voleIhatComSigSingleForgerWord` of
`Cslib.Crypto.AnonymousToken.VoleIhatD32.voleIhatComSigSingleForger` (`VoleIhatD32.lean`, `#7068`,
`#5293`).

`voleIhatComSigMultiForgerWord` realizes `voleIhatComSigMultiForger` as a
`Signature.WordMultiKeyForger` over `voleIhatComSigWord`, and `voleIhatComSigSingleForgerWord`
composes it directly with `Signature.singleKeyOfMultiKeyForgerWord` (reusing
`CslibFrontier/Crypto/Computational/Signature/MultiKeyPolyTime.lean`).

## Main definitions

* `rawSigFixedBytes`, `voleIhatComSigWord`: `FixedBytes 45` typed slice and word-level
  hash-and-sign `WordSignatureScheme` composing `rawSig` with `comOfInputWord`.
* `WordVoleIhatIssueQuery`, `WordVoleIhatIssueStmt`, `WordVoleIhatIssueWit`,
  `WordVoleIhatRedeemStmt`, `WordVoleIhatRedeemWit`, `WordVoleIhatRedemption`,
  `WordVoleIhatOmufOutput`, `WordVoleIhatOmufAdversary`: word-level OMUF records, encodings,
  total query decoder, and typed adapters.
* `voleIhatComSigSignHandlerWord`, `voleIhatComSigCheckRedemptionWord`,
  `voleIhatComSigFindForgeWord`, `voleIhatComSigMultiForgerWord`,
  `voleIhatComSigSingleForgerWord`, `voleIhatComSigWordGame`: word-level extracted hash-and-sign
  multi-key forger, single-key reduction, and untruncated multi-key forgery experiment.

## Main results

* `isOraclePPT_voleIhatComSigMultiForgerWord`, `isOraclePPT_voleIhatComSigSingleForgerWord`:
  uniform strict oracle-PPT certificates.
* `succProbability_eufCmaGame_voleIhatComSigSingleForgerWord_eq`: exact dyadic-scaled EUF-CMA
  success-probability equality with `voleIhatComSigSingleForger`.
* `succProbability_voleIhatComSigWordGame_le`, `negligible_voleIhatComSigWordGame_of_eufCma`:
  concrete dyadic bound and asymptotic EUF-CMA unforgeability of `voleIhatComSigWordGame` under
  `(voleIhatComSigWord comOfInputWord hcom rawSig).EUFCMA`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.1 (Attack Game 13.1, Definition 13.2, pp. 529–530).
* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIhatD32

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open scoped BigOperators ENNReal NNReal

/-! ### 1. Hash-and-sign scheme and word-level OMUF interface -/

/-- Typed `FixedBytes 45`-message slice of a `WordSignatureScheme` at parameter `n`. -/
@[expose] def rawSigFixedBytes (rawSig : WordSignatureScheme) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) (FixedBytes 45) (List Bool) where
  keyGen := rawSig.keyGen n
  sign sk c := rawSig.sign sk (fixedBytesToWord c)
  verify pk c sig := rawSig.verify pk (fixedBytesToWord c) sig

/-- Word-level hash-and-sign `WordSignatureScheme` composing `rawSig` with a plain
polynomial-time commitment map `comOfInputWord`. -/
@[expose] def voleIhatComSigWord (comOfInputWord : List Bool → List Bool)
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme) : WordSignatureScheme where
  keyGen := rawSig.keyGen
  sign sk msg := rawSig.sign sk (comOfInputWord msg)
  verify pk msg sig := rawSig.verify pk (comOfInputWord msg) sig
  keyGen_ppt := rawSig.keyGen_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by fun_prop
  verify_sign n pk sk hks msg sig hsig :=
    rawSig.verify_sign n pk sk hks (comOfInputWord msg) sig hsig

/-- Word-level `IHAT-OMUF` issuance query `(anchor, ctxIss, com, proof)` carried on the single
`Unit` oracle port. -/
structure WordVoleIhatIssueQuery where
  /-- Target honest Anchor index (encoded in unary). -/
  anchor : ℕ
  /-- Issuance context bit string (`128` bits normalized). -/
  ctxIss : List Bool
  /-- Blinded commitment bit string (`360` bits normalized). -/
  com : List Bool
  /-- Issuance presentation proof bit string. -/
  proof : List Bool
  deriving DecidableEq

/-- Framed encoding and total decoder for `WordVoleIhatIssueQuery`. -/
dec_structure encWordVoleIhatIssueQuery wordVoleIhatIssueQueryDecoder : WordVoleIhatIssueQuery where
  anchor : Decoder.unary, ctxIss : Decoder.bits, com : Decoder.bits, proof : Decoder.bits

attribute [fun_prop] encWordVoleIhatIssueQuery_anchor_polyTime
  encWordVoleIhatIssueQuery_ctxIss_polyTime encWordVoleIhatIssueQuery_com_polyTime
  encWordVoleIhatIssueQuery_proof_polyTime encWordVoleIhatIssueQuery_mk_polyTime

/-- Word-level `VoleIhatIssueStmt` (`ctxIss`, `c`). -/
structure WordVoleIhatIssueStmt where
  /-- Issuance context bit string. -/
  ctxIss : List Bool
  /-- Commitment digest bit string. -/
  c : List Bool
  deriving DecidableEq

/-- Framed encoding for `WordVoleIhatIssueStmt`. -/
enc_structure encWordVoleIhatIssueStmt : WordVoleIhatIssueStmt where
  ctxIss : encBits, c : encBits

attribute [fun_prop] encWordVoleIhatIssueStmt_ctxIss_polyTime encWordVoleIhatIssueStmt_c_polyTime
  encWordVoleIhatIssueStmt_mk_polyTime

/-- Word-level `VoleIhatIssueWit` (`nfKey`, `r`). -/
structure WordVoleIhatIssueWit where
  /-- Nullifier key bit string. -/
  nfKey : List Bool
  /-- Opening randomness bit string. -/
  r : List Bool
  deriving DecidableEq

/-- Framed encoding for `WordVoleIhatIssueWit`. -/
enc_structure encWordVoleIhatIssueWit : WordVoleIhatIssueWit where
  nfKey : encBits, r : encBits

attribute [fun_prop] encWordVoleIhatIssueWit_nfKey_polyTime encWordVoleIhatIssueWit_r_polyTime
  encWordVoleIhatIssueWit_mk_polyTime

/-- Word-level `VoleIhatRedeemStmt (List Bool)`. -/
structure WordVoleIhatRedeemStmt where
  /-- Ordered Anchor Set public keys. -/
  anchors : List (List Bool)
  /-- Issuance context bit string. -/
  ctxIss : List Bool
  /-- Redemption context bit string. -/
  ctxRed : List Bool
  /-- Per-redemption challenge bit string. -/
  chal : List Bool
  /-- Per-context show limit (encoded in binary). -/
  maxShows : ℕ
  /-- Derived nullifier bit string. -/
  nf : List Bool
  deriving DecidableEq

/-- Framed encoding for `WordVoleIhatRedeemStmt`. -/
enc_structure encWordVoleIhatRedeemStmt : WordVoleIhatRedeemStmt where
  anchors : (encList encBits), ctxIss : encBits, ctxRed : encBits, chal : encBits,
  maxShows : encNat, nf : encBits

attribute [fun_prop] encWordVoleIhatRedeemStmt_anchors_polyTime
  encWordVoleIhatRedeemStmt_ctxIss_polyTime encWordVoleIhatRedeemStmt_ctxRed_polyTime
  encWordVoleIhatRedeemStmt_chal_polyTime encWordVoleIhatRedeemStmt_maxShows_polyTime
  encWordVoleIhatRedeemStmt_nf_polyTime encWordVoleIhatRedeemStmt_mk_polyTime

/-- Word-level `VoleIhatRedeemWit (List Bool)`. -/
structure WordVoleIhatRedeemWit where
  /-- Index of the issuing Anchor in `stmt.anchors` (encoded in binary). -/
  anchorIdx : ℕ
  /-- Nullifier key bit string. -/
  nfKey : List Bool
  /-- Opening randomness bit string. -/
  r : List Bool
  /-- Multishow index (encoded in binary). -/
  showIndex : ℕ
  /-- Signature bit string. -/
  sig : List Bool
  deriving DecidableEq

/-- Framed encoding for `WordVoleIhatRedeemWit`. -/
enc_structure encWordVoleIhatRedeemWit : WordVoleIhatRedeemWit where
  anchorIdx : encNat, nfKey : encBits, r : encBits, showIndex : encNat, sig : encBits

attribute [fun_prop] encWordVoleIhatRedeemWit_anchorIdx_polyTime
  encWordVoleIhatRedeemWit_nfKey_polyTime encWordVoleIhatRedeemWit_r_polyTime
  encWordVoleIhatRedeemWit_showIndex_polyTime encWordVoleIhatRedeemWit_sig_polyTime
  encWordVoleIhatRedeemWit_mk_polyTime

/-- Word-level candidate redemption `(nf, proof, chal)` in an OMUF output. -/
structure WordVoleIhatRedemption where
  /-- Revealed nullifier bit string. -/
  nf : List Bool
  /-- Redemption presentation proof bit string. -/
  proof : List Bool
  /-- Per-redemption challenge bit string. -/
  chal : List Bool
  deriving DecidableEq

/-- Framed encoding for `WordVoleIhatRedemption`. -/
enc_structure encWordVoleIhatRedemption : WordVoleIhatRedemption where
  nf : encBits, proof : encBits, chal : encBits

attribute [fun_prop] encWordVoleIhatRedemption_nf_polyTime
  encWordVoleIhatRedemption_proof_polyTime encWordVoleIhatRedemption_chal_polyTime
  encWordVoleIhatRedemption_mk_polyTime

/-- Word-level `IHAT.OmufOutput` for `VOLE-IHAT`. -/
structure WordVoleIhatOmufOutput where
  /-- Target Anchor Set public keys. -/
  anchors : List (List Bool)
  /-- Target issuance context bit string. -/
  ctxIss : List Bool
  /-- Target redemption context bit string. -/
  ctxRed : List Bool
  /-- Target show limit (encoded in binary). -/
  maxShows : ℕ
  /-- Candidate redemptions. -/
  redemptions : List WordVoleIhatRedemption
  deriving DecidableEq

/-- Framed encoding for `WordVoleIhatOmufOutput`. -/
enc_structure encWordVoleIhatOmufOutput : WordVoleIhatOmufOutput where
  anchors : (encList encBits), ctxIss : encBits, ctxRed : encBits, maxShows : encNat,
  redemptions : (encList encWordVoleIhatRedemption)

attribute [fun_prop] encWordVoleIhatOmufOutput_anchors_polyTime
  encWordVoleIhatOmufOutput_ctxIss_polyTime encWordVoleIhatOmufOutput_ctxRed_polyTime
  encWordVoleIhatOmufOutput_maxShows_polyTime encWordVoleIhatOmufOutput_redemptions_polyTime
  encWordVoleIhatOmufOutput_mk_polyTime

/-- Word-level adaptive `VOLE-IHAT` OMUF adversary receiving unary `n` and `encList encBits pks`. -/
abbrev WordVoleIhatOmufAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit WordVoleIhatOmufOutput

/-- Serialize a typed `VoleIhatIssueStmt` to its canonical fixed-width `WordVoleIhatIssueStmt`. -/
@[expose] def issueStmtToWord (stmt : VoleIhatIssueStmt) : WordVoleIhatIssueStmt :=
  ⟨fixedBytesToWord stmt.ctxIss, fixedBytesToWord stmt.c⟩

/-- Convert a `WordVoleIhatIssueWit` to a typed `VoleIhatIssueWit` by `128`-bit normalization. -/
@[expose] def wordToIssueWit (w : WordVoleIhatIssueWit) : VoleIhatIssueWit :=
  ⟨bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.nfKey),
   bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.r)⟩

/-- Serialize a typed `VoleIhatRedeemStmt (List Bool)` to its canonical fixed-width
`WordVoleIhatRedeemStmt`. -/
@[expose] def redeemStmtToWord (stmt : VoleIhatRedeemStmt (List Bool)) : WordVoleIhatRedeemStmt :=
  ⟨stmt.anchors, fixedBytesToWord stmt.ctxIss, fixedBytesToWord stmt.ctxRed,
   fixedBytesToWord stmt.chal, stmt.maxShows, fixedBytesToWord stmt.nf⟩

/-- Convert a `WordVoleIhatRedeemWit` to a typed `VoleIhatRedeemWit (List Bool)`. -/
@[expose] def wordToRedeemWit (w : WordVoleIhatRedeemWit) : VoleIhatRedeemWit (List Bool) :=
  ⟨w.anchorIdx, bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.nfKey),
   bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.r), w.showIndex, w.sig⟩

/-- Convert a `WordVoleIhatOmufOutput` to a typed `VOLE-IHAT` `IHAT.OmufOutput` by fixed-width
normalization of context, challenge, and nullifier fields. -/
@[expose] def WordVoleIhatOmufOutput.toTyped (out : WordVoleIhatOmufOutput) :
    IHAT.OmufOutput (ihatTypes (voleIhatCarriers (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))) where
  anchors := out.anchors
  ctxIss := bitsToFixedBytesBE 16 (BitString.listRow 128 0 out.ctxIss)
  ctxRed := bitsToFixedBytesBE 16 (BitString.listRow 128 0 out.ctxRed)
  maxShows := out.maxShows
  redemptions := out.redemptions.map fun r =>
    ⟨⟨bitsToFixedBytesBE 24 (BitString.listRow 192 0 r.nf), r.proof⟩,
     bitsToFixedBytesBE 32 (BitString.listRow 256 0 r.chal)⟩

/-- Typed `IHAT.OmufAdversary` adapter for a `WordVoleIhatOmufAdversary` at parameter `n` and `N`
honest Anchors: out-of-range anchor queries (`q.anchor ≥ N`) return `none` (`[]`) without querying
the typed oracle. -/
@[expose] def WordVoleIhatOmufAdversary.toTyped (A : WordVoleIhatOmufAdversary) (n N : ℕ) :
    IHAT.OmufAdversary
      (ihatTypes (voleIhatCarriers (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)))
      N :=
  fun pks => do
    let out ← ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        let q := wordVoleIhatIssueQueryDecoder.decode req.2
        if h : q.anchor < N then
          encSilentOption encBits <$> ProbOracleComp.query
            ⟨⟨q.anchor, h⟩,
             ⟨bitsToFixedBytesBE 45 (BitString.listRow 360 0 q.com), q.proof⟩,
             bitsToFixedBytesBE 16 (BitString.listRow 128 0 q.ctxIss)⟩
        else pure (encSilentOption encBits none))
      (A n (encList encBits (List.ofFn pks)))
    return out.toTyped

/-! ### 2. Word-level extracted hash-and-sign multi-key and single-key forgers -/

/-- Stateful word-level issuance handler for `voleIhatComSigMultiForgerWord`: verifies the issuance
proof, runs `issExtract`, checks commitment consistency against `comOfInputWord`, forwards valid
queries to the word multi-key signing oracle (truncating replies to `sigBound n 384` bits), and
logs `(anchor, c)`. -/
@[expose] def voleIhatComSigSignHandlerWord
    (comOfInputWord : List Bool → List Bool)
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (n numKeys : ℕ) (sigBound : ℕ → ℕ → ℕ)
    (req : Unit × List Bool) :
    StateT (List (ℕ × List Bool)) (FunctionOracleComp Unit) (List Bool) := fun log =>
  let q := wordVoleIhatIssueQueryDecoder.decode req.2
  if !(q.anchor < numKeys) then
    pure (encSilentOption encBits none, log)
  else
    let ctxIss := BitString.listRow 128 0 q.ctxIss
    let c := BitString.listRow 360 0 q.com
    let stmt : WordVoleIhatIssueStmt := ⟨ctxIss, c⟩
    if !issueVerify stmt q.proof then
      pure (encSilentOption encBits none, log)
    else
      match issExtract stmt q.proof with
      | none => pure (encSilentOption encBits none, log)
      | some w =>
        let inpWord := BitString.listRow 128 0 w.nfKey ++ ctxIss ++ BitString.listRow 128 0 w.r
        if BitString.listRow 360 0 (comOfInputWord inpWord) == c then do
          let sig ← List.take (sigBound n 384) <$>
            ProbOracleComp.query ((), Signature.encWordMultiKeySignQuery ⟨q.anchor, inpWord⟩)
          return (encSilentOption encBits (some sig), (q.anchor, c) :: log)
        else
          pure (encSilentOption encBits none, log)

/-- Per-redemption forgery check used by `voleIhatComSigFindForgeWord`. -/
@[expose] def voleIhatComSigCheckRedemptionWord
    (comOfInputWord : List Bool → List Bool)
    (rawSig : WordSignatureScheme)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (pks : List (List Bool)) (out : WordVoleIhatOmufOutput)
    (log : List (ℕ × List Bool)) (r : WordVoleIhatRedemption) :
    Option Signature.WordMultiKeyForgery :=
  let ctxIss := BitString.listRow 128 0 out.ctxIss
  let ctxRed := BitString.listRow 128 0 out.ctxRed
  let stmt : WordVoleIhatRedeemStmt :=
    ⟨out.anchors, ctxIss, ctxRed, BitString.listRow 256 0 r.chal, out.maxShows,
     BitString.listRow 192 0 r.nf⟩
  if !redeemVerify stmt r.proof then none
  else (redExtract stmt r.proof).elim none fun w =>
    (out.anchors[min out.anchors.length w.anchorIdx]?).elim none fun pk =>
      let inpWord := BitString.listRow 128 0 w.nfKey ++ ctxIss ++ BitString.listRow 128 0 w.r
      let c := BitString.listRow 360 0 (comOfInputWord inpWord)
      if rawSig.verify pk c w.sig then
        ((List.range pks.length).find? fun k =>
            (pks.getD k [] == pk) &&
              !(log.any fun e => (e.1 == k) && (e.2 == c))).elim none fun k =>
          if (List.range pks.length).all fun k' =>
              !(pks.getD k' [] == pk) || !(log.any fun e => (e.1 == k') && (e.2 == c)) then
            some ⟨k, inpWord, w.sig⟩
          else none
      else none

/-- Word-level forgery-extraction scan matching `voleIhatComSigFindForge`. -/
@[expose] def voleIhatComSigFindForgeWord
    (comOfInputWord : List Bool → List Bool)
    (rawSig : WordSignatureScheme)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (pks : List (List Bool)) (out : WordVoleIhatOmufOutput)
    (log : List (ℕ × List Bool)) : Option Signature.WordMultiKeyForgery :=
  out.redemptions.findSome?
    (voleIhatComSigCheckRedemptionWord comOfInputWord rawSig redeemVerify redExtract pks out log)

/-- Word-level extracted multi-key hash-and-sign forger realizing `voleIhatComSigMultiForger` as a
`Signature.WordMultiKeyForger`. -/
@[expose] def voleIhatComSigMultiForgerWord
    (comOfInputWord : List Bool → List Bool)
    (rawSig : WordSignatureScheme)
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordVoleIhatOmufAdversary) : Signature.WordMultiKeyForger :=
  fun n pksWord => do
    let pks := frames pksWord
    let (out, log) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n) sigBound))
      (A n pksWord)).run []
    return (voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
      pks out log).getD ⟨0, List.replicate 384 false, []⟩

/-- Word-level strict-PPT realization of `voleIhatComSigSingleForger`, composing
`voleIhatComSigMultiForgerWord` with `Signature.singleKeyOfMultiKeyForgerWord` over
`voleIhatComSigWord`. -/
@[expose] noncomputable def voleIhatComSigSingleForgerWord
    (comOfInputWord : List Bool → List Bool)
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordVoleIhatOmufAdversary) : Cslib.Crypto.Forger :=
  Signature.singleKeyOfMultiKeyForgerWord (voleIhatComSigWord comOfInputWord hcom rawSig)
    count sigBound
    (voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
      issExtract redExtract count sigBound A)

/-- Untruncated word-level multi-key extracted forgery experiment for `VOLE-IHAT`: samples
`count n` keys from `rawSig.keyGen n`, answers valid extracted issuance queries by signing
`comOfInputWord inpWord` under `keys[anchor]`, and accepts when `voleIhatComSigFindForgeWord`
produces an unsigned valid signature on `voleIhatComSigWord`. -/
@[expose] def voleIhatComSigWordGame
    (comOfInputWord : List Bool → List Bool)
    (rawSig : WordSignatureScheme)
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (count : ℕ → ℕ) (A : WordVoleIhatOmufAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← OracleComp.replicate (count n) (rawSig.keyGen n)
  let pks := keys.map Prod.fst
  let (out, logs) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun (req : Unit × List Bool)
          (st : List (ℕ × List Bool) × List (ℕ × List Bool)) =>
        let q := wordVoleIhatIssueQueryDecoder.decode req.2
        if !(q.anchor < keys.length) then
          pure (encSilentOption encBits none, st)
        else
          let ctxIss := BitString.listRow 128 0 q.ctxIss
          let c := BitString.listRow 360 0 q.com
          let stmt : WordVoleIhatIssueStmt := ⟨ctxIss, c⟩
          if !issueVerify stmt q.proof then
            pure (encSilentOption encBits none, st)
          else
            match issExtract stmt q.proof with
            | none => pure (encSilentOption encBits none, st)
            | some w =>
              let inpWord :=
                BitString.listRow 128 0 w.nfKey ++ ctxIss ++ BitString.listRow 128 0 w.r
              if BitString.listRow 360 0 (comOfInputWord inpWord) == c then do
                let sig ← rawSig.sign (keys.getD q.anchor ([], [])).2 (comOfInputWord inpWord)
                return (encSilentOption encBits (some sig),
                  ((q.anchor, c) :: st.1, (q.anchor, inpWord) :: st.2))
              else
                pure (encSilentOption encBits none, st)))
    (A n (encList encBits pks))).run ([], [])
  let forge := (voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
    pks out logs.1).getD ⟨0, List.replicate 384 false, []⟩
  return decide (forge.slot < keys.length) &&
    !logs.2.contains (forge.slot, forge.msg) &&
    rawSig.verify (keys.getD forge.slot ([], [])).1 (comOfInputWord forge.msg) forge.sig

/-! ### 3. Uniform strict oracle-PPT certificates -/

private lemma list_findSome?_eq_find?_bind {α β : Type*} (l : List α) (f : α → Option β) :
    l.findSome? f = (l.find? fun x => (f x).isSome).bind f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.findSome?_cons, List.find?_cons]
    cases h : f hd with
    | none => simp [ih]
    | some b => simp [h]

private lemma computableInPolyTime_checkRedemptionWord
    {comOfInputWord : List Bool → List Bool}
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    {redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool}
    (hredV : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redeemVerify p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits) encBool)
    {redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit}
    (hredE : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redExtract p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits)
      (encSilentOption encWordVoleIhatRedeemWit)) :
    ComputableInPolyTime
      (fun p : (List (List Bool) × WordVoleIhatOmufOutput × List (ℕ × List Bool)) ×
          WordVoleIhatRedemption =>
        voleIhatComSigCheckRedemptionWord comOfInputWord rawSig redeemVerify redExtract
          p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encList encBits)
        (encProd encWordVoleIhatOmufOutput (encList (encProd encUnary encBits))))
        encWordVoleIhatRedemption)
      (encSilentOption Signature.encWordMultiKeyForgery) := by
  unfold voleIhatComSigCheckRedemptionWord
  have hgetD_poly : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1.getD p.2 [])
      (encProd (encList encBits) encUnary) encBits := by
    have h1 : ComputableInPolyTime (fun p : List (List Bool) × ℕ => p.1[p.2]?)
        (encProd (encList encBits) encUnary) (encSilentOption encBits) :=
      ComputableInPolyTime.getElem? (encA := encBits) (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)
    have h2 : ComputableInPolyTime (fun p : List (List Bool) × ℕ => (p.1[p.2]?).getD [])
        (encProd (encList encBits) encUnary) encBits :=
      ComputableInPolyTime.optionGetDWithInput h1 (ComputableInPolyTime.const ([] : List Bool))
    exact h2.of_enc_eq fun p => congrArg encBits List.getD_eq_getElem?_getD.symm
  have hgetD_at : ∀ {γ : Type} {encIn : γ ↪ List Bool}
      {pks : γ → List (List Bool)} {k : γ → ℕ},
      ComputableInPolyTime pks encIn (encList encBits) →
      ComputableInPolyTime k encIn encUnary →
      ComputableInPolyTime (fun x => (pks x).getD (k x) []) encIn encBits :=
    fun hp hk => hgetD_poly.comp (hp.prod hk)
  refine ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const none) ?_
  refine ComputableInPolyTime.optionElimWithInput (by fun_prop)
    (ComputableInPolyTime.const none) ?_
  have hmin : ComputableInPolyTime
      (fun p : ((List (List Bool) × WordVoleIhatOmufOutput × List (ℕ × List Bool)) ×
          WordVoleIhatRedemption) × WordVoleIhatRedeemWit =>
        min p.1.1.2.1.anchors.length p.2.anchorIdx)
      (encProd (encProd (encProd (encList encBits)
        (encProd encWordVoleIhatOmufOutput (encList (encProd encUnary encBits))))
        encWordVoleIhatRedemption) encWordVoleIhatRedeemWit)
      encUnary :=
    ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)
  refine ComputableInPolyTime.optionElimWithInput (encB := encBits)
    (ComputableInPolyTime.getElem? (encA := encBits) (by fun_prop) hmin)
    (ComputableInPolyTime.const none) ?_
  refine ComputableInPolyTime.ite (by fun_prop) ?_ (ComputableInPolyTime.const none)
  refine ComputableInPolyTime.optionElimWithInput (encB := encUnary)
    (ComputableInPolyTime.findWithInput (by fun_prop)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.beq (hgetD_at (by fun_prop) (by fun_prop)) (by fun_prop))
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)))))
    (ComputableInPolyTime.const none) ?_
  refine ComputableInPolyTime.ite
    (ComputableInPolyTime.allWithInput (by fun_prop)
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq (hgetD_at (by fun_prop) (by fun_prop)) (by fun_prop)))
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)))))
    (by fun_prop) (ComputableInPolyTime.const none)

private lemma computableInPolyTime_findForgeWord
    {comOfInputWord : List Bool → List Bool}
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    {redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool}
    (hredV : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redeemVerify p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits) encBool)
    {redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit}
    (hredE : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redExtract p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits)
      (encSilentOption encWordVoleIhatRedeemWit)) :
    ComputableInPolyTime
      (fun p : List (List Bool) × WordVoleIhatOmufOutput × List (ℕ × List Bool) =>
        voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
          p.1 p.2.1 p.2.2)
      (encProd (encList encBits)
        (encProd encWordVoleIhatOmufOutput (encList (encProd encUnary encBits))))
      (encSilentOption Signature.encWordMultiKeyForgery) := by
  have hchk := computableInPolyTime_checkRedemptionWord hcom rawSig hredV hredE
  have hfind : ComputableInPolyTime
      (fun p : List (List Bool) × WordVoleIhatOmufOutput × List (ℕ × List Bool) =>
        (p.2.1.redemptions.find? fun r =>
          (voleIhatComSigCheckRedemptionWord comOfInputWord rawSig redeemVerify redExtract
            p.1 p.2.1 p.2.2 r).isSome).elim none
          (voleIhatComSigCheckRedemptionWord comOfInputWord rawSig redeemVerify redExtract
            p.1 p.2.1 p.2.2))
      (encProd (encList encBits)
        (encProd encWordVoleIhatOmufOutput (encList (encProd encUnary encBits))))
      (encSilentOption Signature.encWordMultiKeyForgery) := by
    refine ComputableInPolyTime.optionElimWithInput ?_ (ComputableInPolyTime.const none) hchk
    exact ComputableInPolyTime.findWithInput (by fun_prop)
      (ComputableInPolyTime.optionIsSome hchk)
  refine hfind.of_enc_eq fun p => congrArg (encSilentOption Signature.encWordMultiKeyForgery) ?_
  dsimp only [voleIhatComSigFindForgeWord]
  rw [list_findSome?_eq_find?_bind]
  cases p.2.1.redemptions.find? _ <;> rfl

private lemma voleIhatComSigSignHandlerWord_bounds
    (comOfInputWord : List Bool → List Bool)
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (n numKeys : ℕ) (sigBound : ℕ → ℕ → ℕ)
    (req : Unit × List Bool) (log : List (ℕ × List Bool))
    (res : List Bool × List (ℕ × List Bool))
    (hres : res ∈ OracleComp.support
      (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n numKeys sigBound
        req log)) :
    res.1.length ≤ sigBound n 384 + 1 ∧
      (encList (encProd encUnary encBits) res.2).length ≤
        (encList (encProd encUnary encBits) log).length + (4 * numKeys + 724) := by
  simp only [voleIhatComSigSignHandlerWord] at hres
  split_ifs at hres with hlt hver
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨by simp [encSilentOption], Nat.le_add_right _ _⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨by simp [encSilentOption], Nat.le_add_right _ _⟩
  · cases hExt : issExtract _ _ with
    | none =>
      rw [hExt] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact ⟨by simp [encSilentOption], Nat.le_add_right _ _⟩
    | some w =>
      rw [hExt] at hres
      dsimp only at hres
      split_ifs at hres with hcm
      · simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_map_iff] at hres
        obtain ⟨_, ⟨sig, _, rfl⟩, hres'⟩ := hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres'
        have hlt' : (wordVoleIhatIssueQueryDecoder.decode req.2).anchor < numKeys := by
          simpa using hlt
        refine ⟨?_, ?_⟩
        · have htakeLen : (List.take (sigBound n 384) sig).length ≤ sigBound n 384 :=
            List.length_take_le (sigBound n 384) sig
          simp only [encSilentOption, Function.Embedding.coeFn_mk, Option.elim_some, encBits_apply,
            List.length_cons]
          omega
        · have hcLen : (BitString.listRow 360 0
              (wordVoleIhatIssueQueryDecoder.decode req.2).com).length = 360 :=
            BitString.length_listRow 360 0 _
          enc_len
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨by simp [encSilentOption], Nat.le_add_right _ _⟩

/-- `voleIhatComSigMultiForgerWord` is uniformly strict oracle-PPT whenever `comOfInputWord`,
`issueVerify`, `redeemVerify`, `issExtract`, `redExtract`, unary `count`, and unary `sigBound` are
plain polynomial-time computable and `A` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_voleIhatComSigMultiForgerWord
    {comOfInputWord : List Bool → List Bool}
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    {issueVerify : WordVoleIhatIssueStmt → List Bool → Bool}
    (hissV : ComputableInPolyTime (fun p : WordVoleIhatIssueStmt × List Bool =>
      issueVerify p.1 p.2) (encProd encWordVoleIhatIssueStmt encBits) encBool)
    {redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool}
    (hredV : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redeemVerify p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits) encBool)
    {issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit}
    (hissE : ComputableInPolyTime (fun p : WordVoleIhatIssueStmt × List Bool =>
      issExtract p.1 p.2) (encProd encWordVoleIhatIssueStmt encBits)
      (encSilentOption encWordVoleIhatIssueWit))
    {redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit}
    (hredE : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redExtract p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits)
      (encSilentOption encWordVoleIhatRedeemWit))
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {A : WordVoleIhatOmufAdversary} (hA : IsOraclePPT encWordVoleIhatOmufOutput A) :
    IsOraclePPT Signature.encWordMultiKeyForgery
      (voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
        issExtract redExtract count sigBound A) := by
  let callerEnc : ℕ × List Bool ↪ List Bool := encProd encUnary encBits
  let logEnc : List (ℕ × List Bool) ↪ List Bool := encList (encProd encUnary encBits)
  let encCall := encHandlerCall callerEnc (encFinEnum Unit) logEnc
  have hhandler : IsOraclePPTOn encCall (encProd encBits logEnc)
      (fun ⟨caller, req, log⟩ =>
        voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract
          caller.1 (count caller.1) sigBound req log) := by
    dsimp only [encCall, callerEnc, logEnc, encHandlerCall, voleIhatComSigSignHandlerWord]
    have hnone : IsOraclePPTOn encCall (encProd encBits logEnc)
        (fun (p : (ℕ × List Bool) × (Unit × List Bool) × List (ℕ × List Bool)) =>
          (pure (encSilentOption encBits none, p.2.2) :
            FunctionOracleComp Unit (List Bool × List (ℕ × List Bool)))) := by
      dsimp only [encCall, callerEnc, logEnc, encHandlerCall]
      realize_ppt
    have hbranch : IsOraclePPTOn (encProd encCall encWordVoleIhatIssueWit)
        (encProd encBits logEnc)
        (fun p =>
          let q := wordVoleIhatIssueQueryDecoder.decode p.1.2.1.2
          let ctxIss := BitString.listRow 128 0 q.ctxIss
          let c := BitString.listRow 360 0 q.com
          let inpWord :=
            BitString.listRow 128 0 p.2.nfKey ++ ctxIss ++ BitString.listRow 128 0 p.2.r
          if BitString.listRow 360 0 (comOfInputWord inpWord) == c then do
            let sig ← List.take (sigBound p.1.1.1 384) <$>
              ProbOracleComp.query ((), Signature.encWordMultiKeySignQuery ⟨q.anchor, inpWord⟩)
            return (encSilentOption encBits (some sig), (q.anchor, c) :: p.1.2.2)
          else
            pure (encSilentOption encBits none, p.1.2.2)) := by
      have _ : ComputableInPolyTime (fun x => Signature.encWordMultiKeySignQuery x)
          Signature.encWordMultiKeySignQuery encBits :=
        ComputableInPolyTime.of_eq fun _ => rfl
      have _ : ComputableInPolyTime (fun x => encSilentOption encBits (some x))
          encBits encBits :=
        (ComputableInPolyTime.of_eq (encIn := encSilentOption encBits) (encOut := encBits)
          (f := fun o => encSilentOption encBits o) fun _ => rfl).comp
          (ComputableInPolyTime.optionSome encBits)
      dsimp only [encCall, callerEnc, logEnc, encHandlerCall]
      realize_ppt
    have hmatch : IsOraclePPTOn encCall (encProd encBits logEnc)
        (fun p =>
          let q := wordVoleIhatIssueQueryDecoder.decode p.2.1.2
          let ctxIss := BitString.listRow 128 0 q.ctxIss
          let c := BitString.listRow 360 0 q.com
          let stmt : WordVoleIhatIssueStmt := ⟨ctxIss, c⟩
          match issExtract stmt q.proof with
          | none => pure (encSilentOption encBits none, p.2.2)
          | some w =>
            let inpWord :=
              BitString.listRow 128 0 w.nfKey ++ ctxIss ++ BitString.listRow 128 0 w.r
            if BitString.listRow 360 0 (comOfInputWord inpWord) == c then do
              let sig ← List.take (sigBound p.1.1 384) <$>
                ProbOracleComp.query ((), Signature.encWordMultiKeySignQuery ⟨q.anchor, inpWord⟩)
              return (encSilentOption encBits (some sig), (q.anchor, c) :: p.2.2)
            else
              pure (encSilentOption encBits none, p.2.2)) := by
      have hExtCall : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (Unit × List Bool) × List (ℕ × List Bool) =>
            let q := wordVoleIhatIssueQueryDecoder.decode p.2.1.2
            issExtract ⟨BitString.listRow 128 0 q.ctxIss, BitString.listRow 360 0 q.com⟩ q.proof)
          encCall (encSilentOption encWordVoleIhatIssueWit) := by
        dsimp only [encCall, callerEnc, logEnc, encHandlerCall]
        fun_prop
      have hIsSome : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (Unit × List Bool) × List (ℕ × List Bool) =>
            let q := wordVoleIhatIssueQueryDecoder.decode p.2.1.2
            (issExtract ⟨BitString.listRow 128 0 q.ctxIss, BitString.listRow 360 0 q.com⟩
              q.proof).isSome)
          encCall encBool := ComputableInPolyTime.optionIsSome hExtCall
      have hGetD : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × (Unit × List Bool) × List (ℕ × List Bool) =>
            let q := wordVoleIhatIssueQueryDecoder.decode p.2.1.2
            (issExtract ⟨BitString.listRow 128 0 q.ctxIss, BitString.listRow 360 0 q.com⟩
              q.proof).getD (⟨[], []⟩ : WordVoleIhatIssueWit))
          encCall encWordVoleIhatIssueWit :=
        ComputableInPolyTime.optionGetDWithInput hExtCall
          (ComputableInPolyTime.const (⟨[], []⟩ : WordVoleIhatIssueWit))
      have hite := IsOraclePPTOn.ite
        (condition := fun p : (ℕ × List Bool) × (Unit × List Bool) × List (ℕ × List Bool) =>
          let q := wordVoleIhatIssueQueryDecoder.decode p.2.1.2
          (issExtract ⟨BitString.listRow 128 0 q.ctxIss, BitString.listRow 360 0 q.com⟩
            q.proof).isSome = true)
        (by simpa only [Bool.decide_eq_true] using hIsSome)
        (hbranch.preprocess (ComputableInPolyTime.id'.prod hGetD)) hnone
      refine hite.of_eq fun p => ?_
      dsimp only
      cases issExtract _ _ <;> simp
    have hinner : IsOraclePPTOn encCall (encProd encBits logEnc)
        (fun p =>
          let q := wordVoleIhatIssueQueryDecoder.decode p.2.1.2
          if !issueVerify ⟨BitString.listRow 128 0 q.ctxIss, BitString.listRow 360 0 q.com⟩
              q.proof then
            pure (encSilentOption encBits none, p.2.2)
          else
            let ctxIss := BitString.listRow 128 0 q.ctxIss
            let c := BitString.listRow 360 0 q.com
            match issExtract ⟨ctxIss, c⟩ q.proof with
            | none => pure (encSilentOption encBits none, p.2.2)
            | some w =>
              let inpWord :=
                BitString.listRow 128 0 w.nfKey ++ ctxIss ++ BitString.listRow 128 0 w.r
              if BitString.listRow 360 0 (comOfInputWord inpWord) == c then do
                let sig ← List.take (sigBound p.1.1 384) <$>
                  ProbOracleComp.query ((), Signature.encWordMultiKeySignQuery ⟨q.anchor, inpWord⟩)
                return (encSilentOption encBits (some sig), (q.anchor, c) :: p.2.2)
              else
                pure (encSilentOption encBits none, p.2.2)) :=
      IsOraclePPTOn.ite (by dsimp only [encCall, callerEnc, logEnc, encHandlerCall]; fun_prop)
        hnone hmatch
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (Unit × List Bool) × List (ℕ × List Bool) =>
          !decide ((wordVoleIhatIssueQueryDecoder.decode p.2.1.2).anchor < count p.1.1))
        encCall encBool := by
      dsimp only [encCall, callerEnc, logEnc, encHandlerCall]
      fun_prop
    exact IsOraclePPTOn.ite hcond hnone hinner
  have hrun := hA.on.run_interpret_preprocess_open
    (input := callerEnc) (operationEncoding := encFinEnum Unit)
    (stateEncoding := logEnc)
    (handler := fun caller req log =>
      voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract
        caller.1 (count caller.1) sigBound req log)
    (prepare := id)
    (initial := fun _ => ([] : List (ℕ × List Bool)))
    (resources := fun caller _ => sigBound caller.1 384 + 4 * count caller.1 + 725)
    (by dsimp only [callerEnc]; realize_ppt)
    hhandler
    (.const ([] : List (ℕ × List Bool)))
    (fun _ _ => True)
    (fun _ => trivial)
    (by dsimp only [callerEnc]; realize_ppt)
    (fun caller req log _ res hres => by
      obtain ⟨hrep, hgrow⟩ := voleIhatComSigSignHandlerWord_bounds comOfInputWord issueVerify
        issExtract caller.1 (count caller.1) sigBound req log res hres
      dsimp only [logEnc]
      exact ⟨trivial, hrep.trans (by omega), hgrow.trans (by omega)⟩)
  have hfind := computableInPolyTime_findForgeWord hcom rawSig hredV hredE
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (WordVoleIhatOmufOutput × List (ℕ × List Bool)) =>
        (voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
          (frames p.1.2) p.2.1 p.2.2).getD
          (⟨0, List.replicate 384 false, []⟩ : Signature.WordMultiKeyForgery))
      (encProd callerEnc (encProd encWordVoleIhatOmufOutput logEnc))
      Signature.encWordMultiKeyForgery := by
    have hproj : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (WordVoleIhatOmufOutput × List (ℕ × List Bool)) =>
          (frames p.1.2, p.2.1, p.2.2))
        (encProd callerEnc (encProd encWordVoleIhatOmufOutput logEnc))
        (encProd (encList encBits) (encProd encWordVoleIhatOmufOutput logEnc)) := by
      dsimp only [callerEnc, logEnc]
      fun_prop
    exact ComputableInPolyTime.optionGetDWithInput (hfind.comp hproj)
      (ComputableInPolyTime.const
        (⟨0, List.replicate 384 false, []⟩ : Signature.WordMultiKeyForgery))
  have hfinal : IsOraclePPTOn callerEnc Signature.encWordMultiKeyForgery
      (fun p : ℕ × List Bool =>
        voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
          issExtract redExtract count sigBound A p.1 p.2) := by
    unfold voleIhatComSigMultiForgerWord
    dsimp only [callerEnc, logEnc] at hrun hpost ⊢
    realize_ppt
  exact hfinal.isOraclePPT

/-- `voleIhatComSigSingleForgerWord` is uniformly strict oracle-PPT whenever `comOfInputWord`,
`issueVerify`, `redeemVerify`, `issExtract`, `redExtract`, unary `count`, and unary `sigBound` are
plain polynomial-time computable and `A` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_voleIhatComSigSingleForgerWord
    {comOfInputWord : List Bool → List Bool}
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    {issueVerify : WordVoleIhatIssueStmt → List Bool → Bool}
    (hissV : ComputableInPolyTime (fun p : WordVoleIhatIssueStmt × List Bool =>
      issueVerify p.1 p.2) (encProd encWordVoleIhatIssueStmt encBits) encBool)
    {redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool}
    (hredV : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redeemVerify p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits) encBool)
    {issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit}
    (hissE : ComputableInPolyTime (fun p : WordVoleIhatIssueStmt × List Bool =>
      issExtract p.1 p.2) (encProd encWordVoleIhatIssueStmt encBits)
      (encSilentOption encWordVoleIhatIssueWit))
    {redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit}
    (hredE : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redExtract p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits)
      (encSilentOption encWordVoleIhatRedeemWit))
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {A : WordVoleIhatOmufAdversary} (hA : IsOraclePPT encWordVoleIhatOmufOutput A) :
    IsOraclePPT (encProd encBits encBits)
      (voleIhatComSigSingleForgerWord comOfInputWord hcom rawSig issueVerify redeemVerify
        issExtract redExtract count sigBound A) :=
  Signature.isOraclePPT_singleKeyOfMultiKeyForgerWord
    (voleIhatComSigWord comOfInputWord hcom rawSig) hcount hsigBound
    (isOraclePPT_voleIhatComSigMultiForgerWord hcom rawSig hissV hredV hissE hredE
      hcount hsigBound hA)

/-! ### 4. Exact EUF-CMA success-probability equality with `voleIhatComSigSingleForger` -/

private lemma getElem?_min_length {α : Type*} (l : List α) (i : ℕ) :
    l[min l.length i]? = l[i]? := by
  by_cases hi : i < l.length
  · rw [Nat.min_eq_right hi.le]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt hi), List.getElem?_eq_none le_rfl,
      List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private lemma fixedBytesToWord_listRow_16 (w : List Bool) :
    fixedBytesToWord (bitsToFixedBytesBE 16 (BitString.listRow 128 0 w)) =
      BitString.listRow 128 0 w :=
  fixedBytesToWord_bitsToFixedBytesBE_listRow 16 w

private lemma fixedBytesToWord_listRow_24 (w : List Bool) :
    fixedBytesToWord (bitsToFixedBytesBE 24 (BitString.listRow 192 0 w)) =
      BitString.listRow 192 0 w :=
  fixedBytesToWord_bitsToFixedBytesBE_listRow 24 w

private lemma fixedBytesToWord_listRow_32 (w : List Bool) :
    fixedBytesToWord (bitsToFixedBytesBE 32 (BitString.listRow 256 0 w)) =
      BitString.listRow 256 0 w :=
  fixedBytesToWord_bitsToFixedBytesBE_listRow 32 w

private lemma fixedBytesToWord_listRow_45 (w : List Bool) :
    fixedBytesToWord (bitsToFixedBytesBE 45 (BitString.listRow 360 0 w)) =
      BitString.listRow 360 0 w :=
  fixedBytesToWord_bitsToFixedBytesBE_listRow 45 w

private lemma listRow_fixedBytesToWord_45 (b : FixedBytes 45) :
    BitString.listRow 360 0 (fixedBytesToWord b) = fixedBytesToWord b := by
  rw [BitString.listRow, Nat.zero_mul, List.drop_zero,
    List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

private lemma runWith_simulateState {Q₁ Q₂ S₁ S₂ α : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (O : (q : Q₂) → StateT S₂ PMF (spec₂ q))
    (h : (q : Q₁) → StateT S₁ (ProbOracleComp spec₂) (spec₁ q))
    (prog : ProbOracleComp spec₁ α) (s₁ : S₁) (s₂ : S₂) :
    ProbOracleComp.runWith O ((ProbOracleComp.simulateState h prog).run s₁) s₂ =
      (ProbOracleComp.runWith
        (fun q (s : S₁ × S₂) =>
          (ProbOracleComp.runWith O (h q s.1) s.2).map fun ⟨⟨r, s₁'⟩, s₂'⟩ => (r, s₁', s₂'))
        prog (s₁, s₂)).map fun ⟨a, s₁', s₂'⟩ => ((a, s₁'), s₂') := by
  induction prog generalizing s₁ s₂ with
  | pure a =>
    simp [ProbOracleComp.simulateState, ProbOracleComp.runWith_pure, PMF.pure_map]
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      change ProbOracleComp.runWith O
          ((ProbOracleComp.simulateState h (ProbOracleComp.sample (ProbComp.unifFin k) >>=
            cont)).run s₁) s₂ =
        (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
          (s₁, s₂)).map _
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
        StateT.run_bind, StateT.run_lift, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_unifFin,
        PMF.bind_map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.map_bind]
      refine congrArg (PMF.uniformOfFintype (Fin (k + 1))).bind (funext fun r => ?_)
      exact ih r s₁ s₂
    | inr q =>
      change ProbOracleComp.runWith O
          ((ProbOracleComp.simulateState h (ProbOracleComp.query q >>= cont)).run s₁) s₂ =
        (ProbOracleComp.runWith _ (ProbOracleComp.query q >>= cont) (s₁, s₂)).map _
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (ProbOracleComp.runWith O (h q s₁) s₂).bind
        (funext fun ⟨⟨r, s₁'⟩, s₂'⟩ => ?_)
      exact ih r s₁' s₂'

private lemma findForgeWord_eq_typed
    (π : Equiv.Perm (FixedBytes 100))
    (comOfInputWord : List Bool → List Bool)
    (hcomAgree : ∀ inp : IhatComInput,
      comOfInputWord (ihatComInputToWord inp) = fixedBytesToWord (kp800IhatComOfInput π inp))
    (rawSig : WordSignatureScheme)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt (List Bool))
      (VoleIhatRedeemWit (List Bool)) (List Bool))
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (hredVerify : ∀ stmt pf, redeemVerify (redeemStmtToWord stmt) pf = redeemSys.verify stmt pf)
    (redExtractTyped : VoleIhatRedeemStmt (List Bool) → List Bool →
      Option (VoleIhatRedeemWit (List Bool)))
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (hredExtract : ∀ stmt pf,
      (redExtract (redeemStmtToWord stmt) pf).map wordToRedeemWit = redExtractTyped stmt pf)
    {n m : ℕ} (pks : Fin (m + 1) → List Bool)
    (out : WordVoleIhatOmufOutput) (log : List (Fin (m + 1) × FixedBytes 45)) :
    voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
        (List.ofFn pks) out (log.map fun p => (p.1.val, fixedBytesToWord p.2)) =
      (voleIhatComSigFindForge π (rawSigFixedBytes rawSig n) redeemSys m redExtractTyped
        pks out.toTyped log).map fun f => ⟨f.slot.val, ihatComInputToWord f.msg, f.sig⟩ := by
  have hlogMem : ∀ (k : Fin (m + 1)) (c : FixedBytes 45),
      (log.map fun p => (p.1.val, fixedBytesToWord p.2)).any
          (fun e => (e.1 == k.val) && (e.2 == fixedBytesToWord c)) =
        decide ((k, c) ∈ log) := by
    intro k c
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, Function.comp_apply, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k', c'⟩, hmem, hk, hc⟩
      obtain rfl : k' = k := Fin.ext hk
      obtain rfl : c' = c := fixedBytesToWord_injective hc
      exact hmem
    · intro hmem
      exact ⟨(k, c), hmem, rfl, rfl⟩
  have hrange : List.range (List.ofFn pks).length = (List.finRange (m + 1)).map Fin.val := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  have hfindMap : ∀ {α β γ : Type} (g : β → γ) (f : α → Option β) (l : List α),
      l.findSome? (fun x => (f x).map g) = (l.findSome? f).map g := by
    intro _ _ _ g f l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.findSome?_cons]
      cases f x with
      | none => exact ih
      | some _ => rfl
  dsimp only [voleIhatComSigFindForgeWord, voleIhatComSigFindForge]
  rw [show out.toTyped.redemptions = out.redemptions.map (fun r =>
      ⟨⟨bitsToFixedBytesBE 24 (BitString.listRow 192 0 r.nf), r.proof⟩,
       bitsToFixedBytesBE 32 (BitString.listRow 256 0 r.chal)⟩) from rfl,
    List.findSome?_map, ← hfindMap]
  refine congrArg (fun f => out.redemptions.findSome? f) (funext fun r => ?_)
  dsimp only [Function.comp_apply]
  set stmtT : VoleIhatRedeemStmt (List Bool) :=
    IhatRedeemStmt.ofParams (out.toTyped.redeemParams
      (bitsToFixedBytesBE 32 (BitString.listRow 256 0 r.chal)))
      (bitsToFixedBytesBE 24 (BitString.listRow 192 0 r.nf))
  have hstmtEq :
      (⟨out.anchors, BitString.listRow 128 0 out.ctxIss, BitString.listRow 128 0 out.ctxRed,
        BitString.listRow 256 0 r.chal, out.maxShows, BitString.listRow 192 0 r.nf⟩ :
          WordVoleIhatRedeemStmt) = redeemStmtToWord stmtT := by
    simp [stmtT, redeemStmtToWord, IhatRedeemStmt.ofParams, IHAT.OmufOutput.redeemParams,
      WordVoleIhatOmufOutput.toTyped, fixedBytesToWord_listRow_16, fixedBytesToWord_listRow_24,
      fixedBytesToWord_listRow_32]
  dsimp only [voleIhatComSigCheckRedemptionWord, WordVoleIhatOmufOutput.toTyped]
  rw [hstmtEq, hredVerify stmtT r.proof]
  by_cases hv : redeemSys.verify stmtT r.proof = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← hredExtract stmtT r.proof]
    cases hre : redExtract (redeemStmtToWord stmtT) r.proof with
    | none => simp only [Option.map_none, Option.elim_none]
    | some w =>
      simp only [Option.map_some, Option.elim_some, wordToRedeemWit, getElem?_min_length]
      cases hpk : out.anchors[w.anchorIdx]? with
      | none => simp only [Option.map_none, Option.elim_none]
      | some pk =>
        simp only [Option.elim_some]
        dsimp only [rawSigFixedBytes]
        let inpT : IhatComInput :=
          ⟨bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.nfKey),
           bitsToFixedBytesBE 16 (BitString.listRow 128 0 out.ctxIss),
           bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.r)⟩
        have hinpEq : BitString.listRow 128 0 w.nfKey ++ BitString.listRow 128 0 out.ctxIss ++
            BitString.listRow 128 0 w.r = ihatComInputToWord inpT := by
          simp [ihatComInputToWord, inpT, fixedBytesToWord_listRow_16]
        have hcEq : BitString.listRow 360 0 (comOfInputWord (ihatComInputToWord inpT)) =
            fixedBytesToWord (kp800IhatComOfInput π inpT) := by
          rw [hcomAgree inpT, listRow_fixedBytesToWord_45]
        rw [hinpEq, hcEq]
        suffices hgen : ∀ (inp : IhatComInput),
            (if rawSig.verify pk (fixedBytesToWord (kp800IhatComOfInput π inp)) w.sig then
              ((List.range (List.ofFn pks).length).find? fun k =>
                ((List.ofFn pks).getD k [] == pk) &&
                  !((log.map fun p => (p.1.val, fixedBytesToWord p.2)).any fun e =>
                    (e.1 == k) &&
                      (e.2 == fixedBytesToWord (kp800IhatComOfInput π inp)))).elim none fun k =>
                if (List.range (List.ofFn pks).length).all fun k' =>
                    !((List.ofFn pks).getD k' [] == pk) ||
                      !((log.map fun p => (p.1.val, fixedBytesToWord p.2)).any fun e =>
                        (e.1 == k') &&
                          (e.2 == fixedBytesToWord (kp800IhatComOfInput π inp))) then
                  some (⟨k, ihatComInputToWord inp, w.sig⟩ : Signature.WordMultiKeyForgery)
                else none
            else none) =
            (if rawSig.verify pk (fixedBytesToWord (kp800IhatComOfInput π inp)) w.sig then
              match (List.finRange (m + 1)).find? fun k =>
                  decide (pks k = pk ∧ (k, kp800IhatComOfInput π inp) ∉ log) with
              | some k =>
                if (List.finRange (m + 1)).all fun k' =>
                    decide (pks k' = pk → (k', kp800IhatComOfInput π inp) ∉ log) then
                  some (Signature.MultiKeyForgery.mk k inp w.sig)
                else none
              | none => none
            else none).map fun f => ⟨f.slot.val, ihatComInputToWord f.msg, f.sig⟩ from hgen inpT
        intro inp
        by_cases hsig : rawSig.verify pk (fixedBytesToWord (kp800IhatComOfInput π inp)) w.sig =
            true
        · simp only [hsig, ↓reduceIte, hrange, List.find?_map, List.all_map]
          have hpred : (fun k : Fin (m + 1) =>
              ((List.ofFn pks).getD k.val [] == pk) &&
                !((log.map fun p => (p.1.val, fixedBytesToWord p.2)).any
                  fun e => (e.1 == k.val) &&
                    (e.2 == fixedBytesToWord (kp800IhatComOfInput π inp)))) =
              (fun k : Fin (m + 1) =>
                decide (pks k = pk ∧ (k, kp800IhatComOfInput π inp) ∉ log)) := by
            funext k
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left k.isLt,
              Option.getD_some, hlogMem k (kp800IhatComOfInput π inp)]
            by_cases h1 : pks k = pk <;> by_cases h2 : (k, kp800IhatComOfInput π inp) ∈ log <;>
              simp [h1, h2]
          have hallPred : (fun k : Fin (m + 1) =>
              !((List.ofFn pks).getD k.val [] == pk) ||
                !((log.map fun p => (p.1.val, fixedBytesToWord p.2)).any
                  fun e => (e.1 == k.val) &&
                    (e.2 == fixedBytesToWord (kp800IhatComOfInput π inp)))) =
              (fun k : Fin (m + 1) =>
                decide (pks k = pk → (k, kp800IhatComOfInput π inp) ∉ log)) := by
            funext k
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left k.isLt,
              Option.getD_some, hlogMem k (kp800IhatComOfInput π inp)]
            by_cases h1 : pks k = pk <;> by_cases h2 : (k, kp800IhatComOfInput π inp) ∈ log <;>
              simp [h1, h2]
          change (((List.finRange (m + 1)).find?
                (fun k => ((List.ofFn pks).getD k.val [] == pk) &&
                  !((log.map fun p => (p.1.val, fixedBytesToWord p.2)).any
                    fun e => (e.1 == k.val) &&
                      (e.2 == fixedBytesToWord (kp800IhatComOfInput π inp))))).map Fin.val).elim
            none
            (fun k =>
              if (List.finRange (m + 1)).all
                  (fun k' => !((List.ofFn pks).getD k'.val [] == pk) ||
                    !((log.map fun p => (p.1.val, fixedBytesToWord p.2)).any
                      fun e => (e.1 == k'.val) &&
                        (e.2 == fixedBytesToWord (kp800IhatComOfInput π inp)))) then
                some (⟨k, ihatComInputToWord inp, w.sig⟩ : Signature.WordMultiKeyForgery)
              else none) = _
          rw [hpred, hallPred]
          cases hfind : (List.finRange (m + 1)).find?
              (fun k => decide (pks k = pk ∧ (k, kp800IhatComOfInput π inp) ∉ log)) with
          | none => simp only [Option.map_none, Option.elim_none]
          | some k =>
            simp only [Option.map_some, Option.elim_some]
            split_ifs <;> rfl
        · simp only [hsig, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  · simp only [hv, Bool.not_false, ↓reduceIte, Option.map_none]

private lemma eval_eufCmaExperiment_voleIhatComSigSingleForger_eq_wordTyped
    (π : Equiv.Perm (FixedBytes 100))
    (comOfInputWord : List Bool → List Bool)
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (hcomAgree : ∀ inp : IhatComInput,
      comOfInputWord (ihatComInputToWord inp) = fixedBytesToWord (kp800IhatComOfInput π inp))
    (rawSig : WordSignatureScheme)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit (List Bool))
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt (List Bool))
      (VoleIhatRedeemWit (List Bool)) (List Bool))
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (hissVerify : ∀ stmt pf, issueVerify (issueStmtToWord stmt) pf = issueSys.verify stmt pf)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (hredVerify : ∀ stmt pf, redeemVerify (redeemStmtToWord stmt) pf = redeemSys.verify stmt pf)
    (issExtractTyped : VoleIhatIssueStmt → List Bool → Option VoleIhatIssueWit)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (hissExtract : ∀ stmt pf,
      (issExtract (issueStmtToWord stmt) pf).map wordToIssueWit = issExtractTyped stmt pf)
    (redExtractTyped : VoleIhatRedeemStmt (List Bool) → List Bool →
      Option (VoleIhatRedeemWit (List Bool)))
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (hredExtract : ∀ stmt pf,
      (redExtract (redeemStmtToWord stmt) pf).map wordToRedeemWit = redExtractTyped stmt pf)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordVoleIhatOmufAdversary) {n m : ℕ} (hcount : count n = m + 1)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (rawSig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (rawSig.sign keys.2 (comOfInputWord msg))).support →
        sig.length ≤ sigBound n msg.length) :
    ProbComp.eval ((voleIhatComSig π (rawSigFixedBytes rawSig n)).eufCmaExperiment
        (voleIhatComSigSingleForger π (rawSigFixedBytes rawSig n) issueSys redeemSys (m + 1)
          issExtractTyped redExtractTyped (A.toTyped n (m + 1)))) =
      ProbComp.eval (((voleIhatComSigWord comOfInputWord hcom rawSig).toScheme n).eufCmaExperiment
        (Signature.singleKeyOfMultiKeyForger
          ((voleIhatComSigWord comOfInputWord hcom rawSig).toScheme n) m
          ((voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
            issExtract redExtract count sigBound A).toTyped n m))) := by
  dsimp only [voleIhatComSigSingleForger]
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment,
    Signature.singleKeyOfMultiKeyForger]
  set S_t := voleIhatComSig π (rawSigFixedBytes rawSig n)
  set S_w := (voleIhatComSigWord comOfInputWord hcom rawSig).toScheme n
  have hsignEq : ∀ sk (inp : IhatComInput),
      S_t.sign sk inp = S_w.sign sk (ihatComInputToWord inp) := fun sk inp => by
    simp [S_t, S_w, voleIhatComSig, Signature.hashAndSignScheme, rawSigFixedBytes,
      voleIhatComSigWord, hcomAgree inp]
  have hverEq : ∀ pk (inp : IhatComInput) sig,
      S_t.verify pk inp sig = S_w.verify pk (ihatComInputToWord inp) sig := fun pk inp sig => by
    simp [S_t, S_w, voleIhatComSig, Signature.hashAndSignScheme, rawSigFixedBytes,
      voleIhatComSigWord, hcomAgree inp]
  simp only [
    show ∀ sk, Signer.ofSign S_t.sign sk = fun _ inp => some (S_t.sign sk inp)
      from fun _ => rfl,
    show ∀ sk, Signer.ofSign S_w.sign sk = fun _ msg => some (S_w.sign sk msg)
      from fun _ => rfl,
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkey =>
    Probability.PMF.bind_congr_on_support _ _ _ fun guess _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun otherKeys hother => ?_
  dsimp only
  have hotherKey : ∀ j : Fin m, otherKeys j ∈ (ProbComp.eval (rawSig.keyGen n)).support := by
    intro j
    exact (ProbComp.mem_support_replicateFin_iff _ _ _).mp hother j
  set pks : Fin (m + 1) → List Bool := guess.insertNth pk fun j => (otherKeys j).1
  let repState (s : List (Fin (m + 1) × FixedBytes 45) × List (IhatComInput × List Bool)) :
      List (ℕ × List Bool) × List (List Bool × List Bool) :=
    (s.1.map fun p => (p.1.val, fixedBytesToWord p.2),
     s.2.map fun p => (ihatComInputToWord p.1, p.2))
  let runTyped : PMF (WordVoleIhatOmufOutput ×
      (List (Fin (m + 1) × FixedBytes 45) × List (IhatComInput × List Bool))) :=
    ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
          (s : List (Fin (m + 1) × FixedBytes 45) × List (IhatComInput × List Bool)) =>
        let q := wordVoleIhatIssueQueryDecoder.decode req.2
        if h : q.anchor < m + 1 then
          let qT : IHAT.OmufQuery (ihatTypes (voleIhatCarriers (List Bool) (List Bool)
              (List Bool) (List Bool) (List Bool))) (m + 1) :=
            ⟨⟨q.anchor, h⟩, ⟨bitsToFixedBytesBE 45 (BitString.listRow 360 0 q.com), q.proof⟩,
             bitsToFixedBytesBE 16 (BitString.listRow 128 0 q.ctxIss)⟩
          ((ProbOracleComp.runWith
            (fun (sq : Signature.MultiKeySignQuery (m + 1) IhatComInput)
                (sl : List (IhatComInput × List Bool)) =>
              ProbOracleComp.runWith
                (fun inp sl' => (ProbComp.eval (S_t.sign sk inp)).bind fun sig =>
                  PMF.pure (sig, sl' ++ [(inp, sig)]))
                (Signature.slotSignHandler S_t guess otherKeys sq) sl)
            (voleIhatComSigSignHandler (PK := List Bool) (SK := List Bool) (Sig := List Bool)
              (RedeemProof := List Bool) π issueSys m issExtractTyped qT s.1) s.2).map
            fun ⟨⟨resp?, log'⟩, sl'⟩ => (encSilentOption encBits resp?, log', sl'))
        else PMF.pure (encSilentOption encBits none, s))
      (A n (encList encBits (List.ofFn pks))) ([], [])
  let runWord : PMF (WordVoleIhatOmufOutput ×
      (List (ℕ × List Bool) × List (List Bool × List Bool))) :=
    ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
          (s : List (ℕ × List Bool) × List (List Bool × List Bool)) =>
        (ProbOracleComp.runWith
          (fun (req' : Unit × List Bool) (sl : List (List Bool × List Bool)) =>
            let mq := Signature.wordMultiKeySignQueryDecoder.decode req'.2
            if h : mq.slot < m + 1 then
              ProbOracleComp.runWith
                (fun msg sl' => (ProbComp.eval (S_w.sign sk msg)).bind fun sig =>
                  PMF.pure (sig, sl' ++ [(msg, sig)]))
                (Signature.slotSignHandler S_w guess otherKeys ⟨⟨mq.slot, h⟩, mq.msg⟩) sl
            else PMF.pure ([], sl))
          (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n) sigBound
            req s.1) s.2).map fun ⟨⟨resp, log'⟩, sl'⟩ => (resp, log', sl'))
      (A n (encList encBits (List.ofFn pks))) ([], [])
  have hsim : runTyped.map (fun ⟨out, s⟩ => (out, repState s)) = runWord := by
    refine ProbOracleComp.runWith_map_state _ _ repState (fun req ⟨log, sl⟩ => ?_)
      (A n (encList encBits (List.ofFn pks))) ([], [])
    simp only [voleIhatComSigSignHandler, voleIhatComSigSignHandlerWord, hcount]
    set q := wordVoleIhatIssueQueryDecoder.decode req.2
    by_cases hlt : q.anchor < m + 1
    · simp only [hlt, decide_true, ↓reduceDIte, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set stmtT : VoleIhatIssueStmt :=
        ⟨bitsToFixedBytesBE 16 (BitString.listRow 128 0 q.ctxIss),
         bitsToFixedBytesBE 45 (BitString.listRow 360 0 q.com)⟩
      have hstmtEq : (⟨BitString.listRow 128 0 q.ctxIss, BitString.listRow 360 0 q.com⟩ :
          WordVoleIhatIssueStmt) = issueStmtToWord stmtT := by
        simp [stmtT, issueStmtToWord, fixedBytesToWord_listRow_16, fixedBytesToWord_listRow_45]
      rw [hstmtEq, hissVerify stmtT q.proof]
      by_cases hver : issueSys.verify stmtT q.proof = true
      · simp only [hver, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← hissExtract stmtT q.proof]
        cases hExt : issExtract (issueStmtToWord stmtT) q.proof with
        | none =>
          simp only [Option.map_none, ProbOracleComp.runWith_pure, PMF.pure_map]
        | some w =>
          simp only [Option.map_some, wordToIssueWit]
          set inpT : IhatComInput :=
            ⟨bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.nfKey),
             bitsToFixedBytesBE 16 (BitString.listRow 128 0 q.ctxIss),
             bitsToFixedBytesBE 16 (BitString.listRow 128 0 w.r)⟩
          have hinpEq : BitString.listRow 128 0 w.nfKey ++ BitString.listRow 128 0 q.ctxIss ++
              BitString.listRow 128 0 w.r = ihatComInputToWord inpT := by
            simp [ihatComInputToWord, inpT, fixedBytesToWord_listRow_16]
          have hcEq : BitString.listRow 360 0 (comOfInputWord (ihatComInputToWord inpT)) =
              fixedBytesToWord (kp800IhatComOfInput π inpT) := by
            rw [hcomAgree inpT, listRow_fixedBytesToWord_45]
          have hcmIff : (BitString.listRow 360 0 (comOfInputWord (ihatComInputToWord inpT)) ==
              BitString.listRow 360 0 q.com) =
              decide (kp800IhatComOfInput π inpT =
                bitsToFixedBytesBE 45 (BitString.listRow 360 0 q.com)) := by
            conv_lhs => rw [hcEq, ← fixedBytesToWord_listRow_45 q.com]
            exact Bool.eq_iff_iff.mpr (by
              simp only [beq_iff_eq, decide_eq_true_eq]
              exact ⟨fun h => fixedBytesToWord_injective h, congrArg fixedBytesToWord⟩)
          rw [hinpEq, hcmIff]
          by_cases hcm : kp800IhatComOfInput π inpT =
              bitsToFixedBytesBE 45 (BitString.listRow 360 0 q.com)
          · simp only [hcm, decide_true, ↓reduceIte, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
              Signature.wordMultiKeySignQueryDecoder.decode_enc, hlt, ↓reduceDIte]
            dsimp only [Signature.slotSignHandler]
            by_cases hslot : (⟨q.anchor, hlt⟩ : Fin (m + 1)) = guess
            · subst hslot
              simp only [Fin.insertNth_apply_same, ProbOracleComp.runWith_query, hsignEq, pmf_norm,
                PMF.map_bind, PMF.pure_map]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
              have hlen : sig.length ≤ sigBound n 384 := by
                simpa only [length_ihatComInputToWord] using
                  hsigBound (pk, sk) hkey (ihatComInputToWord inpT) sig hsig
              simp [repState, fixedBytesToWord_listRow_45, List.take_of_length_le hlen,
                List.map_append]
            · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hslot
              rw [← hj]
              simp only [Fin.insertNth_apply_succAbove, ProbOracleComp.runWith_sample,
                hsignEq, pmf_norm, PMF.map_bind, PMF.pure_map]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
              have hlen : sig.length ≤ sigBound n 384 := by
                simpa only [length_ihatComInputToWord] using
                  hsigBound (otherKeys j) (hotherKey j) (ihatComInputToWord inpT) sig hsig
              simp [repState, hj, fixedBytesToWord_listRow_45, List.take_of_length_le hlen]
          · simp only [hcm, decide_false, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_pure, PMF.pure_map]
      · simp only [hver, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [hlt, decide_false, ↓reduceDIte, Bool.not_false, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map]
  have hLhs :
      ProbComp.eval ((ProbOracleComp.runState
        (ProbOracleComp.simulate (Signature.slotSignHandler S_t guess otherKeys)
          (voleIhatComSigMultiForger π (rawSigFixedBytes rawSig n) issueSys redeemSys m
            issExtractTyped redExtractTyped (A.toTyped n (m + 1)) pks))
        (fun inp sl => (fun r => (r, sl ++ [(inp, r)])) <$> S_t.sign sk inp)).run []) =
      runTyped.map fun ⟨out, log, sl⟩ =>
        ((voleIhatComSigFindForge π (rawSigFixedBytes rawSig n) redeemSys m redExtractTyped
          pks out.toTyped log).getD ⟨0, ⟨0, 0, 0⟩, []⟩, sl) := by
    simp only [voleIhatComSigMultiForger, WordVoleIhatOmufAdversary.toTyped,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate,
      runWith_simulateState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      pmf_norm, PMF.map_bind, PMF.pure_map, runTyped]
    congr 1
    refine congrArg (fun O => ProbOracleComp.runWith O (A n (encList encBits (List.ofFn pks)))
      ([], [])) (funext fun req => funext fun s => ?_)
    split_ifs with hlt
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pmf_norm]
      rfl
    · simp only [ProbOracleComp.runWith_pure, pmf_norm]
  have hRhs :
      ProbComp.eval ((ProbOracleComp.runState
        (ProbOracleComp.simulate (Signature.slotSignHandler S_w guess otherKeys)
          ((voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
            issExtract redExtract count sigBound A).toTyped n m pks))
        (fun msg sl => (fun r => (r, sl ++ [(msg, r)])) <$> S_w.sign sk msg)).run []) =
      runWord.map fun ⟨out, log, sl⟩ =>
        let f := (voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
          (List.ofFn pks) out log).getD ⟨0, List.replicate 384 false, []⟩
        (⟨if h : f.slot < m + 1 then ⟨f.slot, h⟩ else 0, f.msg, f.sig⟩, sl) := by
    simp only [Signature.WordMultiKeyForger.toTyped, voleIhatComSigMultiForgerWord,
      frames_encList, show List.map (⇑encBits) (List.ofFn pks) = List.ofFn pks from List.map_id' _,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.eval_runState, pmf_norm, runWord]
    have hsimState :
        ∀ (prog : FunctionOracleComp Unit WordVoleIhatOmufOutput),
          ProbOracleComp.runWith
            (fun q state => PMF.map (fun r => (r, state ++ [(q, r)])) (S_w.sign sk q).eval)
            (ProbOracleComp.simulate (Signature.slotSignHandler S_w guess otherKeys)
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  let mq := Signature.wordMultiKeySignQueryDecoder.decode req.2
                  if h : mq.slot < m + 1 then ProbOracleComp.query ⟨⟨mq.slot, h⟩, mq.msg⟩
                  else pure [])
                ((OracleComp.interpret
                  (OracleComp.sumHandler
                    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                    (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n)
                      sigBound)) prog).run []))) [] =
          (ProbOracleComp.runWith
            (fun (req : Unit × List Bool)
                (s : List (ℕ × List Bool) × List (List Bool × List Bool)) =>
              (ProbOracleComp.runWith
                (fun (req' : Unit × List Bool) (sl : List (List Bool × List Bool)) =>
                  let mq := Signature.wordMultiKeySignQueryDecoder.decode req'.2
                  if h : mq.slot < m + 1 then
                    ProbOracleComp.runWith
                      (fun msg sl' => (S_w.sign sk msg).eval.bind fun sig =>
                        PMF.pure (sig, sl' ++ [(msg, sig)]))
                      (Signature.slotSignHandler S_w guess otherKeys ⟨⟨mq.slot, h⟩, mq.msg⟩) sl
                  else PMF.pure ([], sl))
                (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n)
                  sigBound req s.1) s.2).map fun ⟨⟨resp, log'⟩, sl'⟩ => (resp, log', sl'))
            prog ([], [])).map fun ⟨out, log, sl⟩ => ((out, log), sl) := by
      intro prog
      change ProbOracleComp.runWith _
        (ProbOracleComp.simulate _ (ProbOracleComp.simulate _
          ((ProbOracleComp.simulateState
            (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n)
              sigBound) prog).run []))) [] = _
      rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate, runWith_simulateState]
      congr 1
      refine congrArg (fun O => ProbOracleComp.runWith O prog ([], []))
        (funext fun req => funext fun s => ?_)
      congr 1
      refine congrArg (fun O => ProbOracleComp.runWith O _ s.2)
        (funext fun req' => funext fun sl => ?_)
      dsimp only
      split_ifs with h
      · simp only [ProbOracleComp.runWith_query]
        rfl
      · simp only [ProbOracleComp.runWith_pure]
    rw [hsimState]
    simp only [PMF.bind_map, Function.comp_def]
    rfl
  change (ProbComp.eval _).bind _ = (ProbComp.eval _).bind _
  rw [hLhs, hRhs, ← hsim, PMF.bind_map, PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, log, sl⟩ _ => ?_
  dsimp only [Function.comp_apply, repState]
  rw [findForgeWord_eq_typed (n := n) π comOfInputWord hcomAgree rawSig redeemSys redeemVerify
    hredVerify redExtractTyped redExtract hredExtract pks out log]
  have hfresh : ∀ (inp : IhatComInput) (sig : List Bool),
      freshMessage (ihatComInputToWord inp) sig
        (sl.map fun p => (ihatComInputToWord p.1, p.2)) =
      freshMessage inp sig sl := by
    intro inp sig
    simp only [freshMessage, List.map_map, Function.comp_def]
    apply decide_eq_decide.mpr
    simp only [List.mem_map, not_exists, not_and]
    constructor
    · intro h p hp heq; exact h p hp (congrArg ihatComInputToWord heq)
    · intro h p hp heq; exact h p hp (ihatComInputToWord_injective heq)
  cases voleIhatComSigFindForge π (rawSigFixedBytes rawSig n) redeemSys m redExtractTyped
      pks out.toTyped log with
  | none =>
    simp only [Option.map_none, Option.getD_none, ← ihatComInputToWord_zero, hverEq, hfresh]
  | some f =>
    simp only [Option.map_some, Option.getD_some, hverEq, hfresh]

/-- Exact dyadic-scaled EUF-CMA success-probability equality between `voleIhatComSigSingleForger`
(at `rawSigFixedBytes rawSig n`, `m + 1` honest Anchors, and `A.toTyped n (m + 1)`) and
`voleIhatComSigSingleForgerWord` (in `(voleIhatComSigWord comOfInputWord hcom rawSig).eufCmaGame`),
whenever `count n = m + 1`, `comOfInputWord` agrees with `kp800IhatComOfInput π`, the word
verifiers/extractors agree with `(issueSys, redeemSys, issExtractTyped, redExtractTyped)`, and
`sigBound` bounds `voleIhatComSigWord.sign` output lengths. -/
theorem succProbability_eufCmaGame_voleIhatComSigSingleForgerWord_eq
    (π : Equiv.Perm (FixedBytes 100))
    (comOfInputWord : List Bool → List Bool)
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (hcomAgree : ∀ inp : IhatComInput,
      comOfInputWord (ihatComInputToWord inp) = fixedBytesToWord (kp800IhatComOfInput π inp))
    (rawSig : WordSignatureScheme)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit (List Bool))
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt (List Bool))
      (VoleIhatRedeemWit (List Bool)) (List Bool))
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (hissVerify : ∀ stmt pf, issueVerify (issueStmtToWord stmt) pf = issueSys.verify stmt pf)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (hredVerify : ∀ stmt pf, redeemVerify (redeemStmtToWord stmt) pf = redeemSys.verify stmt pf)
    (issExtractTyped : VoleIhatIssueStmt → List Bool → Option VoleIhatIssueWit)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (hissExtract : ∀ stmt pf,
      (issExtract (issueStmtToWord stmt) pf).map wordToIssueWit = issExtractTyped stmt pf)
    (redExtractTyped : VoleIhatRedeemStmt (List Bool) → List Bool →
      Option (VoleIhatRedeemWit (List Bool)))
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (hredExtract : ∀ stmt pf,
      (redExtract (redeemStmtToWord stmt) pf).map wordToRedeemWit = redExtractTyped stmt pf)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordVoleIhatOmufAdversary) {n m : ℕ} (hcount : count n = m + 1)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (rawSig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (rawSig.sign keys.2 (comOfInputWord msg))).support →
        sig.length ≤ sigBound n msg.length) :
    ((m + 1 : ℕ) : ℝ) *
        (Experiment.succProbability
          ((voleIhatComSig π (rawSigFixedBytes rawSig n)).eufCmaExperiment
            (voleIhatComSigSingleForger π (rawSigFixedBytes rawSig n) issueSys redeemSys (m + 1)
              issExtractTyped redExtractTyped (A.toTyped n (m + 1)))) : ℝ) =
      ((dyadicSize (count n) : ℕ) : ℝ) *
        (Game.succProbability
          (ProbComp.eval
            ((voleIhatComSigWord comOfInputWord hcom rawSig).eufCmaGame
              (voleIhatComSigSingleForgerWord comOfInputWord hcom rawSig issueVerify redeemVerify
                issExtract redExtract count sigBound A) n)) : ℝ) := by
  have heval := eval_eufCmaExperiment_voleIhatComSigSingleForger_eq_wordTyped
    π comOfInputWord hcom hcomAgree rawSig issueSys redeemSys issueVerify hissVerify redeemVerify
    hredVerify issExtractTyped issExtract hissExtract redExtractTyped redExtract hredExtract
    count sigBound A hcount hsigBound
  rw [Experiment.succProbability, heval]
  exact Signature.succProbability_eufCmaGame_singleKeyOfMultiKeyForgerWord_eq
    (voleIhatComSigWord comOfInputWord hcom rawSig) count sigBound
    (voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
      issExtract redExtract count sigBound A) hcount hsigBound

/-! ### 5. Concrete and asymptotic word-level EUF-CMA headline -/

private lemma eval_voleIhatComSigWordGame_eq_multiKeyWordGame
    (comOfInputWord : List Bool → List Bool)
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordVoleIhatOmufAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (rawSig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (rawSig.sign keys.2 (comOfInputWord msg))).support →
        sig.length ≤ sigBound n msg.length) :
    ProbComp.eval (voleIhatComSigWordGame comOfInputWord rawSig issueVerify redeemVerify
        issExtract redExtract count A n) =
      ProbComp.eval (Signature.multiKeyEufCmaWordGame
        (voleIhatComSigWord comOfInputWord hcom rawSig) count
        (voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
          issExtract redExtract count sigBound A) n) := by
  simp only [voleIhatComSigWordGame, Signature.multiKeyEufCmaWordGame,
    voleIhatComSigMultiForgerWord, ProbComp.eval_bind,
    ProbOracleComp.eval_run_interpret_eq_runWith, frames_encList]
  have hmapId : ∀ l : List (List Bool), l.map (⇑encBits) = l := fun l => List.map_id' l
  simp only [hmapId]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hkeysLen : keys.length = count n := by
    obtain ⟨f, _, rfl⟩ := by
      simpa only [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, PMF.mem_support_map_iff]
        using hkeys
    simp
  have hkeysMem : ∀ j, j < keys.length →
      keys.getD j ([], []) ∈ (ProbComp.eval (rawSig.keyGen n)).support := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact (ProbComp.mem_support_replicate_iff _ _ _).mp hkeys |>.2 _ (List.getElem_mem hj)
  have hrunEq :
      (ProbOracleComp.runWith
        (fun req st =>
          ProbComp.eval ((fun (req : Unit × List Bool)
              (st : List (ℕ × List Bool) × List (ℕ × List Bool)) =>
            let q := wordVoleIhatIssueQueryDecoder.decode req.2
            if !(q.anchor < keys.length) then pure (encSilentOption encBits none, st)
            else
              let ctxIss := BitString.listRow 128 0 q.ctxIss
              let c := BitString.listRow 360 0 q.com
              let stmt : WordVoleIhatIssueStmt := ⟨ctxIss, c⟩
              if !issueVerify stmt q.proof then pure (encSilentOption encBits none, st)
              else match issExtract stmt q.proof with
                | none => pure (encSilentOption encBits none, st)
                | some w =>
                  let inpWord :=
                    BitString.listRow 128 0 w.nfKey ++ ctxIss ++ BitString.listRow 128 0 w.r
                  if BitString.listRow 360 0 (comOfInputWord inpWord) == c then do
                    let sig ← rawSig.sign (keys.getD q.anchor ([], [])).2 (comOfInputWord inpWord)
                    return (encSilentOption encBits (some sig),
                      ((q.anchor, c) :: st.1, (q.anchor, inpWord) :: st.2))
                  else pure (encSilentOption encBits none, st)) req st))
        (A n (encList encBits (keys.map Prod.fst))) ([], [])) =
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (st : List (ℕ × List Bool) × List (ℕ × List Bool)) =>
          (ProbOracleComp.runWith
            (fun r qd => ProbComp.eval
              (Signature.multiKeySigningOracle (voleIhatComSigWord comOfInputWord hcom rawSig)
                keys r qd))
            (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n)
              sigBound req st.1) st.2).map fun ⟨⟨resp, l1⟩, l2⟩ => (resp, l1, l2))
        (A n (encList encBits (keys.map Prod.fst))) ([], [])) := by
    refine congrArg (fun O => ProbOracleComp.runWith O
      (A n (encList encBits (keys.map Prod.fst))) ([], []))
      (funext fun req => funext fun ⟨l1, l2⟩ => ?_)
    simp only [voleIhatComSigSignHandlerWord, hkeysLen]
    set q := wordVoleIhatIssueQueryDecoder.decode req.2
    by_cases hlt : q.anchor < count n
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hver : issueVerify ⟨BitString.listRow 128 0 q.ctxIss,
          BitString.listRow 360 0 q.com⟩ q.proof = true
      · simp only [hver, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hExt : issExtract ⟨BitString.listRow 128 0 q.ctxIss,
            BitString.listRow 360 0 q.com⟩ q.proof with
        | none => simp [ProbOracleComp.runWith_pure, pmf_norm]
        | some w =>
          dsimp only
          by_cases hcm : (BitString.listRow 360 0 (comOfInputWord
              (BitString.listRow 128 0 w.nfKey ++ BitString.listRow 128 0 q.ctxIss ++
                BitString.listRow 128 0 w.r)) == BitString.listRow 360 0 q.com) = true
          · simp only [hcm, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
              Signature.multiKeySigningOracle,
              Signature.wordMultiKeySignQueryDecoder.decode_enc, hkeysLen, hlt,
              voleIhatComSigWord, pmf_norm, PMF.map_bind, PMF.pure_map]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
            have hinpLen : (BitString.listRow 128 0 w.nfKey ++ BitString.listRow 128 0 q.ctxIss ++
                BitString.listRow 128 0 w.r).length = 384 := by
              simp [BitString.length_listRow]
            have htake : List.take (sigBound n 384) sig = sig :=
              List.take_of_length_le (by
                simpa only [hinpLen] using
                  hsigBound _ (hkeysMem q.anchor (by omega)) _ sig hsig)
            simp [htake]
          · simp only [hcm, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
      · simp [hver, ProbOracleComp.runWith_pure, pmf_norm]
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure,
        pmf_norm]
  have hRhsUnfold :
      ProbOracleComp.runWith
        (fun r qd => ProbComp.eval
          (Signature.multiKeySigningOracle (voleIhatComSigWord comOfInputWord hcom rawSig)
            keys r qd))
        (do
          let (out, log) ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n)
                sigBound))
            (A n (encList encBits (keys.map Prod.fst)))).run []
          return (voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
            (keys.map Prod.fst) out log).getD ⟨0, List.replicate 384 false, []⟩) [] =
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (st : List (ℕ × List Bool) × List (ℕ × List Bool)) =>
          (ProbOracleComp.runWith
            (fun r qd => ProbComp.eval
              (Signature.multiKeySigningOracle (voleIhatComSigWord comOfInputWord hcom rawSig)
                keys r qd))
            (voleIhatComSigSignHandlerWord comOfInputWord issueVerify issExtract n (count n)
              sigBound req st.1) st.2).map fun ⟨⟨resp, l1⟩, l2⟩ => (resp, l1, l2))
        (A n (encList encBits (keys.map Prod.fst))) ([], [])).map fun ⟨out, l1, l2⟩ =>
          ((voleIhatComSigFindForgeWord comOfInputWord rawSig redeemVerify redExtract
            (keys.map Prod.fst) out l1).getD ⟨0, List.replicate 384 false, []⟩, l2) := by
    rw [ProbOracleComp.runWith_bind]
    change (ProbOracleComp.runWith _ ((ProbOracleComp.simulateState _ _).run []) []).bind _ = _
    rw [runWith_simulateState]
    simp only [ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
    rfl
  rw [hRhsUnfold, ← hrunEq, PMF.bind_map]
  rfl

/-- Concrete word-level bound for `voleIhatComSigWordGame` with dyadic factor
`dyadicSize (count n) ≤ 2 * (count n + 1)`. -/
theorem succProbability_voleIhatComSigWordGame_le
    (comOfInputWord : List Bool → List Bool)
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    (issueVerify : WordVoleIhatIssueStmt → List Bool → Bool)
    (redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool)
    (issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit)
    (redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit)
    (count : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (A : WordVoleIhatOmufAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (rawSig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (rawSig.sign keys.2 (comOfInputWord msg))).support →
        sig.length ≤ sigBound n msg.length) :
    (Game.succProbability (ProbComp.eval (voleIhatComSigWordGame comOfInputWord rawSig
        issueVerify redeemVerify issExtract redExtract count A n)) : ℝ) ≤
      ((dyadicSize (count n) : ℕ) : ℝ) *
        (Game.succProbability (ProbComp.eval
          ((voleIhatComSigWord comOfInputWord hcom rawSig).eufCmaGame
            (voleIhatComSigSingleForgerWord comOfInputWord hcom rawSig issueVerify redeemVerify
              issExtract redExtract count sigBound A) n)) : ℝ) := by
  rw [eval_voleIhatComSigWordGame_eq_multiKeyWordGame comOfInputWord hcom rawSig issueVerify
    redeemVerify issExtract redExtract count sigBound A n hsigBound]
  exact Signature.succProbability_multiKeyEufCmaWordGame_le
    (voleIhatComSigWord comOfInputWord hcom rawSig) count sigBound
    (voleIhatComSigMultiForgerWord comOfInputWord rawSig issueVerify redeemVerify
      issExtract redExtract count sigBound A) n hsigBound

/-- Asymptotic EUF-CMA unforgeability of `voleIhatComSigWordGame`: under
`(voleIhatComSigWord comOfInputWord hcom rawSig).EUFCMA`, every uniform strict oracle-PPT
`WordVoleIhatOmufAdversary` has negligible winning probability, proved by applying `hEUF` to
`voleIhatComSigSingleForgerWord`. -/
theorem negligible_voleIhatComSigWordGame_of_eufCma
    (comOfInputWord : List Bool → List Bool)
    (hcom : ComputableInPolyTime comOfInputWord encBits encBits)
    (rawSig : WordSignatureScheme)
    (hEUF : (voleIhatComSigWord comOfInputWord hcom rawSig).EUFCMA)
    {issueVerify : WordVoleIhatIssueStmt → List Bool → Bool}
    (hissV : ComputableInPolyTime (fun p : WordVoleIhatIssueStmt × List Bool =>
      issueVerify p.1 p.2) (encProd encWordVoleIhatIssueStmt encBits) encBool)
    {redeemVerify : WordVoleIhatRedeemStmt → List Bool → Bool}
    (hredV : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redeemVerify p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits) encBool)
    {issExtract : WordVoleIhatIssueStmt → List Bool → Option WordVoleIhatIssueWit}
    (hissE : ComputableInPolyTime (fun p : WordVoleIhatIssueStmt × List Bool =>
      issExtract p.1 p.2) (encProd encWordVoleIhatIssueStmt encBits)
      (encSilentOption encWordVoleIhatIssueWit))
    {redExtract : WordVoleIhatRedeemStmt → List Bool → Option WordVoleIhatRedeemWit}
    (hredE : ComputableInPolyTime (fun p : WordVoleIhatRedeemStmt × List Bool =>
      redExtract p.1 p.2) (encProd encWordVoleIhatRedeemStmt encBits)
      (encSilentOption encWordVoleIhatRedeemWit))
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    (A : WordVoleIhatOmufAdversary)
    (hA : IsOraclePPT encWordVoleIhatOmufOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (voleIhatComSigWordGame comOfInputWord rawSig
        issueVerify redeemVerify issExtract redExtract count A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ :=
    (voleIhatComSigWord comOfInputWord hcom rawSig).toSignatureScheme.exists_sign_length_bound
  have hsingle := hEUF.negligible
    (voleIhatComSigSingleForgerWord comOfInputWord hcom rawSig issueVerify redeemVerify
      issExtract redExtract count sigBound A)
    (isOraclePPT_voleIhatComSigSingleForgerWord hcom rawSig hissV hredV hissE hredE
      hcount hsigPoly hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (voleIhatComSigWordGame comOfInputWord rawSig
          issueVerify redeemVerify issExtract redExtract count A n)) : ℝ) ≤
        ((dyadicSize (count n) : ℕ) : ℝ) *
          (Game.succProbability (ProbComp.eval
            ((voleIhatComSigWord comOfInputWord hcom rawSig).eufCmaGame
              (voleIhatComSigSingleForgerWord comOfInputWord hcom rawSig issueVerify redeemVerify
                issExtract redExtract count sigBound A) n)) : ℝ) :=
    fun n => succProbability_voleIhatComSigWordGame_le comOfInputWord hcom rawSig issueVerify
      redeemVerify issExtract redExtract count sigBound A n (hsigLen n)
  negligible using hle

end Cslib.Crypto.AnonymousToken.VoleIhatD32
