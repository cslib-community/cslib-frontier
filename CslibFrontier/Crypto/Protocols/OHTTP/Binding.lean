/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# OHTTP Request-Response Binding Security and Missing-`enc`-in-Salt Counterexample

This module formalizes **Request-Response Binding** for Oblivious HTTP (M. Thomson and C. A. Wood,
*Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.4 and 8; locator not verified): an active
network or Relay adversary who observes an honest response `(rn*, ctHonest)` for target request
encapsulation `enc*` and has adaptive access to a cross-request response oracle for arbitrary other
encapsulations `enc' ≠ enc*` (even under the same exporter secret and arbitrary response nonces
`rn'`) cannot forge a valid response `(rnCand, ctCand) ≠ (rn*, ctHonest)` that decrypts under
`enc*`'s response keys derived from `salt = enc || response_nonce`.

We establish three complementary results:

1. **Concrete Full-Stack Binding Reduction (`ohttpBindingExperiment`, `ohttpBinding_succProb_le`):**
   A tight five-hop reduction (zero query-index loss, zero factor of 2) composing
   `KEM.cpaExperiment` (`ohttpBindingKemRed`), HPKE exporter `kdfPrfExperiment`
   (`ohttpBindingExpKdfRed`), response HKDF `kdfPrfExperiment` on
   `salt = encProd encBits encBits (enc, rn)` (`ohttpBindingRespKdfRed`),
   1-query same-`rn*` `NonceCipher.ciGame` (`ohttpBindingSameCiRed`), and 0-query fresh-`rn`
   `NonceCipher.ciGame` (`ohttpBindingFreshCiRed`), with direct strict-PPT and strict oracle-PPT
   certificates for all five reductions.
2. **Asymptotic Response-Layer Binding (`ohttpRespBindingGame`,
   `ohttpRespBinding_negligible_of_prf_intCtxt`):**
   Over fixed-length concatenations `salt = enc ++ rn`, proves `Negligible` forging probability
   against every uniform strict oracle-PPT adversary directly from `PseudorandomFunctionOn` (for the
   response HKDF) and `NonceCipher.CiphertextIntegrity` (for the response AEAD), with `IsOraclePPT`
   certificates for `ohttpRespBindingToPrfRed`, `ohttpRespBindingSameCiRed`, and
   `ohttpRespBindingFreshCiRed`.
3. **Defensive Missing-`enc`-in-Salt Counterexample (`ohttpBindingNoEncInSaltExperiment`,
   `ohttpCrossRequestSpliceAdv`, `ohttpBinding_broken_without_enc_in_salt`):**
   Proves that omitting `enc` from `salt` (`salt := rn`) lets an explicit 1-query cross-request
   splicing adversary win with exact probability `1` for every correct AEAD, demonstrating why
   RFC 9458 Section 4.4 mandates `salt = concat(enc, response_nonce)`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingInput`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingQuery`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingForgery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingCrossOracle`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingExperiment`: concrete full-stack Request-Response Binding
  game and cross-request oracle.
* `Cslib.Crypto.Protocols.OHTTP.ohttpBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingFreshCiRed`: explicit reductions for all five hops.
* `Cslib.Crypto.Protocols.OHTTP.ohttpSaltValid`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingToPrfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingFreshCiRed`: asymptotic response-layer binding game
  and explicit reductions to `PseudorandomFunctionOn` and `NonceCipher.CiphertextIntegrity`.
* `Cslib.Crypto.Protocols.OHTTP.ohttpBindingNoEncInSaltExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpCrossRequestSpliceAdv`: broken game omitting `enc` from `salt`
  and explicit 1-query cross-request splicing adversary.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpBinding_succProb_le`: tight five-hop concrete Request-Response
  Binding bound.
* `Cslib.Crypto.Protocols.OHTTP.isPPTOn_ohttpBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpBindingFreshCiRed`: strict-PPT / oracle-PPT
  certificates for all five concrete reductions.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRespBinding_negligible_of_prf_intCtxt`: asymptotic
  Request-Response Binding from `PseudorandomFunctionOn` and `NonceCipher.CiphertextIntegrity`.
* `Cslib.Crypto.Protocols.OHTTP.ohttpBinding_broken_without_enc_in_salt`: exact probability-1
  cross-request splicing counterexample when `enc` is omitted from `salt`.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.4 and 8
  (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.2 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete full-stack Request-Response Binding game and reductions -/

/-- Public input handed to a Request-Response Binding adversary: Gateway public key `pk`, target
request encapsulation `encStar`, honest target response nonce `rnStar`, and honest response
ciphertext `ctHonest`. -/
structure OHTTPBindingInput where
  /-- Gateway public key `pk`. -/
  pk : List Bool
  /-- Target request encapsulation `enc*`. -/
  encStar : List Bool
  /-- Target honest response nonce `rn*`. -/
  rnStar : List Bool
  /-- Target honest response ciphertext `ctHonest`. -/
  ctHonest : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPBindingInput`. -/
enc_structure encOHTTPBindingInput : OHTTPBindingInput where
  pk : encBits, encStar : encBits, rnStar : encBits, ctHonest : encBits

/-- Cross-request response oracle query `(enc, rn, resp)` in Request-Response Binding. -/
structure OHTTPBindingQuery where
  /-- Request encapsulation `enc'` (must differ from target `enc*`). -/
  enc : List Bool
  /-- Response nonce `rn'`. -/
  rn : List Bool
  /-- Response plaintext `resp'`. -/
  resp : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `OHTTPBindingQuery`. -/
dec_structure encOHTTPBindingQuery decOHTTPBindingQuery : OHTTPBindingQuery where
  enc : Decoder.bits, rn : Decoder.bits, resp : Decoder.bits

/-- Candidate response forgery `(rn, ct)` targeting the request `enc*`. -/
structure OHTTPBindingForgery where
  /-- Candidate response nonce `rn`. -/
  rn : List Bool
  /-- Candidate response AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPBindingForgery`. -/
enc_structure encOHTTPBindingForgery : OHTTPBindingForgery where
  rn : encBits, ct : encBits

/-- Cross-request response oracle: on a query `(enc', rn', resp')` with `enc' ≠ encStar` and
`validResp resp' = true`, derives response keys from `salt = encProd encBits encBits (enc', rn')`
and returns `some (aead.encrypt k resp' [] n)`. -/
@[expose] def ohttpBindingCrossOracle
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool) (expSec encStar : List Bool)
    (req : Unit × List Bool) : List Bool :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc != encStar && validResp q.resp then
    let kn := respKdf expSec (encProd encBits encBits (q.enc, q.rn))
    encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    []

/-- **Concrete full-stack OHTTP Request-Response Binding experiment:** generates `(pk, sk)`,
encapsulates `enc*` and `ss*`, derives `expSec := expKs ss* infoStar`, computes honest response
`ctHonest` at `(enc*, rn*)`, grants adaptive cross-request oracle access for `enc' ≠ enc*`, and
accepts `some cand` iff `(cand.rn, cand.ct) ≠ (rn*, ctHonest)` and `cand.ct` decrypts under
`respKdf expSec (encProd encBits encBits (enc*, cand.rn))`. -/
@[expose] noncomputable def ohttpBindingExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let expSec := expKs encOut.2 infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec (encProd encBits encBits (encOut.1, rnStar))
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpBindingCrossOracle respKdf aead validResp expSec encOut.1 req)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec (encProd encBits encBits (encOut.1, cand.rn))
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

/-- **Explicit KEM `IND-CPA` reduction** for Request-Response Binding: embeds `ch = (pk, enc*, ss)`
into exporter derivation and runs `ohttpBindingExperiment`'s cross-request oracle and forgery
check. -/
noncomputable def ohttpBindingKemRed
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) : ProbComp Bool := do
  let expSec := expKs ch.key infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec (encProd encBits encBits (ch.ct, rnStar))
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨ch.pk, ch.ct, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpBindingCrossOracle respKdf aead validResp expSec ch.ct req)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec (encProd encBits encBits (ch.ct, cand.rn))
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

/-- Exporter KDF lifted to `List Bool → List Bool → List Bool × List Bool` for
`kdfPrfExperiment`. -/
@[expose] def ohttpExpAsPair (expKs : List Bool → List Bool → List Bool)
    (ss info : List Bool) : List Bool × List Bool :=
  (expKs ss info, [])

/-- Independent exporter sampler lifted to pair form for `kdfPrfExperiment`. -/
@[expose] noncomputable def ohttpSampleExpAsPair (sampleExpSec : ProbComp (List Bool)) :
    ProbComp (List Bool × List Bool) :=
  (fun es => (es, [])) <$> sampleExpSec

/-- **Explicit 1-query HPKE exporter KDF `PRF` reduction** for Request-Response Binding. -/
noncomputable def ohttpBindingExpKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool) (expCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let raw ← List.take expCap <$> ProbOracleComp.query ((), infoStar)
  let expSec := ((Decoder.pair Decoder.bits Decoder.bits).decode raw).1
  let rnStar ← ProbOracleComp.sample sampleRN
  let respKN := respKdf expSec (encProd encBits encBits (encOut.1, rnStar))
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← ProbOracleComp.sample ((A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpBindingCrossOracle respKdf aead validResp expSec encOut.1 req))
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec (encProd encBits encBits (encOut.1, cand.rn))
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

private def bindingRespKdfHandler
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool) (respKnCap : ℕ) (encStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc != encStar && validResp q.resp then do
    let raw ← List.take respKnCap <$>
      ProbOracleComp.query ((), encProd encBits encBits (q.enc, q.rn))
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    return encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    pure []

/-- **Explicit response HKDF `PRF` reduction** for Request-Response Binding: queries the external
`respKdf` PRF oracle on `salt = encProd encBits encBits (enc*, rn*)`, on every admissible
cross-request query `enc' ≠ enc*`, and on the candidate forgery salt `(enc*, cand.rn)`. -/
noncomputable def ohttpBindingRespKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (honestResp : List Bool) (respKnCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let rawStar ← List.take respKnCap <$>
    ProbOracleComp.query ((), encProd encBits encBits (encOut.1, rnStar))
  let knStar := (Decoder.pair Decoder.bits Decoder.bits).decode rawStar
  let ctHonest := aead.encrypt knStar.1 honestResp [] knStar.2
  let out ← OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (bindingRespKdfHandler aead validResp respKnCap encOut.1))
    (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else do
      let rawCand ← List.take respKnCap <$>
        ProbOracleComp.query ((), encProd encBits encBits (encOut.1, cand.rn))
      let knCand := (Decoder.pair Decoder.bits Decoder.bits).decode rawCand
      return (aead.decrypt knCand.1 cand.ct [] knCand.2).isSome

/-- Local lazy cross-request handler over independent `(sampleRespKey, sampleRespNonce)`. -/
private noncomputable def lazyCrossOracleHandler
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (encStar : List Bool) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    let q := decOHTTPBindingQuery.decode req.2
    if q.enc != encStar && validResp q.resp then do
      let (raw, cache') ← cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (encProd encBits encBits (q.enc, q.rn)) cache
      let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      return (encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2)), cache')
    else
      pure ([], cache)

private noncomputable def runLazyCross
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (inp : OHTTPBindingInput) : ProbComp (Option OHTTPBindingForgery) :=
  Prod.fst <$>
    ((A inp).runState
      (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar)).run []

/-- **Explicit 1-query same-nonce `NonceCipher.ciGame` reduction** for Request-Response Binding:
encrypts `honestResp` once via the `INT-CTXT` encryption oracle at `respNonce*`, simulates
cross-request queries locally with independent cached keys, and outputs `⟨cand.ct, [], respNonce*⟩`
when `cand.rn = rn*` and `cand.ct ≠ ctHonest`. -/
noncomputable def ohttpBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) (ctCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let respNonce ← ProbOracleComp.sample sampleRespNonce
  let rawCt ← List.take (ctCap + 1) <$>
    ProbOracleComp.query ((), encEncQuery encBits encBits encBits ⟨honestResp, [], respNonce⟩)
  match (Decoder.option Decoder.bits).decode rawCt with
  | none => return none
  | some ctHonest =>
    let out ← ProbOracleComp.sample
      (runLazyCross aead sampleRespKey sampleRespNonce validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
    match out with
    | none => return none
    | some cand =>
      if cand.rn == rnStar && cand.ct != ctHonest then
        return some ⟨cand.ct, [], respNonce⟩
      else
        return none

/-- **Explicit 0-query fresh-nonce `NonceCipher.ciGame` reduction** for Request-Response Binding:
generates the honest response locally under independent `(respKey*, respNonce*)`, simulates
cross-request queries locally, and whenever `cand.rn ≠ rn*`, samples a fresh `respNonceCand` and
outputs `⟨cand.ct, [], respNonceCand⟩` against the external `INT-CTXT` key. -/
noncomputable def ohttpBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let respKeyStar ← ProbOracleComp.sample sampleRespKey
  let respNonceStar ← ProbOracleComp.sample sampleRespNonce
  let ctHonest := aead.encrypt respKeyStar honestResp [] respNonceStar
  let out ← ProbOracleComp.sample
    (runLazyCross aead sampleRespKey sampleRespNonce validResp A
      ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
  match out with
  | none => return none
  | some cand =>
    if cand.rn != rnStar then do
      let respNonceCand ← ProbOracleComp.sample sampleRespNonce
      return some ⟨cand.ct, [], respNonceCand⟩
    else
      return none

/-! ### 2. Concrete 5-hop proof of `ohttpBinding_succProb_le` -/

private noncomputable def bindingIdealGame
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let rnStar ← sampleRN
  let kStar ← sampleRespKey
  let nStar ← sampleRespNonce
  let ctHonest := aead.encrypt kStar honestResp [] nStar
  let out ← runLazyCross aead sampleRespKey sampleRespNonce validResp A
    ⟨keys.1, encOut.1, rnStar, ctHonest⟩
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else if cand.rn == rnStar then
      return (aead.decrypt kStar cand.ct [] nStar).isSome
    else do
      let kCand ← sampleRespKey
      let nCand ← sampleRespNonce
      return (aead.decrypt kCand cand.ct [] nCand).isSome

private theorem encProd_bits_ne_of_fst_ne {a₁ b₁ a₂ b₂ : List Bool} (h : a₁ ≠ a₂) :
    encProd encBits encBits (a₁, b₁) ≠ encProd encBits encBits (a₂, b₂) :=
  fun heq => h (congrArg Prod.fst ((encProd encBits encBits).injective heq))

private theorem eval_ohttpBindingKemRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (E.cpaExperiment sampleSS
        (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) false) =
      ProbComp.eval (ohttpBindingExperiment E expKs respKdf aead sampleRN validResp
        infoStar honestResp A) := by
  simp [KEM.cpaExperiment, ohttpBindingKemRed, ohttpBindingExperiment, pmf_norm]

private theorem eval_ohttpBindingExpKdfRed_false
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS sampleExpSec : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool) {expCap : ℕ}
    (hExpCap : ∀ ss, (encProd encBits encBits (expKs ss infoStar, [])).length ≤ expCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS
        (ohttpSampleExpAsPair sampleExpSec)
        (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
        false) =
      ProbComp.eval (E.cpaExperiment sampleSS
        (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true) := by
  simp only [kdfPrfExperiment, ohttpExpAsPair, ohttpBindingExpKdfRed, KEM.cpaExperiment,
    ohttpBindingKemRed, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  pmf_swap with keys encOut ss
  have htake := List.take_of_length_le (hExpCap ss)
  simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  refine congrArg (PMF.bind _) (funext fun rnStar =>
    congrArg (PMF.bind _) (funext fun out => ?_))
  cases out with
  | none => simp [runWith_norm]
  | some cand =>
    dsimp only
    split_ifs <;> simp [runWith_norm]

private theorem eval_ohttpBindingExpKdfRed_true
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS sampleExpSec : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (infoStar honestResp : List Bool) {expCap respKnCap : ℕ}
    (hExpSupp : ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (es, [])).length ≤ expCap)
    (hRespKnCap : ∀ es salt, (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS
        (ohttpSampleExpAsPair sampleExpSec)
        (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
        true) =
      ProbComp.eval (kdfPrfExperiment respKdf sampleExpSec
        (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false) := by
  simp only [kdfPrfExperiment, ohttpSampleExpAsPair, ohttpBindingExpKdfRed,
    ohttpBindingRespKdfRed, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_runState,
    eval_cachedSamplerOracle, cachedDistOracle, Cslib.memoize, List.lookup_nil,
    runWith_norm, pmf_norm]
  conv_lhs => arg 2; ext keys; rw [PMF.bind_comm (ProbComp.eval (E.encaps keys.1))]
  rw [PMF.bind_comm (ProbComp.eval E.keyGen)]
  refine PMF.bind_congr_on_support _ _ _ fun es hes => ?_
  have htakeExp := List.take_of_length_le (hExpSupp es hes)
  have htakeKN (salt : List Bool) := List.take_of_length_le (hRespKnCap es salt)
  refine congrArg (PMF.bind _) (funext fun keys =>
    congrArg (PMF.bind _) (funext fun encOut => ?_))
  simp only [htakeExp, htakeKN, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  refine congrArg (PMF.bind _) (funext fun rnStar => ?_)
  congr 1
  · congr 2
    funext req
    dsimp only [bindingRespKdfHandler, ohttpBindingCrossOracle]
    split_ifs <;> simp only [runWith_norm, pmf_norm, htakeKN,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · funext out
    cases out with
    | none => simp [runWith_norm]
    | some cand =>
      dsimp only
      split_ifs <;> simp only [runWith_norm, pmf_norm, htakeKN,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]

private theorem lazyCross_cache_inv
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRespKey sampleRespNonce : ProbComp (List Bool)} {validResp : List Bool → Bool}
    {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    {encStar : List Bool} (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encProd encBits encBits (encStar, rn)) ∧
      e.2.length ≤ respKnCap)
    (a : List Bool) (cache' : List (List Bool × List Bool))
    (hmem : (a, cache') ∈ (ProbComp.eval (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce
      validResp encStar req cache)).support) :
    ∀ e ∈ cache', (∀ rn, e.1 ≠ encProd encBits encBits (encStar, rn)) ∧
      e.2.length ≤ respKnCap := by
  dsimp only [lazyCrossOracleHandler] at hmem
  split_ifs at hmem with hcond
  · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    have hne : (decOHTTPBindingQuery.decode req.2).enc ≠ encStar := hcond.1
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_cachedSamplerOracle, cachedDistOracle,
      ↓reduceIte, Cslib.memoize, ohttpSampleRespKN, ProbComp.eval_map, pmf_norm] at hmem
    cases hcl : cache.lookup (encProd encBits encBits
        ((decOHTTPBindingQuery.decode req.2).enc, (decOHTTPBindingQuery.decode req.2).rn)) with
    | some w =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem
      exact hinv
    | none =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem with ⟨k, hk, n, hn, _, rfl⟩
      exact List.forall_mem_cons.mpr
        ⟨⟨fun rn => encProd_bits_ne_of_fst_ne hne, hRespKnSupp k hk n hn⟩, hinv⟩
  · simp only [ProbComp.eval_pure] at hmem
    supp_cases hmem
    exact hinv

private theorem lazyCross_handler_bisim
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRespKey sampleRespNonce : ProbComp (List Bool)} {validResp : List Bool → Bool}
    {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    {encStar rnStar wStar : List Bool} (req : Unit × List Bool)
    (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encProd encBits encBits (encStar, rn)) ∧
      e.2.length ≤ respKnCap) :
    (ProbComp.eval (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp encStar
      req cache)).map
        (fun p => (p.1, p.2 ++ [(encProd encBits encBits (encStar, rnStar), wStar)])) =
    ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$>
          ohttpSampleRespKN sampleRespKey sampleRespNonce)) r.2 s)
      (bindingRespKdfHandler aead validResp respKnCap encStar req)
      (cache ++ [(encProd encBits encBits (encStar, rnStar), wStar)]) := by
  dsimp only [lazyCrossOracleHandler, bindingRespKdfHandler]
  rcases hq : decOHTTPBindingQuery.decode req.2 with ⟨qe, qr, qm⟩
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    have hne : qe ≠ encStar := hcond.1
    have hsaltNe : (encProd encBits encBits (qe, qr) ==
        encProd encBits encBits (encStar, rnStar)) = false :=
      beq_eq_false_iff_ne.mpr (encProd_bits_ne_of_fst_ne hne)
    simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      ohttpSampleRespKN, List.lookup_append, List.lookup, hsaltNe, Option.or_none,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    cases hcl : cache.lookup (encProd encBits encBits (qe, qr)) with
    | some w =>
      have hlen := (hinv _ (List.mem_of_lookup_eq_some hcl)).2
      simp [List.take_of_length_le hlen]
    | none =>
      simp only [pmf_norm, List.cons_append]
      refine PMF.bind_congr_on_support _ _ _ fun k hk =>
        PMF.bind_congr_on_support _ _ _ fun n hn => ?_
      rw [List.take_of_length_le (hRespKnSupp k hk n hn)]
  · simp [runWith_norm]

private theorem eval_ohttpBindingRespKdfRed_true
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (kdfPrfExperiment respKdf sampleExpSec
        (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) true) =
      ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce
        validResp honestResp A) := by
  simp only [kdfPrfExperiment, ohttpBindingRespKdfRed, bindingIdealGame, runLazyCross,
    ohttpSampleRespKN, ↓reduceIte, ProbOracleComp.eval_runState, eval_cachedSamplerOracle,
    cachedDistOracle, Cslib.memoize, List.lookup_nil, runWith_norm, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun keys =>
    congrArg (PMF.bind _) (funext fun encOut =>
      congrArg (PMF.bind _) (funext fun rnStar =>
        PMF.bind_congr_on_support _ _ _ fun kStar hkStar =>
          PMF.bind_congr_on_support _ _ _ fun nStar hnStar => ?_)))
  have htakeStar := List.take_of_length_le (hRespKnSupp kStar hkStar nStar hnStar)
  simp only [htakeStar, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  set wStar := encProd encBits encBits (kStar, nStar)
  set saltStar := encProd encBits encBits (encOut.1, rnStar)
  set ctHonest := aead.encrypt kStar honestResp [] nStar
  set inv : List (List Bool × List Bool) → Prop :=
    fun c => ∀ e ∈ c, (∀ rn, e.1 ≠ encProd encBits encBits (encOut.1, rn)) ∧ e.2.length ≤ respKnCap
  have hbisim := ProbOracleComp.runWith_map_state_of_invariant
    (fun req c => ProbComp.eval (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce
      validResp encOut.1 req c))
    (fun req c => ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$>
          ohttpSampleRespKN sampleRespKey sampleRespNonce)) r.2 s)
      (bindingRespKdfHandler aead validResp respKnCap encOut.1 req) c)
    (fun c => c ++ [(saltStar, wStar)]) inv
    (lazyCross_cache_inv hRespKnSupp)
    (lazyCross_handler_bisim hRespKnSupp)
    (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩) [] (by simp [inv])
  simp only [List.nil_append, cachedDistOracle, Cslib.memoize, ohttpSampleRespKN,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, ↓reduceIte,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def] at hbisim
  rw [← hbisim, PMF.bind_map]
  simp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
  have hresInv : inv res.2 := ProbOracleComp.runWith_invariant _ inv
    (lazyCross_cache_inv hRespKnSupp) _ [] (by simp [inv]) res.1 res.2 hres
  cases hcand : res.1 with
  | none => simp [runWith_norm, pmf_norm]
  | some cand =>
    dsimp only
    have hnone : res.2.lookup (encProd encBits encBits (encOut.1, cand.rn)) = none :=
      List.lookup_eq_none_of_forall_ne fun e he => (hresInv e he).1 cand.rn
    split_ifs with hEq hSame
    · simp [runWith_norm, pmf_norm]
    · have hsaltEq : encProd encBits encBits (encOut.1, cand.rn) = saltStar := by
        simp [saltStar, eq_of_beq hSame]
      rw [hsaltEq] at hnone
      simp only [runWith_norm, pmf_norm, List.lookup_append, hsaltEq, hnone, List.lookup,
        beq_self_eq_true, Option.none_or, htakeStar, wStar,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · have hneRn : cand.rn ≠ rnStar := fun h => hSame (beq_iff_eq.mpr h)
      have hsaltNe : (encProd encBits encBits (encOut.1, cand.rn) == saltStar) = false :=
        beq_eq_false_iff_ne.mpr fun h =>
          hneRn (congrArg Prod.snd ((encProd encBits encBits).injective h))
      simp only [runWith_norm, pmf_norm, List.lookup_append, hnone, List.lookup, hsaltNe,
        Option.none_or]
      refine PMF.bind_congr_on_support _ _ _ fun kC hkC =>
        PMF.bind_congr_on_support _ _ _ fun nC hnC => ?_
      rw [List.take_of_length_le (hRespKnSupp kC hkC nC hnC)]
      simp only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]

private theorem eval_ohttpBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp validRespNonce : List Bool → Bool) (honestResp : List Bool) {ctCap : ℕ}
    (hHonestValid : validResp honestResp = true)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtCap : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ n,
      (aead.encrypt k honestResp [] n).length ≤ ctCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp honestResp
          ctCap A)) =
      (ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
      (ProbComp.eval sampleRN).bind fun rnStar =>
      (ProbComp.eval sampleRespKey).bind fun kStar =>
      (ProbComp.eval sampleRespNonce).bind fun nStar =>
      let ctHonest := aead.encrypt kStar honestResp [] nStar
      (ProbComp.eval (runLazyCross aead sampleRespKey sampleRespNonce validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)).bind fun out =>
      PMF.pure (match out with
        | none => false
        | some cand =>
          cand.rn == rnStar && cand.ct != ctHonest &&
            (aead.decrypt kStar cand.ct [] nStar).isSome) := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpBindingSameCiRed, runWith_norm, pmf_norm]
  pmf_swap with keys encOut rnStar
  peel_binds kStar nStar
  have hdecQ : encQueryCodec.decodeQuery
      ((), encEncQuery encBits encBits encBits ⟨honestResp, [], nStar⟩) =
      some ⟨honestResp, [], nStar⟩ := by
    rw [encQueryCodec.decodeQuery_eq_some_iff]; rfl
  rw [encQueryCodec.functionOracle_stateT_of_some _ hdecQ]
  have htake : List.take (ctCap + 1)
      (encSilentOption encBits (some (aead.encrypt kStar honestResp [] nStar))) =
      encSilentOption encBits (some (aead.encrypt kStar honestResp [] nStar)) :=
    take_encSilentOption_of_le encBits
      (fun _ h => by cases h; exact hCtCap kStar kStar_mem nStar)
  simp only [NonceCipher.intCtxtOracle, hHonestValid, hRNValid nStar nStar_mem, List.not_mem_nil,
    not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, encQueryCodec, pmf_norm, htake,
    (Decoder.option Decoder.bits).decode_enc, runWith_norm]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  cases out with
  | none => simp [runWith_norm]
  | some cand =>
    by_cases h1 : cand.rn == rnStar && cand.ct != aead.encrypt kStar honestResp [] nStar
    · have h1' := h1
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1'
      have hneCt : cand.ct ≠ aead.encrypt kStar honestResp [] nStar := h1'.2
      have hnotMem : (⟨cand.ct, [], nStar⟩ : Forgery (List Bool) (List Bool) (List Bool)) ∉
          [⟨aead.encrypt kStar honestResp [] nStar, [], nStar⟩] := by
        simp [hneCt]
      simp [h1, hRNValid nStar nStar_mem, hnotMem, runWith_norm]
    · simp [h1, runWith_norm]

private theorem eval_ohttpBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp validRespNonce : List Bool → Bool) (honestResp : List Bool)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
          honestResp A)) =
      (ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
      (ProbComp.eval sampleRN).bind fun rnStar =>
      (ProbComp.eval sampleRespKey).bind fun kStar =>
      (ProbComp.eval sampleRespNonce).bind fun nStar =>
      let ctHonest := aead.encrypt kStar honestResp [] nStar
      (ProbComp.eval (runLazyCross aead sampleRespKey sampleRespNonce validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)).bind fun out =>
      match out with
      | none => PMF.pure false
      | some cand =>
        if cand.rn != rnStar then
          (ProbComp.eval sampleRespKey).bind fun kCand =>
          (ProbComp.eval sampleRespNonce).bind fun nCand =>
            PMF.pure (aead.decrypt kCand cand.ct [] nCand).isSome
        else
          PMF.pure false := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpBindingFreshCiRed, runWith_norm, pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval sampleRespKey)]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  rw [PMF.bind_comm (ProbComp.eval sampleRespKey)]
  refine congrArg (PMF.bind _) (funext fun encOut => ?_)
  rw [PMF.bind_comm (ProbComp.eval sampleRespKey)]
  refine congrArg (PMF.bind _) (funext fun rnStar => ?_)
  rw [PMF.bind_comm (ProbComp.eval sampleRespKey)]
  refine congrArg (PMF.bind _) (funext fun kStar => ?_)
  rw [PMF.bind_comm (ProbComp.eval sampleRespKey)]
  refine congrArg (PMF.bind _) (funext fun nStar => ?_)
  rw [PMF.bind_comm (ProbComp.eval sampleRespKey)]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  cases out with
  | none => simp [PMF.bind_const]
  | some cand =>
    by_cases hne : cand.rn != rnStar
    · simp only [hne, ↓reduceIte, runWith_norm, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun kCand =>
        PMF.bind_congr_on_support _ _ _ fun nCand hnCand => ?_)
      simp [hRNValid nCand hnCand]
    · simp [hne, PMF.bind_const]

/-- **Concrete 5-hop OHTTP Request-Response Binding reduction:** bounds the forgery probability of
any cross-request adversary `A` against `ohttpBindingExperiment` tightly by:
1. KEM `IND-CPA` advantage of `ohttpBindingKemRed`
2. `+` HPKE exporter KDF-PRF advantage of `ohttpBindingExpKdfRed`
3. `+` response HKDF-PRF advantage of `ohttpBindingRespKdfRed` on `salt = enc || response_nonce`
4. `+` 1-query same-nonce AEAD `INT-CTXT` forging probability of `ohttpBindingSameCiRed`
5. `+` 0-query fresh-nonce AEAD `INT-CTXT` forging probability of `ohttpBindingFreshCiRed`. -/
theorem ohttpBinding_succProb_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS sampleExpSec : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp validRespNonce : List Bool → Bool) (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    {expCap respKnCap ctCap : ℕ}
    (hExpCap : ∀ ss, (encProd encBits encBits (expKs ss infoStar, [])).length ≤ expCap)
    (hExpSupp : ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (es, [])).length ≤ expCap)
    (hRespKnCap : ∀ es salt, (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hHonestValid : validResp honestResp = true)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtCap : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ n,
      (aead.encrypt k honestResp [] n).length ≤ ctCap) :
    Game.succProbability (ProbComp.eval (ohttpBindingExperiment E expKs respKdf aead sampleRN
        validResp infoStar honestResp A)) ≤
      Experiment.advantage
          (E.cpaExperiment sampleSS
            (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) false)
          (E.cpaExperiment sampleSS
            (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true) +
        Experiment.advantage
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
            false)
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A)
            true) +
        Experiment.advantage
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false)
          (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) true) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp honestResp
            ctCap A))) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
            honestResp A))) := by
  let g0 := ProbComp.eval
    (ohttpBindingExperiment E expKs respKdf aead sampleRN validResp infoStar honestResp A)
  let g1 := ProbComp.eval (E.cpaExperiment sampleSS
    (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true)
  let g2 := ProbComp.eval (kdfPrfExperiment respKdf sampleExpSec
    (ohttpSampleRespKN sampleRespKey sampleRespNonce)
    (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false)
  let g3 := ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce
    validResp honestResp A)
  have hAdv01 : Game.advantage g0 g1 = Experiment.advantage
      (E.cpaExperiment sampleSS
        (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) false)
      (E.cpaExperiment sampleSS
        (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) true) := by
    simp only [Experiment.advantage, g0, g1, eval_ohttpBindingKemRed]
  have hAdv12 : Game.advantage g1 g2 = Experiment.advantage
      (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
        (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A) false)
      (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
        (ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp expCap A) true) := by
    simp only [Experiment.advantage, g1, g2,
      eval_ohttpBindingExpKdfRed_false E sampleSS sampleExpSec expKs respKdf aead sampleRN
        validResp infoStar honestResp hExpCap A,
      eval_ohttpBindingExpKdfRed_true E sampleSS sampleExpSec expKs respKdf aead sampleRN
        sampleRespKey sampleRespNonce validResp infoStar honestResp hExpSupp hRespKnCap A]
  have hAdv23 : Game.advantage g2 g3 = Experiment.advantage
      (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) false)
      (kdfPrfExperiment respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) true) := by
    simp only [Experiment.advantage, g2, g3,
      eval_ohttpBindingRespKdfRed_true E sampleExpSec respKdf aead sampleRN sampleRespKey
        sampleRespNonce validResp honestResp hRespKnSupp A]
  have hIdealLe : Game.succProbability g3 ≤
      Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp honestResp
          ctCap A))) +
      Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
          honestResp A))) := by
    rw [eval_ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
      validRespNonce honestResp hHonestValid hRNValid hCtCap A,
      eval_ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
      validRespNonce honestResp hRNValid A]
    simp only [g3, bindingIdealGame, ProbComp.eval_bind]
    refine Game.succProbability_bind_le_add_on_support _ fun keys _ =>
      Game.succProbability_bind_le_add_on_support _ fun encOut _ =>
      Game.succProbability_bind_le_add_on_support _ fun rnStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun kStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun nStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun out _ => ?_
    cases out with
    | none => simp
    | some cand =>
      by_cases hEq : (cand.rn, cand.ct) == (rnStar, aead.encrypt kStar honestResp [] nStar)
      · simp [hEq, Game.succProbability_pure_false]
      · by_cases hSame : cand.rn == rnStar
        · have hneCt : (cand.ct != aead.encrypt kStar honestResp [] nStar) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro hc
            exact hEq (by simp [eq_of_beq hSame, hc])
          simp [hEq, hSame, hneCt]
        · have hneRn : (cand.rn != rnStar) = true := by simp [bne, hSame]
          simp [hEq, hSame, hneRn, Game.succProbability_pure_false, PMF.map, Function.comp_def]
  have h01 := Game.succProbability_le_add_of_advantage_le (g₀ := g0) (g₁ := g1) le_rfl
  have h12 := Game.succProbability_le_add_of_advantage_le (g₀ := g1) (g₁ := g2) le_rfl
  have h23 := Game.succProbability_le_add_of_advantage_le (g₀ := g2) (g₁ := g3) le_rfl
  rw [hAdv01] at h01
  rw [hAdv12] at h12
  rw [hAdv23] at h23
  calc Game.succProbability g0
      ≤ Game.succProbability g1 + _ := h01
    _ ≤ (Game.succProbability g2 + _) + _ := add_le_add h12 le_rfl
    _ ≤ ((Game.succProbability g3 + _) + _) + _ := add_le_add (add_le_add h23 le_rfl) le_rfl
    _ ≤ _ := (add_le_add (add_le_add (add_le_add hIdealLe le_rfl) le_rfl) le_rfl).trans_eq (by ring)

/-! ### 3. Direct strict-PPT and strict oracle-PPT certificates for concrete reductions -/

private theorem ohttpBindingCrossOracle_polyTime
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool)
    (hRespKdf : ComputableInPolyTime (fun p : List Bool × List Bool => respKdf p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hValidResp : ComputableInPolyTime validResp encBits encBool) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (Unit × List Bool) =>
        ohttpBindingCrossOracle respKdf aead validResp p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) (encProd encUnit encBits)) encBits := by
  unfold ohttpBindingCrossOracle
  realize_ppt

private theorem isPPTOn_runLazyCross
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) {respKnCap : ℕ}
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSampleRespKey : IsPPTOn encUnit encBits (fun _ => sampleRespKey))
    (hSampleRespNonce : IsPPTOn encUnit encBits (fun _ => sampleRespNonce))
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsPPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery)
      (runLazyCross aead sampleRespKey sampleRespNonce validResp A) := by
  have hSampleKN : IsPPTOn encUnit encBits
      (fun _ => encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce) := by
    unfold ohttpSampleRespKN
    realize_ppt
  have hHandler : IsPPTOn
      (encHandlerCall encOHTTPBindingInput encUnit (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨inp, req, cache⟩ =>
        lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar req
          cache) := by
    dsimp only [encHandlerCall]
    unfold lazyCrossOracleHandler
    realize_ppt
  have hRun : IsPPTOn encOHTTPBindingInput
      (encProd (encSilentOption encOHTTPBindingForgery) (encList (encProd encBits encBits)))
      (fun inp =>
        ((A inp).runState
          (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar)).run
            []) := by
    refine hA.run_interpret_preprocess_of_cons_le (input := encOHTTPBindingInput)
      (operationEncoding := encUnit) (entryEncoding := encProd encBits encBits)
      (handler := fun inp req cache =>
        lazyCrossOracleHandler aead sampleRespKey sampleRespNonce validResp inp.encStar req cache)
      (prepare := id) (entryBound := fun _ w => 6 * w.length + 10 + respKnCap)
      (by realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro inp req cache result hres
    dsimp only [lazyCrossOracleHandler] at hres
    split_ifs at hres with hcond
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hres
      supp_cases hres with ⟨res, hmemC, rfl⟩
      rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
      · exact Or.inl heq
      · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
          hfresh, ohttpSampleRespKN, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
          pmf_norm] at hmemC
        supp_cases hmemC with ⟨k, hk, n, hn, rfl⟩
        set w := encProd encBits encBits (k, n)
        set q := decOHTTPBindingQuery.decode req.2
        refine Or.inr ⟨(encProd encBits encBits (q.enc, q.rn), w), rfl, ?_⟩
        have hqEnc : q.enc.length ≤ req.2.length := Cslib.Encoding.length_undelimit_le _
        have hqRn : q.rn.length ≤ req.2.length :=
          (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
        have hwLe : w.length ≤ respKnCap := hRespKnSupp k hk n hn
        enc_len [hqEnc, hqRn, hwLe]
    · supp_cases hres
      exact Or.inl rfl
  unfold runLazyCross
  exact hRun.map (.fst (encSilentOption encOHTTPBindingForgery) _)

/-- **Strict-PPT certificate for `ohttpBindingKemRed`.** -/
theorem isPPTOn_ohttpBindingKemRed
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hExpKs : ComputableInPolyTime (fun p : List Bool × List Bool => expKs p.1 p.2)
      (encProd encBits encBits) encBits)
    (hRespKdf : ComputableInPolyTime (fun p : List Bool × List Bool => respKdf p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsPPTOn encKEMChallengeBits encBool
      (ohttpBindingKemRed expKs respKdf aead sampleRN validResp infoStar honestResp A) := by
  have hO := ohttpBindingCrossOracle_polyTime respKdf aead validResp hRespKdf hEnc hValidResp
  have hRun : IsPPTOn (encProd (encProd encOHTTPBindingInput encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : (OHTTPBindingInput × List Bool) × List Bool =>
        (A p.1.1).run fun req =>
          pure (ohttpBindingCrossOracle respKdf aead validResp p.1.2 p.2 req)) :=
    hA.isPPTOn_run (input := encProd (encProd encOHTTPBindingInput encBits) encBits)
      (operationEncoding := encUnit) (prepare := fun p => p.1.1) (by realize_ppt)
      (hO.comp (g := fun p : ((OHTTPBindingInput × List Bool) × List Bool) × (Unit × List Bool) =>
        ((p.1.1.2, p.1.2), p.2)) (by realize_ppt)).isPPTOn
  unfold ohttpBindingKemRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingExpKdfRed`.** -/
theorem isOraclePPTOn_ohttpBindingExpKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool) (expCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hRespKdf : ComputableInPolyTime (fun p : List Bool × List Bool => respKdf p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit encBool
      (fun _ => ohttpBindingExpKdfRed E respKdf aead sampleRN validResp infoStar honestResp
        expCap A) := by
  have hO := ohttpBindingCrossOracle_polyTime respKdf aead validResp hRespKdf hEnc hValidResp
  have hRun : IsPPTOn (encProd (encProd encOHTTPBindingInput encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : (OHTTPBindingInput × List Bool) × List Bool =>
        (A p.1.1).run fun req =>
          pure (ohttpBindingCrossOracle respKdf aead validResp p.1.2 p.2 req)) :=
    hA.isPPTOn_run (input := encProd (encProd encOHTTPBindingInput encBits) encBits)
      (operationEncoding := encUnit) (prepare := fun p => p.1.1) (by realize_ppt)
      (hO.comp (g := fun p : ((OHTTPBindingInput × List Bool) × List Bool) × (Unit × List Bool) =>
        ((p.1.1.2, p.1.2), p.2)) (by realize_ppt)).isPPTOn
  unfold ohttpBindingExpKdfRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingRespKdfRed`.** -/
theorem isOraclePPTOn_ohttpBindingRespKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (honestResp : List Bool) (respKnCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit encBool
      (fun _ => ohttpBindingRespKdfRed E aead sampleRN validResp honestResp respKnCap A) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encBits encUnit) encBits
      (fun p : List Bool × (Unit × List Bool) =>
        bindingRespKdfHandler aead validResp respKnCap p.1 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold bindingRespKdfHandler
    realize_ppt
  have hRun : IsOraclePPTOn
      (encProd (encProd (encProd (encProd encUnit (encProd encBits encBits))
        (encProd encBits encBits)) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : (((Unit × (List Bool × List Bool)) × (List Bool × List Bool)) × List Bool) ×
          List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (bindingRespKdfHandler aead validResp respKnCap p.1.1.2.1))
          (A ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
            aead.encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1 honestResp []
              ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩)) :=
    hA.interpret_preprocess_open
      (input := encProd (encProd (encProd (encProd encUnit (encProd encBits encBits))
        (encProd encBits encBits)) encBits) encBits)
      (operationEncoding := encUnit)
      (prepare := fun p : (((Unit × (List Bool × List Bool)) × (List Bool × List Bool)) ×
          List Bool) × List Bool =>
        ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
          aead.encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1 honestResp []
            ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩)
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : ((((Unit × (List Bool × List Bool)) × (List Bool × List Bool)) ×
            List Bool) × List Bool) × (Unit × List Bool) => (p.1.1.1.2.1, p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold ohttpBindingRespKdfRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingSameCiRed`.** -/
theorem isOraclePPTOn_ohttpBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) {respKnCap : ℕ} (ctCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hSampleRespKey : IsPPTOn encUnit encBits (fun _ => sampleRespKey))
    (hSampleRespNonce : IsPPTOn encUnit encBits (fun _ => sampleRespNonce))
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit (encSilentOption (encForgery encBits encBits encBits))
      (fun _ => ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
        honestResp ctCap A) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce validResp A
    hEnc hSampleRespKey hSampleRespNonce hRespKnSupp hValidResp hA
  unfold ohttpBindingSameCiRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpBindingFreshCiRed`.** -/
theorem isOraclePPTOn_ohttpBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → Bool) (honestResp : List Bool) {respKnCap : ℕ}
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSampleRN : IsPPTOn encUnit encBits (fun _ => sampleRN))
    (hSampleRespKey : IsPPTOn encUnit encBits (fun _ => sampleRespKey))
    (hSampleRespNonce : IsPPTOn encUnit encBits (fun _ => sampleRespNonce))
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hValidResp : ComputableInPolyTime validResp encBits encBool)
    (hA : IsOraclePPTOn encOHTTPBindingInput (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPTOn encUnit (encSilentOption (encForgery encBits encBits encBits))
      (fun _ => ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce validResp
        honestResp A) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce validResp A
    hEnc hSampleRespKey hSampleRespNonce hRespKnSupp hValidResp hA
  unfold ohttpBindingFreshCiRed
  realize_ppt

/-! ### 4. Asymptotic Response-Layer Binding (`PseudorandomFunctionOn` + `INT-CTXT`) -/

/-- Domain predicate recognizing fixed-length RFC 9458 response salts `salt = enc ++ rn` of length
`encLen n + rnLen n`. -/
@[expose] def ohttpSaltValid (encLen rnLen : ℕ → ℕ) (n : ℕ) (salt : List Bool) : Bool :=
  salt.length == encLen n + rnLen n

/-- Cross-request response oracle for the asymptotic fixed-length response-layer binding game:
accepts `(enc', rn', resp')` with `enc'.length = encLen n`, `rn'.length = rnLen n`,
`enc' ≠ encStar`, and `validResp n resp' = true`, evaluating `respKdf secret (enc' ++ rn')` and
splitting into `(keyLen n, nonceLen n)`. -/
@[expose] def ohttpRespBindingCrossOracle
    (encLen rnLen keyLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (n : ℕ) (secret encStar : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc.length == encLen n && q.rn.length == rnLen n && q.enc != encStar &&
      validResp n q.resp then
    let kn := respKdf secret (q.enc ++ q.rn)
    encSilentOption encBits
      (some ((aead n).encrypt (kn.take (keyLen n)) q.resp [] (kn.drop (keyLen n))))
  else
    []

/-- **Asymptotic RFC 9458 response-layer Request-Response Binding game** using raw fixed-length
concatenation `salt = enc ++ rn`: samples `secret ← BitString.sampleList n`,
`enc* ← BitString.sampleList (encLen n)`, `rn* ← BitString.sampleList (rnLen n)`, computes
`ctHonest`, grants adaptive cross-request oracle access for `enc' ≠ enc*`, and accepts `some cand`
iff `cand.rn.length = rnLen n`, `(cand.rn, cand.ct) ≠ (rn*, ctHonest)`, and `cand.ct` decrypts
under `respKdf secret (enc* ++ cand.rn)`. -/
@[expose] noncomputable def ohttpRespBindingGame
    (encLen rnLen keyLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (n : ℕ) : ProbComp Bool := do
  let secret ← BitString.sampleList n
  let encStar ← BitString.sampleList (encLen n)
  let rnStar ← BitString.sampleList (rnLen n)
  let knStar := respKdf secret (encStar ++ rnStar)
  let ctHonest := (aead n).encrypt (knStar.take (keyLen n)) (honestResp n) []
    (knStar.drop (keyLen n))
  let out ← (A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest))).run
    fun req => pure (ohttpRespBindingCrossOracle encLen rnLen keyLen respKdf aead validResp
      n secret encStar req)
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen n && (cand.rn, cand.ct) != (rnStar, ctHonest) then
      let knCand := respKdf secret (encStar ++ cand.rn)
      return ((aead n).decrypt (knCand.take (keyLen n)) cand.ct []
        (knCand.drop (keyLen n))).isSome
    else
      return false

private def respBindingPrfHandler
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (n : ℕ) (encStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc.length == encLen n && q.rn.length == rnLen n && q.enc != encStar &&
      validResp n q.resp then do
    let kn ← List.take (keyLen n + nonceLen n) <$> ProbOracleComp.query ((), q.enc ++ q.rn)
    return encSilentOption encBits
      (some ((aead n).encrypt (kn.take (keyLen n)) q.resp [] (kn.drop (keyLen n))))
  else
    pure []

/-- **Explicit uniform `PseudorandomFunctionOn` distinguisher** for `ohttpRespBindingGame`. -/
noncomputable def ohttpRespBindingToPrfRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    OracleDistinguisher :=
  fun n _ => do
    let encStar ← ProbOracleComp.sample (BitString.sampleList (encLen n))
    let rnStar ← ProbOracleComp.sample (BitString.sampleList (rnLen n))
    let knStar ← List.take (keyLen n + nonceLen n) <$> ProbOracleComp.query ((), encStar ++ rnStar)
    let ctHonest := (aead n).encrypt (knStar.take (keyLen n)) (honestResp n) []
      (knStar.drop (keyLen n))
    let out ← OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp n encStar))
      (A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest)))
    match out with
    | none => return false
    | some cand =>
      if cand.rn.length == rnLen n && (cand.rn, cand.ct) != (rnStar, ctHonest) then do
        let knCand ← List.take (keyLen n + nonceLen n) <$>
          ProbOracleComp.query ((), encStar ++ cand.rn)
        return ((aead n).decrypt (knCand.take (keyLen n)) cand.ct []
          (knCand.drop (keyLen n))).isSome
      else
        return false

private noncomputable def lazyAsymCrossHandler
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (n : ℕ) (encStar : List Bool)
    (req : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    let q := decOHTTPBindingQuery.decode req.2
    if q.enc.length == encLen n && q.rn.length == rnLen n && q.enc != encStar &&
        validResp n q.resp then do
      let (kn, cache') ← cachedRandomFunctionOracle (fun _ => true) (keyLen n + nonceLen n)
        (q.enc ++ q.rn) cache
      return (encSilentOption encBits
        (some ((aead n).encrypt (kn.take (keyLen n)) q.resp [] (kn.drop (keyLen n)))), cache')
    else
      pure ([], cache)

private noncomputable def runLazyAsymCross
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (n : ℕ) (encStar rnStar ctHonest : List Bool) : ProbComp (Option OHTTPBindingForgery) :=
  Prod.fst <$>
    ((A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest))).runState
      (lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp n encStar)).run []

/-- **Explicit uniform 1-query same-nonce `CiphertextIntegrity` reduction** for
`ohttpRespBindingGame`. -/
noncomputable def ohttpRespBindingSameCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ℕ → List Bool → FunctionOracleComp Unit
      (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let encStar ← ProbOracleComp.sample (BitString.sampleList (encLen n))
    let rnStar ← ProbOracleComp.sample (BitString.sampleList (rnLen n))
    let respNonce ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let rawCt ← List.take (ctCap n + 1) <$>
      ProbOracleComp.query ((), encEncQuery encBits encBits encBits ⟨honestResp n, [], respNonce⟩)
    match (Decoder.option Decoder.bits).decode rawCt with
    | none => return none
    | some ctHonest =>
      let out ← ProbOracleComp.sample
        (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A n encStar rnStar ctHonest)
      match out with
      | none => return none
      | some cand =>
        if cand.rn.length == rnLen n && cand.rn == rnStar && cand.ct != ctHonest then
          return some ⟨cand.ct, [], respNonce⟩
        else
          return none

/-- **Explicit uniform 0-query fresh-nonce `CiphertextIntegrity` reduction** for
`ohttpRespBindingGame`. -/
noncomputable def ohttpRespBindingFreshCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ℕ → List Bool → FunctionOracleComp Unit
      (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let encStar ← ProbOracleComp.sample (BitString.sampleList (encLen n))
    let rnStar ← ProbOracleComp.sample (BitString.sampleList (rnLen n))
    let kStar ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
    let nStar ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
    let out ← ProbOracleComp.sample
      (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A n encStar rnStar ctHonest)
    match out with
    | none => return none
    | some cand =>
      if cand.rn.length == rnLen n && cand.rn != rnStar then do
        let nCand ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
        return some ⟨cand.ct, [], nCand⟩
      else
        return none

private theorem append_ne_of_prefix_ne {a₁ b₁ a₂ b₂ : List Bool}
    (hlen : a₁.length = a₂.length) (hne : a₁ ≠ a₂) : a₁ ++ b₁ ≠ a₂ ++ b₂ :=
  fun h => hne (List.append_inj_left h hlen)

private theorem eval_ohttpRespBindingToPrfRed_real
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (hLen : ∀ key query, ohttpSaltValid encLen rnLen key.length query = true →
      (respKdf key query).length = keyLen key.length + nonceLen key.length)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval (prfRealGameOn (ohttpSaltValid encLen rnLen) respKdf
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n) =
      ProbComp.eval (ohttpRespBindingGame encLen rnLen keyLen respKdf aead validResp
        honestResp A n) := by
  simp only [prfRealGameOn, ohttpRespBindingToPrfRed, ohttpRespBindingGame,
    BitString.eval_sampleList, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sec hsec =>
    PMF.bind_congr_on_support _ _ _ fun encStar henc =>
      PMF.bind_congr_on_support _ _ _ fun rnStar hrn => ?_
  have hsecLen := BitString.length_of_mem_support_uniformList hsec
  have hencLen := BitString.length_of_mem_support_uniformList henc
  have hrnLen := BitString.length_of_mem_support_uniformList hrn
  have hvalid (e r : List Bool) (he : e.length = encLen n) (hr : r.length = rnLen n) :
      ohttpSaltValid encLen rnLen n (e ++ r) = true := by
    simp [ohttpSaltValid, he, hr]
  have htake (e r : List Bool) (he : e.length = encLen n) (hr : r.length = rnLen n) :
      List.take (keyLen n + nonceLen n) (respKdf sec (e ++ r)) = respKdf sec (e ++ r) := by
    apply List.take_of_length_le
    have hEq := hLen sec (e ++ r) (by simpa [hsecLen] using hvalid e r he hr)
    rw [hsecLen] at hEq
    exact hEq.le
  simp only [prfOracleOn, hvalid encStar rnStar hencLen hrnLen, ↓reduceIte,
    htake encStar rnStar hencLen hrnLen]
  congr 1
  · congr 2
    funext req
    dsimp only [respBindingPrfHandler, ohttpRespBindingCrossOracle]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      simp [runWith_norm, hvalid _ _ hcond.1.1.1 hcond.1.1.2,
        htake _ _ hcond.1.1.1 hcond.1.1.2]
    · simp [runWith_norm]
  · funext out
    cases out with
    | none => simp [runWith_norm]
    | some cand =>
      by_cases hcond : cand.rn.length == rnLen n &&
          (cand.rn, cand.ct) != (rnStar, (aead n).encrypt ((respKdf sec (encStar ++ rnStar)).take
            (keyLen n)) (honestResp n) [] ((respKdf sec (encStar ++ rnStar)).drop (keyLen n)))
      · have hcond' := hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond'
        simp [hcond, runWith_norm, hvalid _ _ hencLen hcond'.1,
          htake _ _ hencLen hcond'.1]
      · simp [hcond, runWith_norm]

private theorem lazyAsymCross_cache_inv
    {encLen rnLen keyLen nonceLen : ℕ → ℕ}
    {aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validResp : ℕ → List Bool → Bool} {n : ℕ} {encStar : List Bool}
    (hencLen : encStar.length = encLen n)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n)
    (a : List Bool) (cache' : List (List Bool × List Bool))
    (hmem : (a, cache') ∈ (ProbComp.eval (lazyAsymCrossHandler encLen rnLen keyLen nonceLen
      aead validResp n encStar req cache)).support) :
    ∀ e ∈ cache', (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n := by
  dsimp only [lazyAsymCrossHandler] at hmem
  split_ifs at hmem with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    have hqe : (decOHTTPBindingQuery.decode req.2).enc.length = encLen n := hcond.1.1.1
    have hne : (decOHTTPBindingQuery.decode req.2).enc ≠ encStar := hcond.1.2
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, cachedRandomFunctionOracle,
      eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      BitString.eval_sampleList, pmf_norm] at hmem
    cases hcl : cache.lookup
        ((decOHTTPBindingQuery.decode req.2).enc ++ (decOHTTPBindingQuery.decode req.2).rn) with
    | some w =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem
      exact hinv
    | none =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem with ⟨kn, hkn, _, rfl⟩
      exact List.forall_mem_cons.mpr
        ⟨⟨fun rn => append_ne_of_prefix_ne (hqe.trans hencLen.symm) hne,
          BitString.length_of_mem_support_uniformList hkn⟩, hinv⟩
  · simp only [ProbComp.eval_pure] at hmem
    supp_cases hmem
    exact hinv

private theorem lazyAsymCross_handler_bisim
    {encLen rnLen keyLen nonceLen : ℕ → ℕ}
    {aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validResp : ℕ → List Bool → Bool} {n : ℕ} {encStar rnStar knStar : List Bool}
    (hencLen : encStar.length = encLen n)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n) :
    (ProbComp.eval (lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp n encStar
      req cache)).map (fun p => (p.1, p.2 ++ [(encStar ++ rnStar, knStar)])) =
    ProbOracleComp.runWith
      (fun r s => cachedDistOracle (ohttpSaltValid encLen rnLen n)
        (BitString.uniformList (keyLen n + nonceLen n)) r.2 s)
      (respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp n encStar req)
      (cache ++ [(encStar ++ rnStar, knStar)]) := by
  dsimp only [lazyAsymCrossHandler, respBindingPrfHandler]
  rcases hq : decOHTTPBindingQuery.decode req.2 with ⟨qe, qr, qm⟩
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    have hqe : qe.length = encLen n := hcond.1.1.1
    have hqr : qr.length = rnLen n := hcond.1.1.2
    have hne : qe ≠ encStar := hcond.1.2
    have hval : ohttpSaltValid encLen rnLen n (qe ++ qr) = true := by
      simp [ohttpSaltValid, hqe, hqr]
    have hsaltNe : (qe ++ qr == encStar ++ rnStar) = false :=
      beq_eq_false_iff_ne.mpr (append_ne_of_prefix_ne (hqe.trans hencLen.symm) hne)
    simp only [runWith_norm, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
      cachedDistOracle, hval, ↓reduceIte, Cslib.memoize, BitString.eval_sampleList,
      List.lookup_append, List.lookup, hsaltNe, Option.or_none, pmf_norm]
    cases hcl : cache.lookup (qe ++ qr) with
    | some w =>
      have hlen := (hinv _ (List.mem_of_lookup_eq_some hcl)).2
      simp [List.take_of_length_le hlen.le]
    | none =>
      simp only [pmf_norm, List.cons_append]
      refine PMF.bind_congr_on_support _ _ _ fun kn hkn => ?_
      rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hkn).le]
  · simp [runWith_norm]

private theorem eval_ohttpRespBindingPrfIdeal
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn (ohttpSaltValid encLen rnLen)
        (fun m => keyLen m + nonceLen m)
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n) =
      (BitString.uniformList (encLen n)).bind fun encStar =>
      (BitString.uniformList (rnLen n)).bind fun rnStar =>
      (BitString.uniformList (keyLen n)).bind fun kStar =>
      (BitString.uniformList (nonceLen n)).bind fun nStar =>
      let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
      (ProbComp.eval (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
        n encStar rnStar ctHonest)).bind fun out =>
      match out with
      | none => PMF.pure false
      | some cand =>
        if cand.rn.length == rnLen n && (cand.rn, cand.ct) != (rnStar, ctHonest) then
          if cand.rn == rnStar then
            PMF.pure ((aead n).decrypt kStar cand.ct [] nStar).isSome
          else
            (BitString.uniformList (keyLen n)).bind fun kC =>
            (BitString.uniformList (nonceLen n)).bind fun nC =>
              PMF.pure ((aead n).decrypt kC cand.ct [] nC).isSome
        else
          PMF.pure false := by
  simp only [prfIdealGameOn, ohttpRespBindingToPrfRed, runLazyAsymCross,
    ProbOracleComp.eval_run_interpret_eq_runWith, cachedRandomFunctionOracle,
    eval_cachedSamplerOracle, BitString.eval_sampleList, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun encStar henc =>
    PMF.bind_congr_on_support _ _ _ fun rnStar hrn => ?_
  have hencLen := BitString.length_of_mem_support_uniformList henc
  have hrnLen := BitString.length_of_mem_support_uniformList hrn
  have hvalStar : ohttpSaltValid encLen rnLen n (encStar ++ rnStar) = true := by
    simp [ohttpSaltValid, hencLen, hrnLen]
  simp only [cachedDistOracle, hvalStar, ↓reduceIte, Cslib.memoize, List.lookup_nil, pmf_norm]
  conv_lhs => arg 1; rw [BitString.uniformList_add (keyLen n) (nonceLen n)]
  rw [PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun kStar hkStar => ?_
  rw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun nStar hnStar => ?_
  have hkLen := BitString.length_of_mem_support_uniformList hkStar
  have hnLen := BitString.length_of_mem_support_uniformList hnStar
  have htakeStar : List.take (keyLen n + nonceLen n) (kStar ++ nStar) = kStar ++ nStar :=
    List.take_of_length_le (by simp [hkLen, hnLen])
  have htk : (kStar ++ nStar).take (keyLen n) = kStar := by rw [← hkLen, List.take_left]
  have hdn : (kStar ++ nStar).drop (keyLen n) = nStar := by rw [← hkLen, List.drop_left]
  simp only [Function.comp_def, htakeStar, htk, hdn]
  set ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
  set inv : List (List Bool × List Bool) → Prop :=
    fun c => ∀ e ∈ c, (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n
  have hbisim := ProbOracleComp.runWith_map_state_of_invariant
    (fun req c => ProbComp.eval (lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead
      validResp n encStar req c))
    (fun req c => ProbOracleComp.runWith
      (fun r s => cachedDistOracle (ohttpSaltValid encLen rnLen n)
        (BitString.uniformList (keyLen n + nonceLen n)) r.2 s)
      (respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp n encStar req) c)
    (fun c => c ++ [(encStar ++ rnStar, kStar ++ nStar)]) inv
    (lazyAsymCross_cache_inv hencLen)
    (lazyAsymCross_handler_bisim hencLen)
    (A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest))) []
    (by simp [inv])
  simp only [List.nil_append, cachedDistOracle, Cslib.memoize, PMF.monad_pure_eq_pure,
    PMF.monad_bind_eq_bind] at hbisim
  rw [← hbisim, PMF.bind_map, ProbOracleComp.eval_runState]
  simp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
  have hresInv : inv res.2 := ProbOracleComp.runWith_invariant _ inv
    (lazyAsymCross_cache_inv hencLen) _ [] (by simp [inv]) res.1 res.2 hres
  cases hcand : res.1 with
  | none => simp [runWith_norm, pmf_norm]
  | some cand =>
    dsimp only
    split_ifs with hcond hSame
    · have hnoneStar := List.lookup_eq_none_of_forall_ne fun e he => (hresInv e he).1 rnStar
      simp only [runWith_norm, eq_of_beq hSame, hvalStar, ↓reduceIte, List.lookup_append,
        hnoneStar, List.lookup, beq_self_eq_true, Option.none_or, htakeStar, htk, hdn, pmf_norm]
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      have hvalC : ohttpSaltValid encLen rnLen n (encStar ++ cand.rn) = true := by
        simp [ohttpSaltValid, hencLen, hcond.1]
      have hnone := List.lookup_eq_none_of_forall_ne fun e he => (hresInv e he).1 cand.rn
      have hneRn : cand.rn ≠ rnStar := fun h => hSame (beq_iff_eq.mpr h)
      have hsaltNe : (encStar ++ cand.rn == encStar ++ rnStar) = false :=
        beq_eq_false_iff_ne.mpr fun h => hneRn (List.append_cancel_left h)
      simp only [runWith_norm, hvalC, ↓reduceIte, List.lookup_append, hnone, List.lookup, hsaltNe,
        Option.none_or, pmf_norm]
      rw [BitString.uniformList_add (keyLen n) (nonceLen n), PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun kC hkC => ?_
      rw [PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun nC hnC => ?_
      have hkCLen := BitString.length_of_mem_support_uniformList hkC
      have hnCLen := BitString.length_of_mem_support_uniformList hnC
      have htakeC : List.take (keyLen n + nonceLen n) (kC ++ nC) = kC ++ nC :=
        List.take_of_length_le (by simp [hkCLen, hnCLen])
      have htkC : (kC ++ nC).take (keyLen n) = kC := by rw [← hkCLen, List.take_left]
      have hdnC : (kC ++ nC).drop (keyLen n) = nC := by rw [← hkCLen, List.drop_left]
      simp [htakeC, htkC, hdnC]
    · simp [runWith_norm, pmf_norm]

private theorem eval_ohttpRespBindingSameCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (hHonestValid : ∀ n, validResp n (honestResp n) = true)
    (hCtCap : ∀ n k, k.length = keyLen n → ∀ r, r.length = nonceLen n →
      ((aead n).encrypt k (honestResp n) [] r).length ≤ ctCap n)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A
          n [])) =
      (BitString.uniformList (encLen n)).bind fun encStar =>
      (BitString.uniformList (rnLen n)).bind fun rnStar =>
      (BitString.uniformList (keyLen n)).bind fun kStar =>
      (BitString.uniformList (nonceLen n)).bind fun nStar =>
      let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
      (ProbComp.eval (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
        n encStar rnStar ctHonest)).bind fun out =>
      PMF.pure (match out with
        | none => false
        | some cand =>
          cand.rn.length == rnLen n && cand.rn == rnStar && cand.ct != ctHonest &&
            ((aead n).decrypt kStar cand.ct [] nStar).isSome) := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpRespBindingSameCiRed, BitString.eval_sampleList, runWith_norm, pmf_norm]
  pmf_swap with encStar rnStar
  peel_binds kStar nStar
  have hkLen := BitString.length_of_mem_support_uniformList kStar_mem
  have hnLen := BitString.length_of_mem_support_uniformList nStar_mem
  have hdecQ : encQueryCodec.decodeQuery
      ((), encEncQuery encBits encBits encBits ⟨honestResp n, [], nStar⟩) =
      some ⟨honestResp n, [], nStar⟩ := by
    rw [encQueryCodec.decodeQuery_eq_some_iff]; rfl
  rw [encQueryCodec.functionOracle_stateT_of_some _ hdecQ]
  have htake : List.take (ctCap n + 1)
      (encSilentOption encBits (some ((aead n).encrypt kStar (honestResp n) [] nStar))) =
      encSilentOption encBits (some ((aead n).encrypt kStar (honestResp n) [] nStar)) :=
    take_encSilentOption_of_le encBits
      (fun _ h => by cases h; exact hCtCap n kStar hkLen nStar hnLen)
  simp only [NonceCipher.intCtxtOracle, hHonestValid n, hnLen, beq_self_eq_true,
    List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, encQueryCodec,
    pmf_norm, htake, (Decoder.option Decoder.bits).decode_enc, runWith_norm]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  cases out with
  | none => simp [runWith_norm]
  | some cand =>
    by_cases h1 : cand.rn.length == rnLen n && cand.rn == rnStar &&
        cand.ct != (aead n).encrypt kStar (honestResp n) [] nStar
    · have h1' := h1
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1'
      have hnotMem : (⟨cand.ct, [], nStar⟩ : Forgery (List Bool) (List Bool) (List Bool)) ∉
          [⟨(aead n).encrypt kStar (honestResp n) [] nStar, [], nStar⟩] := by
        simp [h1'.2]
      simp [h1, hnLen, hnotMem, runWith_norm]
    · simp [h1, runWith_norm]

private theorem eval_ohttpRespBindingFreshCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A
          n [])) =
      (BitString.uniformList (encLen n)).bind fun encStar =>
      (BitString.uniformList (rnLen n)).bind fun rnStar =>
      (BitString.uniformList (keyLen n)).bind fun kStar =>
      (BitString.uniformList (nonceLen n)).bind fun nStar =>
      let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
      (ProbComp.eval (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
        n encStar rnStar ctHonest)).bind fun out =>
      match out with
      | none => PMF.pure false
      | some cand =>
        if cand.rn.length == rnLen n && cand.rn != rnStar then
          (BitString.uniformList (keyLen n)).bind fun kC =>
          (BitString.uniformList (nonceLen n)).bind fun nC =>
            PMF.pure ((aead n).decrypt kC cand.ct [] nC).isSome
        else
          PMF.pure false := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpRespBindingFreshCiRed, BitString.eval_sampleList, runWith_norm, pmf_norm]
  rw [PMF.bind_comm (BitString.uniformList (keyLen n))]
  refine congrArg (PMF.bind _) (funext fun encStar => ?_)
  rw [PMF.bind_comm (BitString.uniformList (keyLen n))]
  refine congrArg (PMF.bind _) (funext fun rnStar => ?_)
  rw [PMF.bind_comm (BitString.uniformList (keyLen n))]
  refine congrArg (PMF.bind _) (funext fun kStar => ?_)
  rw [PMF.bind_comm (BitString.uniformList (keyLen n))]
  refine congrArg (PMF.bind _) (funext fun nStar => ?_)
  rw [PMF.bind_comm (BitString.uniformList (keyLen n))]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  cases out with
  | none => simp [PMF.bind_const]
  | some cand =>
    by_cases h1 : cand.rn.length == rnLen n && cand.rn != rnStar
    · simp only [h1, ↓reduceIte, BitString.eval_sampleList, runWith_norm, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun kC =>
        PMF.bind_congr_on_support _ _ _ fun nC hnC => ?_)
      simp [BitString.length_of_mem_support_uniformList hnC]
    · simp [h1, PMF.bind_const]

private theorem succProb_respBindingPrfIdeal_le
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (hHonestValid : ∀ n, validResp n (honestResp n) = true)
    (hCtCap : ∀ n k, k.length = keyLen n → ∀ r, r.length = nonceLen n →
      ((aead n).encrypt k (honestResp n) [] r).length ≤ ctCap n)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGameOn (ohttpSaltValid encLen rnLen)
        (fun m => keyLen m + nonceLen m)
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n)) ≤
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A
          n []))) +
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A
          n []))) := by
  rw [eval_ohttpRespBindingPrfIdeal encLen rnLen keyLen nonceLen aead validResp honestResp A n,
    eval_ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap
      hHonestValid hCtCap A n,
    eval_ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A n]
  refine Game.succProbability_bind_le_add_on_support _ fun encStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun rnStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun kStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun nStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun out _ => ?_
  cases out with
  | none => simp
  | some cand =>
    by_cases hlen : cand.rn.length == rnLen n
    · by_cases hEq : (cand.rn, cand.ct) != (rnStar, (aead n).encrypt kStar (honestResp n) [] nStar)
      · by_cases hSame : cand.rn == rnStar
        · have hneCt : (cand.ct != (aead n).encrypt kStar (honestResp n) [] nStar) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro hc
            have hpair :
                (cand.rn, cand.ct) = (rnStar, (aead n).encrypt kStar (honestResp n) [] nStar) :=
              Prod.ext (eq_of_beq hSame) hc
            simp [hpair] at hEq
          simp [hlen, hEq, hSame, hneCt]
        · have hneRn : (cand.rn != rnStar) = true := by simp [bne, hSame]
          simp [hlen, hEq, hSame, hneRn, Game.succProbability_pure_false]
      · simp [hlen, hEq, Game.succProbability_pure_false]
    · simp [hlen, Game.succProbability_pure_false]

/-- **Strict oracle-PPT certificate for `ohttpRespBindingToPrfRed`.** -/
theorem isOraclePPT_ohttpRespBindingToPrfRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPT encBool
      (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall (encProd encUnary encBits) encUnit)
      encBits
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp p.1.1 p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold respBindingPrfHandler
    realize_ppt
  have hRun : IsOraclePPTOn
      (encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp p.1.1.1 p.1.1.2))
          (A p.1.1.1 (encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2)))) :=
    hA.interpret_preprocess_open
      (input := encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (operationEncoding := encUnit)
      (prepare := fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        (p.1.1.1, encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2)))
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : (((ℕ × List Bool) × List Bool) × List Bool) × (Unit × List Bool) =>
          ((p.1.1.1.1, p.1.1.1.2), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold ohttpRespBindingToPrfRed
  realize_ppt

private theorem isPPTOn_runLazyAsymCross
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsPPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
          p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hKeyPoly := hKeyLen.polyBounded
  have hNoncePoly := hNonceLen.polyBounded
  have hHandler : IsPPTOn
      (encHandlerCall (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnit
        (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ =>
        lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp
          caller.1.1.1 caller.1.1.2 req cache) := by
    dsimp only [encHandlerCall]
    unfold lazyAsymCrossHandler cachedRandomFunctionOracle
    realize_ppt
  have hRun : IsPPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (encProd (encSilentOption encOHTTPBindingForgery) (encList (encProd encBits encBits)))
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        ((A p.1.1.1 (encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2))).runState
          (lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp
            p.1.1.1 p.1.1.2)).run []) := by
    refine hA.run_interpret_preprocess_of_cons_le
      (input := encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (operationEncoding := encUnit) (entryEncoding := encProd encBits encBits)
      (handler := fun p req cache =>
        lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp p.1.1.1 p.1.1.2 req cache)
      (prepare := fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        (p.1.1.1, encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2)))
      (entryBound := fun p w => 4 * w.length + 2 + (keyLen p.1.1.1 + nonceLen p.1.1.1))
      (by realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro p req cache result hres
    dsimp only [lazyAsymCrossHandler] at hres
    split_ifs at hres with hcond
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hres
      supp_cases hres with ⟨res, hmemC, rfl⟩
      rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
      · exact Or.inl heq
      · simp only [cachedRandomFunctionOracle, eval_cachedSamplerOracle, cachedDistOracle,
          ↓reduceIte, Cslib.memoize, hfresh, BitString.eval_sampleList, pmf_norm] at hmemC
        supp_cases hmemC with ⟨kn, hkn, rfl⟩
        set q := decOHTTPBindingQuery.decode req.2
        refine Or.inr ⟨(q.enc ++ q.rn, kn), rfl, ?_⟩
        have hqEnc : q.enc.length ≤ req.2.length := Cslib.Encoding.length_undelimit_le _
        have hqRn : q.rn.length ≤ req.2.length :=
          (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
        have hknLen : kn.length = keyLen p.1.1.1 + nonceLen p.1.1.1 :=
          BitString.length_of_mem_support_uniformList hkn
        enc_len [hqEnc, hqRn, hknLen]
    · supp_cases hres
      exact Or.inl rfl
  unfold runLazyAsymCross
  exact hRun.map (.fst (encSilentOption encOHTTPBindingForgery) _)

/-- **Strict oracle-PPT certificate for `ohttpRespBindingSameCiRed`.** -/
theorem isOraclePPT_ohttpRespBindingSameCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap
        A) := by
  have hLazy := isPPTOn_runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
    hEncLen hRnLen hKeyLen hNonceLen hEnc hValidResp hA
  unfold ohttpRespBindingSameCiRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpRespBindingFreshCiRed`.** -/
theorem isOraclePPT_ohttpRespBindingFreshCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A) := by
  have hLazy := isPPTOn_runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
    hEncLen hRnLen hKeyLen hNonceLen hEnc hValidResp hA
  unfold ohttpRespBindingFreshCiRed
  realize_ppt

/-- **Asymptotic OHTTP Request-Response Binding from `PseudorandomFunctionOn` and
`NonceCipher.CiphertextIntegrity`:** when the response HKDF `respKdf` is a domain-restricted PRF on
`salt = enc ++ rn` and `aead` satisfies `CiphertextIntegrity`, every uniform strict oracle-PPT
adversary has negligible probability of forging a cross-request or tampered response in
`ohttpRespBindingGame`. -/
theorem ohttpRespBinding_negligible_of_prf_intCtxt
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hCtCapPoly : ComputableInPolyTime ctCap encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hHonestValid : ∀ n, validResp n (honestResp n) = true)
    (hCtCap : ∀ n k, k.length = keyLen n → ∀ r, r.length = nonceLen n →
      ((aead n).encrypt k (honestResp n) [] r).length ≤ ctCap n)
    (hPRF : PseudorandomFunctionOn (ohttpSaltValid encLen rnLen)
      (fun n => keyLen n + nonceLen n) respKdf)
    (hCI : CiphertextIntegrity aead (fun n => BitString.sampleList (keyLen n))
      validResp (fun n r => r.length == nonceLen n))
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame encLen rnLen keyLen respKdf aead validResp honestResp A n))) := by
  have hPrfNeg := hPRF.secure
    (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A)
    (isOraclePPT_ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A
      hEncLen hRnLen hKeyLen hNonceLen hEnc hDec hValidResp hHonestResp hA)
  have hSameNeg := hCI.negligible
    (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A)
    (isOraclePPT_ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp
      ctCap A hEncLen hRnLen hKeyLen hNonceLen hCtCapPoly hEnc hValidResp hHonestResp hA)
  have hFreshNeg := hCI.negligible
    (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A)
    (isOraclePPT_ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp
      A hEncLen hRnLen hKeyLen hNonceLen hEnc hValidResp hHonestResp hA)
  have hBound (n : ℕ) : Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame encLen rnLen keyLen respKdf aead validResp honestResp A n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGameOn (ohttpSaltValid encLen rnLen) respKdf
          (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n))
        (ProbComp.eval (prfIdealGameOn (ohttpSaltValid encLen rnLen)
          (fun m => keyLen m + nonceLen m)
          (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n)) +
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A
          n []))) +
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A
          n []))) := by
    rw [← eval_ohttpRespBindingToPrfRed_real encLen rnLen keyLen nonceLen respKdf hPRF.length_eq
      aead validResp honestResp A n]
    have hStep1 := Game.succProbability_le_add_of_advantage_le
      (g₀ := ProbComp.eval (prfRealGameOn (ohttpSaltValid encLen rnLen) respKdf
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n))
      (g₁ := ProbComp.eval (prfIdealGameOn (ohttpSaltValid encLen rnLen)
        (fun m => keyLen m + nonceLen m)
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n))
      le_rfl
    have hStep2 := succProb_respBindingPrfIdeal_le encLen rnLen keyLen nonceLen aead validResp
      honestResp ctCap hHonestValid hCtCap A n
    exact (hStep1.trans (add_le_add hStep2 le_rfl)).trans_eq (by ring)
  negligible using hBound

/-! ### 5. Defensive Missing-`enc`-in-Salt Counterexample -/

/-- Broken variant of `ohttpBindingCrossOracle` that omits `enc` from `salt` (`salt := q.rn`
instead of `encProd encBits encBits (q.enc, q.rn)`). -/
@[expose] def ohttpBindingCrossOracleNoEncInSalt
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : List Bool → Bool) (expSec encStar : List Bool)
    (req : Unit × List Bool) : List Bool :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc != encStar && validResp q.resp then
    let kn := respKdf expSec q.rn
    encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    []

/-- Broken Request-Response Binding experiment omitting `enc` from the response HKDF `salt`. -/
@[expose] noncomputable def ohttpBindingNoEncInSaltExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let expSec := expKs encOut.2 infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec rnStar
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpBindingCrossOracleNoEncInSalt respKdf aead validResp expSec encOut.1 req)
  match out with
  | none => return false
  | some cand =>
    if (cand.rn, cand.ct) == (rnStar, ctHonest) then
      return false
    else
      let kn := respKdf expSec cand.rn
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome

/-- Explicit 1-query cross-request splicing adversary: queries a distinct encapsulation
`enc' := true :: inp.encStar` with a fresh response nonce `rn' := true :: inp.rnStar` and valid
response `resp₀`, then replays the resulting `(rn', ct')` directly onto target `enc*`. -/
@[expose] def ohttpCrossRequestSpliceAdv (resp₀ : List Bool)
    (inp : OHTTPBindingInput) : FunctionOracleComp Unit (Option OHTTPBindingForgery) := do
  let rn' := true :: inp.rnStar
  let raw ← ProbOracleComp.query
    ((), encOHTTPBindingQuery ⟨true :: inp.encStar, rn', resp₀⟩)
  match (Decoder.option Decoder.bits).decode raw with
  | none => return none
  | some ct' => return some ⟨rn', ct'⟩

/-- **Defensive missing-`enc`-in-salt counterexample:** omitting `enc` from RFC 9458 Section 4.4's
response `salt = concat(enc, response_nonce)` completely breaks Request-Response Binding: for EVERY
KEM, exporter KDF, response KDF, and correct `NonceCipher`, `ohttpCrossRequestSpliceAdv` wins
`ohttpBindingNoEncInSaltExperiment` with exact probability `1`. -/
theorem ohttpBinding_broken_without_enc_in_salt
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hAeadCorr : aead.Correct) (sampleRN : ProbComp (List Bool))
    (validResp : List Bool → Bool) (infoStar honestResp resp₀ : List Bool)
    (hResp₀ : validResp resp₀ = true) :
    Game.succProbability (ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment E expKs respKdf aead sampleRN validResp
        infoStar honestResp (ohttpCrossRequestSpliceAdv resp₀))) = 1 := by
  have heval : ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment E expKs respKdf aead sampleRN validResp
        infoStar honestResp (ohttpCrossRequestSpliceAdv resp₀)) = PMF.pure true := by
    simp only [ohttpBindingNoEncInSaltExperiment, ohttpCrossRequestSpliceAdv,
      ohttpBindingCrossOracleNoEncInSalt, decOHTTPBindingQuery.decode_enc, runWith_norm, pmf_norm]
    trans ((ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval (E.encaps keys.1)).bind fun _ =>
        (ProbComp.eval sampleRN).bind fun _ => PMF.pure true)
    · refine congrArg (PMF.bind _) (funext fun keys =>
        congrArg (PMF.bind _) (funext fun encOut =>
          congrArg (PMF.bind _) (funext fun rnStar => ?_)))
      have hneEnc : (true :: encOut.1 != encOut.1) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        have := congrArg List.length h
        simp at this
      have hneRn : true :: rnStar ≠ rnStar := fun h => by
        have := congrArg List.length h
        simp at this
      have hpairNe : ((true :: rnStar,
          aead.encrypt (respKdf (expKs encOut.2 infoStar) (true :: rnStar)).1 resp₀ []
            (respKdf (expKs encOut.2 infoStar) (true :: rnStar)).2) ==
          (rnStar, aead.encrypt (respKdf (expKs encOut.2 infoStar) rnStar).1 honestResp []
            (respKdf (expKs encOut.2 infoStar) rnStar).2)) = false :=
        beq_eq_false_iff_ne.mpr fun h => hneRn (congrArg Prod.fst h)
      simp only [hneEnc, hResp₀, Bool.and_self, ↓reduceIte,
        (Decoder.option Decoder.bits).decode_enc, runWith_norm, pmf_norm, hpairNe,
        Bool.false_eq_true]
      rw [hAeadCorr _ _ _ _]
      rfl
    · simp only [PMF.bind_const]
  rw [heval, Game.succProbability_pure_true]

end Cslib.Crypto.Protocols.OHTTP
