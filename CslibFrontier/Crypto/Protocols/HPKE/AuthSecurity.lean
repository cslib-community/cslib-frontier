/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# RFC 9180 HPKE Auth-Mode Insider-`IND-CCA2` and Sender Authentication

This module builds on `CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity` to formalize concrete
game-hop security bounds and strict-PPT / strict oracle-PPT reduction efficiency certificates for
Auth-mode Hybrid Public Key Encryption (RFC 9180, Section 6.2; Alwen, Blanchet, Hauck, Kiltz,
Lipp, and Riepel, EUROCRYPT 2021, Sections 3 and 6):

1. **Auth-mode Insider-`IND-CCA2` (`hpkeAuth_indCca2_adv_le`):** defines `AuthKEM`, embeds it
   into `AuthKEM.toEffectiveKEM`, and reduces Insider-CCA2 (where the adversary receives the
   sender secret key `skS` and queries `OpenAuth` under arbitrary `pkS'`) directly to
   `hpkeBase_indCca2_adv_le`, certifying every adapter and reduction with `IsPPTOn`/`IsOraclePPTOn`.
2. **Auth-mode Outsider Sender Authentication (`hpkeAuth_senderAuth_adv_le`):** bounds outsider
   ciphertext forgery probability (covering both `enc_f = enc*` and `enc_f ≠ enc*`) by Auth-KEM
   Outsider-Auth, two KDF-PRF hops, one-time AEAD `INT-CTXT`, and fresh-key AEAD `INT-CTXT`, with
   direct strict-PPT / oracle-PPT certificates for all six reductions.

## Main definitions

* `Cslib.Crypto.Protocols.HPKE.AuthKEM`, `Cslib.Crypto.Protocols.HPKE.AuthKEM.Correct`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEM.toEffectiveKEM`: word-level authenticated KEM and its
  effective plain-KEM embedding.
* `Cslib.Crypto.Protocols.HPKE.HPKEAuthPub`, `Cslib.Crypto.Protocols.HPKE.HPKEAuthQuery`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEMChallenge`, `Cslib.Crypto.Protocols.HPKE.HPKEAuthCCAAdv`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthIndCca2Exp`,
  `Cslib.Crypto.Protocols.HPKE.authKemInsiderCcaExp`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthToBaseAdv`, `Cslib.Crypto.Protocols.HPKE.hpkeAuthKemRed`:
  Auth-mode Insider-CCA2 experiments and reductions.
* `Cslib.Crypto.Protocols.HPKE.HPKEAuthSenderChoice`,
  `Cslib.Crypto.Protocols.HPKE.HPKEAuthSenderAdv`,
  `Cslib.Crypto.Protocols.HPKE.AuthKEMOutsiderChallenge`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAuthExp`,
  `Cslib.Crypto.Protocols.HPKE.authKemOutsiderAuthExp`,
  `Cslib.Crypto.Protocols.HPKE.AEADIntCtxtAdv`, `Cslib.Crypto.Protocols.HPKE.aeadIntCtxtExp`,
  `Cslib.Crypto.Protocols.HPKE.aeadFreshIntCtxtExp`: Auth-mode sender authentication experiments.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKemRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKdfRedSame`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderKdfRedFresh`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedSame`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedDiffInfo`,
  `Cslib.Crypto.Protocols.HPKE.hpkeAuthSenderAeadRedFreshEnc`: explicit sender-auth reductions.

## Main results

* `Cslib.Crypto.Protocols.HPKE.AuthKEM.toEffectiveKEM_correct`: correctness preservation.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuth_indCca2_adv_le`: concrete Auth-mode Insider-`IND-CCA2`
  security bound.
* `Cslib.Crypto.Protocols.HPKE.hpkeAuth_senderAuth_adv_le`: concrete Auth-mode sender
  authentication (`INT-CTXT`) security bound.
* `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthKemRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKemRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKdfRedSame`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeAuthSenderKdfRedFresh`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedSame_choose`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedSame_forge`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedDiffInfo`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeAuthSenderAeadRedFreshEnc`: direct strict-PPT /
  oracle-PPT certificates for every Auth-mode reduction.

## References

* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Section 6.2.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, and D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021, Sections 3 and 6.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 3.1, 9.5, and 12.7.
-/

public section

namespace Cslib.Crypto.Protocols.HPKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Auth-mode HPKE Insider-`IND-CCA2` (`hpkeAuth_indCca2_adv_le`) -/

/-- Word-level Authenticated KEM (`AuthKEM`, Alwen et al., EUROCRYPT 2021, §3.1): `keyGen` samples
a `(pk, sk)` pair; `authEncap pkR skS` encapsulates to recipient `pkR` authenticated by sender
`skS`; `authDecap enc skR pkS` decapsulates for recipient `skR` verifying sender `pkS`. -/
structure AuthKEM where
  /-- Key generation producing `(pk, sk)`. -/
  keyGen : ProbComp (List Bool × List Bool)
  /-- Authenticated encapsulation `authEncap pkR skS → (enc, ss)`. -/
  authEncap : List Bool → List Bool → ProbComp (List Bool × List Bool)
  /-- Authenticated decapsulation `authDecap enc skR pkS → Option ss`. -/
  authDecap : List Bool → List Bool → List Bool → Option (List Bool)

/-- Correctness of an `AuthKEM`: decapsulating any supported `authEncap kr.1 ks.2` output under
`(kr.2, ks.1)` recovers the exact shared secret. -/
@[expose] def AuthKEM.Correct (K : AuthKEM) : Prop :=
  ∀ kr ∈ (ProbComp.eval K.keyGen).support,
    ∀ ks ∈ (ProbComp.eval K.keyGen).support,
      ∀ out ∈ (ProbComp.eval (K.authEncap kr.1 ks.2)).support,
        K.authDecap out.1 kr.2 ks.1 = some out.2

/-- Public/insider key bundle `(pkR, pkS, skS)` given to an Auth-mode Insider-CCA2 adversary. -/
structure HPKEAuthPub where
  /-- Recipient public key `pkR`. -/
  pkR : List Bool
  /-- Honest sender public key `pkS`. -/
  pkS : List Bool
  /-- Honest sender secret key `skS` (corrupted / revealed in Insider-CCA2). -/
  skS : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `HPKEAuthPub`. -/
enc_structure encHPKEAuthPub : HPKEAuthPub where
  pkR : encBits, pkS : encBits, skS : encBits

/-- Unpack a bit string encoded by `encHPKEAuthPub`. -/
@[expose] def unpackHPKEAuthPub (w : List Bool) : HPKEAuthPub :=
  let pkR := undelimit w
  let r₁ := dropDelimited w
  ⟨pkR, undelimit r₁, dropDelimited r₁⟩

/-- `unpackHPKEAuthPub` left-inverts `encHPKEAuthPub`. -/
theorem unpackHPKEAuthPub_enc (p : HPKEAuthPub) :
    unpackHPKEAuthPub (encHPKEAuthPub p) = p := by
  cases p
  simp [unpackHPKEAuthPub, encHPKEAuthPub_apply, encProd_apply, encBits_apply]

/-- `unpackHPKEAuthPub` is computable in polynomial time. -/
@[fun_prop]
theorem unpackHPKEAuthPub_polyTime :
    ComputableInPolyTime unpackHPKEAuthPub encBits encHPKEAuthPub := by
  have hU : ComputableInPolyTime undelimit encBits encBits := unpackPairBits_polyTime.fst'
  have hD : ComputableInPolyTime dropDelimited encBits encBits := unpackPairBits_polyTime.snd'
  change ComputableInPolyTime
    (fun w => HPKEAuthPub.mk (undelimit w) (undelimit (dropDelimited w))
      (dropDelimited (dropDelimited w))) encBits encHPKEAuthPub
  realize_ppt

/-- Decryption oracle query `(pkS, enc, info, aad, ct)` in Auth-mode HPKE `IND-CCA2`. -/
structure HPKEAuthQuery where
  /-- Claimed sender public key `pkS'`. -/
  pkS : List Bool
  /-- Encapsulated ciphertext `enc`. -/
  enc : List Bool
  /-- Application context `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `HPKEAuthQuery`. -/
enc_structure encHPKEAuthQuery : HPKEAuthQuery where
  pkS : encBits, enc : encBits, info : encBits, aad : encBits, ct : encBits

/-- Unpack a bit string encoded by `encHPKEAuthQuery`. -/
@[expose] def unpackHPKEAuthQuery (w : List Bool) : HPKEAuthQuery :=
  let pkS := undelimit w
  let r₁ := dropDelimited w
  let enc := undelimit r₁
  let r₂ := dropDelimited r₁
  let info := undelimit r₂
  let r₃ := dropDelimited r₂
  ⟨pkS, enc, info, undelimit r₃, dropDelimited r₃⟩

/-- `unpackHPKEAuthQuery` is computable in polynomial time. -/
@[fun_prop]
theorem unpackHPKEAuthQuery_polyTime :
    ComputableInPolyTime unpackHPKEAuthQuery encBits encHPKEAuthQuery := by
  have hU : ComputableInPolyTime undelimit encBits encBits := unpackPairBits_polyTime.fst'
  have hD : ComputableInPolyTime dropDelimited encBits encBits := unpackPairBits_polyTime.snd'
  have hD2 : ComputableInPolyTime (fun w => dropDelimited (dropDelimited w)) encBits encBits :=
    hD.comp hD
  have hD3 : ComputableInPolyTime
      (fun w => dropDelimited (dropDelimited (dropDelimited w))) encBits encBits :=
    hD.comp hD2
  change ComputableInPolyTime (fun w => HPKEAuthQuery.mk (undelimit w)
      (undelimit (dropDelimited w)) (undelimit (dropDelimited (dropDelimited w)))
      (undelimit (dropDelimited (dropDelimited (dropDelimited w))))
      (dropDelimited (dropDelimited (dropDelimited (dropDelimited w))))) encBits encHPKEAuthQuery
  realize_ppt

/-- Insider-CCA2 challenge bundle `(pkR, pkS, skS, enc*, ss_chal)` for an `AuthKEM`. -/
structure AuthKEMChallenge where
  /-- Recipient public key `pkR`. -/
  pkR : List Bool
  /-- Sender public key `pkS`. -/
  pkS : List Bool
  /-- Sender secret key `skS` (given to the insider adversary). -/
  skS : List Bool
  /-- Challenge encapsulation `enc*`. -/
  enc : List Bool
  /-- Real or random shared secret `ss_chal`. -/
  ss : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `AuthKEMChallenge`. -/
enc_structure encAuthKEMChallenge : AuthKEMChallenge where
  pkR : encBits, pkS : encBits, skS : encBits, enc : encBits, ss : encBits

/-- Two-stage Auth-mode Insider-CCA2 adversary for single-shot HPKE. -/
structure HPKEAuthCCAAdv where
  /-- Phase 1: given `(pkR, pkS, skS)`, query `OpenAuth` and emit `HPKEBaseChoice`. -/
  choose : HPKEAuthPub → FunctionOracleComp Unit HPKEBaseChoice
  /-- Phase 2: given `(state, enc*, ct*)`, query `OpenAuth` (excluding the challenge) and guess. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Embed an `AuthKEM` as a plain word-level `KEM` whose effective public key bundles
`(pkR, pkS, skS)` and whose effective ciphertext bundles `(pkS', enc')`. -/
@[expose] noncomputable def AuthKEM.toEffectiveKEM (K : AuthKEM) :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := do
    let kr ← K.keyGen
    let ks ← K.keyGen
    return (encHPKEAuthPub ⟨kr.1, ks.1, ks.2⟩, kr.2)
  encaps pkEff :=
    let pub := unpackHPKEAuthPub pkEff
    (fun p => (encProd encBits encBits (pub.pkS, p.1), p.2)) <$> K.authEncap pub.pkR pub.skS
  decaps skR ctEff :=
    let p := unpackPairBits ctEff
    K.authDecap p.2 skR p.1

/-- `AuthKEM.Correct` implies `K.toEffectiveKEM.Correct`. -/
theorem AuthKEM.toEffectiveKEM_correct {K : AuthKEM} (hCorr : K.Correct) :
    K.toEffectiveKEM.Correct := by
  intro keys hkeys out hout
  simp only [AuthKEM.toEffectiveKEM, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at hkeys hout
  obtain ⟨kr, hkr, ks, hks, rfl⟩ := hkeys
  simp only [unpackHPKEAuthPub_enc] at hout
  obtain ⟨p, hp, rfl⟩ := hout
  simp only [AuthKEM.toEffectiveKEM, unpackPairBits_enc]
  exact hCorr kr hkr ks hks p hp

/-- Strict-PPT certificate for `AuthKEM.toEffectiveKEM.keyGen`. -/
theorem isPPTOn_toEffectiveKEM_keyGen (K : AuthKEM)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen)) :
    IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.toEffectiveKEM.keyGen) := by
  unfold AuthKEM.toEffectiveKEM
  dsimp only
  realize_ppt

/-- Strict-PPT certificate for `AuthKEM.toEffectiveKEM.encaps`. -/
theorem isPPTOn_toEffectiveKEM_encaps (K : AuthKEM)
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2)) :
    IsPPTOn encBits (encProd encBits encBits) K.toEffectiveKEM.encaps := by
  unfold AuthKEM.toEffectiveKEM
  dsimp only
  realize_ppt

/-- Polynomial-time certificate for `AuthKEM.toEffectiveKEM.decaps`. -/
theorem toEffectiveKEM_decaps_polyTime (K : AuthKEM)
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encBits) (encSilentOption encBits)) :
    ComputableInPolyTime (fun p : List Bool × List Bool => K.toEffectiveKEM.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
  unfold AuthKEM.toEffectiveKEM
  dsimp only
  realize_ppt

/-- Word-level Auth-mode `OpenAuth` evaluation on an unpacked query. -/
@[expose] def hpkeAuthOpenFn (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (skR : List Bool) (q : HPKEAuthQuery) : Option (List Bool) :=
  (K.authDecap q.enc skR q.pkS).bind fun ss =>
    let kn := ks ss q.info
    aead.decrypt kn.1 q.ct q.aad kn.2

/-- Stateless Phase-1 decryption oracle for Auth-mode HPKE Insider-CCA2. -/
@[expose] def hpkeAuthPhase1Oracle (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (skR : List Bool) (req : Unit × List Bool) : List Bool :=
  encSilentOption encBits (hpkeAuthOpenFn K ks aead skR (unpackHPKEAuthQuery req.2))

/-- Stateless Phase-2 decryption oracle for Auth-mode HPKE Insider-CCA2, rejecting the exact
challenge tuple `(pkS*, enc*, info*, aad*, ct*)`. -/
@[expose] def hpkeAuthPhase2Oracle (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (skR pkSStar encStar infoStar aadStar ctStar : List Bool) (req : Unit × List Bool) :
    List Bool :=
  let q := unpackHPKEAuthQuery req.2
  if q == ⟨pkSStar, encStar, infoStar, aadStar, ctStar⟩ then []
  else encSilentOption encBits (hpkeAuthOpenFn K ks aead skR q)

/-- **Auth-mode HPKE Insider-`IND-CCA2` experiment** (Alwen et al., EUROCRYPT 2021, §6.2):
the adversary receives `(pkR, pkS, skS)` (insider corruption of the sender key), queries
`OpenAuth` under arbitrary `pkS'`, receives `(enc*, ct*)` authenticated from `skS`, and guesses
`bit` without querying `(pkS, enc*, info*, aad*, ct*)`. -/
@[expose] noncomputable def hpkeAuthIndCca2Exp (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← (A.choose ⟨kr.1, ksKey.1, ksKey.2⟩).run fun req =>
    pure (hpkeAuthPhase1Oracle K ks aead kr.2 req)
  if valid choice.msg₀ choice.msg₁ then
    let encOut ← K.authEncap kr.1 ksKey.2
    let kn := ks encOut.2 choice.info
    let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (hpkeAuthPhase2Oracle K ks aead kr.2 ksKey.1 encOut.1 choice.info choice.aad ctStar req)
  else
    return false

/-- **Auth-KEM Insider-`IND-CCA` experiment** (Alwen et al., EUROCRYPT 2021, §3.2): reveals
`(pkR, pkS, skS, enc*, ss_chal)` and provides an `AuthDecap` oracle answering
`encProd encBits encBits (pkS', enc')` while rejecting `(pkS, enc*)`. -/
@[expose] noncomputable def authKemInsiderCcaExp (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (D : AuthKEMChallenge → FunctionOracleComp Unit Bool) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let encOut ← K.authEncap kr.1 ksKey.2
  let ssChal ← if bit then sampleSS else pure encOut.2
  (D ⟨kr.1, ksKey.1, ksKey.2, encOut.1, ssChal⟩).run fun req =>
    if req.2 == encProd encBits encBits (ksKey.1, encOut.1) then pure []
    else
      let p := unpackPairBits req.2
      pure (encSilentOption encBits (K.authDecap p.2 kr.2 p.1))

/-- Query-forwarding adapter translating an `HPKEAuthQuery` word into an effective `HPKEBaseQuery`
word on `K.toEffectiveKEM`, capping decryption replies at `q.ct.length + pad + 1` bits. -/
private def authQueryForwardHandler (pad : ℕ) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let q := unpackHPKEAuthQuery req.2
  List.take (q.ct.length + pad + 1) <$>
    ProbOracleComp.query
      ((), encHPKEBaseQuery ⟨encProd encBits encBits (q.pkS, q.enc), q.info, q.aad, q.ct⟩)

/-- Adapt an Auth-mode `HPKEAuthCCAAdv` to a Base-mode `HPKEBaseCCAAdv` playing against
`K.toEffectiveKEM` with reply-capped query forwarding. -/
noncomputable def hpkeAuthToBaseAdv (pad : ℕ) (A : HPKEAuthCCAAdv) : HPKEBaseCCAAdv where
  choose pkEff :=
    ProbOracleComp.simulate (authQueryForwardHandler pad) (A.choose (unpackHPKEAuthPub pkEff))
  guess state ctEff ctStar :=
    ProbOracleComp.simulate (authQueryForwardHandler pad)
      (A.guess state (unpackPairBits ctEff).2 ctStar)

/-- Strict oracle-PPT certificate for `(hpkeAuthToBaseAdv pad A).choose`. -/
theorem isOraclePPTOn_hpkeAuthToBaseAdv_choose (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hChoose : IsOraclePPTOn encHPKEAuthPub encHPKEBaseChoice A.choose) :
    IsOraclePPTOn encBits encHPKEBaseChoice (hpkeAuthToBaseAdv pad A).choose := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encBits encUnit) encBits
      (fun p : List Bool × (Unit × List Bool) => authQueryForwardHandler pad p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold authQueryForwardHandler
    realize_ppt
  unfold hpkeAuthToBaseAdv
  dsimp only
  exact hChoose.isOraclePPTOn_simulate (operationEncoding := encUnit)
    (prepare := unpackHPKEAuthPub) (by realize_ppt) hHandler

/-- Strict oracle-PPT certificate for `(hpkeAuthToBaseAdv pad A).guess`. -/
theorem isOraclePPTOn_hpkeAuthToBaseAdv_guess (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (hpkeAuthToBaseAdv pad A).guess p.1 p.2.1 p.2.2) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encTripleBits encUnit) encBits
      (fun p : (List Bool × List Bool × List Bool) × (Unit × List Bool) =>
        authQueryForwardHandler pad p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold authQueryForwardHandler
    realize_ppt
  unfold hpkeAuthToBaseAdv
  dsimp only
  exact hGuess.isOraclePPTOn_simulate (operationEncoding := encUnit)
    (prepare := fun p : List Bool × List Bool × List Bool => (p.1, (unpackPairBits p.2.1).2, p.2.2))
    (by realize_ppt) hHandler

/-- **Explicit Auth-mode Insider-`IND-CCA` Auth-KEM reduction**: adapts `hpkeBaseKemRed` to
`authKemInsiderCcaExp`. -/
noncomputable def hpkeAuthKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : HPKEAuthCCAAdv)
    (ch : AuthKEMChallenge) : FunctionOracleComp Unit Bool :=
  hpkeBaseKemRed ks aead valid ssLen (hpkeAuthToBaseAdv pad A)
    ⟨encHPKEAuthPub ⟨ch.pkR, ch.pkS, ch.skS⟩, encProd encBits encBits (ch.pkS, ch.enc), ch.ss⟩

/-- Strict oracle-PPT certificate for `hpkeAuthKemRed`. -/
theorem isOraclePPTOn_hpkeAuthKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : HPKEAuthCCAAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encHPKEAuthPub encHPKEBaseChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encAuthKEMChallenge encBool (hpkeAuthKemRed ks aead valid ssLen pad A) := by
  have hBase := isOraclePPTOn_hpkeBaseKemRed ks aead valid ssLen (hpkeAuthToBaseAdv pad A)
    hKs hEnc hDec hValid (isOraclePPTOn_hpkeAuthToBaseAdv_choose pad A hChoose)
    (isOraclePPTOn_hpkeAuthToBaseAdv_guess pad A hGuess)
  unfold hpkeAuthKemRed
  exact hBase.preprocess (input := encAuthKEMChallenge)
    (prepare := fun ch : AuthKEMChallenge =>
      ⟨encHPKEAuthPub ⟨ch.pkR, ch.pkS, ch.skS⟩, encProd encBits encBits (ch.pkS, ch.enc), ch.ss⟩)
    (by realize_ppt)

private theorem isQueryBounded_authToBase_choose {q₁ : ℕ} (pad : ℕ) (A : HPKEAuthCCAAdv)
    (hQ₁ : ∀ pub, (A.choose pub).IsQueryBounded q₁) (pkEff : List Bool) :
    ((hpkeAuthToBaseAdv pad A).choose pkEff).IsQueryBounded q₁ := by
  have h1 : ∀ req : Unit × List Bool, (authQueryForwardHandler pad req).IsQueryBounded 1 := by
    intro req
    unfold authQueryForwardHandler
    rw [← bind_pure_comp]
    exact ProbOracleComp.IsQueryBounded.query_bind_pure _ _
  exact (hQ₁ (unpackHPKEAuthPub pkEff)).simulate h1

private theorem eval_hpkeAuthIndCca2Exp_eq_base (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : HPKEAuthCCAAdv) (b : Bool) :
    ProbComp.eval (hpkeAuthIndCca2Exp K ks aead valid A b) =
      ProbComp.eval (hpkeBaseIndCca2Exp K.toEffectiveKEM ks aead valid
        (hpkeAuthToBaseAdv pad A) b) := by
  have htake (o : Option (List Bool)) (ct : List Bool)
      (h : ∀ m, o = some m → m.length ≤ ct.length + pad) :
      List.take (ct.length + pad + 1) (encSilentOption encBits o) = encSilentOption encBits o := by
    apply List.take_of_length_le
    cases o with
    | none => simp
    | some m =>
      have hm := h m rfl
      simp [encSilentOption, encBits_apply]
      omega
  simp only [hpkeAuthIndCca2Exp, hpkeBaseIndCca2Exp, AuthKEM.toEffectiveKEM,
    hpkeAuthToBaseAdv, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    ProbOracleComp.eval_run_eq_evalWith, ProbOracleComp.evalWith_interpret_sumHandler,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, unpackHPKEAuthPub_enc]
  refine congrArg (PMF.bind _) (funext fun kr => congrArg (PMF.bind _) (funext fun ksKey => ?_))
  have hO1 :
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun req =>
          PMF.pure (hpkeAuthPhase1Oracle K ks aead kr.2 req))
        (A.choose ⟨kr.1, ksKey.1, ksKey.2⟩) =
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun req =>
          OracleComp.evalWith
            (OracleComp.sumHandler ProbComp.unifOracle fun r =>
              PMF.pure (hpkeBasePhase1Oracle K.toEffectiveKEM ks aead kr.2 r))
            (authQueryForwardHandler pad req))
        (A.choose ⟨kr.1, ksKey.1, ksKey.2⟩) := by
    congr 2
    funext req
    simp only [authQueryForwardHandler, OracleComp.evalWith_map, ProbOracleComp.query,
      OracleComp.evalWith_query, OracleComp.sumHandler, PMF.pure_map, hpkeBasePhase1Oracle,
      hpkeAuthPhase1Oracle, hpkeBaseOpenFn, hpkeAuthOpenFn, AuthKEM.toEffectiveKEM,
      unpackHPKEBaseQuery_enc, unpackPairBits_enc]
    congr 1
    symm
    apply htake
    intro m hm
    cases hd : K.authDecap (unpackHPKEAuthQuery req.2).enc kr.2 (unpackHPKEAuthQuery req.2).pkS with
    | none => simp [hd] at hm
    | some ss =>
      simp only [hd, Option.bind_some] at hm
      exact hPtLen _ _ _ _ m hm
  rw [hO1]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  cases valid choice.msg₀ choice.msg₁
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def, unpackPairBits_enc]
    refine congrArg (PMF.bind _) (funext fun encOut => ?_)
    simp only [ProbOracleComp.eval_run_eq_evalWith, ProbOracleComp.evalWith_interpret_sumHandler]
    congr 2
    funext req
    simp only [authQueryForwardHandler, OracleComp.evalWith_map, ProbOracleComp.query,
      OracleComp.evalWith_query, OracleComp.sumHandler, hpkeBasePhase2Oracle,
      hpkeAuthPhase2Oracle, hpkeBaseOpenFn, hpkeAuthOpenFn, unpackHPKEBaseQuery_enc,
      unpackPairBits_enc]
    set q := unpackHPKEAuthQuery req.2
    set ctStar := aead.encrypt (ks encOut.2 choice.info).1
      (if b then choice.msg₁ else choice.msg₀) choice.aad (ks encOut.2 choice.info).2
    have hiff :
        (HPKEBaseQuery.mk (encProd encBits encBits (q.pkS, q.enc)) q.info q.aad q.ct ==
          HPKEBaseQuery.mk (encProd encBits encBits (ksKey.1, encOut.1))
            choice.info choice.aad ctStar) =
        (q == ⟨ksKey.1, encOut.1, choice.info, choice.aad, ctStar⟩) := by
      by_cases hq : q = ⟨ksKey.1, encOut.1, choice.info, choice.aad, ctStar⟩
      · simp [hq]
      · have hne : HPKEBaseQuery.mk (encProd encBits encBits (q.pkS, q.enc)) q.info q.aad q.ct ≠
            HPKEBaseQuery.mk (encProd encBits encBits (ksKey.1, encOut.1))
              choice.info choice.aad ctStar := by
          intro h
          have he := congrArg HPKEBaseQuery.enc h
          have hi := congrArg HPKEBaseQuery.info h
          have ha := congrArg HPKEBaseQuery.aad h
          have hc := congrArg HPKEBaseQuery.ct h
          have hp := (encProd encBits encBits).injective he
          obtain ⟨hpks, henc⟩ := Prod.mk.inj hp
          dsimp only at hi ha hc
          apply hq
          change HPKEAuthQuery.mk q.pkS q.enc q.info q.aad q.ct = _
          rw [hpks, henc, hi, ha, hc]
        simp only [beq_eq_false_iff_ne.mpr hq, beq_eq_false_iff_ne.mpr hne]
    rw [hiff]
    split_ifs with hforb
    · simp [ProbComp.eval_pure, PMF.pure_map]
    · simp only [ProbComp.eval_pure, PMF.pure_map]
      congr 1
      symm
      apply htake
      intro m hm
      cases hd : K.authDecap q.enc kr.2 q.pkS with
      | none => simp [hd] at hm
      | some ss =>
        simp only [hd, Option.bind_some] at hm
        exact hPtLen _ _ _ _ m hm

private theorem eval_authKemInsiderCcaExp_eq_base (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : HPKEAuthCCAAdv) (b : Bool) :
    ProbComp.eval (authKemInsiderCcaExp K sampleSS
        (hpkeAuthKemRed ks aead valid ssLen pad A) b) =
      ProbComp.eval (kemIndCcaExp K.toEffectiveKEM sampleSS
        (hpkeBaseKemRed ks aead valid ssLen (hpkeAuthToBaseAdv pad A)) b) := by
  simp only [authKemInsiderCcaExp, kemIndCcaExp, hpkeAuthKemRed, AuthKEM.toEffectiveKEM,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_map, Function.comp_def, unpackHPKEAuthPub_enc]

/-- **Auth-mode HPKE Insider-`IND-CCA2` concrete security bound** (RFC 9180, Section 6.2; Alwen et
al., EUROCRYPT 2021, §6.2): even when the adversary receives the sender's secret key `skS`
(insider corruption) and queries `OpenAuth` under arbitrary `pkS'`, Auth-mode `IND-CCA2` advantage
is bounded by twice the Auth-KEM Insider-CCA advantage of `hpkeAuthKemRed`, plus the Phase-1
encapsulation-guessing loss `2 * q₁ * γ`, plus twice the KDF-PRF advantage, plus the one-time
AEAD-CCA advantage. -/
theorem hpkeAuth_indCca2_adv_le
    (K : AuthKEM) (hCorr : K.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEAuthCCAAdv)
    {q₁ ssLen knCap pad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pub, (A.choose pub).IsQueryBounded q₁)
    (hEncGuess : ∀ kr ∈ (ProbComp.eval K.keyGen).support,
      ∀ ksKey ∈ (ProbComp.eval K.keyGen).support, ∀ c,
        Pr[(fun p => decide (p.1 = c)) <$> K.authEncap kr.1 ksKey.2] ≤ (γ : ℝ))
    (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (hpkeAuthIndCca2Exp K ks aead valid A false)
        (hpkeAuthIndCca2Exp K ks aead valid A true) ≤
      2 * Experiment.advantage
          (authKemInsiderCcaExp K sampleSS
            (hpkeAuthKemRed ks aead valid ssLen pad A) false)
          (authKemInsiderCcaExp K sampleSS
            (hpkeAuthKemRed ks aead valid ssLen pad A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExp ks sampleSS sampleKN
            (hpkeBaseKdfRed K.toEffectiveKEM ks aead valid knCap
              (hpkeAuthToBaseAdv pad A)) false)
          (kdfPrfExp ks sampleSS sampleKN
            (hpkeBaseKdfRed K.toEffectiveKEM ks aead valid knCap
              (hpkeAuthToBaseAdv pad A)) true) +
        Experiment.advantage
          (aeadIndCcaExp aead sampleKN valid
            (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead pad
              (hpkeAuthToBaseAdv pad A)) false)
          (aeadIndCcaExp aead sampleKN valid
            (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead pad
              (hpkeAuthToBaseAdv pad A)) true) := by
  have hEncEff : ∀ keys ∈ (ProbComp.eval K.toEffectiveKEM.keyGen).support, ∀ cEff,
      Pr[(fun p => decide (p.1 = cEff)) <$> K.toEffectiveKEM.encaps keys.1] ≤ (γ : ℝ) := by
    intro keys hkeys cEff
    simp only [AuthKEM.toEffectiveKEM, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
    obtain ⟨kr, hkr, ksKey, hksKey, rfl⟩ := hkeys
    have hle :
        Pr[(fun p => decide (p.1 = cEff)) <$> K.toEffectiveKEM.encaps
            (encHPKEAuthPub ⟨kr.1, ksKey.1, ksKey.2⟩)] ≤
          Pr[(fun p => decide (p.1 = (unpackPairBits cEff).2)) <$>
            K.authEncap kr.1 ksKey.2] := by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ true) ?_
      simp only [AuthKEM.toEffectiveKEM, unpackHPKEAuthPub_enc, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def, PMF.map_apply]
      refine tsum_le_tsum fun a => ?_
      by_cases h1 : encProd encBits encBits (ksKey.1, a.1) = cEff
      · have h2 : a.1 = (unpackPairBits cEff).2 := by
          have := congrArg unpackPairBits h1
          simp only [unpackPairBits_enc] at this
          exact congrArg Prod.snd this
        rw [h1, h2]
        simp
      · simp only [h1, decide_false, Bool.true_eq_false, ↓reduceIte, zero_le]
    exact hle.trans (hEncGuess kr hkr ksKey hksKey (unpackPairBits cEff).2)
  have hBase := hpkeBase_indCca2_adv_le K.toEffectiveKEM (AuthKEM.toEffectiveKEM_correct hCorr)
    sampleSS sampleKN ks aead valid (hpkeAuthToBaseAdv pad A)
    (isQueryBounded_authToBase_choose pad A hQ₁) hEncEff
    (fun sk c ss h => hSSLen _ sk _ ss h) hKnCap hKnSupp hPtLen
  simp only [Experiment.advantage,
    eval_hpkeAuthIndCca2Exp_eq_base K ks aead valid hPtLen A,
    eval_authKemInsiderCcaExp_eq_base K sampleSS ks aead valid ssLen pad A]
  exact hBase

/-! ### 2. Auth-mode HPKE Sender Authentication (`hpkeAuth_senderAuth_adv_le`) -/

/-- Phase-1 plaintext/context choice of an Auth-mode outsider sender-authentication adversary. -/
structure HPKEAuthSenderChoice where
  /-- Plaintext sealed honestly by the sender `skS` to `pkR`. -/
  pt : List Bool
  /-- Application context `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- Saved adversary state passed to the forgery stage. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `HPKEAuthSenderChoice`. -/
enc_structure encHPKEAuthSenderChoice : HPKEAuthSenderChoice where
  pt : encBits, info : encBits, aad : encBits, state : encBits

/-- Outsider sender-authentication adversary for Auth-mode HPKE: given `(pkR, pkS)` (without
either secret key), chooses a plaintext/context to be sealed honestly, receives `(enc*, ct*)`, and
attempts to forge a distinct ciphertext `(enc_f, info_f, aad_f, ct_f)` accepted by
`OpenAuth(..., skR, pkS)`. -/
structure HPKEAuthSenderAdv where
  /-- Stage 1: given `(pkR, pkS)`, choose plaintext, context, AAD, and saved state. -/
  choose : List Bool → List Bool → ProbComp HPKEAuthSenderChoice
  /-- Stage 2: given `(state, enc*, ct*)`, emit a candidate forgery `(enc_f, info_f, aad_f, ct_f)`.
  -/
  forge : List Bool → List Bool → List Bool → ProbComp HPKEBaseQuery

/-- Outsider-Auth challenge `(pkR, pkS, enc*, ss_chal)` for an `AuthKEM`. -/
structure AuthKEMOutsiderChallenge where
  /-- Recipient public key `pkR`. -/
  pkR : List Bool
  /-- Honest sender public key `pkS`. -/
  pkS : List Bool
  /-- Honest encapsulation `enc*`. -/
  enc : List Bool
  /-- Real or random shared secret `ss_chal`. -/
  ss : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `AuthKEMOutsiderChallenge`. -/
enc_structure encAuthKEMOutsiderChallenge : AuthKEMOutsiderChallenge where
  pkR : encBits, pkS : encBits, enc : encBits, ss : encBits

/-- **Auth-mode HPKE Outsider Sender Authentication (`INT-CTXT`) experiment** (Alwen et al.,
EUROCRYPT 2021, §6.3): the adversary wins if it outputs a distinct ciphertext tuple
`(enc_f, info_f, aad_f, ct_f) ≠ (enc*, info*, aad*, ct*)` that decrypts cleanly under
`OpenAuth(·, skR, pkS)`. -/
@[expose] noncomputable def hpkeAuthSenderAuthExp (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let knStar := ks encOut.2 choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then
    return false
  else
    match K.authDecap f.enc kr.2 ksKey.1 with
    | none => return false
    | some ssF =>
      let knF := ks ssF f.info
      return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome

/-- **Auth-KEM Outsider-Auth experiment** (Alwen et al., EUROCRYPT 2021, §3.2): reveals
`(pkR, pkS, enc*, ss_chal)` without either secret key and provides an `AuthDecap(·, skR, pkS)`
oracle returning real shared secrets in world `false` and independent random shared secrets
(`ssChal` on `enc*`, `ssFresh` on valid `enc' ≠ enc*`) in world `true`. -/
@[expose] noncomputable def authKemOutsiderAuthExp (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (D : AuthKEMOutsiderChallenge → FunctionOracleComp Unit Bool) (bit : Bool) : Experiment := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let encOut ← K.authEncap kr.1 ksKey.2
  let ssChal ← if bit then sampleSS else pure encOut.2
  let ssFresh ← sampleSS
  (D ⟨kr.1, ksKey.1, encOut.1, ssChal⟩).run fun req =>
    if bit then
      if req.2 == encOut.1 then pure (encSilentOption encBits (some ssChal))
      else if (K.authDecap req.2 kr.2 ksKey.1).isSome then
        pure (encSilentOption encBits (some ssFresh))
      else pure []
    else
      pure (encSilentOption encBits (K.authDecap req.2 kr.2 ksKey.1))

/-- One-time AEAD ciphertext-integrity (`INT-CTXT`) adversary: chooses `(pt, aad, state)`,
receives one encryption `ct*`, and outputs a candidate forgery `(aad_f, ct_f)`. -/
structure AEADIntCtxtAdv where
  /-- Choose plaintext, associated data, and saved state. -/
  choose : ProbComp (List Bool × List Bool × List Bool)
  /-- Given `(state, ct*)`, emit a candidate forgery `(aad_f, ct_f)`. -/
  forge : List Bool → List Bool → ProbComp (List Bool × List Bool)

/-- **One-time AEAD `INT-CTXT` experiment**: draws `(k*, n*) ← sampleKN`, encrypts `pt` under
`aad`, and checks whether `A.forge` produces a distinct `(aad_f, ct_f) ≠ (aad, ct*)` accepted by
`aead.decrypt k* ct_f aad_f n*`. -/
@[expose] noncomputable def aeadIntCtxtExp
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool)) (A : AEADIntCtxtAdv) : Experiment := do
  let kn ← sampleKN
  let (pt, aad, st) ← A.choose
  let ctStar := aead.encrypt kn.1 pt aad kn.2
  let f ← A.forge st ctStar
  if f == (aad, ctStar) then return false
  else return (aead.decrypt kn.1 f.2 f.1 kn.2).isSome

/-- **Fresh-key (zero-query) AEAD `INT-CTXT` experiment**: draws an unseen `(k, n) ← sampleKN` and
checks whether `F` outputs a ciphertext `(aad_f, ct_f)` accepted by `aead.decrypt k ct_f aad_f n`.
-/
@[expose] noncomputable def aeadFreshIntCtxtExp
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool)) (F : ProbComp (List Bool × List Bool)) :
    Experiment := do
  let kn ← sampleKN
  let f ← F
  return (aead.decrypt kn.1 f.2 f.1 kn.2).isSome

/-- **Reduction 1 (Auth-KEM Outsider-Auth)** for `hpkeAuth_senderAuth_adv_le`: simulates the
honest sender ciphertext using `ch.ss` and checks the adversary's forgery via one capped call to
the `AuthDecap` oracle. -/
noncomputable def hpkeAuthSenderKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (A : HPKEAuthSenderAdv) (ch : AuthKEMOutsiderChallenge) :
    FunctionOracleComp Unit Bool := do
  let choice ← ProbOracleComp.sample (A.choose ch.pkR ch.pkS)
  let knStar := ks ch.ss choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← ProbOracleComp.sample (A.forge choice.state ch.enc ctStar)
  if f == ⟨ch.enc, choice.info, choice.aad, ctStar⟩ then
    return false
  else
    let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), f.enc)
    match decSilentOptionBits raw with
    | none => return false
    | some ssF =>
      let knF := ks ssF f.info
      return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome

/-- **Reduction 2 (KDF-PRF on `ss*`, `enc_f = enc*` branch)** for `hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderKdfRedSame (K : AuthKEM)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv) : FunctionOracleComp Unit Bool := do
  let kr ← ProbOracleComp.sample K.keyGen
  let ksKey ← ProbOracleComp.sample K.keyGen
  let choice ← ProbOracleComp.sample (A.choose kr.1 ksKey.1)
  let encOut ← ProbOracleComp.sample (K.authEncap kr.1 ksKey.2)
  let rawStar ← List.take knCap <$> ProbOracleComp.query ((), choice.info)
  let knStar := unpackPairBits rawStar
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← ProbOracleComp.sample (A.forge choice.state encOut.1 ctStar)
  if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then
    return false
  else if f.enc == encOut.1 then do
    let rawF ← List.take knCap <$> ProbOracleComp.query ((), f.info)
    let knF := unpackPairBits rawF
    return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
  else
    return false

/-- **Reduction 3 (KDF-PRF on `ssFresh`, `enc_f ≠ enc*` branch)** for
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderKdfRedFresh (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv) : FunctionOracleComp Unit Bool := do
  let kr ← ProbOracleComp.sample K.keyGen
  let ksKey ← ProbOracleComp.sample K.keyGen
  let choice ← ProbOracleComp.sample (A.choose kr.1 ksKey.1)
  let encOut ← ProbOracleComp.sample (K.authEncap kr.1 ksKey.2)
  let ssStar ← ProbOracleComp.sample sampleSS
  let knStar := ks ssStar choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← ProbOracleComp.sample (A.forge choice.state encOut.1 ctStar)
  if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then
    return false
  else if f.enc == encOut.1 then
    return false
  else if (K.authDecap f.enc kr.2 ksKey.1).isSome then do
    let rawF ← List.take knCap <$> ProbOracleComp.query ((), f.info)
    let knF := unpackPairBits rawF
    return (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
  else
    return false

/-- **Reduction 4 (one-time AEAD `INT-CTXT`, `enc_f = enc* ∧ info_f = info*` branch)** for
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderAeadRedSame (K : AuthKEM) (A : HPKEAuthSenderAdv) :
    AEADIntCtxtAdv where
  choose := do
    let kr ← K.keyGen
    let ksKey ← K.keyGen
    let choice ← A.choose kr.1 ksKey.1
    let encOut ← K.authEncap kr.1 ksKey.2
    return (choice.pt, choice.aad, encProd encBits encBits (choice.state, encOut.1))
  forge state ctStar := do
    let st := unpackPairBits state
    let f ← A.forge st.1 st.2 ctStar
    return (f.aad, f.ct)

/-- **Reduction 5 (fresh-key AEAD `INT-CTXT`, `enc_f = enc* ∧ info_f ≠ info*` branch)** for
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderAeadRedDiffInfo (K : AuthKEM)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) : ProbComp (List Bool × List Bool) := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let knStar ← sampleKN
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  return (f.aad, f.ct)

/-- **Reduction 6 (fresh-key AEAD `INT-CTXT`, `enc_f ≠ enc*` branch)** for
`hpkeAuth_senderAuth_adv_le`. -/
noncomputable def hpkeAuthSenderAeadRedFreshEnc (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) : ProbComp (List Bool × List Bool) := do
  let kr ← K.keyGen
  let ksKey ← K.keyGen
  let choice ← A.choose kr.1 ksKey.1
  let encOut ← K.authEncap kr.1 ksKey.2
  let ssStar ← sampleSS
  let knStar := ks ssStar choice.info
  let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
  let f ← A.forge choice.state encOut.1 ctStar
  return (f.aad, f.ct)

private theorem succProbability_le_advantage_add (e₀ e₁ : Experiment) :
    Experiment.succProbability e₀ ≤ Experiment.advantage e₀ e₁ + Experiment.succProbability e₁ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Experiment.coe_succProbability,
    Experiment.coe_succProbability, Experiment.coe_advantage]
  have h := le_abs_self (Pr[e₀] - Pr[e₁])
  linarith

private theorem succProbability_map_le_add {α : Type} (p : ProbComp α)
    (f g h : α → Bool) (hle : ∀ a ∈ (ProbComp.eval p).support, h a = true →
      f a = true ∨ g a = true) :
    Experiment.succProbability (h <$> p) ≤
      Experiment.succProbability (f <$> p) + Experiment.succProbability (g <$> p) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Experiment.coe_succProbability,
    Experiment.coe_succProbability, Experiment.coe_succProbability]
  simp only [ProbComp.eval_map]
  have hsum : ((ProbComp.eval p).map h) true ≤
      ((ProbComp.eval p).map f) true + ((ProbComp.eval p).map g) true := by
    simp only [PMF.map_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases hp : (ProbComp.eval p) a = 0
    · simp [hp]
    · have ha : a ∈ (ProbComp.eval p).support := (PMF.mem_support_iff _ _).mpr hp
      cases hh : h a
      · simp
      · rcases hle a ha hh with hf | hg
        · simp [hf]
        · simp [hg]
  have hfin1 : ((ProbComp.eval p).map f) true ≠ ⊤ := PMF.apply_ne_top _ true
  have hfin2 : ((ProbComp.eval p).map g) true ≠ ⊤ := PMF.apply_ne_top _ true
  calc (((ProbComp.eval p).map h) true).toReal
      ≤ (((ProbComp.eval p).map f) true + ((ProbComp.eval p).map g) true).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hsum
    _ = (((ProbComp.eval p).map f) true).toReal + (((ProbComp.eval p).map g) true).toReal :=
        ENNReal.toReal_add hfin1 hfin2

private theorem eval_authKemOutsiderAuthExp_false (K : AuthKEM) (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (A : HPKEAuthSenderAdv) :
    ProbComp.eval (authKemOutsiderAuthExp K sampleSS
        (hpkeAuthSenderKemRed ks aead ssLen A) false) =
      ProbComp.eval (hpkeAuthSenderAuthExp K ks aead A) := by
  simp only [authKemOutsiderAuthExp, hpkeAuthSenderKemRed, hpkeAuthSenderAuthExp,
    Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_run_eq_evalWith, OracleComp.evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  pmf_swap with kr ksKey
  simp_rw [PMF.bind_const]
  rw [PMF.bind_comm (ProbComp.eval (K.authEncap kr.1 ksKey.2))]
  refine congrArg (PMF.bind _) (funext fun choice =>
    congrArg (PMF.bind _) (funext fun encOut => congrArg (PMF.bind _) (funext fun f => ?_)))
  by_cases hf : (f == ⟨encOut.1, choice.info, choice.aad,
      aead.encrypt (ks encOut.2 choice.info).1 choice.pt choice.aad
        (ks encOut.2 choice.info).2⟩) = true
  · simp [hf]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, OracleComp.evalWith_bind,
      OracleComp.evalWith_map, ProbOracleComp.query, OracleComp.evalWith_query,
      OracleComp.sumHandler, PMF.pure_map, PMF.pure_bind]
    cases hd : K.authDecap f.enc kr.2 ksKey.1 with
    | none => simp [decSilentOptionBits]
    | some ssF =>
      have htake : List.take ssLen ssF = ssF :=
        List.take_of_length_le (hSSLen f.enc kr.2 ksKey.1 ssF hd)
      simp [decSilentOptionBits, htake]

private theorem senderAuth_kdfSplit
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {ssLen knCap : ℕ}
    (hSSSupp : ∀ ss ∈ (ProbComp.eval sampleSS).support, ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap) :
    Experiment.succProbability (authKemOutsiderAuthExp K sampleSS
        (hpkeAuthSenderKemRed ks aead ssLen A) true) ≤
      Experiment.succProbability (kdfPrfExp ks sampleSS sampleKN
          (hpkeAuthSenderKdfRedSame K aead knCap A) false) +
        Experiment.succProbability (kdfPrfExp ks sampleSS sampleKN
          (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) false) := by
  let baseSample : ProbComp
      ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
        (List Bool × List Bool) × List Bool × List Bool × HPKEBaseQuery) := do
    let kr ← K.keyGen
    let ksKey ← K.keyGen
    let choice ← A.choose kr.1 ksKey.1
    let encOut ← K.authEncap kr.1 ksKey.2
    let ssStar ← sampleSS
    let ssFresh ← sampleSS
    let knStar := ks ssStar choice.info
    let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
    let f ← A.forge choice.state encOut.1 ctStar
    return (kr, ksKey, choice, encOut, ssStar, ssFresh, f)
  let predAll : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × List Bool × List Bool × HPKEBaseQuery) → Bool :=
    fun ⟨kr, ksKey, choice, encOut, ssStar, ssFresh, f⟩ =>
      let knStar := ks ssStar choice.info
      let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
      if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then false
      else if f.enc == encOut.1 then
        let knF := ks ssStar f.info
        (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
      else if (K.authDecap f.enc kr.2 ksKey.1).isSome then
        let knF := ks ssFresh f.info
        (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
      else false
  let predSame : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × List Bool × List Bool × HPKEBaseQuery) → Bool :=
    fun ⟨_, _, choice, encOut, ssStar, _, f⟩ =>
      let knStar := ks ssStar choice.info
      let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
      if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then false
      else if f.enc == encOut.1 then
        let knF := ks ssStar f.info
        (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
      else false
  let predFresh : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × List Bool × List Bool × HPKEBaseQuery) → Bool :=
    fun ⟨kr, ksKey, choice, encOut, ssStar, ssFresh, f⟩ =>
      let knStar := ks ssStar choice.info
      let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
      if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then false
      else if f.enc == encOut.1 then false
      else if (K.authDecap f.enc kr.2 ksKey.1).isSome then
        let knF := ks ssFresh f.info
        (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
      else false
  have hAll : ProbComp.eval (authKemOutsiderAuthExp K sampleSS
      (hpkeAuthSenderKemRed ks aead ssLen A) true) = ProbComp.eval (predAll <$> baseSample) := by
    simp only [authKemOutsiderAuthExp, hpkeAuthSenderKemRed, baseSample, predAll, ↓reduceIte,
      ProbOracleComp.eval_run_eq_evalWith, OracleComp.evalWith_bind,
      ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_map, PMF.map_bind, PMF.pure_map]
    pmf_swap with kr ksKey choice encOut
    refine PMF.bind_congr_on_support _ _ _ fun ssStar hssStar => ?_
    refine PMF.bind_congr_on_support _ _ _ fun ssFresh hssFresh => ?_
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    have htakeStar : List.take ssLen ssStar = ssStar :=
      List.take_of_length_le (hSSSupp ssStar hssStar)
    have htakeFresh : List.take ssLen ssFresh = ssFresh :=
      List.take_of_length_le (hSSSupp ssFresh hssFresh)
    split_ifs with h1 h2 h3
    · simp
    · have h2eq : f.enc = encOut.1 := eq_of_beq h2
      simp [OracleComp.evalWith_bind, ProbOracleComp.query, OracleComp.evalWith_query,
        OracleComp.sumHandler, h2eq, decSilentOptionBits, htakeStar]
    · have h2ne : f.enc ≠ encOut.1 := fun h => h2 (beq_iff_eq.mpr h)
      simp [OracleComp.evalWith_bind, ProbOracleComp.query, OracleComp.evalWith_query,
        OracleComp.sumHandler, h2ne, h3, decSilentOptionBits, htakeFresh]
    · have h2ne : f.enc ≠ encOut.1 := fun h => h2 (beq_iff_eq.mpr h)
      simp [OracleComp.evalWith_bind, ProbOracleComp.query, OracleComp.evalWith_query,
        OracleComp.sumHandler, h2ne, h3, decSilentOptionBits]
  have hSame : ProbComp.eval (kdfPrfExp ks sampleSS sampleKN
      (hpkeAuthSenderKdfRedSame K aead knCap A) false) =
      ProbComp.eval (predSame <$> baseSample) := by
    simp only [kdfPrfExp, hpkeAuthSenderKdfRedSame, baseSample, predSame, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.eval_run_eq_evalWith, OracleComp.evalWith_bind,
      OracleComp.evalWith_map, ProbOracleComp.query, OracleComp.evalWith_query,
      OracleComp.sumHandler, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map_bind, PMF.pure_bind,
      PMF.pure_map]
    pmf_swap with kr ksKey choice encOut ssStar
    have htake (info : List Bool) :
        List.take knCap (delimit (ks ssStar info).1 ++ (ks ssStar info).2) =
          delimit (ks ssStar info).1 ++ (ks ssStar info).2 := by
      simpa only [encProd_apply, encBits_apply] using
        List.take_of_length_le (hKnCap ssStar info)
    have htakeEnc (info : List Bool) :
        List.take knCap (encProd encBits encBits (ks ssStar info)) =
          encProd encBits encBits (ks ssStar info) :=
      List.take_of_length_le (hKnCap ssStar info)
    simp only [htakeEnc, unpackPairBits_enc]
    rw [PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs with h1 h2
    · rfl
    · simp [htake, unpackPairBits, undelimit_delimit_append, dropDelimited_delimit_append]
    · rfl
  have hFresh : ProbComp.eval (kdfPrfExp ks sampleSS sampleKN
      (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) false) =
      ProbComp.eval (predFresh <$> baseSample) := by
    simp only [kdfPrfExp, hpkeAuthSenderKdfRedFresh, baseSample, predFresh, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.eval_run_eq_evalWith, OracleComp.evalWith_bind,
      ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_map, PMF.map_bind, PMF.pure_map]
    pmf_swap with kr ksKey choice encOut
    rw [PMF.bind_comm (ProbComp.eval sampleSS)]
    refine congrArg (PMF.bind _) (funext fun ssStar =>
      congrArg (PMF.bind _) (funext fun ssFresh =>
        congrArg (PMF.bind _) (funext fun f => ?_)))
    have htake (info : List Bool) :
        List.take knCap (delimit (ks ssFresh info).1 ++ (ks ssFresh info).2) =
          delimit (ks ssFresh info).1 ++ (ks ssFresh info).2 := by
      simpa only [encProd_apply, encBits_apply] using
        List.take_of_length_le (hKnCap ssFresh info)
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · simp [OracleComp.evalWith_map, ProbOracleComp.query, OracleComp.evalWith_query,
        OracleComp.sumHandler, PMF.pure_map, htake, unpackPairBits,
        undelimit_delimit_append, dropDelimited_delimit_append]
    · rfl
  simp only [Experiment.succProbability, hAll, hSame, hFresh]
  exact succProbability_map_le_add baseSample predSame predFresh predAll (by
    rintro ⟨kr, ksKey, choice, encOut, ssStar, ssFresh, f⟩ _ hwin
    dsimp only [predAll, predSame, predFresh] at hwin ⊢
    split_ifs at hwin ⊢ with h1 h2 h3
    · exact Or.inl hwin
    · exact Or.inr hwin)

private theorem senderAuth_sameEnc_aeadBound
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (kdfPrfExp ks sampleSS sampleKN
        (hpkeAuthSenderKdfRedSame K aead knCap A) true) ≤
      Experiment.succProbability (aeadIntCtxtExp aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
        Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
          (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) := by
  let sameSample : ProbComp
      ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
        (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) ×
        HPKEBaseQuery) := do
    let kr ← K.keyGen
    let ksKey ← K.keyGen
    let choice ← A.choose kr.1 ksKey.1
    let encOut ← K.authEncap kr.1 ksKey.2
    let knStar ← sampleKN
    let knFresh ← sampleKN
    let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
    let f ← A.forge choice.state encOut.1 ctStar
    return (kr, ksKey, choice, encOut, knStar, knFresh, f)
  let pAll : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) ×
      HPKEBaseQuery) → Bool :=
    fun ⟨_, _, choice, encOut, knStar, knFresh, f⟩ =>
      let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
      if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then false
      else if f.enc == encOut.1 then
        let knF := if f.info == choice.info then knStar else knFresh
        (aead.decrypt knF.1 f.ct f.aad knF.2).isSome
      else false
  let pSameInfo : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) ×
      HPKEBaseQuery) → Bool :=
    fun ⟨_, _, choice, _, knStar, _, f⟩ =>
      let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
      if (f.aad, f.ct) == (choice.aad, ctStar) then false
      else (aead.decrypt knStar.1 f.ct f.aad knStar.2).isSome
  let pDiffInfo : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × (List Bool × List Bool) × (List Bool × List Bool) ×
      HPKEBaseQuery) → Bool :=
    fun ⟨_, _, _, _, _, knFresh, f⟩ =>
      (aead.decrypt knFresh.1 f.ct f.aad knFresh.2).isSome
  have hKdfTrue : ProbComp.eval (kdfPrfExp ks sampleSS sampleKN
      (hpkeAuthSenderKdfRedSame K aead knCap A) true) =
      ProbComp.eval (pAll <$> sameSample) := by
    simp only [kdfPrfExp, hpkeAuthSenderKdfRedSame, sameSample, pAll, ↓reduceIte,
      ProbComp.eval_map, ProbOracleComp.eval_runState, runWith_norm, eval_cachedSamplerOracle,
      cachedDistOracle, Cslib.memoize, List.lookup_nil, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm]
    refine congrArg (PMF.bind _) (funext fun kr =>
      congrArg (PMF.bind _) (funext fun ksKey =>
        congrArg (PMF.bind _) (funext fun choice =>
          congrArg (PMF.bind _) (funext fun encOut => ?_))))
    refine PMF.bind_congr_on_support _ _ _ fun knStar hknStar => ?_
    have htakeStar : List.take knCap (encProd encBits encBits knStar) =
        encProd encBits encBits knStar :=
      List.take_of_length_le (hKnSupp knStar hknStar)
    have htakeStar' : List.take knCap (delimit knStar.1 ++ knStar.2) =
        delimit knStar.1 ++ knStar.2 := by
      simpa only [encProd_apply, encBits_apply] using htakeStar
    simp only [htakeStar, unpackPairBits_enc]
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs with h1 h2 hinfo
    · simp [PMF.bind_const]
    · simp [runWith_norm, List.lookup, hinfo, htakeStar', unpackPairBits,
        undelimit_delimit_append, dropDelimited_delimit_append, PMF.bind_const]
    · have hbeq : (f.info == choice.info) = false :=
        Bool.eq_false_iff.mpr hinfo
      simp only [runWith_norm, List.lookup, hbeq, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun knFresh hknFresh => ?_
      have htakeF : List.take knCap (delimit knFresh.1 ++ knFresh.2) =
          delimit knFresh.1 ++ knFresh.2 := by
        simpa only [encProd_apply, encBits_apply] using
          List.take_of_length_le (hKnSupp knFresh hknFresh)
      simp [htakeF, unpackPairBits, undelimit_delimit_append, dropDelimited_delimit_append]
    · simp [PMF.bind_const]
  have hSameAead : ProbComp.eval (aeadIntCtxtExp aead sampleKN
      (hpkeAuthSenderAeadRedSame K A)) = ProbComp.eval (pSameInfo <$> sameSample) := by
    simp only [aeadIntCtxtExp, hpkeAuthSenderAeadRedSame, sameSample, pSameInfo,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, pmf_norm, unpackPairBits_enc,
      apply_ite ProbComp.eval]
    pmf_swap with kr ksKey choice encOut knStar
    rw [PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs <;> rfl
  have hDiffAead : ProbComp.eval (aeadFreshIntCtxtExp aead sampleKN
      (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) =
      ProbComp.eval (pDiffInfo <$> sameSample) := by
    simp only [aeadFreshIntCtxtExp, hpkeAuthSenderAeadRedDiffInfo, sameSample, pDiffInfo,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, pmf_norm]
    pmf_swap with kr ksKey choice encOut
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
  simp only [Experiment.succProbability, hKdfTrue, hSameAead, hDiffAead]
  exact succProbability_map_le_add sameSample pSameInfo pDiffInfo pAll (by
    rintro ⟨kr, ksKey, choice, encOut, knStar, knFresh, f⟩ _ hwin
    dsimp only [pAll, pSameInfo, pDiffInfo] at hwin ⊢
    split_ifs at hwin with h1 h2 hinfo
    · have hne : (f.aad, f.ct) ≠
          (choice.aad, aead.encrypt knStar.1 choice.pt choice.aad knStar.2) := by
        intro hp
        obtain ⟨haad, hct⟩ := Prod.mk.inj hp
        have henc : f.enc = encOut.1 := eq_of_beq h2
        have hi : f.info = choice.info := eq_of_beq hinfo
        apply h1
        apply beq_iff_eq.mpr
        change HPKEBaseQuery.mk f.enc f.info f.aad f.ct = _
        rw [henc, hi, haad, hct]
      exact Or.inl (by simp [beq_eq_false_iff_ne.mpr hne, hwin])
    · exact Or.inr hwin)

private theorem senderAuth_freshEnc_aeadBound
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {knCap : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (kdfPrfExp ks sampleSS sampleKN
        (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) true) ≤
      Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
        (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)) := by
  let freshSample : ProbComp
      ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
        (List Bool × List Bool) × List Bool × (List Bool × List Bool) × HPKEBaseQuery) := do
    let kr ← K.keyGen
    let ksKey ← K.keyGen
    let choice ← A.choose kr.1 ksKey.1
    let encOut ← K.authEncap kr.1 ksKey.2
    let ssStar ← sampleSS
    let knFresh ← sampleKN
    let knStar := ks ssStar choice.info
    let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
    let f ← A.forge choice.state encOut.1 ctStar
    return (kr, ksKey, choice, encOut, ssStar, knFresh, f)
  let qGuard : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × List Bool × (List Bool × List Bool) × HPKEBaseQuery) → Bool :=
    fun ⟨kr, ksKey, choice, encOut, ssStar, knFresh, f⟩ =>
      let knStar := ks ssStar choice.info
      let ctStar := aead.encrypt knStar.1 choice.pt choice.aad knStar.2
      if f == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then false
      else if f.enc == encOut.1 then false
      else if (K.authDecap f.enc kr.2 ksKey.1).isSome then
        (aead.decrypt knFresh.1 f.ct f.aad knFresh.2).isSome
      else false
  let qFull : ((List Bool × List Bool) × (List Bool × List Bool) × HPKEAuthSenderChoice ×
      (List Bool × List Bool) × List Bool × (List Bool × List Bool) × HPKEBaseQuery) → Bool :=
    fun ⟨_, _, _, _, _, knFresh, f⟩ =>
      (aead.decrypt knFresh.1 f.ct f.aad knFresh.2).isSome
  have hKdfTrue : ProbComp.eval (kdfPrfExp ks sampleSS sampleKN
      (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) true) =
      ProbComp.eval (qGuard <$> freshSample) := by
    simp only [kdfPrfExp, hpkeAuthSenderKdfRedFresh, freshSample, qGuard, ↓reduceIte,
      ProbComp.eval_map, ProbOracleComp.eval_runState, runWith_norm, eval_cachedSamplerOracle,
      cachedDistOracle, Cslib.memoize, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun kr =>
      congrArg (PMF.bind _) (funext fun ksKey =>
        congrArg (PMF.bind _) (funext fun choice =>
          congrArg (PMF.bind _) (funext fun encOut =>
            congrArg (PMF.bind _) (funext fun ssStar => ?_)))))
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    split_ifs with h1 h2 h3
    · simp [PMF.bind_const]
    · simp [PMF.bind_const]
    · simp only [runWith_norm, List.lookup_nil, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun knFresh hknFresh => ?_
      have htakeF : List.take knCap (delimit knFresh.1 ++ knFresh.2) =
          delimit knFresh.1 ++ knFresh.2 := by
        simpa only [encProd_apply, encBits_apply] using
          List.take_of_length_le (hKnSupp knFresh hknFresh)
      simp [htakeF, unpackPairBits, undelimit_delimit_append, dropDelimited_delimit_append]
    · simp [PMF.bind_const]
  have hFreshAead : ProbComp.eval (aeadFreshIntCtxtExp aead sampleKN
      (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)) =
      ProbComp.eval (qFull <$> freshSample) := by
    simp only [aeadFreshIntCtxtExp, hpkeAuthSenderAeadRedFreshEnc, freshSample, qFull,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, pmf_norm]
    pmf_swap with kr ksKey choice encOut ssStar knFresh
    rfl
  have hle := succProbability_map_le_add freshSample qFull (fun _ => false) qGuard (by
    rintro ⟨kr, ksKey, choice, encOut, ssStar, knFresh, f⟩ _ hwin
    dsimp only [qGuard, qFull] at hwin ⊢
    split_ifs at hwin with h1 h2 h3
    exact Or.inl hwin)
  have hzero : Experiment.succProbability ((fun _ => false) <$> freshSample) = 0 := by
    rw [← NNReal.coe_inj, Experiment.coe_succProbability]
    simp [ProbComp.eval_map, PMF.map_apply]
  simp only [Experiment.succProbability, hKdfTrue, hFreshAead]
  simpa only [hzero, add_zero] using hle

/-- **Auth-mode HPKE Sender Authentication (`INT-CTXT`) concrete security bound** (RFC 9180,
Section 6.2; Alwen et al., EUROCRYPT 2021, §6.3): for any `AuthKEM` `K`, key schedule `ks`,
nonce-based AEAD `aead`, and outsider forging adversary `A`, the probability of producing any
nontrivial valid Auth-mode ciphertext (whether `enc_f = enc*` or `enc_f ≠ enc*`) is bounded by the
Auth-KEM Outsider-Auth advantage, two KDF-PRF advantages, one-time AEAD `INT-CTXT`, and fresh-key
AEAD `INT-CTXT`. -/
theorem hpkeAuth_senderAuth_adv_le
    (K : AuthKEM) (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv) {ssLen knCap : ℕ}
    (hSSLen : ∀ enc skR pkS ss, K.authDecap enc skR pkS = some ss → ss.length ≤ ssLen)
    (hSSSupp : ∀ ss ∈ (ProbComp.eval sampleSS).support, ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap) :
    Experiment.succProbability (hpkeAuthSenderAuthExp K ks aead A) ≤
      Experiment.advantage
          (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) false)
          (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) true) +
        Experiment.advantage
          (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) false)
          (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) true) +
        Experiment.advantage
          (kdfPrfExp ks sampleSS sampleKN
            (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) false)
          (kdfPrfExp ks sampleSS sampleKN
            (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) true) +
        Experiment.succProbability (aeadIntCtxtExp aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
        Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
          (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) +
        Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
          (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)) := by
  have hStep1 : Experiment.succProbability (hpkeAuthSenderAuthExp K ks aead A) ≤
      Experiment.advantage
          (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) false)
          (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) true) +
        Experiment.succProbability (authKemOutsiderAuthExp K sampleSS
          (hpkeAuthSenderKemRed ks aead ssLen A) true) := by
    have heq : Experiment.succProbability (hpkeAuthSenderAuthExp K ks aead A) =
        Experiment.succProbability (authKemOutsiderAuthExp K sampleSS
          (hpkeAuthSenderKemRed ks aead ssLen A) false) := by
      simp only [Experiment.succProbability,
        eval_authKemOutsiderAuthExp_false K sampleSS ks aead hSSLen A]
    rw [heq]
    exact succProbability_le_advantage_add _ _
  have hStep2 := senderAuth_kdfSplit K sampleSS sampleKN ks aead A hSSSupp hKnCap
  have hStep3a := senderAuth_sameEnc_aeadBound K sampleSS sampleKN ks aead A hKnSupp
  have hStep4 := senderAuth_freshEnc_aeadBound K sampleSS sampleKN ks aead A hKnSupp
  have hKdfSame := succProbability_le_advantage_add
    (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) false)
    (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) true)
  have hKdfFresh := succProbability_le_advantage_add
    (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) false)
    (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) true)
  calc _ ≤ _ := hStep1
    _ ≤ Experiment.advantage
            (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) false)
            (authKemOutsiderAuthExp K sampleSS (hpkeAuthSenderKemRed ks aead ssLen A) true) +
          ((Experiment.advantage
              (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) false)
              (kdfPrfExp ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead knCap A) true) +
            (Experiment.succProbability
                (aeadIntCtxtExp aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
              Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
                (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)))) +
           (Experiment.advantage
              (kdfPrfExp ks sampleSS sampleKN
                (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) false)
              (kdfPrfExp ks sampleSS sampleKN
                (hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) true) +
            Experiment.succProbability (aeadFreshIntCtxtExp aead sampleKN
              (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)))) := by
        refine add_le_add le_rfl (hStep2.trans (add_le_add ?_ ?_))
        · exact hKdfSame.trans (add_le_add le_rfl hStep3a)
        · exact hKdfFresh.trans (add_le_add le_rfl hStep4)
    _ = _ := by ring

/-! #### Strict-PPT / oracle-PPT certificates for all six Auth-mode sender-auth reductions -/

/-- Strict oracle-PPT certificate for `hpkeAuthSenderKemRed`. -/
theorem isOraclePPTOn_hpkeAuthSenderKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (A : HPKEAuthSenderAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encAuthKEMOutsiderChallenge encBool
      (hpkeAuthSenderKemRed ks aead ssLen A) := by
  unfold hpkeAuthSenderKemRed
  realize_ppt

/-- Strict oracle-PPT certificate for `hpkeAuthSenderKdfRedSame`. -/
theorem isOraclePPTOn_hpkeAuthSenderKdfRedSame (K : AuthKEM)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool (fun _ => hpkeAuthSenderKdfRedSame K aead knCap A) := by
  unfold hpkeAuthSenderKdfRedSame
  realize_ppt

/-- Strict oracle-PPT certificate for `hpkeAuthSenderKdfRedFresh`. -/
theorem isOraclePPTOn_hpkeAuthSenderKdfRedFresh (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hDecap : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => K.authDecap p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encBits) (encSilentOption encBits))
    (hSampleSS : IsPPTOn encUnit encBits (fun _ => sampleSS))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool
      (fun _ => hpkeAuthSenderKdfRedFresh K ks sampleSS aead knCap A) := by
  unfold hpkeAuthSenderKdfRedFresh
  realize_ppt

/-- Strict-PPT certificate for `(hpkeAuthSenderAeadRedSame K A).choose`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedSame_choose (K : AuthKEM) (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2)) :
    IsPPTOn encUnit encTripleBits (fun _ => (hpkeAuthSenderAeadRedSame K A).choose) := by
  unfold hpkeAuthSenderAeadRedSame
  dsimp only
  realize_ppt

/-- Strict-PPT certificate for `(hpkeAuthSenderAeadRedSame K A).forge`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedSame_forge (K : AuthKEM) (A : HPKEAuthSenderAdv)
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => (hpkeAuthSenderAeadRedSame K A).forge p.1 p.2) := by
  unfold hpkeAuthSenderAeadRedSame
  dsimp only
  realize_ppt

/-- Strict-PPT certificate for `hpkeAuthSenderAeadRedDiffInfo`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedDiffInfo (K : AuthKEM)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsPPTOn encUnit (encProd encBits encBits)
      (fun _ => hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A) := by
  unfold hpkeAuthSenderAeadRedDiffInfo
  realize_ppt

/-- Strict-PPT certificate for `hpkeAuthSenderAeadRedFreshEnc`. -/
theorem isPPTOn_hpkeAuthSenderAeadRedFreshEnc (K : AuthKEM)
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleSS : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : HPKEAuthSenderAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => K.keyGen))
    (hEncap : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => K.authEncap p.1 p.2))
    (hSampleSS : IsPPTOn encUnit encBits (fun _ => sampleSS))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hChoose : IsPPTOn (encProd encBits encBits) encHPKEAuthSenderChoice
      (fun p => A.choose p.1 p.2))
    (hForge : IsPPTOn encTripleBits encHPKEBaseQuery
      (fun p => A.forge p.1 p.2.1 p.2.2)) :
    IsPPTOn encUnit (encProd encBits encBits)
      (fun _ => hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A) := by
  unfold hpkeAuthSenderAeadRedFreshEnc
  realize_ppt

end Cslib.Crypto.Protocols.HPKE
