/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime
public import CslibFrontier.Crypto.Protocols.IoT.AuthKEMSecurity
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity
public import CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for EDHOC, AuthKEM-EDHOC, and Group OSCORE Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord` and `Cslib.Crypto.Protocols.AEAD.PolyCodec`) efficiency
certificates for every explicit security reduction defined across:

* `CslibFrontier.Crypto.Protocols.IoT.EDHOCSecurity` (shared exporter tail + 13 EDHOC SIGMA-I
  reductions),
* `CslibFrontier.Crypto.Protocols.IoT.AuthKEMSecurity` (14 `AuthKEM-EDHOC` reductions), and
* `CslibFrontier.Crypto.Protocols.IoT.GroupOSCORESecurity` (cross-mode PRF, Group Mode insider
  countersignature forger, 6 Pairwise Mode insider reductions, and 3 EDHOC / `AuthKEM-EDHOC` →
  Group OSCORE exporter-composition reductions).

The multi-sender Group OSCORE AEAD reductions (`kdfCPAReduction`, `hybridCPAReduction`,
`kdfIntCtxtReduction`, `slotIntCtxtReduction`) already carry direct `IsOraclePPTOn` certificates in
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime`.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.EDHOCSigmaEncCtx`: fixed-parameter encoding, exponent-sampler, and
  primitive-PPT context for RFC 9528 EDHOC SIGMA-I reductions.
* `Cslib.Crypto.Protocols.IoT.AuthKEMEncCtx`: fixed-parameter encoding and primitive-PPT context
  for `AuthKEM-EDHOC` reductions.
* `Cslib.Crypto.Protocols.IoT.GroupOSCOREEncCtx`: fixed-parameter encoding, exponent-sampler, and
  primitive-PPT context for RFC 10021 Group OSCORE reductions and EDHOC exporter compositions.

## Main results

* Shared exporter-tail certificates: `isPPTOn_edhocExporterKDFDist`,
  `isOraclePPTOn_edhocExporterToPRF`.
* RFC 9528 EDHOC SIGMA-I certificates: `isOraclePPTOn_edhocSigmaToRespSigForger`,
  `isOraclePPTOn_edhocSigmaToInitSigForger`, `isPPTOn_edhocSigmaToMsg2CRHF`,
  `isPPTOn_edhocSigmaToMsg3CRHF`, `isPPTOn_edhocSigmaToDDH`, `isPPTOn_edhocSigmaToDDHIdeal`,
  `isPPTOn_edhocSigmaToPRK2eKDF`, `isPPTOn_edhocSigmaToPRK2eKDFIdeal`,
  `isOraclePPTOn_edhocSigmaToPRK2ePRFAux`, `isOraclePPTOn_edhocSigmaToPRK2ePRF`,
  `isOraclePPTOn_edhocSigmaToPRK2ePRFIdeal`, `isPPTOn_edhocSigmaPostView`,
  `isPPTOn_edhocSigmaPostCont`.
* `AuthKEM-EDHOC` certificates: `isPPTOn_authKEMRunFromPRK3e2m`,
  `isOraclePPTOn_authKEMPRK3e2mToPRF`, `isPPTOn_authKEMPRK4e3mToKDF`,
  `isOraclePPTOn_authKEMPRK4e3mToPRF`, `isPPTOn_authKEMTailPostView`,
  `isPPTOn_authKEMTailPostCont`, `isPPTOn_authKEMFSToKemE`, `isPPTOn_authKEMFSToPRK2eKDF`,
  `isOraclePPTOn_authKEMFSToPRK2ePRF`, `isPPTOn_authKEMRespAuthToKemR`,
  `isPPTOn_authKEMInitAuthToKemI`, `isPPTOn_authKEMInitAuthExtract`,
  `isPPTOn_authKEMInitAuthToPRK4e3mKDF`, `isOraclePPTOn_authKEMInitAuthToPRK4e3mPRF`.
* RFC 10021 Group OSCORE & exporter-composition certificates:
  `isOraclePPTOn_groupOSCORECrossModeToPRF`, `isOraclePPTOn_groupOSCOREToCounterSigForger`,
  `isPPTOn_groupOSCOREPairwiseCPAToDDH`, `isPPTOn_groupOSCOREPairwiseCPAToKDF`,
  `isOraclePPTOn_groupOSCOREPairwiseCPAToAEAD`, `isPPTOn_groupOSCOREPairwiseIntCtxtToDDH`,
  `isPPTOn_groupOSCOREPairwiseIntCtxtToKDF`, `isOraclePPTOn_groupOSCOREPairwiseIntCtxtToAEAD`,
  `isPPTOn_edhocSigmaOSCOREToFSCPA`, `isPPTOn_edhocSigmaOSCOREToFSIntCtxt`,
  `isPPTOn_authKEMOSCOREToFSCPA`.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.AEAD Cslib.Probability Turing.MultiTapeTM
open scoped NonceCipher

/-! ### 1. Structure Encodings and Shared Word-Oracle / AEAD Experiment Helpers -/

section Encodings

variable {G MK K D CID Cred EAD PK SK Sig CT3 PKE SKE CTE PKR SKR CTR PKI SKI CTI SS
  M C N SID GID PT2 : Type} {q : ℕ}

/-- Polynomial-time encoding of `EDHOCLabel`. -/
abbrev encEDHOCLabel : EDHOCLabel ↪ List Bool :=
  encFinEnum EDHOCLabel

/-- Polynomial-time encoding of `GroupOSCOREMode`. -/
abbrev encGroupOSCOREMode : GroupOSCOREMode ↪ List Bool :=
  encFinEnum GroupOSCOREMode

/-- Polynomial-time encoding of `EDHOCRole` (`responder ↦ [false]`, `initiator ↦ [true]`). -/
def encEDHOCRole : EDHOCRole ↪ List Bool :=
  ⟨fun
    | .responder => [false]
    | .initiator => [true],
   fun a b h => by cases a <;> cases b <;> first | rfl | cases h⟩

/-- Framed triple encoding of a DDH challenge `(X, Y, Z)`. -/
abbrev encIoTDDHTriple (encG : G ↪ List Bool) : (G × G × G) ↪ List Bool :=
  encProd encG (encProd encG encG)

/-- Framed triple encoding of an EDHOC session/exporter key triple `(prkOut, ms, salt)`. -/
abbrev encKeyTriple (encK : K ↪ List Bool) : (K × K × K) ↪ List Bool :=
  encProd encK (encProd encK encK)

/-- Polynomial-time encoding of `KEM.Challenge PK CT SS`. -/
enc_structure encIoTKEMChallenge (encPK : PK ↪ List Bool) (encCT : CTE ↪ List Bool)
    (encSS : SS ↪ List Bool) : KEM.Challenge PK CTE SS where
  pk : encPK, ct : encCT, key : encSS

/-- Polynomial-time encoding of `EDHOCMsg1`. -/
enc_structure encEDHOCMsg1 (encG : G ↪ List Bool) (encCID : CID ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : EDHOCMsg1 G CID EAD where
  method : encNat, suite : encNat, gX : encG, cI : encCID, ead1 : encEAD

/-- Polynomial-time encoding of `EDHOCPlaintext2`. -/
enc_structure encEDHOCPlaintext2 (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    EDHOCPlaintext2 CID Cred Sig EAD where
  cR : encCID, idCredR : encCred, sig2 : encSig, ead2 : encEAD

/-- Polynomial-time encoding of `EDHOCMsg2`. -/
enc_structure encEDHOCMsg2 (encG : G ↪ List Bool) (encPT2 : PT2 ↪ List Bool) :
    EDHOCMsg2 G PT2 where
  gY : encG, ciphertext2 : encPT2

/-- Polynomial-time encoding of `EDHOCPlaintext3`. -/
enc_structure encEDHOCPlaintext3 (encCred : Cred ↪ List Bool) (encSig : Sig ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : EDHOCPlaintext3 Cred Sig EAD where
  idCredI : encCred, sig3 : encSig, ead3 : encEAD

/-- Polynomial-time encoding of `EDHOCMsg3`. -/
enc_structure encEDHOCMsg3 (encCT3 : CT3 ↪ List Bool) : EDHOCMsg3 CT3 where
  ciphertext3 : encCT3

/-- Polynomial-time encoding of `EDHOCSignMsg`. -/
enc_structure encEDHOCSignMsg (encD : D ↪ List Bool) (encK : K ↪ List Bool) :
    EDHOCSignMsg D K where
  role : encEDHOCRole, contextDigest : encD, macTag : encK

/-- Polynomial-time encoding of `EDHOCMsg2Binding`. -/
enc_structure encEDHOCMsg2Binding (encG : G ↪ List Bool) (encCID : CID ↪ List Bool)
    (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    EDHOCMsg2Binding G CID Cred EAD where
  gY : encG, msg1 : (encEDHOCMsg1 encG encCID encEAD), cR : encCID, idCredR : encCred,
  ead2 : encEAD

/-- Polynomial-time encoding of `EDHOCMsg3Binding`. -/
enc_structure encEDHOCMsg3Binding (encD : D ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : EDHOCMsg3Binding D Cred EAD where
  idCredI : encCred, th3 : encD, ead3 : encEAD

/-- Polynomial-time encoding of `AuthKEMMsg1`. -/
enc_structure encAuthKEMMsg1 (encPKE : PKE ↪ List Bool) (encCID : CID ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : AuthKEMMsg1 PKE CID EAD where
  method : encNat, suite : encNat, pkE : encPKE, cI : encCID, ead1 : encEAD

/-- Polynomial-time encoding of `AuthKEMPlaintext2`. -/
enc_structure encAuthKEMPlaintext2 (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encCTI : CTI ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    AuthKEMPlaintext2 CID Cred CTI EAD where
  cR : encCID, idCredR : encCred, ctI : encCTI, ead2 : encEAD

/-- Polynomial-time encoding of `AuthKEMMsg2`. -/
enc_structure encAuthKEMMsg2 (encCTE : CTE ↪ List Bool) (encPT2 : PT2 ↪ List Bool) :
    AuthKEMMsg2 CTE PT2 where
  ctE : encCTE, ciphertext2 : encPT2

/-- Polynomial-time encoding of `AuthKEMPlaintext3`. -/
enc_structure encAuthKEMPlaintext3 (encCred : Cred ↪ List Bool) (encK : K ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : AuthKEMPlaintext3 Cred K EAD where
  idCredI : encCred, mac3 : encK, ead3 : encEAD

/-- Polynomial-time encoding of `AuthKEMMsg3`. -/
enc_structure encAuthKEMMsg3 (encCTR : CTR ↪ List Bool) (encCT3 : CT3 ↪ List Bool) :
    AuthKEMMsg3 CTR CT3 where
  ctR : encCTR, ciphertext3 : encCT3

/-- Polynomial-time encoding of `AuthKEMEDHOCScheme.AuthKEMFSView`. -/
enc_structure encAuthKEMFSView (encPKE : PKE ↪ List Bool) (encCTE : CTE ↪ List Bool)
    (encCTR : CTR ↪ List Bool) (encCTI : CTI ↪ List Bool) (encPKR : PKR ↪ List Bool)
    (encSKR : SKR ↪ List Bool) (encPKI : PKI ↪ List Bool) (encSKI : SKI ↪ List Bool)
    (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool)
    (encCT3 : CT3 ↪ List Bool) :
    AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 where
  pkI : encPKI, skI : encSKI, pkR : encPKR, skR : encSKR,
  msg1 : (encAuthKEMMsg1 encPKE encCID encEAD),
  msg2 : (encAuthKEMMsg2 encCTE (encAuthKEMPlaintext2 encCID encCred encCTI encEAD)),
  msg3 : (encAuthKEMMsg3 encCTR encCT3)

/-- Polynomial-time encoding of `AuthKEMEDHOCScheme.AuthKEMRespAuthView`. -/
enc_structure encAuthKEMRespAuthView (encPKE : PKE ↪ List Bool) (encSKE : SKE ↪ List Bool)
    (encCTE : CTE ↪ List Bool) (encCTR : CTR ↪ List Bool) (encCTI : CTI ↪ List Bool)
    (encPKR : PKR ↪ List Bool) (encPKI : PKI ↪ List Bool) (encSKI : SKI ↪ List Bool)
    (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool)
    (encCT3 : CT3 ↪ List Bool) :
    AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 where
  pkE : encPKE, skE : encSKE, pkI : encPKI, skI : encSKI, pkR : encPKR,
  msg1 : (encAuthKEMMsg1 encPKE encCID encEAD),
  msg2 : (encAuthKEMMsg2 encCTE (encAuthKEMPlaintext2 encCID encCred encCTI encEAD)),
  msg3 : (encAuthKEMMsg3 encCTR encCT3)

/-- Polynomial-time encoding of `GroupOSCOREGroupPacket`. -/
enc_structure encGroupOSCOREGroupPacket (encC : C ↪ List Bool) (encSig : Sig ↪ List Bool) :
    GroupOSCOREGroupPacket C Sig where
  ciphertext : encC, counterSig : encSig

/-- Framed encoding of a single-user `NonceCipher` CPA query `(pair, ad, nonce)`. -/
abbrev encSingleCPAQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    (MessagePair M × D × N) ↪ List Bool :=
  encProd (encMessagePair encM) (encProd encD encN)

/-- Framed encoding of an optional single-user `NonceCipher` forgery. -/
abbrev encOptForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    Option (NonceCipher.Forgery C D N) ↪ List Bool :=
  encSilentOption (NonceCipher.encForgery encC encD encN)

/-- Framed encoding of an optional multi-sender Group OSCORE forgery over `SID × N`. -/
abbrev encOptMultiForgery (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encSID : SID ↪ List Bool) (encN : N ↪ List Bool) :
    Option (NonceCipher.Forgery C D (SID × N)) ↪ List Bool :=
  encSilentOption (NonceCipher.encForgery encC encD (encProd encSID encN))

/-- Framed encoding of a Group Mode protection query `(msg, ad, piv)`. -/
abbrev encGroupProtectQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) :
    (M × D × ℕ) ↪ List Bool :=
  encProd encM (encProd encD encNat)

/-- Framed encoding of a Group Mode countersignature payload `(ct, ad, nonce)`. -/
abbrev encCounterSigPayload (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : (C × D × N) ↪ List Bool :=
  encProd encC (encProd encD encN)

/-- Framed encoding of a Group Mode insider-authentication adversary output `(piv, ad, pkt)`. -/
abbrev encGroupAuthOutput (encD : D ↪ List Bool) (encC : C ↪ List Bool)
    (encSig : Sig ↪ List Bool) : (ℕ × D × GroupOSCOREGroupPacket C Sig) ↪ List Bool :=
  encProd encNat (encProd encD (encGroupOSCOREGroupPacket encC encSig))

/-- Framed encoding of an exporter-tail continuation input `(v, prkOut, ms, salt)`. -/
abbrev encExporterContIn {V : Type} (encV : V ↪ List Bool) (encK : K ↪ List Bool) :
    (V × K × K × K) ↪ List Bool :=
  encProd encV (encKeyTriple encK)

/-- Framed encoding of an AuthKEM post-`PRK_3e2m` prefix `(view, th3, ssI, idCredI, ead3)`. -/
abbrev encAuthKEMTailPref {V : Type} (encV : V ↪ List Bool) (encD : D ↪ List Bool)
    (encSS : SS ↪ List Bool) (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    (V × D × SS × Cred × EAD) ↪ List Bool :=
  encProd encV (encProd encD (encProd encSS (encProd encCred encEAD)))

/-- Framed encoding of a DH public-key pair with a derived key `((X, Y), k)`. -/
abbrev encGroupPairKey (encG : G ↪ List Bool) (encK : K ↪ List Bool) :
    ((G × G) × K) ↪ List Bool :=
  encProd (encProd encG encG) encK

/-- Framed encoding of `hashCtx2` input `(cR, idCredR, th2, ead2)`. -/
abbrev encHashCtx2In (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encD : D ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    (CID × Cred × D × EAD) ↪ List Bool :=
  encProd encCID (encProd encCred (encProd encD encEAD))

/-- Framed encoding of `hashCtx3` input `(idCredI, th3, ead3)`. -/
abbrev encHashCtx3In (encCred : Cred ↪ List Bool) (encD : D ↪ List Bool)
    (encEAD : EAD ↪ List Bool) : (Cred × D × EAD) ↪ List Bool :=
  encProd encCred (encProd encD encEAD)

/-- Framed encoding of `deriveSenderKey` input `(mk, gid, sid)`. -/
abbrev encSenderKeyIn (encMK : MK ↪ List Bool) (encGID : GID ↪ List Bool)
    (encSID : SID ↪ List Bool) : (MK × GID × SID) ↪ List Bool :=
  encProd encMK (encProd encGID encSID)

/-- Framed encoding of `derivePairwiseKey` input
`(baseKey, credS, credR, dhShared, gid, sid)`. -/
abbrev encPairwiseKeyIn (encK : K ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encG : G ↪ List Bool) (encGID : GID ↪ List Bool) (encSID : SID ↪ List Bool) :
    (K × Cred × Cred × G × GID × SID) ↪ List Bool :=
  encProd encK (encProd encCred (encProd encCred (encProd encG (encProd encGID encSID))))

/-- Framed encoding of an AuthKEM post-`PRK_3e2m` continuation input
`(view, ct3, prkOut, ms, salt)`. -/
abbrev encAuthKEMTailContIn {V : Type} (encV : V ↪ List Bool) (encCT3 : CT3 ↪ List Bool)
    (encK : K ↪ List Bool) : (V × CT3 × K × K × K) ↪ List Bool :=
  encProd encV (encProd encCT3 (encKeyTriple encK))

/-- Polynomial-time encoding of `EDHOCSession`. -/
enc_structure encEDHOCSession (encCred : Cred ↪ List Bool) (encEAD : EAD ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) : EDHOCSession Cred EAD K D where
  peerIdCred : encCred, ead2 : encEAD, ead3 : encEAD, th2 : encD, th3 : encD, th4 : encD,
  prkOut : encK, prkExporter : encK, oscoreMasterSecret : encK, oscoreMasterSalt : encK

/-- Polynomial-time encoding of `EDHOCSigmaScheme.RespState`. -/
enc_structure encEDHOCSigmaRespState (encExp : ZMod q ↪ List Bool)
    (encG : G ↪ List Bool) (encK : K ↪ List Bool) (encD : D ↪ List Bool)
    (encCID : CID ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    EDHOCSigmaScheme.RespState (q := q) G K D CID Cred EAD where
  y : encExp, msg1 : (encEDHOCMsg1 encG encCID encEAD), th2 : encD, th3 : encD, ead2 : encEAD,
  prk3e2m : encK, k3 : encK, iv3 : encK

/-- Polynomial-time encoding of `AuthKEMEDHOCScheme.RespState`. -/
enc_structure encAuthKEMRespState (encCID : CID ↪ List Bool) (encCred : Cred ↪ List Bool)
    (encCTI : CTI ↪ List Bool) (encSS : SS ↪ List Bool) (encK : K ↪ List Bool)
    (encD : D ↪ List Bool) (encEAD : EAD ↪ List Bool) :
    AuthKEMEDHOCScheme.RespState CID Cred CTI SS K D EAD where
  th2 : encD, pt2 : (encAuthKEMPlaintext2 encCID encCred encCTI encEAD), salt3e2m : encK,
  ssI : encSS

/-- Polynomial-time encoding of `NonceCipher.IntCtxtState`. -/
enc_structure encIoTIntCtxtState (encC : C ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : NonceCipher.IntCtxtState C D N where
  ok : encBool, seen : (encList encN), log : (encList (NonceCipher.encForgery encC encD encN))

end Encodings

section OracleHelpers

private theorem isOraclePPTOn_queryWord_const {Op Q R : Type} [DecidableEq Op] [Finite Op]
    (c : OracleCodec Op Q fun _ => R) {opEncoding : Op ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (hEncQ : ComputableInPolyTime c.encodeQuery encQ (encProd opEncoding encBits))
    {decR : List Bool → R} (hDecR : ComputableInPolyTime decR encBits encR) (maxReply : ℕ) :
    IsOraclePPTOn encQ encR (c.queryWord (fun _ => maxReply) (fun _ => decR)) :=
  IsOraclePPTOn.queryWord c (opEncoding := opEncoding) hEncQ
    (ComputableInPolyTime.const maxReply) (by realize_ppt)

private theorem polyCodec_query_len_bound {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ q : Q, (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
  obtain ⟨c, d, hbound⟩ := pc.hDecodeQuery.polyBounded_length.exists_le
  refine ⟨c * 2 ^ d, d, fun q => ?_⟩
  have hdec := hbound (pc.codec.encodeQuery q)
  rw [pc.codec.decodeQuery_encodeQuery] at hdec
  have hu : (encFinEnum Unit (pc.codec.encodeQuery q).1).length = 0 := by
    cases (pc.codec.encodeQuery q).1
    rfl
  have hdec' : (encQ q).length + 1 ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := by
    have heq : (encProd (encFinEnum Unit) encBits (pc.codec.encodeQuery q)).length + 1 =
        (pc.codec.encodeQuery q).2.length + 2 := by
      rw [length_encProd, hu, encBits_apply]
      omega
    have hq' : (encSilentOption encQ (some q)).length = (encQ q).length + 1 := by enc_len
    rwa [hq', heq] at hdec
  have hpow : ((pc.codec.encodeQuery q).2.length + 2) ^ d ≤
      2 ^ d * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) d
  nlinarith

private theorem simulate_functionOracle_stateless {Q₁ Q₂ Q₃ R₁ : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Unit Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → ProbOracleComp spec₂ R₁) (req : Unit × List Bool) :
    ProbOracleComp.simulate sim (c.functionOracle h req) =
      c.functionOracle (fun q => ProbOracleComp.simulate sim (h q)) req := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q => exact ProbOracleComp.simulate_map sim (c.encodeReply q) (h q)

private theorem isOraclePPTOn_toWord_simulate_adapt
    {Q₁ R₁ Q₂ R₂ α β Caller : Type}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    (pcIn : PolyCodec Q₁ R₁ encQ₁ encR₁)
    (pcOut : PolyCodec Q₂ R₂ encQ₂ encR₂)
    {AWord : α → FunctionOracleComp Unit β}
    (hA : IsOraclePPTOn encSrc encOut AWord)
    {prepare : Caller → α}
    (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {typed : Caller → Q₁ → ProbOracleComp (fun _ : Q₂ => R₂) R₁}
    (hTyped : IsOraclePPTOn (encProd encCaller encQ₁) encR₁
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 p.2)) :
    IsOraclePPTOn encCaller encOut fun a =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (ProbOracleComp.simulate (typed a) (pcIn.codec.adapt (AWord (prepare a)))) := by
  have hDecQ := pcIn.hDecodeQuery
  have hEncR := pcIn.hEncodeReply
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encCaller (encFinEnum Unit)) encBits
      (fun p => pcIn.codec.functionOracle
        (fun q => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 q)) p.2) := by
    refine (by realize_ppt [encStatelessHandlerCall] :
      IsOraclePPTOn (encStatelessHandlerCall encCaller (encFinEnum Unit)) encBits
        (fun p =>
          if (pcIn.codec.decodeQuery p.2).isSome then
            let q := (pcIn.codec.decodeQuery p.2).getD pcIn.defaultQuery
            pcIn.codec.encodeReply q <$>
              pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 q)
          else pure [])).of_eq fun ⟨a, req⟩ => ?_
    unfold OracleCodec.functionOracle
    cases pcIn.codec.decodeQuery req <;> simp
  refine (hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (handler := fun a req => pcIn.codec.functionOracle
      (fun q => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed a q)) req)
    hPrepare hHandler).of_eq fun a => ?_
  simp only [OracleCodec.toWord, OracleCodec.adapt, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h (AWord (prepare a))) (funext fun req => ?_)
  rw [simulate_functionOracle_stateless]
  simp only [OracleCodec.functionOracle]
  cases pcIn.codec.decodeQuery req with
  | none => rfl
  | some q => simp only [ProbOracleComp.simulate_query]

private theorem isPPTOn_functionOracle_closed
    {Q R Caller State : Type}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encCaller : Caller ↪ List Bool} {encSt : State ↪ List Bool}
    (pc : PolyCodec Q R encQ encR)
    {typed : Caller → Q → StateT State ProbComp R}
    (hTyped : IsPPTOn (encProd encCaller (encProd encQ encSt)) (encProd encR encSt)
      fun p => typed p.1 p.2.1 p.2.2) :
    IsPPTOn (encHandlerCall encCaller (encFinEnum Unit) encSt) (encProd encBits encSt)
      (fun ⟨a, req, st⟩ => pc.codec.functionOracle (typed a) req st) := by
  have hLift : IsOraclePPTOn (Operation := Empty)
      (encProd encCaller (encProd encQ encSt)) (encProd encR encSt)
      (fun p => ProbOracleComp.sample (typed p.1 p.2.1 p.2.2)) :=
    hTyped.isOraclePPTOn
  have hOpen := IsOraclePPTOn.functionOracle_state (External := Empty)
    (opEncoding := encFinEnum Unit)
    (typed := fun a q st => ProbOracleComp.sample (typed a q st))
    pc.codec pc.defaultQuery pc.hDecodeQuery pc.hEncodeReply hLift
  refine (hOpen.congr fun ⟨a, req, st⟩ _ _ _ => ?_).isPPTOn
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  dsimp only [OracleCodec.functionOracle]
  cases pc.codec.decodeQuery req with
  | none =>
    change (pure ([], st) : FunctionOracleComp Empty (List Bool × State)) =
      ProbOracleComp.sample (pure ([], st))
    exact (ProbOracleComp.sample_pure ([], st)).symm
  | some q =>
    let hEmpty : StateT State (FunctionOracleComp Empty) R :=
      fun s => ProbOracleComp.sample (typed a q s)
    change (pc.codec.encodeReply q <$> hEmpty).run st =
      ProbOracleComp.sample ((pc.codec.encodeReply q <$> typed a q).run st)
    rw [StateT.run_map, StateT.run_map, ProbOracleComp.sample_map]
    rfl

private theorem isPPTOn_nonceCipher_cpaExperiment
    {K M D C N α Caller : Type} [DecidableEq N]
    {encK : K ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN : N ↪ List Bool}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool}
    (pc : PolyCodec (MessagePair M × D × N) (Option C)
      (encSingleCPAQuery encM encD encN) (encSilentOption encC))
    (E : NonceCipher K M D C N) (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hEnc : ComputableInPolyTime (fun p : K × M × D × N => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK encM encD encN) encC)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidN : ComputableInPolyTime validN encN encBool)
    {keyOf : Caller → K} (hKey : ComputableInPolyTime keyOf encCaller encK)
    {prepare : Caller → α} (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {AWord : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encSrc encBool AWord) :
    IsPPTOn encCaller encBool fun a =>
      E.cpaExperiment (pure (keyOf a)) valid validN (pc.codec.adapt (AWord (prepare a))) bit := by
  have hTyped : IsPPTOn
      (encProd encCaller
        (encProd (encSingleCPAQuery encM encD encN) (encProd encBool (encList encN))))
      (encProd (encSilentOption encC) (encProd encBool (encList encN)))
      (fun p => E.cpaOracle valid validN (keyOf p.1) bit p.2.1 p.2.2) := by
    cases bit <;>
    · unfold NonceCipher.cpaOracle MessagePair.select
      dsimp only [cond]
      realize_ppt
  have hHandler := isPPTOn_functionOracle_closed
    (typed := fun a => E.cpaOracle valid validN (keyOf a) bit) pc hTyped
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_bound pc
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let growth (_ : Caller) (w : List Bool) : ℕ := 2 * Q w + 8
  have hRun := hA.run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encProd encBool (encList encN))
    (handler := fun a req st => pc.codec.functionOracle (E.cpaOracle valid validN (keyOf a) bit)
      req st)
    hPrepare hHandler (.const (true, [])) (fun _ _ => True) (fun _ => trivial)
    (growth := growth) (by dsimp only [growth, Q]; growth_poly)
    fun a req st _ res hres => by
      refine ⟨trivial, ?_⟩
      unfold OracleCodec.functionOracle at hres
      cases hd : pc.codec.decodeQuery req with
      | none =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval (pure ([], st))).support at hres
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres
        exact Nat.le_add_right _ _
      | some q =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval ((pc.codec.encodeReply q <$>
          E.cpaOracle valid validN (keyOf a) bit q).run st)).support at hres
        rw [StateT.run_map, ProbComp.eval_map] at hres
        obtain ⟨raw, hraw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
        have hreq := (pc.codec.decodeQuery_eq_some_iff req q).mp hd
        rcases q with ⟨pair, d, nonce⟩
        have hQ : (encSingleCPAQuery encM encD encN (pair, d, nonce)).length ≤ Q req.2 := by
          rw [← hreq]
          exact hqLen (pair, d, nonce)
        have hN : (encN nonce).length ≤ Q req.2 := by
          enc_len [encSingleCPAQuery] at hQ ⊢
        rcases st with ⟨ok, seen⟩
        dsimp only [StateT.run, NonceCipher.cpaOracle] at hraw
        split_ifs at hraw <;>
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hraw
          subst hraw
          enc_len [growth]
  refine (hRun.map (f := fun p : Bool × Bool × List N => p.2.1 && p.1) (by realize_ppt)).congr
    fun a => ?_
  simp only [NonceCipher.cpaExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, OracleCodec.interpret_adapt]
  rfl

private theorem isPPTOn_nonceCipher_intCtxtExperiment
    {K M D C N α Caller : Type} [DecidableEq C] [DecidableEq D] [DecidableEq N]
    {encK : K ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encC : C ↪ List Bool} {encN : N ↪ List Bool}
    {encSrc : α ↪ List Bool} {encCaller : Caller ↪ List Bool}
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option C)
      (NonceCipher.encEncQuery encM encD encN) (encSilentOption encC))
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validN : N → Bool)
    (hEnc : ComputableInPolyTime (fun p : K × M × D × N => E.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK encM encD encN) encC)
    (hDec : ComputableInPolyTime (fun p : K × C × D × N => E.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput encK encC encD encN) (encSilentOption encM))
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidN : ComputableInPolyTime validN encN encBool)
    {keyOf : Caller → K} (hKey : ComputableInPolyTime keyOf encCaller encK)
    {prepare : Caller → α} (hPrepare : ComputableInPolyTime prepare encCaller encSrc)
    {AWord : α → FunctionOracleComp Unit (Option (NonceCipher.Forgery C D N))}
    (hA : IsOraclePPTOn encSrc (encOptForgery encC encD encN) AWord) :
    IsPPTOn encCaller encBool fun a =>
      E.intCtxtExperiment (pure (keyOf a)) validMsg validN
        (pc.codec.adapt (AWord (prepare a))) := by
  have hTyped : IsPPTOn
      (encProd encCaller
        (encProd (NonceCipher.encEncQuery encM encD encN) (encIoTIntCtxtState encC encD encN)))
      (encProd (encSilentOption encC) (encIoTIntCtxtState encC encD encN))
      (fun p => E.intCtxtOracle validMsg validN (keyOf p.1) p.2.1 p.2.2) := by
    unfold NonceCipher.intCtxtOracle
    realize_ppt
  have hHandler := isPPTOn_functionOracle_closed
    (typed := fun a => E.intCtxtOracle validMsg validN (keyOf a)) pc hTyped
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_bound pc
  obtain ⟨ck, dk, hkLen⟩ := hKey.polyBounded_length.exists_le
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let Q (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let KLen (a : Caller) : ℕ := ck * ((encCaller a).length + 1) ^ dk
  let CLen (a : Caller) (w : List Bool) : ℕ := ce * (2 * KLen a + 6 * Q w + 8) ^ de
  let growth (a : Caller) (w : List Bool) : ℕ := 64 * Q w + 16 * CLen a w + 64
  have hRun := hA.run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encIoTIntCtxtState encC encD encN)
    (handler := fun a req st => pc.codec.functionOracle
      (E.intCtxtOracle validMsg validN (keyOf a)) req st)
    hPrepare hHandler (.const ⟨true, [], []⟩) (fun _ _ => True) (fun _ => trivial)
    (growth := growth) (by dsimp only [growth, CLen, KLen, Q]; growth_poly)
    fun a req st _ res hres => by
      refine ⟨trivial, ?_⟩
      unfold OracleCodec.functionOracle at hres
      cases hd : pc.codec.decodeQuery req with
      | none =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval (pure ([], st))).support at hres
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        subst hres
        exact Nat.le_add_right _ _
      | some q =>
        simp only [hd] at hres
        change res ∈ (ProbComp.eval ((pc.codec.encodeReply q <$>
          E.intCtxtOracle validMsg validN (keyOf a) q).run st)).support at hres
        rw [StateT.run_map, ProbComp.eval_map] at hres
        obtain ⟨raw, hraw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
        have hreq := (pc.codec.decodeQuery_eq_some_iff req q).mp hd
        have hQ : (NonceCipher.encEncQuery encM encD encN q).length ≤ Q req.2 := by
          rw [← hreq]
          exact hqLen q
        have hM : (encM q.msg).length ≤ Q req.2 := by
          enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
        have hD : (encD q.ad).length ≤ Q req.2 := by
          enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
        have hN : (encN q.nonce).length ≤ Q req.2 := by
          enc_len [NonceCipher.encEncQuery_apply] at hQ ⊢
        have hK : (encK (keyOf a)).length ≤ KLen a := hkLen a
        have hC : (encC (E.encrypt (keyOf a) q.msg q.ad q.nonce)).length ≤ CLen a req.2 := by
          refine (heLen (keyOf a, q.msg, q.ad, q.nonce)).trans
            (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left ?_ de))
          enc_len
        dsimp only [StateT.run, NonceCipher.intCtxtOracle] at hraw
        split_ifs at hraw <;>
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hraw
          subst hraw
          enc_len [encIoTIntCtxtState_apply, NonceCipher.encForgery_apply, growth]
  have hWins : ComputableInPolyTime
      (fun p : Caller × Option (NonceCipher.Forgery C D N) × NonceCipher.IntCtxtState C D N =>
        E.intCtxtWins validN (keyOf p.1) p.2.1 p.2.2)
      (encProd encCaller
        (encProd (encOptForgery encC encD encN) (encIoTIntCtxtState encC encD encN)))
      encBool := by
    unfold NonceCipher.intCtxtWins
    realize_ppt
  refine (hRun.map_with (f := fun a p => E.intCtxtWins validN (keyOf a) p.1 p.2) hWins).congr
    fun a => ?_
  simp only [NonceCipher.intCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, OracleCodec.interpret_adapt]
  rfl

end OracleHelpers

/-! ### 2. Shared EDHOC Exporter-Tail Certificates -/

section ExporterTailCerts

variable {V K : Type}

/-- **Strict-PPT certificate for `edhocExporterKDFDist`**. -/
theorem isPPTOn_edhocExporterKDFDist
    {encV : V ↪ List Bool} {encK : K ↪ List Bool}
    (exportKey : K → Bool → K)
    (hExport : ComputableInPolyTime (fun p : K × Bool => exportKey p.1 p.2)
      (encProd encK encBool) encK)
    (sampleV : ProbComp V) (hSampleV : IsPPTOn encUnit encV fun _ => sampleV)
    (cont : V → K → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encExporterContIn encV encK) encBool
      fun (v, prkOut, ms, salt) => cont v prkOut ms salt) :
    IsPPTOn (encProd encK encK) encBool
      fun (prkOut, prkExp) => edhocExporterKDFDist exportKey sampleV cont prkOut prkExp := by
  unfold edhocExporterKDFDist
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocExporterToPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocExporterToPRF [Fintype K] [Nonempty K]
    {encV : V ↪ List Bool} {encK : K ↪ List Bool}
    (hUnifK : IsPPTOn encUnit encK fun _ => ProbComp.uniform K)
    (sampleV : ProbComp V) (hSampleV : IsPPTOn encUnit encV fun _ => sampleV)
    (cont : V → K → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encExporterContIn encV encK) encBool
      fun (v, prkOut, ms, salt) => cont v prkOut ms salt)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op Bool fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery encBool (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (edhocExporterToPRF sampleV cont) := by
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (edhocExporterToPRF sampleV cont)) = (fun _ => do
        let v ← ProbOracleComp.sample sampleV
        let uOut ← ProbOracleComp.sample ($ᵗ K)
        let ms ← c.queryWord (fun _ => maxReply) (fun _ => decK) false
        let salt ← c.queryWord (fun _ => maxReply) (fun _ => decK) true
        ProbOracleComp.sample (cont v uOut ms salt)) := by
    funext _
    simp only [edhocExporterToPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

end ExporterTailCerts

/-! ### 3. Fixed-Parameter RFC 9528 EDHOC SIGMA-I PPT Certificates -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for an
`EDHOCSigmaScheme`. -/
structure EDHOCSigmaEncCtx {G K D CID Cred EAD PK SK Sig CT3 : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
    (S : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3)
    (sampleExp : ProbComp (ZMod q)) (St₁ St₂ St₃ : Type) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags. -/
  encK : K ↪ List Bool
  /-- Encoding of transcript digests. -/
  encD : D ↪ List Bool
  /-- Encoding of connection identifiers. -/
  encCID : CID ↪ List Bool
  /-- Encoding of credential identifiers. -/
  encCred : Cred ↪ List Bool
  /-- Encoding of external authorization data. -/
  encEAD : EAD ↪ List Bool
  /-- Encoding of signature verification keys. -/
  encPK : PK ↪ List Bool
  /-- Encoding of signature signing keys. -/
  encSK : SK ↪ List Bool
  /-- Encoding of signatures. -/
  encSig : Sig ↪ List Bool
  /-- Encoding of `message_3` ciphertexts. -/
  encCT3 : CT3 ↪ List Bool
  /-- Encoding of MITM phase-1 state. -/
  encSt₁ : St₁ ↪ List Bool
  /-- Encoding of MITM phase-2 state. -/
  encSt₂ : St₂ ↪ List Bool
  /-- Encoding of MITM phase-3 state. -/
  encSt₃ : St₃ ↪ List Bool
  /-- Strict-PPT scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp fun _ => sampleExp
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK fun _ => ProbComp.uniform K
  /-- Poly-time scalar multiplication `(s, X) ↦ s • X`. -/
  hSmul : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Strict-PPT signature key generation. -/
  hSigKeyGen : IsPPTOn encUnit (encProd encPK encSK) fun _ => S.sigScheme.keyGen
  /-- Strict-PPT signing algorithm. -/
  hSigSign : IsPPTOn (encProd encSK (encEDHOCSignMsg encD encK)) encSig
    fun (sk, m) => S.sigScheme.sign sk m
  /-- Poly-time signature verification. -/
  hSigVerify : ComputableInPolyTime
    (fun (pk, m, σ) => S.sigScheme.verify pk m σ)
    (encProd encPK (encProd (encEDHOCSignMsg encD encK) encSig)) encBool
  /-- Poly-time `hashTH2`. -/
  hHashTH2 : ComputableInPolyTime (fun (gY, m1) => S.hashTH2 gY m1)
    (encProd encG (encEDHOCMsg1 encG encCID encEAD)) encD
  /-- Poly-time `hashCtx2`. -/
  hHashCtx2 : ComputableInPolyTime (fun (cR, idR, th2, ead2) => S.hashCtx2 cR idR th2 ead2)
    (encHashCtx2In encCID encCred encD encEAD) encD
  /-- Poly-time `hashTH3`. -/
  hHashTH3 : ComputableInPolyTime (fun (th2, pt2) => S.hashTH3 th2 pt2)
    (encProd encD (encEDHOCPlaintext2 encCID encCred encSig encEAD)) encD
  /-- Poly-time `hashCtx3`. -/
  hHashCtx3 : ComputableInPolyTime (fun (idI, th3, ead3) => S.hashCtx3 idI th3 ead3)
    (encHashCtx3In encCred encD encEAD) encD
  /-- Poly-time `hashTH4`. -/
  hHashTH4 : ComputableInPolyTime (fun (th3, pt3) => S.hashTH4 th3 pt3)
    (encProd encD (encEDHOCPlaintext3 encCred encSig encEAD)) encD
  /-- Poly-time `extractDH`. -/
  hExtractDH : ComputableInPolyTime (fun (th2, z) => S.extractDH th2 z) (encProd encD encG) encK
  /-- Poly-time `expand`. -/
  hExpand : ComputableInPolyTime (fun (k, lbl, d) => S.expand k lbl d)
    (encProd encK (encProd encEDHOCLabel encD)) encK
  /-- Poly-time `exportKey`. -/
  hExportKey : ComputableInPolyTime (fun (k, b) => S.exportKey k b) (encProd encK encBool) encK
  /-- Poly-time `mask2`. -/
  hMask2 : ComputableInPolyTime (fun (ks, pt2) => S.mask2 ks pt2)
    (encProd encK (encEDHOCPlaintext2 encCID encCred encSig encEAD))
    (encEDHOCPlaintext2 encCID encCred encSig encEAD)
  /-- Poly-time `aead3.encrypt`. -/
  hAead3Enc : ComputableInPolyTime
    (fun (k, pt3, ad, iv) => S.aead3.encrypt k pt3 ad iv)
    (encNonceCipherInput encK (encEDHOCPlaintext3 encCred encSig encEAD) encD encK) encCT3
  /-- Poly-time `aead3.decrypt`. -/
  hAead3Dec : ComputableInPolyTime
    (fun (k, ct3, ad, iv) => S.aead3.decrypt k ct3 ad iv)
    (encNonceCipherInput encK encCT3 encD encK)
    (encSilentOption (encEDHOCPlaintext3 encCred encSig encEAD))

section EDHOCSigmaCerts

variable {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃ : Type}

private structure EDHOCSigmaStageArgs (G K PK SK : Type) where
  pkI : PK
  skI : SK
  pkR : PK
  skR : SK
  X : G
  Y : G
  prk2e : K
  optOverride : Option (K × K × K)

private enc_structure encEDHOCSigmaStageArgs (encG : G ↪ List Bool) (encK : K ↪ List Bool)
    (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    EDHOCSigmaStageArgs G K PK SK where
  pkI : encPK, skI : encSK, pkR : encPK, skR : encSK, X : encG, Y : encG, prk2e : encK,
  optOverride : (encSilentOption (encKeyTriple encK))

variable {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype K] [Nonempty K]
  {S : EDHOCSigmaScheme G q K D CID Cred EAD PK SK Sig CT3} {sampleExp : ProbComp (ZMod q)}
  (ctx : EDHOCSigmaEncCtx S sampleExp St₁ St₂ St₃)

/-- `EDHOCMsg1` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encM1 := encEDHOCMsg1 ctx.encG ctx.encCID ctx.encEAD
/-- `EDHOCPlaintext2` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encPT2 := encEDHOCPlaintext2 ctx.encCID ctx.encCred ctx.encSig ctx.encEAD
/-- `EDHOCMsg2` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encM2 := encEDHOCMsg2 ctx.encG ctx.encPT2
/-- `EDHOCMsg3` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encM3 := encEDHOCMsg3 ctx.encCT3
/-- `EDHOCSignMsg` encoding shorthand for `ctx`. -/
abbrev EDHOCSigmaEncCtx.encSMsg := encEDHOCSignMsg ctx.encD ctx.encK
/-- MITM phase-1 input encoding `(pkI, pkR, msg1)`. -/
abbrev EDHOCSigmaEncCtx.encP1In := encProd ctx.encPK (encProd ctx.encPK ctx.encM1)
/-- MITM phase-1 output encoding `(msg1, st₁)`. -/
abbrev EDHOCSigmaEncCtx.encP1Out := encProd ctx.encM1 ctx.encSt₁
/-- MITM phase-2 input encoding `(st₁, msg2)`. -/
abbrev EDHOCSigmaEncCtx.encP2In := encProd ctx.encSt₁ ctx.encM2
/-- MITM phase-2 output encoding `(msg2, st₂)`. -/
abbrev EDHOCSigmaEncCtx.encP2Out := encProd ctx.encM2 ctx.encSt₂
/-- MITM phase-3 input encoding `(st₂, optMsg3)`. -/
abbrev EDHOCSigmaEncCtx.encP3In := encProd ctx.encSt₂ (encSilentOption ctx.encM3)
/-- MITM phase-3 output encoding `(optMsg3, st₃)`. -/
abbrev EDHOCSigmaEncCtx.encP3Out := encProd (encSilentOption ctx.encM3) ctx.encSt₃
/-- Forward-secrecy `guess` input encoding `(st₃, skI, skR, optChallengeKeys)`. -/
abbrev EDHOCSigmaEncCtx.encGuessIn :=
  encProd ctx.encSt₃
    (encProd ctx.encSK (encProd ctx.encSK (encSilentOption (encKeyTriple ctx.encK))))
/-- Post-handshake exporter view encoding `Option (St₃ × SK × SK × Bool)`. -/
abbrev EDHOCSigmaEncCtx.encPostView :=
  encSilentOption (encProd ctx.encSt₃ (encProd ctx.encSK (encProd ctx.encSK encBool)))
/-- `EDHOCMsg2Binding` pair encoding. -/
abbrev EDHOCSigmaEncCtx.encM2BindPair :=
  encProd (encEDHOCMsg2Binding ctx.encG ctx.encCID ctx.encCred ctx.encEAD)
    (encEDHOCMsg2Binding ctx.encG ctx.encCID ctx.encCred ctx.encEAD)
/-- `EDHOCMsg3Binding` pair encoding. -/
abbrev EDHOCSigmaEncCtx.encM3BindPair :=
  encProd (encEDHOCMsg3Binding ctx.encD ctx.encCred ctx.encEAD)
    (encEDHOCMsg3Binding ctx.encD ctx.encCred ctx.encEAD)

private theorem computable_edhocSigma_resp1WithSig
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (y, msg1, sig2) => S.resp1WithSig y p.cR p.idCredR p.ead2 msg1 sig2)
      (encProd ctx.encExp (encProd ctx.encM1 ctx.encSig))
      (encProd ctx.encM2
        (encEDHOCSigmaRespState (Cred := Cred) ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encCID
          ctx.encEAD)) := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashTH3
  unfold EDHOCSigmaScheme.resp1WithSig
  dsimp only
  realize_ppt

private theorem isPPTOn_edhocSigma_resp1 (p : EDHOCSigmaScheme.SessionParams CID Cred EAD) :
    IsPPTOn (encProd ctx.encSK (encProd ctx.encExp ctx.encM1))
      (encProd ctx.encM2
        (encEDHOCSigmaRespState (Cred := Cred) ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encCID
          ctx.encEAD))
      fun (skR, y, msg1) => S.resp1 skR y p.cR p.idCredR p.ead2 msg1 := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hHashCtx2
  have := ctx.hExpand
  have := ctx.hSigSign
  have := computable_edhocSigma_resp1WithSig ctx p
  unfold EDHOCSigmaScheme.resp1
  dsimp only
  realize_ppt

private theorem computable_edhocSigma_init2WithSig
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (pkR, x, msg1, msg2, sig3) =>
        S.init2WithSig pkR x p.idCredI p.ead3 msg1 msg2 sig3)
      (encProd ctx.encPK (encProd ctx.encExp (encProd ctx.encM1 (encProd ctx.encM2 ctx.encSig))))
      (encSilentOption
        (encProd ctx.encM3 (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD))) := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashCtx2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := ctx.hExportKey
  unfold EDHOCSigmaScheme.init2WithSig
  dsimp only
  realize_ppt

private theorem isPPTOn_edhocSigma_init2 (p : EDHOCSigmaScheme.SessionParams CID Cred EAD) :
    IsPPTOn
      (encProd ctx.encPK (encProd ctx.encSK (encProd ctx.encExp (encProd ctx.encM1 ctx.encM2))))
      (encSilentOption
        (encProd ctx.encM3 (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD)))
      fun (pkR, skI, x, msg1, msg2) => S.init2 pkR skI x p.idCredI p.ead3 msg1 msg2 := by
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashCtx2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hSigSign
  have := computable_edhocSigma_init2WithSig ctx p
  unfold EDHOCSigmaScheme.init2
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToRespSigForger`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToRespSigForger
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCSignMsg D K) fun _ => Sig)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encSMsg (encProd opEncoding encBits))
    (decSig : List Bool → Sig) (hDecSig : ComputableInPolyTime decSig encBits ctx.encSig)
    (maxReply : ℕ) :
    IsOraclePPTOn ctx.encPK (encProd ctx.encSMsg ctx.encSig) fun pkR =>
      c.toWord (fun _ => maxReply) (fun _ => decSig)
        (S.edhocSigmaToRespSigForger sampleExp p M pkR) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hHashCtx2
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashTH3
  have := computable_edhocSigma_resp1WithSig ctx p
  have := isOraclePPTOn_queryWord_const c hEncQ hDecSig maxReply
  have heq : (fun pkR => c.toWord (fun _ => maxReply) (fun _ => decSig)
      (S.edhocSigmaToRespSigForger sampleExp p M pkR)) = (fun pkR => do
        let (pkI, _) ← ProbOracleComp.sample S.sigScheme.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let msg1I := S.init1 p.method p.suite x p.cI p.ead1
        let (msg1R, st₁) ← ProbOracleComp.sample (M.phase1 pkI pkR msg1I)
        let gY := y • S.g
        let th2R := S.hashTH2 gY msg1R
        let prk2eR := S.extractDH th2R (y • msg1R.gX)
        let ctx2R := S.hashCtx2 p.cR p.idCredR th2R p.ead2
        let mac2R := S.expand prk2eR .mac2 ctx2R
        let sig2 ← c.queryWord (fun _ => maxReply) (fun _ => decSig) ⟨.responder, ctx2R, mac2R⟩
        let (msg2R, _) := S.resp1WithSig y p.cR p.idCredR p.ead2 msg1R sig2
        let (msg2I, _) ← ProbOracleComp.sample (M.phase2 st₁ msg2R)
        let th2I := S.hashTH2 msg2I.gY msg1I
        let prk2eI := S.extractDH th2I (x • msg2I.gY)
        let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
        let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
        let mac2I := S.expand prk2eI .mac2 ctx2I
        return (⟨.responder, ctx2I, mac2I⟩, pt2I.sig2)) := by
    funext pkR
    simp only [EDHOCSigmaScheme.edhocSigmaToRespSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  unfold EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToInitSigForger`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToInitSigForger [Inhabited Sig]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => M.phase3 st₂ om3)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCSignMsg D K) fun _ => Sig)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encSMsg (encProd opEncoding encBits))
    (decSig : List Bool → Sig) (hDecSig : ComputableInPolyTime decSig encBits ctx.encSig)
    (maxReply : ℕ) :
    IsOraclePPTOn ctx.encPK (encProd ctx.encSMsg ctx.encSig) fun pkI =>
      c.toWord (fun _ => maxReply) (fun _ => decSig)
        (S.edhocSigmaToInitSigForger sampleExp p M pkI) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashCtx2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hAead3Dec
  have := ctx.hHashTH4
  have := ctx.hExportKey
  have := computable_edhocSigma_init2WithSig ctx p
  have := isOraclePPTOn_queryWord_const c hEncQ hDecSig maxReply
  let step : PK × ZMod q × EDHOCMsg1 G CID EAD ×
      EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) →
      FunctionOracleComp Op (Option (EDHOCMsg3 CT3)) := fun (pkR, x, msg1I, msg2I) =>
    let th2I := S.hashTH2 msg2I.gY msg1I
    let prk2eI := S.extractDH th2I (x • msg2I.gY)
    let pt2I := S.mask2 (S.expand prk2eI .keystream2 th2I) msg2I.ciphertext2
    let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2I pt2I.ead2
    let mac2I := S.expand prk2eI .mac2 ctx2I
    if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then do
      let th3I := S.hashTH3 th2I pt2I
      let ctx3I := S.hashCtx3 p.idCredI th3I p.ead3
      let mac3I := S.expand prk2eI .mac3 ctx3I
      let sig3 ← c.queryWord (fun _ => maxReply) (fun _ => decSig) ⟨.initiator, ctx3I, mac3I⟩
      pure ((S.init2WithSig pkR x p.idCredI p.ead3 msg1I msg2I sig3).map Prod.fst)
    else pure none
  have hStep : IsOraclePPTOn
      (encProd ctx.encPK (encProd ctx.encExp (encProd ctx.encM1 ctx.encM2)))
      (encSilentOption ctx.encM3) step := by
    dsimp only [step]
    realize_ppt
  have heq : (fun pkI => c.toWord (fun _ => maxReply) (fun _ => decSig)
      (S.edhocSigmaToInitSigForger sampleExp p M pkI)) = (fun pkI => do
        let (pkR, skR) ← ProbOracleComp.sample S.sigScheme.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let msg1I := S.init1 p.method p.suite x p.cI p.ead1
        let (msg1R, st₁) ← ProbOracleComp.sample (M.phase1 pkI pkR msg1I)
        let (msg2R, stR) ← ProbOracleComp.sample (S.resp1 skR y p.cR p.idCredR p.ead2 msg1R)
        let (msg2I, st₂) ← ProbOracleComp.sample (M.phase2 st₁ msg2R)
        let optMsg3I ← step (pkR, x, msg1I, msg2I)
        let (optMsg3R, _) ← ProbOracleComp.sample (M.phase3 st₂ optMsg3I)
        match optMsg3R with
        | none => return (⟨.initiator, stR.th3, stR.k3⟩, default)
        | some msg3R =>
          match S.aead3.decrypt stR.k3 msg3R.ciphertext3 stR.th3 stR.iv3 with
          | none => return (⟨.initiator, stR.th3, stR.k3⟩, default)
          | some pt3R =>
            let ctx3R := S.hashCtx3 pt3R.idCredI stR.th3 pt3R.ead3
            let mac3R := S.expand stR.prk3e2m .mac3 ctx3R
            return (⟨.initiator, ctx3R, mac3R⟩, pt3R.sig3)) := by
    funext pkI
    simp only [EDHOCSigmaScheme.edhocSigmaToInitSigForger, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, step]
    refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ => ?_))))))
    split_ifs
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample,
        bind_assoc, pure_bind]
      refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun p₃ => ?_))
      rcases p₃ with ⟨_ | m3, _⟩
      · rfl
      · dsimp only
        cases S.aead3.decrypt _ m3.ciphertext3 _ _ <;> rfl
    · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, pure_bind]
      refine congrArg (Bind.bind _) (funext fun p₃ => ?_)
      rcases p₃ with ⟨_ | m3, _⟩
      · rfl
      · dsimp only
        cases S.aead3.decrypt _ m3.ciphertext3 _ _ <;> rfl
  rw [heq]
  unfold EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToMsg2CRHF`**. -/
theorem isPPTOn_edhocSigmaToMsg2CRHF
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2) :
    IsPPTOn encUnit ctx.encM2BindPair fun _ => S.edhocSigmaToMsg2CRHF sampleExp p M := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  unfold EDHOCSigmaScheme.edhocSigmaToMsg2CRHF EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToMsg3CRHF`**. -/
theorem isPPTOn_edhocSigmaToMsg3CRHF
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (M : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => M.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => M.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => M.phase3 st₂ om3) :
    IsPPTOn encUnit ctx.encM3BindPair fun _ => S.edhocSigmaToMsg3CRHF sampleExp p M := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := isPPTOn_edhocSigma_resp1 ctx p
  have := isPPTOn_edhocSigma_init2 ctx p
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hHashTH3
  have := ctx.hAead3Dec
  unfold EDHOCSigmaScheme.edhocSigmaToMsg3CRHF EDHOCSigmaScheme.init1
  dsimp only
  realize_ppt

private theorem isPPTOn_edhocSigmaMatchedRunner_expand
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encEDHOCSigmaStageArgs ctx.encG ctx.encK ctx.encPK ctx.encSK) encBool
      fun a => S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride := by
  have := ctx.hHashTH2
  have := ctx.hExpand
  have := ctx.hHashCtx2
  have := ctx.hSigSign
  have := ctx.hMask2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := ctx.hExportKey
  unfold EDHOCSigmaScheme.edhocSigmaMatchedRunner
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToDDH`**. -/
theorem isPPTOn_edhocSigmaToDDH
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool
      fun (X, Y, Z) => S.edhocSigmaToDDH p A X Y Z := by
  have := ctx.hSigKeyGen
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (X, Y, Z) => S.edhocSigmaToDDH p A X Y Z) = (fun (X, Y, Z) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let prk2e := S.extractDH (S.hashTH2 Y ⟨p.method, p.suite, X, p.cI, p.ead1⟩) Z
      let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, X, Y, prk2e, none⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToDDHIdeal`**. -/
theorem isPPTOn_edhocSigmaToDDHIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool
      fun (X, Y, Z) => S.edhocSigmaToDDHIdeal p A X Y Z := by
  have := ctx.hSigKeyGen
  have := ctx.hHashTH2
  have := ctx.hExtractDH
  have := ctx.hUnifK
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (X, Y, Z) => S.edhocSigmaToDDHIdeal p A X Y Z) = (fun (X, Y, Z) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let prk2e := S.extractDH (S.hashTH2 Y ⟨p.method, p.suite, X, p.cI, p.ead1⟩) Z
      let uOut ← $ᵗ K
      let uMS ← $ᵗ K
      let uSalt ← $ᵗ K
      let a : EDHOCSigmaStageArgs G K PK SK :=
        ⟨pkI, skI, pkR, skR, X, Y, prk2e, some (uOut, uMS, uSalt)⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToPRK2eKDF`**. -/
theorem isPPTOn_edhocSigmaToPRK2eKDF
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool
      fun (xy, prk2e) => S.edhocSigmaToPRK2eKDF p A xy prk2e := by
  have := ctx.hSigKeyGen
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (xy, prk2e) => S.edhocSigmaToPRK2eKDF p A xy prk2e) = (fun (xy, prk2e) => do
      let (pkI, skI) ← S.sigScheme.keyGen
      let (pkR, skR) ← S.sigScheme.keyGen
      let a : EDHOCSigmaStageArgs G K PK SK := ⟨pkI, skI, pkR, skR, xy.1, xy.2, prk2e, none⟩
      S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
        (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaToPRK2eKDFIdeal`**. -/
theorem isPPTOn_edhocSigmaToPRK2eKDFIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool
      fun (xy, prk2e) => S.edhocSigmaToPRK2eKDFIdeal p A xy prk2e := by
  have := ctx.hSigKeyGen
  have := ctx.hUnifK
  have hStage := isPPTOn_edhocSigmaMatchedRunner_expand ctx p A hP1 hP2 hP3 hGuess
  have heq : (fun (xy, prk2e) => S.edhocSigmaToPRK2eKDFIdeal p A xy prk2e) =
      (fun (xy, prk2e) => do
        let (pkI, skI) ← S.sigScheme.keyGen
        let (pkR, skR) ← S.sigScheme.keyGen
        let uOut ← $ᵗ K
        let uMS ← $ᵗ K
        let uSalt ← $ᵗ K
        let a : EDHOCSigmaStageArgs G K PK SK :=
          ⟨pkI, skI, pkR, skR, xy.1, xy.2, prk2e, some (uOut, uMS, uSalt)⟩
        S.edhocSigmaMatchedRunner p A a.pkI a.skI a.pkR a.skR a.X a.Y
          (fun (lbl, d) => S.expand a.prk2e lbl d) a.optOverride) := rfl
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToPRK2ePRFAux`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToPRK2ePRFAux
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (ideal : Bool) (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.edhocSigmaToPRK2ePRFAux ideal sampleExp p A) := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := ctx.hUnifK
  have := ctx.hHashTH2
  have := ctx.hHashCtx2
  have := ctx.hSigSign
  have := ctx.hMask2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := ctx.hExpand
  have := ctx.hExportKey
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.edhocSigmaToPRK2ePRFAux ideal sampleExp p A)) = (fun _ => do
        let (pkI, skI) ← ProbOracleComp.sample S.sigScheme.keyGen
        let (pkR, skR) ← ProbOracleComp.sample S.sigScheme.keyGen
        let x ← ProbOracleComp.sample sampleExp
        let y ← ProbOracleComp.sample sampleExp
        let X := x • S.g
        let Y := y • S.g
        let msg1I : EDHOCMsg1 G CID EAD := ⟨p.method, p.suite, X, p.cI, p.ead1⟩
        let (msg1R, st₁) ← ProbOracleComp.sample (A.phase1 pkI pkR msg1I)
        if msg1R ≠ msg1I then return false
        else
          let th2 := S.hashTH2 Y msg1I
          let ks2 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.keystream2, th2)
          let ctx2R := S.hashCtx2 p.cR p.idCredR th2 p.ead2
          let mac2R ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac2, ctx2R)
          let sig2 ← ProbOracleComp.sample (S.sigScheme.sign skR ⟨.responder, ctx2R, mac2R⟩)
          let pt2R : EDHOCPlaintext2 CID Cred Sig EAD := ⟨p.cR, p.idCredR, sig2, p.ead2⟩
          let msg2R : EDHOCMsg2 G (EDHOCPlaintext2 CID Cred Sig EAD) := ⟨Y, S.mask2 ks2 pt2R⟩
          let (msg2I, st₂) ← ProbOracleComp.sample (A.phase2 st₁ msg2R)
          if msg2I.gY ≠ Y then return false
          else
            let pt2I := S.mask2 ks2 msg2I.ciphertext2
            let ctx2I := S.hashCtx2 pt2I.cR pt2I.idCredR th2 pt2I.ead2
            let mac2I ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac2, ctx2I)
            if S.sigScheme.verify pkR ⟨.responder, ctx2I, mac2I⟩ pt2I.sig2 then
              let th3 := S.hashTH3 th2 pt2I
              let k3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.k3, th3)
              let iv3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.iv3, th3)
              let ctx3 := S.hashCtx3 p.idCredI th3 p.ead3
              let mac3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac3, ctx3)
              let sig3 ← ProbOracleComp.sample (S.sigScheme.sign skI ⟨.initiator, ctx3, mac3⟩)
              let pt3 : EDHOCPlaintext3 Cred Sig EAD := ⟨p.idCredI, sig3, p.ead3⟩
              let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
              let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ (some ⟨ct3⟩))
              if ideal then
                let uOut ← ProbOracleComp.sample ($ᵗ K)
                let uMS ← ProbOracleComp.sample ($ᵗ K)
                let uSalt ← ProbOracleComp.sample ($ᵗ K)
                ProbOracleComp.sample (A.guess st₃ skI skR (some (uOut, uMS, uSalt)))
              else
                let th4 := S.hashTH4 th3 pt3
                let prkOut ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.prkOut, th4)
                let prkExp := S.expand prkOut .prkExporter S.emptyDigest
                ProbOracleComp.sample (A.guess st₃ skI skR
                  (some (prkOut, S.exportKey prkExp false, S.exportKey prkExp true)))
            else
              let (_, st₃) ← ProbOracleComp.sample (A.phase3 st₂ none)
              ProbOracleComp.sample (A.guess st₃ skI skR none)) := by
    funext _
    cases ideal
    · simp only [EDHOCSigmaScheme.edhocSigmaToPRK2ePRFAux, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_bind, OracleCodec.toWord_sample]
      refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ => ?_)))))
      split_ifs
      · rfl
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample]
        refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ => ?_))))
        split_ifs
        · rfl
        · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query]
          refine congrArg (Bind.bind _) (funext fun _ => ?_)
          split_ifs <;> simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
            OracleCodec.toWord_sample]
    · simp only [EDHOCSigmaScheme.edhocSigmaToPRK2ePRFAux, ↓reduceIte,
        OracleCodec.toWord_bind, OracleCodec.toWord_sample]
      refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ => ?_)))))
      split_ifs
      · rfl
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_sample]
        refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ => ?_))))
        split_ifs
        · rfl
        · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query]
          refine congrArg (Bind.bind _) (funext fun _ => ?_)
          split_ifs <;> simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query,
            OracleCodec.toWord_sample]
  rw [heq]
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `edhocSigmaToPRK2ePRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToPRK2ePRF
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.edhocSigmaToPRK2ePRF sampleExp p A) :=
  isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx false p A hP1 hP2 hP3 hGuess opEncoding c hEncQ
    decK hDecK maxReply

/-- **Strict oracle-PPT certificate for `edhocSigmaToPRK2ePRFIdeal`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_edhocSigmaToPRK2ePRFIdeal
    [DecidableEq G] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.edhocSigmaToPRK2ePRFIdeal sampleExp p A) :=
  isOraclePPTOn_edhocSigmaToPRK2ePRFAux ctx true p A hP1 hP2 hP3 hGuess opEncoding c hEncQ
    decK hDecK maxReply

/-- **Strict-PPT certificate for `edhocSigmaPostView`**. -/
theorem isPPTOn_edhocSigmaPostView
    [DecidableEq G] [DecidableEq D] [DecidableEq CID] [DecidableEq EAD]
    (p : EDHOCSigmaScheme.SessionParams CID Cred EAD)
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hP1 : IsPPTOn ctx.encP1In ctx.encP1Out fun (pkI, pkR, m1) => A.phase1 pkI pkR m1)
    (hP2 : IsPPTOn ctx.encP2In ctx.encP2Out fun (st₁, m2) => A.phase2 st₁ m2)
    (hP3 : IsPPTOn ctx.encP3In ctx.encP3Out fun (st₂, om3) => A.phase3 st₂ om3) :
    IsPPTOn encUnit ctx.encPostView fun _ => S.edhocSigmaPostView sampleExp p A := by
  have := ctx.hSigKeyGen
  have := ctx.hSampleExp
  have := ctx.hSmul
  have := ctx.hUnifK
  have := ctx.hHashTH2
  have := ctx.hHashCtx2
  have := ctx.hSigSign
  have := ctx.hMask2
  have := ctx.hSigVerify
  have := ctx.hHashTH3
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  unfold EDHOCSigmaScheme.edhocSigmaPostView
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `edhocSigmaPostCont`**. -/
theorem isPPTOn_edhocSigmaPostCont
    (A : EDHOCSigmaFSAdversary G CID Cred EAD PK SK Sig CT3 K St₁ St₂ St₃)
    (hGuess : IsPPTOn ctx.encGuessIn encBool fun (st₃, skI, skR, o) => A.guess st₃ skI skR o) :
    IsPPTOn (encExporterContIn ctx.encPostView ctx.encK) encBool
      fun (optView, prkOut, ms, salt) =>
        EDHOCSigmaScheme.edhocSigmaPostCont A optView prkOut ms salt := by
  have heq : (fun (optView, prkOut, ms, salt) =>
      EDHOCSigmaScheme.edhocSigmaPostCont A optView prkOut ms salt) =
      (fun (optView, prkOut, ms, salt) =>
        match optView with
        | none => pure false
        | some (st₃, skI, skR, b) =>
          A.guess st₃ skI skR (if b then some (prkOut, ms, salt) else none)) := by
    funext ⟨o, k₁, k₂, k₃⟩
    rcases o with _ | ⟨_, _, _, _ | _⟩ <;> rfl
  rw [heq]
  realize_ppt

end EDHOCSigmaCerts

/-! ### 4. Fixed-Parameter `AuthKEM-EDHOC` PPT Certificates -/

/-- Fixed-parameter encoding and primitive-PPT context for an `AuthKEMEDHOCScheme`. -/
structure AuthKEMEncCtx
    {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 : Type}
    [Fintype K] [Nonempty K]
    (S : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3) where
  /-- Encoding of ephemeral KEM public keys. -/
  encPKE : PKE ↪ List Bool
  /-- Encoding of ephemeral KEM secret keys. -/
  encSKE : SKE ↪ List Bool
  /-- Encoding of ephemeral KEM ciphertexts. -/
  encCTE : CTE ↪ List Bool
  /-- Encoding of responder static KEM public keys. -/
  encPKR : PKR ↪ List Bool
  /-- Encoding of responder static KEM secret keys. -/
  encSKR : SKR ↪ List Bool
  /-- Encoding of responder static KEM ciphertexts. -/
  encCTR : CTR ↪ List Bool
  /-- Encoding of initiator static KEM public keys. -/
  encPKI : PKI ↪ List Bool
  /-- Encoding of initiator static KEM secret keys. -/
  encSKI : SKI ↪ List Bool
  /-- Encoding of initiator static KEM ciphertexts. -/
  encCTI : CTI ↪ List Bool
  /-- Encoding of KEM shared secrets. -/
  encSS : SS ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags. -/
  encK : K ↪ List Bool
  /-- Encoding of transcript digests. -/
  encD : D ↪ List Bool
  /-- Encoding of connection identifiers. -/
  encCID : CID ↪ List Bool
  /-- Encoding of credential identifiers. -/
  encCred : Cred ↪ List Bool
  /-- Encoding of external authorization data. -/
  encEAD : EAD ↪ List Bool
  /-- Encoding of `message_3` ciphertexts. -/
  encCT3 : CT3 ↪ List Bool
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK fun _ => ProbComp.uniform K
  /-- Strict-PPT `kemE.keyGen`. -/
  hKemEKeyGen : IsPPTOn encUnit (encProd encPKE encSKE) fun _ => S.kemE.keyGen
  /-- Strict-PPT `kemE.encaps`. -/
  hKemEEncaps : IsPPTOn encPKE (encProd encCTE encSS) S.kemE.encaps
  /-- Strict-PPT `kemR.keyGen`. -/
  hKemRKeyGen : IsPPTOn encUnit (encProd encPKR encSKR) fun _ => S.kemR.keyGen
  /-- Strict-PPT `kemR.encaps`. -/
  hKemREncaps : IsPPTOn encPKR (encProd encCTR encSS) S.kemR.encaps
  /-- Poly-time `kemR.decaps`. -/
  hKemRDecaps : ComputableInPolyTime (fun (skR, ctR) => S.kemR.decaps skR ctR)
    (encProd encSKR encCTR) (encSilentOption encSS)
  /-- Strict-PPT `kemI.keyGen`. -/
  hKemIKeyGen : IsPPTOn encUnit (encProd encPKI encSKI) fun _ => S.kemI.keyGen
  /-- Strict-PPT `kemI.encaps`. -/
  hKemIEncaps : IsPPTOn encPKI (encProd encCTI encSS) S.kemI.encaps
  /-- Poly-time `hashTH2`. -/
  hHashTH2 : ComputableInPolyTime (fun (ctE, m1) => S.hashTH2 ctE m1)
    (encProd encCTE (encAuthKEMMsg1 encPKE encCID encEAD)) encD
  /-- Poly-time `hashTH3`. -/
  hHashTH3 : ComputableInPolyTime (fun (th2, pt2, ctR) => S.hashTH3 th2 pt2 ctR)
    (encProd encD (encProd (encAuthKEMPlaintext2 encCID encCred encCTI encEAD) encCTR)) encD
  /-- Poly-time `hashCtx3`. -/
  hHashCtx3 : ComputableInPolyTime (fun (idI, th3, ead3) => S.hashCtx3 idI th3 ead3)
    (encHashCtx3In encCred encD encEAD) encD
  /-- Poly-time `hashTH4`. -/
  hHashTH4 : ComputableInPolyTime (fun (th3, pt3) => S.hashTH4 th3 pt3)
    (encProd encD (encAuthKEMPlaintext3 encCred encK encEAD)) encD
  /-- Poly-time `extract2e`. -/
  hExtract2e : ComputableInPolyTime (fun (th2, ssE) => S.extract2e th2 ssE)
    (encProd encD encSS) encK
  /-- Poly-time `extractNext`. -/
  hExtractNext : ComputableInPolyTime (fun (salt, ss) => S.extractNext salt ss)
    (encProd encK encSS) encK
  /-- Poly-time `expand`. -/
  hExpand : ComputableInPolyTime (fun (k, lbl, d) => S.expand k lbl d)
    (encProd encK (encProd encEDHOCLabel encD)) encK
  /-- Poly-time `exportKey`. -/
  hExportKey : ComputableInPolyTime (fun (k, b) => S.exportKey k b) (encProd encK encBool) encK
  /-- Poly-time `mask2`. -/
  hMask2 : ComputableInPolyTime (fun (ks, pt2) => S.mask2 ks pt2)
    (encProd encK (encAuthKEMPlaintext2 encCID encCred encCTI encEAD))
    (encAuthKEMPlaintext2 encCID encCred encCTI encEAD)
  /-- Poly-time `aead3.encrypt`. -/
  hAead3Enc : ComputableInPolyTime
    (fun (k, pt3, ad, iv) => S.aead3.encrypt k pt3 ad iv)
    (encNonceCipherInput encK (encAuthKEMPlaintext3 encCred encK encEAD) encD encK) encCT3
  /-- Poly-time `aead3.decrypt`. -/
  hAead3Dec : ComputableInPolyTime
    (fun (k, ct3, ad, iv) => S.aead3.decrypt k ct3 ad iv)
    (encNonceCipherInput encK encCT3 encD encK)
    (encSilentOption (encAuthKEMPlaintext3 encCred encK encEAD))

section AuthKEMCerts

variable {PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3 V : Type}
  [Fintype K] [Nonempty K]
  {S : AuthKEMEDHOCScheme PKE SKE CTE PKR SKR CTR PKI SKI CTI SS K D CID Cred EAD CT3}
  (ctx : AuthKEMEncCtx S)

/-- `AuthKEMMsg1` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encM1 := encAuthKEMMsg1 ctx.encPKE ctx.encCID ctx.encEAD
/-- `AuthKEMPlaintext2` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encPT2 := encAuthKEMPlaintext2 ctx.encCID ctx.encCred ctx.encCTI ctx.encEAD
/-- `AuthKEMMsg2` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encM2 := encAuthKEMMsg2 ctx.encCTE ctx.encPT2
/-- `AuthKEMMsg3` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encM3 := encAuthKEMMsg3 ctx.encCTR ctx.encCT3
/-- `AuthKEMFSView` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encFSView :=
  encAuthKEMFSView ctx.encPKE ctx.encCTE ctx.encCTR ctx.encCTI ctx.encPKR ctx.encSKR ctx.encPKI
    ctx.encSKI ctx.encCID ctx.encCred ctx.encEAD ctx.encCT3
/-- `AuthKEMRespAuthView` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encRAView :=
  encAuthKEMRespAuthView ctx.encPKE ctx.encSKE ctx.encCTE ctx.encCTR ctx.encCTI ctx.encPKR
    ctx.encPKI ctx.encSKI ctx.encCID ctx.encCred ctx.encEAD ctx.encCT3
/-- `AuthKEMFSPref` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encFSPref :
    AuthKEMEDHOCScheme.AuthKEMFSPref PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD ↪ List Bool :=
  encProd ctx.encPKI (encProd ctx.encSKI (encProd ctx.encPKR (encProd ctx.encSKR
    (encProd ctx.encM1 (encProd ctx.encM2 ctx.encCTR)))))
/-- `AuthKEMRespAuthPref` encoding shorthand for `ctx`. -/
abbrev AuthKEMEncCtx.encRAPref :
    AuthKEMEDHOCScheme.AuthKEMRespAuthPref PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD ↪
      List Bool :=
  encProd ctx.encPKE (encProd ctx.encSKE (encProd ctx.encPKI (encProd ctx.encSKI
    (encProd ctx.encPKR (encProd ctx.encM1 (encProd ctx.encM2 ctx.encCTR))))))
/-- Forward-secrecy adversary input encoding `(view, keys)`. -/
abbrev AuthKEMEncCtx.encFSAdvIn := encProd ctx.encFSView (encKeyTriple ctx.encK)
/-- Responder-auth adversary input encoding `(view, keys)`. -/
abbrev AuthKEMEncCtx.encRAAdvIn := encProd ctx.encRAView (encKeyTriple ctx.encK)
/-- Active KCI phase-1 input encoding `(pkI, pkR, skR)`. -/
abbrev AuthKEMEncCtx.encInitP1In := encProd ctx.encPKI (encProd ctx.encPKR ctx.encSKR)
/-- Active KCI phase-2 input encoding `(st, msg2, encE)`. -/
abbrev AuthKEMEncCtx.encInitP2In {St : Type} (encSt : St ↪ List Bool) :=
  encProd encSt (encProd ctx.encM2 (encProd ctx.encCTE ctx.encSS))
/-- Active KCI extracted-triple option encoding `Option (K × D × K)`. -/
abbrev AuthKEMEncCtx.encInitExtractOut :=
  encSilentOption (encProd ctx.encK (encProd ctx.encD ctx.encK))

/-- **Strict-PPT certificate for `authKEMRunFromPRK3e2m`**. -/
theorem isPPTOn_authKEMRunFromPRK3e2m
    {encV : V ↪ List Bool} (ideal : Bool)
    (cont : V → CT3 → K → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut, kMS, kSalt) => cont v ct3 kOut kMS kSalt) :
    IsPPTOn (encProd (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) ctx.encK)
      encBool fun (pref, prk3e2m) => S.authKEMRunFromPRK3e2m ideal cont pref prk3e2m := by
  have := ctx.hExpand
  have := ctx.hExtractNext
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hUnifK
  have := ctx.hHashTH4
  have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.authKEMRunFromPRK3e2m
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMPRK3e2mToPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMPRK3e2mToPRF
    {encV : V ↪ List Bool} (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (hPref : IsPPTOn encUnit
      (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) fun _ => samplePref)
    (cont : V → CT3 → K → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut, kMS, kSalt) => cont v ct3 kOut kMS kSalt)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.authKEMPRK3e2mToPRF ideal samplePref cont) := by
  have := ctx.hExtractNext
  have := ctx.hHashCtx3
  have := ctx.hExpand
  have := ctx.hAead3Enc
  have := ctx.hUnifK
  have := ctx.hHashTH4
  have := ctx.hExportKey
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMPRK3e2mToPRF ideal samplePref cont)) = (fun _ => do
        let (view, th3, ssI, idCredI, ead3) ← ProbOracleComp.sample samplePref
        let k3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.k3, th3)
        let iv3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.iv3, th3)
        let salt4e3m ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.salt4e3m, th3)
        let prk4e3m := S.extractNext salt4e3m ssI
        let ctx3 := S.hashCtx3 idCredI th3 ead3
        let mac3 := S.expand prk4e3m .mac3 ctx3
        let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
        let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
        if ideal then
          let uOut ← ProbOracleComp.sample ($ᵗ K)
          let uMS ← ProbOracleComp.sample ($ᵗ K)
          let uSalt ← ProbOracleComp.sample ($ᵗ K)
          ProbOracleComp.sample (cont view ct3 uOut uMS uSalt)
        else
          let th4 := S.hashTH4 th3 pt3
          let prkOut := S.expand prk4e3m .prkOut th4
          let prkExp := S.expand prkOut .prkExporter S.emptyDigest
          ProbOracleComp.sample
            (cont view ct3 prkOut (S.exportKey prkExp false) (S.exportKey prkExp true))) := by
    funext _
    cases ideal <;> simp [AuthKEMEDHOCScheme.authKEMPRK3e2mToPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `authKEMPRK4e3mToKDF`**. -/
theorem isPPTOn_authKEMPRK4e3mToKDF
    {encV : V ↪ List Bool} (ideal : Bool)
    (cont : V → CT3 → K → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut, kMS, kSalt) => cont v ct3 kOut kMS kSalt) :
    IsPPTOn (encProd (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) ctx.encK)
      encBool fun (pref, prk4e3m) => S.authKEMPRK4e3mToKDF ideal cont pref prk4e3m := by
  have := ctx.hUnifK
  have := ctx.hHashCtx3
  have := ctx.hExpand
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.authKEMPRK4e3mToKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMPRK4e3mToPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMPRK4e3mToPRF
    {encV : V ↪ List Bool} (ideal : Bool)
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (hPref : IsPPTOn encUnit
      (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) fun _ => samplePref)
    (cont : V → CT3 → K → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut, kMS, kSalt) => cont v ct3 kOut kMS kSalt)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.authKEMPRK4e3mToPRF ideal samplePref cont) := by
  have := ctx.hUnifK
  have := ctx.hHashCtx3
  have := ctx.hAead3Enc
  have := ctx.hHashTH4
  have := ctx.hExpand
  have := ctx.hExportKey
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMPRK4e3mToPRF ideal samplePref cont)) = (fun _ => do
        let (view, th3, _, idCredI, ead3) ← ProbOracleComp.sample samplePref
        let k3 ← ProbOracleComp.sample ($ᵗ K)
        let iv3 ← ProbOracleComp.sample ($ᵗ K)
        let ctx3 := S.hashCtx3 idCredI th3 ead3
        let mac3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac3, ctx3)
        let pt3 : AuthKEMPlaintext3 Cred K EAD := ⟨idCredI, mac3, ead3⟩
        let ct3 := S.aead3.encrypt k3 pt3 th3 iv3
        if ideal then
          let uOut ← ProbOracleComp.sample ($ᵗ K)
          let uMS ← ProbOracleComp.sample ($ᵗ K)
          let uSalt ← ProbOracleComp.sample ($ᵗ K)
          ProbOracleComp.sample (cont view ct3 uOut uMS uSalt)
        else
          let th4 := S.hashTH4 th3 pt3
          let prkOut ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.prkOut, th4)
          let prkExp := S.expand prkOut .prkExporter S.emptyDigest
          ProbOracleComp.sample
            (cont view ct3 prkOut (S.exportKey prkExp false) (S.exportKey prkExp true))) := by
    funext _
    cases ideal <;> simp [AuthKEMEDHOCScheme.authKEMPRK4e3mToPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `authKEMTailPostView`**. -/
theorem isPPTOn_authKEMTailPostView
    {encV : V ↪ List Bool}
    (samplePref : ProbComp (V × D × SS × Cred × EAD))
    (hPref : IsPPTOn encUnit
      (encAuthKEMTailPref encV ctx.encD ctx.encSS ctx.encCred ctx.encEAD) fun _ => samplePref) :
    IsPPTOn encUnit (encProd encV ctx.encCT3) fun _ => S.authKEMTailPostView samplePref := by
  have := ctx.hUnifK
  have := ctx.hAead3Enc
  unfold AuthKEMEDHOCScheme.authKEMTailPostView
  realize_ppt

/-- **Strict-PPT certificate for `authKEMTailPostCont`**. -/
theorem isPPTOn_authKEMTailPostCont
    {encV : V ↪ List Bool}
    (cont : V → CT3 → K → K → K → ProbComp Bool)
    (hCont : IsPPTOn (encAuthKEMTailContIn encV ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut, kMS, kSalt) => cont v ct3 kOut kMS kSalt) :
    IsPPTOn (encExporterContIn (encProd encV ctx.encCT3) ctx.encK) encBool
      fun (vc, prkOut, ms, salt) =>
        AuthKEMEDHOCScheme.authKEMTailPostCont cont vc prkOut ms salt := by
  unfold AuthKEMEDHOCScheme.authKEMTailPostCont
  realize_ppt

private theorem computable_authKEM_resp1Det (p : AuthKEMSessionParams CID Cred EAD) :
    ComputableInPolyTime
      (fun (msg1, encE, encI) => S.resp1Det p.cR p.idCredR p.ead2 msg1 encE encI)
      (encProd ctx.encM1 (encProd (encProd ctx.encCTE ctx.encSS) (encProd ctx.encCTI ctx.encSS)))
      (encProd ctx.encM2
        (encAuthKEMRespState ctx.encCID ctx.encCred ctx.encCTI ctx.encSS ctx.encK ctx.encD
          ctx.encEAD)) := by
  have := ctx.hHashTH2
  have := ctx.hExtract2e
  have := ctx.hExpand
  have := ctx.hMask2
  unfold AuthKEMEDHOCScheme.resp1Det
  dsimp only
  realize_ppt

private theorem computable_authKEM_resp2 [DecidableEq K] :
    ComputableInPolyTime
      (fun (skR, st, msg3) => S.resp2 skR st msg3)
      (encProd ctx.encSKR
        (encProd
          (encAuthKEMRespState ctx.encCID ctx.encCred ctx.encCTI ctx.encSS ctx.encK ctx.encD
            ctx.encEAD)
          ctx.encM3))
      (encSilentOption (encEDHOCSession ctx.encCred ctx.encEAD ctx.encK ctx.encD)) := by
  have := ctx.hKemRDecaps
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := ctx.hExpand
  have := ctx.hAead3Dec
  have := ctx.hHashCtx3
  have := ctx.hHashTH4
  have := ctx.hExportKey
  unfold AuthKEMEDHOCScheme.resp2
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMFSCont`**. -/
theorem isPPTOn_authKEMFSCont
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, keys) => A v keys) :
    IsPPTOn (encAuthKEMTailContIn ctx.encFSPref ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut, kMS, kSalt) =>
        AuthKEMEDHOCScheme.authKEMFSCont A v ct3 kOut kMS kSalt := by
  unfold AuthKEMEDHOCScheme.authKEMFSCont
  realize_ppt

/-- **Strict-PPT certificate for `authKEMRespAuthCont`**. -/
theorem isPPTOn_authKEMRespAuthCont
    (A : AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K × K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encRAAdvIn encBool fun (v, keys) => A v keys) :
    IsPPTOn (encAuthKEMTailContIn ctx.encRAPref ctx.encCT3 ctx.encK) encBool
      fun (v, ct3, kOut, kMS, kSalt) =>
        AuthKEMEDHOCScheme.authKEMRespAuthCont A v ct3 kOut kMS kSalt := by
  unfold AuthKEMEDHOCScheme.authKEMRespAuthCont
  realize_ppt

/-- **Strict-PPT certificate for `authKEMFSToKemE`**. -/
theorem isPPTOn_authKEMFSToKemE
    (ideal : Bool) (p : AuthKEMSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, keys) => A v keys) :
    IsPPTOn (encIoTKEMChallenge ctx.encPKE ctx.encCTE ctx.encSS) encBool
      (S.authKEMFSToKemE ideal p A) := by
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := ctx.hHashTH2
  have := ctx.hExtract2e
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := computable_authKEM_resp1Det ctx p
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMFSToKemE
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMFSToPRK2eKDF`**. -/
theorem isPPTOn_authKEMFSToPRK2eKDF
    (ideal : Bool) (p : AuthKEMSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, keys) => A v keys) :
    IsPPTOn (encProd (encProd ctx.encPKE ctx.encCTE) ctx.encK) encBool
      fun (pkct, prk2e) => S.authKEMFSToPRK2eKDF ideal p A pkct prk2e := by
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := ctx.hHashTH2
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMFSToPRK2eKDF
  dsimp only
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMFSToPRK2ePRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMFSToPRK2ePRF
    (ideal : Bool) (p : AuthKEMSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 →
      K × K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encFSAdvIn encBool fun (v, keys) => A v keys)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.authKEMFSToPRK2ePRF ideal p A) := by
  have := ctx.hKemEKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := ctx.hHashTH2
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
    (isPPTOn_authKEMFSCont ctx A hA)
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMFSToPRK2ePRF ideal p A)) = (fun _ => do
        let (pkE, _) ← ProbOracleComp.sample S.kemE.keyGen
        let (ctE, _) ← ProbOracleComp.sample (S.kemE.encaps pkE)
        let (pkI, skI) ← ProbOracleComp.sample S.kemI.keyGen
        let (pkR, skR) ← ProbOracleComp.sample S.kemR.keyGen
        let msg1 : AuthKEMMsg1 PKE CID EAD := ⟨p.method, p.suite, pkE, p.cI, p.ead1⟩
        let encI ← ProbOracleComp.sample (S.kemI.encaps pkI)
        let encR ← ProbOracleComp.sample (S.kemR.encaps pkR)
        let th2 := S.hashTH2 ctE msg1
        let ks2 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.keystream2, th2)
        let salt3e2m ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.salt3e2m, th2)
        let pt2 : AuthKEMPlaintext2 CID Cred CTI EAD := ⟨p.cR, p.idCredR, encI.1, p.ead2⟩
        let msg2 : AuthKEMMsg2 CTE (AuthKEMPlaintext2 CID Cred CTI EAD) := ⟨ctE, S.mask2 ks2 pt2⟩
        let prk3e2m := S.extractNext salt3e2m encR.2
        let th3 := S.hashTH3 th2 pt2 encR.1
        ProbOracleComp.sample (S.authKEMRunFromPRK3e2m ideal (AuthKEMEDHOCScheme.authKEMFSCont A)
          ((pkI, skI, pkR, skR, msg1, msg2, encR.1), th3, encI.2, p.idCredI, p.ead3) prk3e2m)) := by
    funext _
    simp only [AuthKEMEDHOCScheme.authKEMFSToPRK2ePRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample, OracleCodec.toWord_query]
  rw [heq]
  dsimp only
  realize_ppt

private theorem isPPTOn_authKEMFSPrefixWithSSR (p : AuthKEMSessionParams CID Cred EAD) :
    IsPPTOn encUnit
      (encProd (encAuthKEMTailPref ctx.encFSPref ctx.encD ctx.encSS ctx.encCred ctx.encEAD)
        ctx.encSS)
      fun _ => S.authKEMFSPrefixWithSSR p := by
  have := ctx.hKemEKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIKeyGen
  have := ctx.hKemRKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemREncaps
  have := ctx.hHashTH2
  have := ctx.hUnifK
  have := ctx.hMask2
  have := ctx.hHashTH3
  unfold AuthKEMEDHOCScheme.authKEMFSPrefixWithSSR
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMFSPrefix`**. -/
theorem isPPTOn_authKEMFSPrefix (p : AuthKEMSessionParams CID Cred EAD) :
    IsPPTOn encUnit
      (encAuthKEMTailPref ctx.encFSPref ctx.encD ctx.encSS ctx.encCred ctx.encEAD)
      fun _ => S.authKEMFSPrefix p :=
  (isPPTOn_authKEMFSPrefixWithSSR ctx p).map (.fst _ _)

/-- **Strict-PPT certificate for `authKEMRespAuthToKemR`**. -/
theorem isPPTOn_authKEMRespAuthToKemR
    (ideal : Bool) (p : AuthKEMSessionParams CID Cred EAD)
    (A : AuthKEMEDHOCScheme.AuthKEMRespAuthView PKE SKE CTE CTR CTI PKR PKI SKI CID Cred EAD CT3 →
      K × K × K → ProbComp Bool)
    (hA : IsPPTOn ctx.encRAAdvIn encBool fun (v, keys) => A v keys) :
    IsPPTOn (encIoTKEMChallenge ctx.encPKR ctx.encCTR ctx.encSS) encBool
      (S.authKEMRespAuthToKemR ideal p A) := by
  have := ctx.hKemEKeyGen
  have := ctx.hKemIKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIEncaps
  have := ctx.hHashTH2
  have := ctx.hExtract2e
  have := ctx.hExpand
  have := ctx.hMask2
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := computable_authKEM_resp1Det ctx p
  have := isPPTOn_authKEMRunFromPRK3e2m ctx ideal (AuthKEMEDHOCScheme.authKEMRespAuthCont A)
    (isPPTOn_authKEMRespAuthCont ctx A hA)
  unfold AuthKEMEDHOCScheme.authKEMRespAuthToKemR
  dsimp only
  realize_ppt

private theorem isPPTOn_authKEMRespAuthPrefixWithSalt (p : AuthKEMSessionParams CID Cred EAD) :
    IsPPTOn encUnit
      (encProd (encAuthKEMTailPref ctx.encRAPref ctx.encD ctx.encSS ctx.encCred ctx.encEAD)
        ctx.encK)
      fun _ => S.authKEMRespAuthPrefixWithSalt p := by
  have := ctx.hKemRKeyGen
  have := ctx.hKemREncaps
  have := ctx.hKemEKeyGen
  have := ctx.hKemIKeyGen
  have := ctx.hKemEEncaps
  have := ctx.hKemIEncaps
  have := ctx.hHashTH3
  have := computable_authKEM_resp1Det ctx p
  unfold AuthKEMEDHOCScheme.authKEMRespAuthPrefixWithSalt
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMRespAuthPrefix`**. -/
theorem isPPTOn_authKEMRespAuthPrefix (p : AuthKEMSessionParams CID Cred EAD) :
    IsPPTOn encUnit
      (encAuthKEMTailPref ctx.encRAPref ctx.encD ctx.encSS ctx.encCred ctx.encEAD)
      fun _ => S.authKEMRespAuthPrefix p :=
  (isPPTOn_authKEMRespAuthPrefixWithSalt ctx p).map (.fst _ _)

/-- **Strict-PPT certificate for `authKEMInitAuthToKemI`**. -/
theorem isPPTOn_authKEMInitAuthToKemI [DecidableEq K]
    {St : Type} (encSt : St ↪ List Bool)
    (p : AuthKEMSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE) :
    IsPPTOn (encIoTKEMChallenge ctx.encPKI ctx.encCTI ctx.encSS) encBool
      (S.authKEMInitAuthToKemI p A) := by
  have := ctx.hKemRKeyGen
  have := ctx.hKemEEncaps
  have := computable_authKEM_resp1Det ctx p
  have := computable_authKEM_resp2 ctx
  unfold AuthKEMEDHOCScheme.authKEMInitAuthToKemI
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMInitAuthExtract`**. -/
theorem isPPTOn_authKEMInitAuthExtract
    {St : Type} (encSt : St ↪ List Bool)
    (p : AuthKEMSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE) :
    IsPPTOn encUnit ctx.encInitExtractOut fun _ => S.authKEMInitAuthExtract p A := by
  have := ctx.hKemIKeyGen
  have := ctx.hKemIEncaps
  have := ctx.hKemRKeyGen
  have := ctx.hKemEEncaps
  have := computable_authKEM_resp1Det ctx p
  have := ctx.hKemRDecaps
  have := ctx.hExtractNext
  have := ctx.hHashTH3
  have := ctx.hExpand
  have := ctx.hAead3Dec
  have := ctx.hHashCtx3
  unfold AuthKEMEDHOCScheme.authKEMInitAuthExtract
  dsimp only
  realize_ppt

/-- **Strict-PPT certificate for `authKEMInitAuthToPRK4e3mKDF`**. -/
theorem isPPTOn_authKEMInitAuthToPRK4e3mKDF [DecidableEq K] :
    IsPPTOn (encProd ctx.encInitExtractOut ctx.encK) encBool
      fun (info, prk4e3m) => S.authKEMInitAuthToPRK4e3mKDF info prk4e3m := by
  have := ctx.hExpand
  unfold AuthKEMEDHOCScheme.authKEMInitAuthToPRK4e3mKDF
  realize_ppt

/-- **Strict oracle-PPT certificate for `authKEMInitAuthToPRK4e3mPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_authKEMInitAuthToPRK4e3mPRF [DecidableEq K]
    {St : Type} (encSt : St ↪ List Bool)
    (p : AuthKEMSessionParams CID Cred EAD)
    (A : AuthKEMInitAuthAdversary PKE PKR SKR PKI CTE CTR CTI SS CID Cred EAD CT3 St)
    (hP1 : IsPPTOn ctx.encInitP1In (encProd ctx.encM1 encSt)
      fun (pkI, pkR, skR) => A.phase1 pkI pkR skR)
    (hP2 : IsPPTOn (ctx.encInitP2In encSt) ctx.encM3
      fun (st, msg2, encE) => A.phase2 st msg2 encE)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (EDHOCLabel × D) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery
      (encProd encEDHOCLabel ctx.encD) (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (S.authKEMInitAuthToPRK4e3mPRF p A) := by
  have := isPPTOn_authKEMInitAuthExtract ctx encSt p A hP1 hP2
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (S.authKEMInitAuthToPRK4e3mPRF p A)) = (fun _ => do
        match ← ProbOracleComp.sample (S.authKEMInitAuthExtract p A) with
        | none => return false
        | some (_, ctx3, mac3) =>
          let expectedMac3 ← c.queryWord (fun _ => maxReply) (fun _ => decK) (.mac3, ctx3)
          return decide (mac3 = expectedMac3)) := by
    funext _
    simp only [AuthKEMEDHOCScheme.authKEMInitAuthToPRK4e3mPRF, OracleCodec.toWord_bind,
      OracleCodec.toWord_sample]
    refine congrArg (Bind.bind _) (funext fun o => ?_)
    cases o <;> simp [OracleCodec.toWord_query, OracleCodec.toWord_pure]
  rw [heq]
  realize_ppt

end AuthKEMCerts

/-! ### 5. Fixed-Parameter RFC 10021 Group OSCORE & Exporter Composition Certificates -/

/-- **Strict oracle-PPT certificate for `groupOSCORECrossModeToPRF`** via `OracleCodec.toWord`. -/
theorem isOraclePPTOn_groupOSCORECrossModeToPRF {K : Type} {encK : K ↪ List Bool}
    (A : K × K → ProbComp Bool) (hA : IsPPTOn (encProd encK encK) encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op GroupOSCOREMode fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery encGroupOSCOREMode (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK) (groupOSCORECrossModeToPRF A) := by
  have := isOraclePPTOn_queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
      (groupOSCORECrossModeToPRF A)) = (fun _ => do
        let kGroup ← c.queryWord (fun _ => maxReply) (fun _ => decK) GroupOSCOREMode.groupMode
        let kPair ← c.queryWord (fun _ => maxReply) (fun _ => decK) GroupOSCOREMode.pairwiseMode
        ProbOracleComp.sample (A (kGroup, kPair))) := by
    funext _
    simp only [groupOSCORECrossModeToPRF, OracleCodec.toWord_bind, OracleCodec.toWord_query,
      OracleCodec.toWord_sample]
  rw [heq]
  realize_ppt

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for a
`GroupOSCOREScheme`. -/
structure GroupOSCOREEncCtx {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G]
    (S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig)
    (sampleExp : ProbComp (ZMod q)) where
  /-- Encoding of DH group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of group master keys. -/
  encMK : MK ↪ List Bool
  /-- Encoding of AEAD keys. -/
  encK : K ↪ List Bool
  /-- Encoding of AEAD plaintexts. -/
  encM : M ↪ List Bool
  /-- Encoding of associated data. -/
  encD : D ↪ List Bool
  /-- Encoding of AEAD ciphertexts. -/
  encCT : CT ↪ List Bool
  /-- Encoding of AEAD nonces. -/
  encN : N ↪ List Bool
  /-- Encoding of sender identifiers. -/
  encSID : SID ↪ List Bool
  /-- Encoding of group identifiers. -/
  encGID : GID ↪ List Bool
  /-- Encoding of peer credentials. -/
  encCred : Cred ↪ List Bool
  /-- Encoding of countersignature verification keys. -/
  encPK : PK ↪ List Bool
  /-- Encoding of countersignatures. -/
  encSig : Sig ↪ List Bool
  /-- Strict-PPT scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp fun _ => sampleExp
  /-- Poly-time scalar multiplication `(s, X) ↦ s • X`. -/
  hSmul : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Poly-time `deriveCommonIV`. -/
  hDeriveCommonIV : ComputableInPolyTime (fun (mkey, gid) => S.deriveCommonIV mkey gid)
    (encProd encMK encGID) encN
  /-- Poly-time `deriveSenderKey`. -/
  hDeriveSenderKey : ComputableInPolyTime (fun (mkey, gid, sid) => S.deriveSenderKey mkey gid sid)
    (encSenderKeyIn encMK encGID encSID) encK
  /-- Poly-time `derivePairwiseKey`. -/
  hDerivePairwiseKey : ComputableInPolyTime
    (fun (baseKey, credS, credR, dhShared, gid, sid) =>
      S.derivePairwiseKey baseKey credS credR dhShared gid sid)
    (encPairwiseKeyIn encK encCred encG encGID encSID) encK
  /-- Poly-time `mkNonce`. -/
  hMkNonce : ComputableInPolyTime (fun (civ, sid, piv) => S.mkNonce civ sid piv)
    (encProd encN (encProd encSID encNat)) encN
  /-- Poly-time single-user `aead.encrypt`. -/
  hAeadEnc : ComputableInPolyTime (fun (k, m, ad, n) => S.aead.encrypt k m ad n)
    (encNonceCipherInput encK encM encD encN) encCT
  /-- Poly-time single-user `aead.decrypt`. -/
  hAeadDec : ComputableInPolyTime (fun (k, c, ad, n) => S.aead.decrypt k c ad n)
    (encNonceCipherInput encK encCT encD encN) (encSilentOption encM)

section GroupOSCORECerts

variable {G MK K M D CT N SID GID Cred PK SK Sig : Type} {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G]
  {S : GroupOSCOREScheme G q MK K M D CT N SID GID Cred PK SK Sig}
  {sampleExp : ProbComp (ZMod q)} (ctx : GroupOSCOREEncCtx S sampleExp)

/-- Single-user CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encCPAQuery := encSingleCPAQuery ctx.encM ctx.encD ctx.encN
/-- Multi-sender Group OSCORE CPA query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiCPAQuery := encExtCPAQuery ctx.encM ctx.encD ctx.encSID ctx.encN
/-- Single-user INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encEncQ := NonceCipher.encEncQuery ctx.encM ctx.encD ctx.encN
/-- Multi-sender Group OSCORE INT-CTXT encryption query encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encMultiEncQ :=
  NonceCipher.encEncQuery ctx.encM ctx.encD (encProd ctx.encSID ctx.encN)
/-- Group Mode packet encoding shorthand for `ctx`. -/
abbrev GroupOSCOREEncCtx.encGroupPkt := encGroupOSCOREGroupPacket ctx.encCT ctx.encSig

/-- **Strict oracle-PPT certificate for `groupOSCOREToCounterSigForger`** via `PolyCodec`. -/
theorem isOraclePPTOn_groupOSCOREToCounterSigForger
    (mk : MK) (gid : GID) (sid : SID)
    (pcIn : PolyCodec (M × D × ℕ) (GroupOSCOREGroupPacket CT Sig)
      (encGroupProtectQuery ctx.encM ctx.encD) ctx.encGroupPkt)
    (pcOut : PolyCodec (CT × D × N) Sig
      (encCounterSigPayload ctx.encCT ctx.encD ctx.encN) ctx.encSig)
    (AWord : PK → FunctionOracleComp Unit (ℕ × D × GroupOSCOREGroupPacket CT Sig))
    (hA : IsOraclePPTOn ctx.encPK (encGroupAuthOutput ctx.encD ctx.encCT ctx.encSig) AWord) :
    IsOraclePPTOn ctx.encPK
      (encProd (encCounterSigPayload ctx.encCT ctx.encD ctx.encN) ctx.encSig) fun pkS =>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          (S.groupOSCOREToCounterSigForger mk gid sid
            (fun pk => pcIn.codec.adapt (AWord pk)) pkS) := by
  have := ctx.hDeriveCommonIV
  have := ctx.hDeriveSenderKey
  have := ctx.hMkNonce
  have := ctx.hAeadEnc
  have hQueryOut := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery
    pcOut.hReplyCap pcOut.hDecodeReply
  have hTyped : IsOraclePPTOn (encProd ctx.encPK (encGroupProtectQuery ctx.encM ctx.encD))
      ctx.encGroupPkt fun p =>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          (S.groupOSCOREProtectHandler mk gid sid p.2) := by
    have heq : (fun p : PK × (M × D × ℕ) => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (S.groupOSCOREProtectHandler mk gid sid p.2)) = (fun p => do
          let (msg, ad, piv) := p.2
          let key := S.deriveSenderKey mk gid sid
          let nonce := S.mkNonce (S.deriveCommonIV mk gid) sid piv
          let ct := S.aead.encrypt key msg ad nonce
          let sig ← pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (ct, ad, nonce)
          return ⟨ct, sig⟩) := by
      funext ⟨_, msg, ad, piv⟩
      simp only [GroupOSCOREScheme.groupOSCOREProtectHandler, OracleCodec.toWord_bind,
        OracleCodec.toWord_query, OracleCodec.toWord_pure]
    rw [heq]
    realize_ppt
  have hSim := isOraclePPTOn_toWord_simulate_adapt pcIn pcOut hA
    (.id' (encIn := ctx.encPK)) (typed := fun _ => S.groupOSCOREProtectHandler mk gid sid) hTyped
  refine (hSim.map
    (f := fun p : ℕ × D × GroupOSCOREGroupPacket CT Sig =>
      ((p.2.2.ciphertext, p.2.1, S.mkNonce (S.deriveCommonIV mk gid) sid p.1),
        p.2.2.counterSig))
    (by realize_ppt)).of_eq fun pkS => ?_
  simp only [GroupOSCOREScheme.groupOSCOREToCounterSigForger, OracleCodec.toWord_bind,
    OracleCodec.toWord_pure, map_eq_bind_pure_comp]
  rfl

/-- **Strict-PPT certificate for `groupOSCOREPairwiseCPAToDDH`**. -/
theorem isPPTOn_groupOSCOREPairwiseCPAToDDH [DecidableEq N]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (MessagePair M × D × N) (Option CT) ctx.encCPAQuery
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool fun (pkS, pkR, dhShared) =>
      S.groupOSCOREPairwiseCPAToDDH mk gid sid credS credR valid validN
        (fun a b => pc.codec.adapt (AWord a b)) bit pkS pkR dhShared := by
  have := ctx.hDeriveSenderKey
  have := ctx.hDerivePairwiseKey
  exact isPPTOn_nonceCipher_cpaExperiment pc S.aead valid validN bit ctx.hAeadEnc hValid hValidN
    (keyOf := fun (p : G × G × G) =>
      S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR p.2.2 gid sid)
    (by realize_ppt)
    (prepare := fun (p : G × G × G) => (p.1, p.2.1)) (by realize_ppt) hA

/-- **Strict-PPT certificate for `groupOSCOREPairwiseCPAToKDF`**. -/
theorem isPPTOn_groupOSCOREPairwiseCPAToKDF [DecidableEq N]
    (valid : M → M → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctx.encM ctx.encM) encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (MessagePair M × D × N) (Option CT) ctx.encCPAQuery
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool fun (pks, pwKey) =>
      S.groupOSCOREPairwiseCPAToKDF valid validN (fun a b => pc.codec.adapt (AWord a b)) bit
        pks pwKey :=
  isPPTOn_nonceCipher_cpaExperiment pc S.aead valid validN bit ctx.hAeadEnc hValid hValidN
    (keyOf := fun (p : (G × G) × K) => p.2) (by realize_ppt)
    (prepare := fun (p : (G × G) × K) => p.1) (by realize_ppt) hA

private theorem isOraclePPTOn_pairwiseToAEAD_aux {Q R Out : Type}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encOut : Out ↪ List Bool}
    (pc : PolyCodec Q R encQ encR) (AWord : G → G → FunctionOracleComp Unit Out)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encOut fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit encOut fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply (do
        let a ← ProbOracleComp.sample sampleExp
        let b ← ProbOracleComp.sample sampleExp
        pc.codec.adapt (AWord (a • S.g) (b • S.g))) := by
  have := ctx.hSampleExp
  have := ctx.hSmul
  have hQuery := IsOraclePPTOn.queryWord pc.codec pc.hEncodeQuery pc.hReplyCap pc.hDecodeReply
  have hSim := isOraclePPTOn_toWord_simulate_adapt pc pc hA
    (.id' (encIn := encProd ctx.encG ctx.encG))
    (typed := fun (_ : G × G) q => ProbOracleComp.query q)
    (by
      have heq : (fun p : (G × G) × Q =>
          pc.codec.toWord pc.replyCap pc.decodeReply
            (ProbOracleComp.query (spec := fun _ => R) p.2)) =
          fun p => pc.codec.queryWord pc.replyCap pc.decodeReply p.2 := rfl
      rw [heq]
      realize_ppt)
  have heq : (fun _ : Unit => pc.codec.toWord pc.replyCap pc.decodeReply (do
      let a ← ProbOracleComp.sample sampleExp
      let b ← ProbOracleComp.sample sampleExp
      pc.codec.adapt (AWord (a • S.g) (b • S.g)))) =
      (fun _ => do
        let a ← ProbOracleComp.sample sampleExp
        let b ← ProbOracleComp.sample sampleExp
        pc.codec.toWord pc.replyCap pc.decodeReply
          (ProbOracleComp.simulate ProbOracleComp.query
            (pc.codec.adapt (AWord (a • S.g) (b • S.g))))) := by
    funext _
    simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      ProbOracleComp.simulate_query_self]
  rw [heq]
  realize_ppt

/-- **Strict oracle-PPT certificate for `groupOSCOREPairwiseCPAToAEAD`** via `PolyCodec`. -/
theorem isOraclePPTOn_groupOSCOREPairwiseCPAToAEAD
    (pc : PolyCodec (MessagePair M × D × N) (Option CT) ctx.encCPAQuery
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) encBool fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (S.groupOSCOREPairwiseCPAToAEAD sampleExp fun a b => pc.codec.adapt (AWord a b)) :=
  isOraclePPTOn_pairwiseToAEAD_aux ctx pc AWord hA

/-- **Strict-PPT certificate for `groupOSCOREPairwiseIntCtxtToDDH`**. -/
theorem isPPTOn_groupOSCOREPairwiseIntCtxtToDDH [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (mk : MK) (gid : GID) (sid : SID) (credS credR : Cred)
    (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option CT) ctx.encEncQ
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D N)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptForgery ctx.encCT ctx.encD ctx.encN)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encIoTDDHTriple ctx.encG) encBool fun (pkS, pkR, dhShared) =>
      S.groupOSCOREPairwiseIntCtxtToDDH mk gid sid credS credR validMsg validN
        (fun a b => pc.codec.adapt (AWord a b)) pkS pkR dhShared := by
  have := ctx.hDeriveSenderKey
  have := ctx.hDerivePairwiseKey
  exact isPPTOn_nonceCipher_intCtxtExperiment pc S.aead validMsg validN ctx.hAeadEnc ctx.hAeadDec
    hValidMsg hValidN
    (keyOf := fun (p : G × G × G) =>
      S.derivePairwiseKey (S.deriveSenderKey mk gid sid) credS credR p.2.2 gid sid)
    (by realize_ppt)
    (prepare := fun (p : G × G × G) => (p.1, p.2.1)) (by realize_ppt) hA

/-- **Strict-PPT certificate for `groupOSCOREPairwiseIntCtxtToKDF`**. -/
theorem isPPTOn_groupOSCOREPairwiseIntCtxtToKDF [DecidableEq CT] [DecidableEq D] [DecidableEq N]
    (validMsg : M → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctx.encM encBool)
    (hValidN : ComputableInPolyTime validN ctx.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option CT) ctx.encEncQ
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D N)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptForgery ctx.encCT ctx.encD ctx.encN)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsPPTOn (encGroupPairKey ctx.encG ctx.encK) encBool fun (pks, pwKey) =>
      S.groupOSCOREPairwiseIntCtxtToKDF validMsg validN (fun a b => pc.codec.adapt (AWord a b))
        pks pwKey :=
  isPPTOn_nonceCipher_intCtxtExperiment pc S.aead validMsg validN ctx.hAeadEnc ctx.hAeadDec
    hValidMsg hValidN
    (keyOf := fun (p : (G × G) × K) => p.2) (by realize_ppt)
    (prepare := fun (p : (G × G) × K) => p.1) (by realize_ppt) hA

/-- **Strict oracle-PPT certificate for `groupOSCOREPairwiseIntCtxtToAEAD`** via `PolyCodec`. -/
theorem isOraclePPTOn_groupOSCOREPairwiseIntCtxtToAEAD
    (pc : PolyCodec (NonceCipher.EncQuery M D N) (Option CT) ctx.encEncQ
      (encSilentOption ctx.encCT))
    (AWord : G → G → FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D N)))
    (hA : IsOraclePPTOn (encProd ctx.encG ctx.encG) (encOptForgery ctx.encCT ctx.encD ctx.encN)
      fun (pkS, pkR) => AWord pkS pkR) :
    IsOraclePPTOn encUnit (encOptForgery ctx.encCT ctx.encD ctx.encN) fun _ =>
      pc.codec.toWord pc.replyCap pc.decodeReply
        (S.groupOSCOREPairwiseIntCtxtToAEAD sampleExp fun a b => pc.codec.adapt (AWord a b)) :=
  isOraclePPTOn_pairwiseToAEAD_aux ctx pc AWord hA

end GroupOSCORECerts

/-! ### 6. End-to-End EDHOC / `AuthKEM-EDHOC` → Group OSCORE Exporter Composition Certificates -/

section CompositionCerts

variable {G K D CID Cred EAD PK SK Sig CT3 St₁ St₂ St₃
  G' M D' CT N SID GID Cred' PK' SK' Sig' : Type} {q q' : ℕ}
  [NeZero q'] [AddCommGroup G'] [Module (ZMod q') G']
  {SO : GroupOSCOREScheme G' q' K K M D' CT N SID GID Cred' PK' SK' Sig'}
  {sampleExpO : ProbComp (ZMod q')} (ctxO : GroupOSCOREEncCtx SO sampleExpO)

private theorem computable_groupOSCORE_deriveSenderKey (gid : GID) :
    ComputableInPolyTime (fun p : K × SID => SO.deriveSenderKey p.1 gid p.2)
      (encProd ctxO.encMK ctxO.encSID) ctxO.encK :=
  ctxO.hDeriveSenderKey.comp
    ((ComputableInPolyTime.fst ctxO.encMK ctxO.encSID).prod
      ((ComputableInPolyTime.const gid).prod (ComputableInPolyTime.snd ctxO.encMK ctxO.encSID)))

private theorem computable_groupOSCOREExtended_encrypt (gid : GID) :
    ComputableInPolyTime
      (fun p : K × M × D' × (SID × N) =>
        (SO.groupOSCOREExtendedCipher gid).encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput ctxO.encMK ctxO.encM ctxO.encD (encProd ctxO.encSID ctxO.encN))
      ctxO.encCT := by
  have := ctxO.hAeadEnc
  have := computable_groupOSCORE_deriveSenderKey ctxO gid
  unfold GroupOSCOREScheme.groupOSCOREExtendedCipher extendNonceCipher
  realize_ppt

private theorem computable_validNoncePair_iot (validSID : SID → Bool) (validN : N → Bool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool) :
    ComputableInPolyTime (validNoncePair validSID validN)
      (encProd ctxO.encSID ctxO.encN) encBool := by
  unfold validNoncePair
  realize_ppt

private theorem isPPTOn_multiSender_cpa_of_key [DecidableEq SID] [DecidableEq N]
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsPPTOn ctxO.encMK encBool fun ms =>
      (SO.groupOSCOREExtendedCipher gid).cpaExperiment (pure ms) valid
        (validNoncePair validSID validN) (pc.codec.adapt AWord) bit :=
  isPPTOn_nonceCipher_cpaExperiment pc (SO.groupOSCOREExtendedCipher gid) valid
    (validNoncePair validSID validN) bit (computable_groupOSCOREExtended_encrypt ctxO gid)
    hValid (computable_validNoncePair_iot ctxO validSID validN hValidSID hValidN)
    (keyOf := _root_.id) (.id' (encIn := ctxO.encMK))
    (prepare := fun _ => ()) (.const ()) hA

private theorem isPPTOn_multiSender_intCtxt_of_key
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID] [DecidableEq N]
    (gid : GID) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (hValidMsg : ComputableInPolyTime validMsg ctxO.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × N)) (Option CT)
      ctxO.encMultiEncQ (encSilentOption ctxO.encCT))
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D' (SID × N))))
    (hA : IsOraclePPTOn encUnit (encOptMultiForgery ctxO.encCT ctxO.encD ctxO.encSID ctxO.encN)
      fun _ => AWord) :
    IsPPTOn ctxO.encMK encBool fun ms =>
      (SO.groupOSCOREExtendedCipher gid).intCtxtExperiment (pure ms) validMsg
        (validNoncePair validSID validN) (pc.codec.adapt AWord) := by
  have := ctxO.hAeadDec
  have := computable_groupOSCORE_deriveSenderKey ctxO gid
  have hExtDec : ComputableInPolyTime
      (fun p : K × CT × D' × (SID × N) =>
        (SO.groupOSCOREExtendedCipher gid).decrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encNonceCipherInput ctxO.encMK ctxO.encCT ctxO.encD (encProd ctxO.encSID ctxO.encN))
      (encSilentOption ctxO.encM) := by
    unfold GroupOSCOREScheme.groupOSCOREExtendedCipher extendNonceCipher
    realize_ppt
  exact isPPTOn_nonceCipher_intCtxtExperiment pc (SO.groupOSCOREExtendedCipher gid) validMsg
    (validNoncePair validSID validN) (computable_groupOSCOREExtended_encrypt ctxO gid)
    hExtDec hValidMsg (computable_validNoncePair_iot ctxO validSID validN hValidSID hValidN)
    (keyOf := _root_.id) (.id' (encIn := ctxO.encMK))
    (prepare := fun _ => ()) (.const ()) hA

/-- **Strict-PPT certificate for `(edhocSigmaOSCOREToFSCPA ...).guess`**. -/
theorem isPPTOn_edhocSigmaOSCOREToFSCPA [DecidableEq SID] [DecidableEq N]
    {encSt₃ : St₃ ↪ List Bool} {encSK : SK ↪ List Bool}
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsPPTOn
      (encProd encSt₃ (encProd encSK (encProd encSK (encSilentOption (encKeyTriple ctxO.encMK)))))
      encBool fun (st₃, skI, skR, optKeys) =>
        (edhocSigmaOSCOREToFSCPA SO gid valid validSID validN Madv (pc.codec.adapt AWord)
          bit).guess st₃ skI skR optKeys := by
  have := isPPTOn_multiSender_cpa_of_key ctxO gid valid validSID validN bit
    hValid hValidSID hValidN pc AWord hA
  unfold edhocSigmaOSCOREToFSCPA
  realize_ppt

/-- **Strict-PPT certificate for `(edhocSigmaOSCOREToFSIntCtxt ...).guess`**. -/
theorem isPPTOn_edhocSigmaOSCOREToFSIntCtxt
    [DecidableEq CT] [DecidableEq D'] [DecidableEq SID] [DecidableEq N]
    {encSt₃ : St₃ ↪ List Bool} {encSK : SK ↪ List Bool}
    (gid : GID) (validMsg : M → Bool) (validSID : SID → Bool) (validN : N → Bool)
    (Madv : EDHOCSigmaMitm G CID Cred EAD PK Sig CT3 St₁ St₂ St₃)
    (hValidMsg : ComputableInPolyTime validMsg ctxO.encM encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (NonceCipher.EncQuery M D' (SID × N)) (Option CT)
      ctxO.encMultiEncQ (encSilentOption ctxO.encCT))
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery CT D' (SID × N))))
    (hA : IsOraclePPTOn encUnit (encOptMultiForgery ctxO.encCT ctxO.encD ctxO.encSID ctxO.encN)
      fun _ => AWord) :
    IsPPTOn
      (encProd encSt₃ (encProd encSK (encProd encSK (encSilentOption (encKeyTriple ctxO.encMK)))))
      encBool fun (st₃, skI, skR, optKeys) =>
        (edhocSigmaOSCOREToFSIntCtxt SO gid validMsg validSID validN Madv
          (pc.codec.adapt AWord)).guess st₃ skI skR optKeys := by
  have := isPPTOn_multiSender_intCtxt_of_key ctxO gid validMsg validSID validN
    hValidMsg hValidSID hValidN pc AWord hA
  unfold edhocSigmaOSCOREToFSIntCtxt
  realize_ppt

/-- **Strict-PPT certificate for `authKEMOSCOREToFSCPA`**. -/
theorem isPPTOn_authKEMOSCOREToFSCPA [DecidableEq SID] [DecidableEq N]
    {PKE CTE PKR SKR CTR PKI SKI CTI : Type}
    {encFSView :
      AuthKEMEDHOCScheme.AuthKEMFSView PKE CTE CTR CTI PKR SKR PKI SKI CID Cred EAD CT3 ↪
        List Bool}
    (gid : GID) (valid : M → M → Bool) (validSID : SID → Bool) (validN : N → Bool) (bit : Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2)
      (encProd ctxO.encM ctxO.encM) encBool)
    (hValidSID : ComputableInPolyTime validSID ctxO.encSID encBool)
    (hValidN : ComputableInPolyTime validN ctxO.encN encBool)
    (pc : PolyCodec (MessagePair M × D' × (SID × N)) (Option CT)
      ctxO.encMultiCPAQuery (encSilentOption ctxO.encCT))
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsPPTOn (encProd encFSView (encKeyTriple ctxO.encMK)) encBool fun (v, keys) =>
      authKEMOSCOREToFSCPA SO gid valid validSID validN (pc.codec.adapt AWord) bit v keys := by
  have := isPPTOn_multiSender_cpa_of_key ctxO gid valid validSID validN bit
    hValid hValidSID hValidN pc AWord hA
  unfold authKEMOSCOREToFSCPA
  realize_ppt

end CompositionCerts

end Cslib.Crypto.Protocols.IoT
