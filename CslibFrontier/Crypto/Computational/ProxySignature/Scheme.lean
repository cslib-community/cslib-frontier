/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Computational.SchnorrSignature
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Protocols.ProxySignature
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Word-level warrant-based Schnorr proxy signatures in the random-oracle model

This module gives the word-level algorithms, polynomial-time and strict-PPT certificates,
completeness, cross-proxy hijacking rejection, word extraction helpers, shared random-oracle
games, and rogue-original-signer attack refutation for the two-Schnorr Kim–Park–Won (ICICS 1997)
warrant-based proxy signature scheme (`Cslib.Crypto.Protocols.ProxySignature`).

## Security scope and KPW97 / BPW03 nuances

* **Malicious-proxy warrant EUF-CMA (`ProxyWarrantEUFCMA`)**: the original signer generates
  `(pkO, skO)` via `schnorrSigKeyGen` and the proxy generates `(pkP, skP)` via `schnorrSigKeyGen`.
  The forger receives the encoded bundle `(pkO, pkP, skP)` and has adaptive oracle access to a
  delegation oracle `Delegate(w)` (channel `false`) and a shared tagged random oracle (`Hw` on
  `proxyHwPoint`, `Hm` on `proxyHmPoint`; channel `true`). A forged `(msg, sig)` wins when it
  passes `proxyVerifyWord` under `(pkO, pkP)` and `sig.warrant` was never delegated. Because the
  forger holds `skP`, it can itself produce proxy signatures for every delegated warrant; security
  is proved under `PrimeOrderGroupFamily.DiscreteLog` in `Security.lean` and covers both
  corrupt-proxy and fresh-warrant outsider forgeries against `pkO`.
* **Fresh-`(w, m)` outsider reuse of delegated warrants (out of scope)**: when both `O` and `P`
  are honest and delegations remain confidential (`ProxySign(w, m)` oracle only), preventing
  outsider forgeries on fresh messages under an *already delegated* `(w, K)` requires a `ProxySign`
  simulator and `skP` extraction (`proxyExtractSignerSk`), left out of scope here.
* **Lack of proxy protection against a dishonest original signer (`not_proxyProtected_kpw97`)**:
  because `proxyPubKey Hw pkO pkP w K = K + Hw w pkP K • pkO + pkP` leaves `+ pkP` unweighted, an
  original signer knowing `skO` (without `skP`) wins the proxy-protection game with probability `1`
  even in the random-oracle model (`originalSignerCancellationForger`, matching the algebraic attack
  noted in `CslibFrontier/Crypto/Protocols/ProxySignature.lean` and Boldyreva, Palacio, and
  Warinschi, ACM CCS 2003).

## Main definitions

* `Cslib.Crypto.ProxySignature.WordDelegation`, `WordProxySig`, `ProxyWarrantKeys`: wire structures
  with `enc_structure` encodings and total polynomial-time decoders.
* `Cslib.Crypto.ProxySignature.proxyHwPoint`, `proxyHmPoint`: disjoint query-point embeddings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyPubKeyWord`, `proxyDelegateCoins`,
  `proxyDeriveSkWord`, `proxySignCoins`, `proxyVerifyDelegationWord`, `proxyVerifyWord`: word
  operations for Kim–Park–Won proxy signatures.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyDelegateROM`, `proxySignROM`,
  `proxyVerifyROM`: sampled native random-oracle programs (`IsOraclePPTOn`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyWarrantEncodedROMScheme`,
  `proxyWarrantNativeROMScheme`, `proxyWarrantWordROMScheme`: ROM signature-style schemes for the
  malicious-proxy warrant-unforgeability game.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordProxyWarrantEufCmaGame`,
  `ProxyWarrantEUFCMA`: native word EUF-CMA game and asymptotic notion.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordProxyProtectionGame`,
  `originalSignerCancellationForger`: proxy-protection game and probability-`1` KPW97 attack.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyVerifyWord_honest`,
  `eval_proxyVerifyROM_honest_eq_one`: honest completeness of word delegation and proxy signing.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyVerifyDelegationWord_hijack_eq_false`,
  `proxyVerifyWord_hijack_eq_false`: word-level cross-proxy hijacking rejection.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyExtractOriginalSk_smul_eq`,
  `proxyExtractSignerSk_smul_eq`: word-level two-fork extraction bridges.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_closeTo_wordProxyWarrantEufCmaGame`:
  reduction of native forgers to call-bounded typed-game forgers with sampling slack.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_originalSignerCancellation_eq_one`,
  `not_proxyProtected_kpw97`: KPW97 fails proxy protection against dishonest original signers.

## References

* [M. Mambo, K. Usuda, E. Okamoto, *Proxy Signatures for Delegating Signing Operation*, ACM CCS
  1996 / IEICE Trans. Fundamentals 1996]
* [S. Kim, S. Park, D. Won, *Proxy Signatures, Revisited*, ICICS 1997]
* [A. Boldyreva, A. Palacio, B. Warinschi, *Secure Proxy Signature Schemes for Delegation of
  Signing Rights*, ACM CCS 2003]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
  Protocols.ProxySignature Interactive OracleComp
open scoped ENNReal NNReal

namespace ProxySignature

/-- Wire delegation record `(warrant, commitK, respSigma)` matching
`Protocols.ProxySignature.Delegation`. -/
@[ext]
structure WordDelegation where
  /-- Authorization warrant bits. -/
  warrant : List Bool
  /-- Encoded delegation commitment `commitK = encode (k • g)`. -/
  commitK : List Bool
  /-- Encoded delegation scalar `respSigma = (k + Hw w pkP K * skO) mod q`. -/
  respSigma : List Bool
  deriving DecidableEq

/-- Encoding of `WordDelegation` as a right-nested product of bit strings. -/
enc_structure encWordDelegation : WordDelegation where
  warrant : encBits, commitK : encBits, respSigma : encBits

/-- Total polynomial-time decoder for `WordDelegation`. -/
@[expose] def decodeWordDelegation : Decoder encWordDelegation :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (w, k, r) => ⟨w, k, r⟩) (fun d => (d.warrant, d.commitK, d.respSigma))
    (fun _ => rfl) (fun d => by simp [encWordDelegation_apply])

/-- `decodeWordDelegation.decode` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeWordDelegation :
    ComputableInPolyTime decodeWordDelegation.decode encBits encWordDelegation :=
  decodeWordDelegation.computableInPolyTime

/-- Wire proxy signature record `(warrant, commitK, sigR, sigS)` matching
`Protocols.ProxySignature.ProxySig`. -/
@[ext]
structure WordProxySig where
  /-- Authorization warrant bits. -/
  warrant : List Bool
  /-- Encoded delegation commitment word. -/
  commitK : List Bool
  /-- Encoded ephemeral signing commitment `sigR = encode (r • g)`. -/
  sigR : List Bool
  /-- Encoded Schnorr signature response `sigS`. -/
  sigS : List Bool
  deriving DecidableEq

/-- Encoding of `WordProxySig` as a right-nested product of bit strings. -/
enc_structure encWordProxySig : WordProxySig where
  warrant : encBits, commitK : encBits, sigR : encBits, sigS : encBits

/-- Total polynomial-time decoder for `WordProxySig`. -/
@[expose] def decodeWordProxySig : Decoder encWordProxySig :=
  (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).map
    (fun (w, k, r, s) => ⟨w, k, r, s⟩)
    (fun s => (s.warrant, s.commitK, s.sigR, s.sigS))
    (fun _ => rfl) (fun s => by simp [encWordProxySig_apply])

/-- `decodeWordProxySig.decode` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeWordProxySig :
    ComputableInPolyTime decodeWordProxySig.decode encBits encWordProxySig :=
  decodeWordProxySig.computableInPolyTime

/-- Public input bundle `(pkO, pkP, skP)` handed to the malicious-proxy forger in the
warrant-unforgeability game. -/
@[ext]
structure ProxyWarrantKeys where
  /-- Encoded original signer public key `pkO`. -/
  pkO : List Bool
  /-- Encoded proxy signer public key `pkP`. -/
  pkP : List Bool
  /-- Encoded proxy signer secret key `skP`. -/
  skP : List Bool
  deriving DecidableEq

/-- Encoding of `ProxyWarrantKeys` as a right-nested product of bit strings. -/
enc_structure encProxyWarrantKeys : ProxyWarrantKeys where
  pkO : encBits, pkP : encBits, skP : encBits

/-- Total polynomial-time decoder for `ProxyWarrantKeys`. -/
@[expose] def decodeProxyWarrantKeys : Decoder encProxyWarrantKeys :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (pkO, pkP, skP) => ⟨pkO, pkP, skP⟩) (fun k => (k.pkO, k.pkP, k.skP))
    (fun _ => rfl) (fun k => by simp [encProxyWarrantKeys_apply])

/-- `decodeProxyWarrantKeys.decode` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeProxyWarrantKeys :
    ComputableInPolyTime decodeProxyWarrantKeys.decode encBits encProxyWarrantKeys :=
  decodeProxyWarrantKeys.computableInPolyTime

/-- Domain-separated query embedding for delegation hash `Hw (warrant, pkP, commitK)` (tag
`false`). -/
@[expose] def proxyHwPoint : (List Bool × List Bool × List Bool) ↪ List Bool where
  toFun p := encProd encBool (encProd encBits (encProd encBits encBits)) (false, p)
  inj' _ _ h := Prod.mk.inj ((encProd encBool _).injective h) |>.2

/-- `proxyHwPoint` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyHwPoint {γ : Type} {encIn : γ ↪ List Bool}
    {w pkP commitK : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits)
    (hpkP : ComputableInPolyTime pkP encIn encBits)
    (hK : ComputableInPolyTime commitK encIn encBits) :
    ComputableInPolyTime (fun x => proxyHwPoint (w x, pkP x, commitK x)) encIn encBits :=
  ComputableInPolyTime.encoding_comp
    (output := encProd encBool (encProd encBits (encProd encBits encBits)))
    ((ComputableInPolyTime.const false).prod (hw.prod (hpkP.prod hK)))

/-- Domain-separated query embedding for signing hash `Hm (warrant, commitK, msg, sigR)` (tag
`true`). -/
@[expose] def proxyHmPoint : (List Bool × List Bool × List Bool × List Bool) ↪ List Bool where
  toFun p :=
    encProd encBool (encProd encBits (encProd encBits (encProd encBits encBits))) (true, p)
  inj' _ _ h := Prod.mk.inj ((encProd encBool _).injective h) |>.2

/-- `proxyHmPoint` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyHmPoint {γ : Type} {encIn : γ ↪ List Bool}
    {w commitK msg sigR : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits)
    (hK : ComputableInPolyTime commitK encIn encBits)
    (hm : ComputableInPolyTime msg encIn encBits)
    (hR : ComputableInPolyTime sigR encIn encBits) :
    ComputableInPolyTime (fun x => proxyHmPoint (w x, commitK x, msg x, sigR x)) encIn encBits :=
  ComputableInPolyTime.encoding_comp
    (output := encProd encBool (encProd encBits (encProd encBits (encProd encBits encBits))))
    ((ComputableInPolyTime.const true).prod (hw.prod (hK.prod (hm.prod hR))))

/-- `proxyHwPoint` and `proxyHmPoint` have strictly disjoint images. -/
theorem proxyHwPoint_ne_proxyHmPoint (a : List Bool × List Bool × List Bool)
    (b : List Bool × List Bool × List Bool × List Bool) :
    proxyHwPoint a ≠ proxyHmPoint b := by
  intro h
  simp [proxyHwPoint, proxyHmPoint, encProd_apply, encBool_apply, delimit] at h

end ProxySignature

namespace DecodablePrimeOrderGroupFamily

open Cslib.Crypto.ProxySignature

variable (F : DecodablePrimeOrderGroupFamily)

/-- Encode a typed `Protocols.ProxySignature.Delegation` as a `WordDelegation`. -/
@[expose] def encodeDelegation (d : F.Desc)
    (del : Delegation (F.Carrier d) (List Bool) (F.order d)) : WordDelegation :=
  ⟨del.warrant, F.encode d del.commitK, F.toPrimeOrderGroupFamily.encScalar d del.respSigma⟩

/-- Encode a typed `Protocols.ProxySignature.ProxySig` as a `WordProxySig`. -/
@[expose] def encodeProxySig (d : F.Desc) (sig : ProxySig (F.Carrier d) (List Bool) (F.order d)) :
    WordProxySig :=
  ⟨sig.warrant, F.encode d sig.commitK, F.encode d sig.sigR,
    F.toPrimeOrderGroupFamily.encScalar d sig.sigS⟩

/-- Derived proxy public key word `commitK + (ofBits hwOut) • pkO + pkP`. -/
@[expose] def proxyPubKeyWord (input : F.Desc × List Bool × List Bool × List Bool × List Bool) :
    List Bool :=
  let (d, pkO, pkP, commitK, hwOut) := input
  F.add (d, F.add (d, commitK, F.smul (d, ofBits hwOut, pkO)), pkP)

/-- On encoded group elements, `proxyPubKeyWord` equals the encoding of
`Protocols.ProxySignature.proxyPubKey`. -/
@[simp] theorem proxyPubKeyWord_encode (d : F.Desc) (uO uP K : F.Carrier d)
    (hwOut : List Bool) :
    F.proxyPubKeyWord (d, F.encode d uO, F.encode d uP, F.encode d K, hwOut) =
      F.encode d (K + (ofBits hwOut : ZMod (F.order d)) • uO + uP) := by
  simp only [proxyPubKeyWord, F.smul_encode, F.add_encode]

/-- Encoding of `(d, pkO, pkP, commitK, hwOut)` for `proxyPubKeyWord`. -/
abbrev encProxyPubKeyWordInput :
    (F.Desc × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- `proxyPubKeyWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyPubKeyWord :
    ComputableInPolyTime F.proxyPubKeyWord (F.encProxyPubKeyWordInput) encBits := by
  fun_prop [proxyPubKeyWord]

/-- Deterministic word delegation from commitment coins `kBits` and challenge word `hwOut`. -/
@[expose] def proxyDelegateCoins
    (input : F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool) :
    WordDelegation :=
  let (d, skO, _pkP, warrant, kBits, hwOut) := input
  ⟨warrant, F.toPrimeOrderGroupFamily.schnorrCommitBits (d, kBits),
    F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skO, kBits, hwOut)⟩

/-- `proxyDelegateCoins` agrees with `encodeDelegation` on scalar inputs. -/
@[simp] theorem proxyDelegateCoins_encScalar (d : F.Desc) (xO k : ZMod (F.order d))
    (pkP warrant hwOut : List Bool) :
    F.proxyDelegateCoins (d, F.toPrimeOrderGroupFamily.encScalar d xO, pkP, warrant,
        F.toPrimeOrderGroupFamily.encScalar d k, hwOut) =
      F.encodeDelegation d
        ⟨warrant, k • F.generator d, k + (ofBits hwOut : ZMod (F.order d)) * xO⟩ := by
  simp [proxyDelegateCoins, encodeDelegation]

/-- Encoding of `(d, skO, pkP, warrant, kBits, hwOut)` for `proxyDelegateCoins`. -/
abbrev encProxyDelegateCoinsInput :
    (F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd F.encDesc
    (encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits))))

/-- `proxyDelegateCoins` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyDelegateCoins :
    ComputableInPolyTime F.proxyDelegateCoins F.encProxyDelegateCoinsInput encWordDelegation := by
  let E := F.encProxyDelegateCoinsInput
  have hc : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool =>
        F.toPrimeOrderGroupFamily.schnorrCommitBits (p.1, p.2.2.2.2.1)) E encBits :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_schnorrCommitBits.comp (by fun_prop)
  have hr : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool =>
        F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2))
      E encBits :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_schnorrRespondBits.comp (by fun_prop)
  have hp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool =>
        (p.2.2.2.1, F.toPrimeOrderGroupFamily.schnorrCommitBits (p.1, p.2.2.2.2.1),
          F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2)))
      E (encProd encBits (encProd encBits encBits)) := by fun_prop
  exact hp.of_enc_eq fun x => by simp [proxyDelegateCoins, encWordDelegation_apply]

/-- Word proxy signing secret derivation `(ofBits del.respSigma + ofBits skP) mod q`. -/
@[expose] def proxyDeriveSkWord (input : F.Desc × List Bool × WordDelegation) : List Bool :=
  let (d, skP, del) := input
  ((ofBits del.respSigma + ofBits skP) % F.order d).bits

/-- On encoded scalars, `proxyDeriveSkWord` equals `encScalar d (deriveProxySk xP del)`. -/
@[simp] theorem proxyDeriveSkWord_encScalar (d : F.Desc) (xP : ZMod (F.order d))
    (del : Delegation (F.Carrier d) (List Bool) (F.order d)) :
    F.proxyDeriveSkWord (d, F.toPrimeOrderGroupFamily.encScalar d xP, F.encodeDelegation d del) =
      F.toPrimeOrderGroupFamily.encScalar d (deriveProxySk xP del) := by
  simp only [proxyDeriveSkWord, encodeDelegation, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, deriveProxySk]
  congr 1
  rw [← ZMod.val_natCast (F.order d), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `proxyDeriveSkWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyDeriveSkWord :
    ComputableInPolyTime F.proxyDeriveSkWord
      (encProd F.encDesc (encProd encBits encWordDelegation)) encBits := by
  fun_prop [proxyDeriveSkWord]

/-- Deterministic word proxy signing from delegation `del`, derived proxy secret `skProxy`,
message nonce `rBits`, and challenge `hmOut`. -/
@[expose] def proxySignCoins
    (input : F.Desc × List Bool × WordDelegation × List Bool × List Bool × List Bool) :
    WordProxySig :=
  let (d, skProxy, del, _msg, rBits, hmOut) := input
  ⟨del.warrant, del.commitK, F.toPrimeOrderGroupFamily.schnorrCommitBits (d, rBits),
    F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skProxy, rBits, hmOut)⟩

/-- `proxySignCoins` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxySignCoins :
    ComputableInPolyTime F.proxySignCoins
      (encProd F.encDesc (encProd encBits (encProd encWordDelegation
        (encProd encBits (encProd encBits encBits)))))
      encWordProxySig := by
  let E := encProd F.encDesc (encProd encBits (encProd encWordDelegation
    (encProd encBits (encProd encBits encBits))))
  have h1 : ComputableInPolyTime
      (fun p : F.Desc × List Bool × WordDelegation × List Bool × List Bool × List Bool =>
        p.2.2.1.warrant) E encBits := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : F.Desc × List Bool × WordDelegation × List Bool × List Bool × List Bool =>
        p.2.2.1.commitK) E encBits := by fun_prop
  have h3 : ComputableInPolyTime
      (fun p : F.Desc × List Bool × WordDelegation × List Bool × List Bool × List Bool =>
        F.toPrimeOrderGroupFamily.schnorrCommitBits (p.1, p.2.2.2.2.1)) E encBits :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_schnorrCommitBits.comp (by fun_prop)
  have h4 : ComputableInPolyTime
      (fun p : F.Desc × List Bool × WordDelegation × List Bool × List Bool × List Bool =>
        F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2))
      E encBits :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_schnorrRespondBits.comp (by fun_prop)
  exact (h1.prod (h2.prod (h3.prod h4))).of_enc_eq fun x => by
    simp [proxySignCoins, encWordProxySig_apply]

/-- Word delegation verification against explicit challenge `hwOut`. -/
@[expose] def proxyVerifyDelegationWord
    (input : F.Desc × List Bool × List Bool × WordDelegation × List Bool) : Bool :=
  let (d, pkO, _pkP, del, hwOut) := input
  F.toPrimeOrderGroupFamily.encodeSchnorrVerify d pkO del.commitK hwOut del.respSigma

/-- `proxyVerifyDelegationWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyVerifyDelegationWord :
    ComputableInPolyTime F.proxyVerifyDelegationWord
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encWordDelegation encBits))))
      encBool := by
  unfold proxyVerifyDelegationWord
  exact F.toPrimeOrderGroupFamily.computableInPolyTime_encodeSchnorrVerify_comp
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- On a canonical original public key `pkO = F.encode d uO`, `proxyVerifyDelegationWord` accepts
if and only if `del.commitK` is canonical and the delegation equation holds in `F.Carrier d`. -/
theorem proxyVerifyDelegationWord_encode (d : F.Desc) (uO : F.Carrier d) (pkP : List Bool)
    (del : WordDelegation) (hwOut : List Bool) :
    F.proxyVerifyDelegationWord (d, F.encode d uO, pkP, del, hwOut) = true ↔
      ∃ K : F.Carrier d, del.commitK = F.encode d K ∧
        (ofBits del.respSigma : ZMod (F.order d)) • F.generator d =
          K + (ofBits hwOut : ZMod (F.order d)) • uO := by
  rw [proxyVerifyDelegationWord, F.toPrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff]
  constructor
  · intro h
    refine ⟨(ofBits del.respSigma : ZMod (F.order d)) • F.generator d -
      (ofBits hwOut : ZMod (F.order d)) • uO, h, by simp⟩
  · rintro ⟨K, hK, h⟩
    rw [hK, (F.encode_injective d).eq_iff, eq_sub_iff_add_eq]
    exact h.symm

/-- Word proxy signature verification against explicit challenges `(hwOut, hmOut)`. Enforces group
membership of `sig.commitK` via `F.isElem` so `proxyPubKeyWord` acts solely on canonical
group encodings, and checks `sig.sigR` via `encodeSchnorrVerify`. -/
@[expose] def proxyVerifyWord
    (input : F.Desc × List Bool × List Bool × List Bool × WordProxySig × List Bool × List Bool) :
    Bool :=
  let (d, pkO, pkP, _msg, sig, hwOut, hmOut) := input
  F.isElem (d, sig.commitK) &&
    F.toPrimeOrderGroupFamily.encodeSchnorrVerify d
      (F.proxyPubKeyWord (d, pkO, pkP, sig.commitK, hwOut)) sig.sigR hmOut sig.sigS

/-- `proxyVerifyWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyVerifyWord :
    ComputableInPolyTime F.proxyVerifyWord
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
        (encProd encWordProxySig (encProd encBits encBits))))))
      encBool := by
  let E := encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
    (encProd encWordProxySig (encProd encBits encBits)))))
  have h1 : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool × WordProxySig × List Bool × List Bool =>
        F.isElem (p.1, p.2.2.2.2.1.commitK)) E encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool × WordProxySig × List Bool × List Bool =>
        F.toPrimeOrderGroupFamily.encodeSchnorrVerify p.1
          (F.proxyPubKeyWord (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1.commitK, p.2.2.2.2.2.1))
          p.2.2.2.2.1.sigR p.2.2.2.2.2.2 p.2.2.2.2.1.sigS) E encBool :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_encodeSchnorrVerify_comp
      (by fun_prop) (F.computableInPolyTime_proxyPubKeyWord.comp (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop)
  exact (ComputableInPolyTime.ite' h1 h2 (ComputableInPolyTime.const false)).of_enc_eq
    fun p => congrArg encBool (by
      dsimp only [proxyVerifyWord]
      cases F.isElem (p.1, p.2.2.2.2.1.commitK) <;> rfl)

/-- On canonical public keys `pkO = F.encode d uO` and `pkP = F.encode d uP`, `proxyVerifyWord`
accepts if and only if both commitments are canonical encodings satisfying the KPW verification
equation in `F.Carrier d`. -/
theorem proxyVerifyWord_encode (d : F.Desc) (uO uP : F.Carrier d) (msg : List Bool)
    (sig : WordProxySig) (hwOut hmOut : List Bool) :
    F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, msg, sig, hwOut, hmOut) = true ↔
      ∃ K R : F.Carrier d, sig.commitK = F.encode d K ∧ sig.sigR = F.encode d R ∧
        (ofBits sig.sigS : ZMod (F.order d)) • F.generator d =
          R + (ofBits hmOut : ZMod (F.order d)) •
            (K + (ofBits hwOut : ZMod (F.order d)) • uO + uP) := by
  simp only [proxyVerifyWord, Bool.and_eq_true, F.isElem_eq_true_iff]
  constructor
  · rintro ⟨⟨K, hK⟩, h⟩
    rw [← hK, F.proxyPubKeyWord_encode,
      F.toPrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff] at h
    exact ⟨K, _, hK.symm, h, by simp⟩
  · rintro ⟨K, R, hK, hR, heq⟩
    refine ⟨⟨K, hK.symm⟩, ?_⟩
    rw [hK, F.proxyPubKeyWord_encode, F.toPrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff, hR,
      (F.encode_injective d).eq_iff]
    exact eq_sub_iff_add_eq.mpr heq.symm

/-- Word completeness: honest delegation followed by derived proxy signing verifies with
`proxyVerifyWord` for any nonce scalars and challenge words. -/
theorem proxyVerifyWord_honest (d : F.Desc) (xO xP k r : ZMod (F.order d))
    (warrant msg hwOut hmOut : List Bool) :
    let pkO := F.encode d (xO • F.generator d)
    let pkP := F.encode d (xP • F.generator d)
    let del := F.proxyDelegateCoins
      (d, F.toPrimeOrderGroupFamily.encScalar d xO, pkP, warrant,
        F.toPrimeOrderGroupFamily.encScalar d k, hwOut)
    let skProxy := F.proxyDeriveSkWord (d, F.toPrimeOrderGroupFamily.encScalar d xP, del)
    let sig := F.proxySignCoins
      (d, skProxy, del, msg, F.toPrimeOrderGroupFamily.encScalar d r, hmOut)
    F.proxyVerifyDelegationWord (d, pkO, pkP, del, hwOut) = true ∧
      F.proxyVerifyWord (d, pkO, pkP, msg, sig, hwOut, hmOut) = true := by
  dsimp only
  rw [F.proxyDelegateCoins_encScalar, F.proxyDeriveSkWord_encScalar]
  refine ⟨?_, ?_⟩
  · rw [F.proxyVerifyDelegationWord_encode]
    refine ⟨k • F.generator d, rfl, ?_⟩
    simp only [encodeDelegation, PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
      encNat_apply, ofBits_bits, ZMod.natCast_zmod_val, add_smul, mul_smul]
  · rw [F.proxyVerifyWord_encode]
    refine ⟨k • F.generator d, r • F.generator d, by simp [proxySignCoins, encodeDelegation],
      by simp [proxySignCoins], ?_⟩
    have hs : (ofBits (F.proxySignCoins (d,
        F.toPrimeOrderGroupFamily.encScalar d (deriveProxySk xP
          ⟨warrant, k • F.generator d, k + (ofBits hwOut : ZMod (F.order d)) * xO⟩),
        F.encodeDelegation d
          ⟨warrant, k • F.generator d, k + (ofBits hwOut : ZMod (F.order d)) * xO⟩,
        msg, F.toPrimeOrderGroupFamily.encScalar d r, hmOut)).sigS : ZMod (F.order d)) =
        r + (ofBits hmOut : ZMod (F.order d)) *
          (k + (ofBits hwOut : ZMod (F.order d)) * xO + xP) := by
      simp only [proxySignCoins, PrimeOrderGroupFamily.schnorrRespondBits,
        PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ofBits_bits, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        deriveProxySk]
    rw [hs, add_smul, mul_smul, add_smul, add_smul, mul_smul]

/-- Word-level cross-proxy hijacking rejection: a delegation valid for `pkP` fails
`proxyVerifyDelegationWord` for any other proxy key `pkE` whenever `Hw` distinguishes them and
`uO ≠ 0`. -/
theorem proxyVerifyDelegationWord_hijack_eq_false (d : F.Desc) {uO : F.Carrier d} (huO : uO ≠ 0)
    (pkP pkE : List Bool) (del : WordDelegation) (hwP hwE : List Bool)
    (hdel : F.proxyVerifyDelegationWord (d, F.encode d uO, pkP, del, hwP) = true)
    (hdiff : (ofBits hwE : ZMod (F.order d)) ≠ ofBits hwP) :
    F.proxyVerifyDelegationWord (d, F.encode d uO, pkE, del, hwE) = false := by
  by_contra hbad
  rw [Bool.not_eq_false] at hbad
  obtain ⟨K₁, hK₁, h₁⟩ := (F.proxyVerifyDelegationWord_encode d uO pkP del hwP).mp hdel
  obtain ⟨K₂, hK₂, h₂⟩ := (F.proxyVerifyDelegationWord_encode d uO pkE del hwE).mp hbad
  have hK : K₁ = K₂ := F.encode_injective d (hK₁.symm.trans hK₂)
  subst hK
  have hsub : ((ofBits hwE : ZMod (F.order d)) - ofBits hwP) • uO = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (h₂.symm.trans h₁)
  rcases smul_eq_zero.mp hsub with hc | hu
  · exact hdiff (sub_eq_zero.mp hc)
  · exact huO hu

/-- Word-level cross-proxy hijacking rejection for signatures: naively signing `del` (valid for
`uP`) under `skE` (`pkE = xE • g`) fails `proxyVerifyWord` under `(uO, uE)` whenever `Hw`
distinguishes `pkP` from `pkE`, `uO ≠ 0`, and `hmOut` is nonzero modulo `q`. -/
theorem proxyVerifyWord_hijack_eq_false (d : F.Desc) {uO : F.Carrier d} (huO : uO ≠ 0)
    (uP : F.Carrier d) (xE r : ZMod (F.order d)) (del : WordDelegation)
    (msg hwP hwE hmOut : List Bool)
    (hdel : F.proxyVerifyDelegationWord (d, F.encode d uO, F.encode d uP, del, hwP) = true)
    (hdiff : (ofBits hwE : ZMod (F.order d)) ≠ ofBits hwP)
    (hm : (ofBits hmOut : ZMod (F.order d)) ≠ 0) :
    let skProxyE := F.proxyDeriveSkWord (d, F.toPrimeOrderGroupFamily.encScalar d xE, del)
    let sigE := F.proxySignCoins
      (d, skProxyE, del, msg, F.toPrimeOrderGroupFamily.encScalar d r, hmOut)
    F.proxyVerifyWord (d, F.encode d uO, F.encode d (xE • F.generator d), msg, sigE, hwE, hmOut) =
      false := by
  by_contra hbad
  rw [Bool.not_eq_false] at hbad
  obtain ⟨K₁, hK₁, h₁⟩ :=
    (F.proxyVerifyDelegationWord_encode d uO (F.encode d uP) del hwP).mp hdel
  obtain ⟨K₂, R₂, hK₂, hR₂, h₂⟩ :=
    (F.proxyVerifyWord_encode d uO (xE • F.generator d) msg _ hwE hmOut).mp hbad
  have hK : K₁ = K₂ := F.encode_injective d (hK₁.symm.trans hK₂)
  have hR : r • F.generator d = R₂ := F.encode_injective d (by simpa [proxySignCoins] using hR₂)
  subst hK hR
  have hresp : (ofBits (F.proxyDeriveSkWord (d, F.toPrimeOrderGroupFamily.encScalar d xE, del)) :
      ZMod (F.order d)) = (ofBits del.respSigma : ZMod (F.order d)) + xE := by
    simp [proxyDeriveSkWord, PrimeOrderGroupFamily.encScalar]
  have hs : (ofBits (F.proxySignCoins (d, F.proxyDeriveSkWord
      (d, F.toPrimeOrderGroupFamily.encScalar d xE, del), del, msg,
      F.toPrimeOrderGroupFamily.encScalar d r, hmOut)).sigS : ZMod (F.order d)) =
      r + (ofBits hmOut : ZMod (F.order d)) * ((ofBits del.respSigma : ZMod (F.order d)) + xE) := by
    simp only [proxySignCoins, PrimeOrderGroupFamily.schnorrRespondBits,
      PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hresp' : (ofBits (F.proxyDeriveSkWord (d, xE.val.bits, del)) : ZMod (F.order d)) =
        (ofBits del.respSigma : ZMod (F.order d)) + xE := hresp
    rw [hresp']
  rw [hs, add_smul, mul_smul] at h₂
  have hsmul : (ofBits hmOut : ZMod (F.order d)) •
      (((ofBits del.respSigma : ZMod (F.order d)) + xE) • F.generator d) =
      (ofBits hmOut : ZMod (F.order d)) •
        (K₁ + (ofBits hwE : ZMod (F.order d)) • uO + xE • F.generator d) :=
    add_left_cancel h₂
  have hcancel := congrArg (fun x => (ofBits hmOut : ZMod (F.order d))⁻¹ • x) hsmul
  simp only [inv_smul_smul₀ hm, add_smul, h₁] at hcancel
  have hsub : ((ofBits hwP : ZMod (F.order d)) - ofBits hwE) • uO = 0 := by
    rw [sub_smul, sub_eq_zero]
    have hadd := add_right_cancel (b := xE • F.generator d) hcancel
    exact add_left_cancel hadd
  rcases smul_eq_zero.mp hsub with hc | hu
  · exact hdiff (sub_eq_zero.mp hc).symm
  · exact huO hu

/-- Word extractor for original signer secret `skO` from two delegations or two proxy secrets
sharing `(K, uP)` at distinct `Hw` challenges `(c₁, c₂)`. -/
@[expose] def proxyExtractOriginalSk (d : F.Desc) (c₁ s₁ c₂ s₂ : List Bool) : List Bool :=
  (PrimeOrderGroupFamily.extractNat (F.order d) (ofBits c₁) (ofBits s₁)
    (ofBits c₂) (ofBits s₂)).bits

/-- `proxyExtractOriginalSk` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyExtractOriginalSk {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {c₁ s₁ c₂ s₂ : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hc₁ : ComputableInPolyTime c₁ encIn encBits)
    (hs₁ : ComputableInPolyTime s₁ encIn encBits)
    (hc₂ : ComputableInPolyTime c₂ encIn encBits)
    (hs₂ : ComputableInPolyTime s₂ encIn encBits) :
    ComputableInPolyTime (fun x => F.proxyExtractOriginalSk (d x) (c₁ x) (s₁ x) (c₂ x) (s₂ x))
      encIn encBits := by
  have hex := F.toPrimeOrderGroupFamily.computableInPolyTime_extractNat hd
    (ComputableInPolyTime.bitsToNat.comp hc₁) (ComputableInPolyTime.bitsToNat.comp hs₁)
    (ComputableInPolyTime.bitsToNat.comp hc₂) (ComputableInPolyTime.bitsToNat.comp hs₂)
  exact (ComputableInPolyTime.natBits.comp hex).of_enc_eq fun _ => rfl

/-- Two accepting `proxyVerifyDelegationWord` delegations with the same `commitK` and distinct
`Hw` challenges extract `skO` satisfying `skO • g = uO`. -/
theorem proxyExtractOriginalSk_smul_eq (d : F.Desc) {uO : F.Carrier d} {pkP : List Bool}
    {del₁ del₂ : WordDelegation} {c₁ c₂ : List Bool}
    (hc : (ofBits c₁ : ZMod (F.order d)) ≠ ofBits c₂)
    (hk : del₁.commitK = del₂.commitK)
    (h₁ : F.proxyVerifyDelegationWord (d, F.encode d uO, pkP, del₁, c₁) = true)
    (h₂ : F.proxyVerifyDelegationWord (d, F.encode d uO, pkP, del₂, c₂) = true) :
    (ofBits (F.proxyExtractOriginalSk d c₁ del₁.respSigma c₂ del₂.respSigma) :
        ZMod (F.order d)) • F.generator d = uO := by
  obtain ⟨K₁, hK₁, heq₁⟩ := (F.proxyVerifyDelegationWord_encode d uO pkP del₁ c₁).mp h₁
  obtain ⟨K₂, hK₂, heq₂⟩ := (F.proxyVerifyDelegationWord_encode d uO pkP del₂ c₂).mp h₂
  have hK : K₁ = K₂ := F.encode_injective d (hK₁.symm.trans (hk.trans hK₂))
  subst hK
  simp only [proxyExtractOriginalSk, ofBits_bits, PrimeOrderGroupFamily.extractNat_cast hc]
  have hdiff : ((ofBits c₁ : ZMod (F.order d)) - ofBits c₂)⁻¹ *
      ((ofBits del₁.respSigma : ZMod (F.order d)) - ofBits del₂.respSigma) =
      Protocols.ProxySignature.extractOriginalSk
        (G := F.Carrier d) (W := List Bool) (q := F.order d)
        (ofBits c₁) (ofBits c₂)
        ⟨del₁.warrant, K₁, ofBits del₁.respSigma⟩
        ⟨del₂.warrant, K₁, ofBits del₂.respSigma⟩ := rfl
  rw [hdiff]
  exact Protocols.ProxySignature.extractOriginalSk_smul_eq_pkO (g := F.generator d) (pkO := uO)
    hc rfl
    (by simp [Protocols.ProxySignature.verifyDelegationWith, SigmaProtocol.schnorr,
      SigmaProtocol.linear, heq₁])
    (by simp [Protocols.ProxySignature.verifyDelegationWith, SigmaProtocol.schnorr,
      SigmaProtocol.linear, heq₂])

/-- Word extractor for proxy signer key `skP` from two accepting `WordProxySig`s sharing
`(warrant, commitK, sigR)` with distinct `Hm` challenges and a valid delegation `del` matching
`(sig₁.warrant, sig₁.commitK)` (`extractProxySignerSk`). -/
@[expose] def proxyExtractSignerSk (d : F.Desc) (del : WordDelegation)
    (e₁ s₁ e₂ s₂ : List Bool) : List Bool :=
  let skProxy := PrimeOrderGroupFamily.extractNat (F.order d) (ofBits e₁) (ofBits s₁)
    (ofBits e₂) (ofBits s₂)
  ((skProxy + (F.order d - ofBits del.respSigma % F.order d)) % F.order d).bits

/-- Extracting from two accepting `WordProxySig`s sharing `(warrant, commitK, sigR)` at
distinct `Hm` challenges together with a valid delegation `del` recovers `uP`. -/
theorem proxyExtractSignerSk_smul_eq (d : F.Desc) {uO uP : F.Carrier d}
    {del : WordDelegation} {hwOut : List Bool}
    (hdel : F.proxyVerifyDelegationWord (d, F.encode d uO, F.encode d uP, del, hwOut) = true)
    {msg₁ msg₂ e₁ e₂ : List Bool} {sig₁ sig₂ : WordProxySig}
    (he : (ofBits e₁ : ZMod (F.order d)) ≠ ofBits e₂)
    (hdw : sig₁.warrant = del.warrant) (hdk : sig₁.commitK = del.commitK)
    (hw : sig₁.warrant = sig₂.warrant) (hk : sig₁.commitK = sig₂.commitK)
    (hr : sig₁.sigR = sig₂.sigR)
    (h₁ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, msg₁, sig₁, hwOut, e₁) = true)
    (h₂ : F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, msg₂, sig₂, hwOut, e₂) = true) :
    (ofBits (F.proxyExtractSignerSk d del e₁ sig₁.sigS e₂ sig₂.sigS) :
        ZMod (F.order d)) • F.generator d = uP := by
  obtain ⟨Kd, hKd, hd_eq⟩ :=
    (F.proxyVerifyDelegationWord_encode d uO (F.encode d uP) del hwOut).mp hdel
  obtain ⟨K₁, R₁, hK₁, hR₁, hp₁⟩ :=
    (F.proxyVerifyWord_encode d uO uP msg₁ sig₁ hwOut e₁).mp h₁
  obtain ⟨K₂, R₂, hK₂, hR₂, hp₂⟩ :=
    (F.proxyVerifyWord_encode d uO uP msg₂ sig₂ hwOut e₂).mp h₂
  have hKd1 : Kd = K₁ := F.encode_injective d (hKd.symm.trans (hdk.symm.trans hK₁))
  have hK12 : K₁ = K₂ := F.encode_injective d (hK₁.symm.trans (hk.trans hK₂))
  have hR12 : R₁ = R₂ := F.encode_injective d (hR₁.symm.trans (hr.trans hR₂))
  subst hKd1 hK12 hR12
  have hneg : (((F.order d - ofBits del.respSigma % F.order d : ℕ) : ZMod (F.order d))) =
      -(ofBits del.respSigma : ZMod (F.order d)) := by
    rw [Nat.cast_sub (Nat.mod_lt _ (F.prime_order d).pos).le, ZMod.natCast_self, zero_sub,
      ZMod.natCast_mod]
  simp only [proxyExtractSignerSk, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
    PrimeOrderGroupFamily.extractNat_cast he, hneg, ← sub_eq_add_neg]
  have hext := Protocols.ProxySignature.extractProxySignerSk_smul_eq_pkP
    (g := F.generator d) (Hw := fun _ _ _ => (ofBits hwOut : ZMod (F.order d)))
    (pkO := uO) (pkP := uP)
    (del := ⟨del.warrant, Kd, ofBits del.respSigma⟩)
    (sig₁ := ⟨sig₁.warrant, Kd, R₁, ofBits sig₁.sigS⟩)
    (sig₂ := ⟨sig₂.warrant, Kd, R₁, ofBits sig₂.sigS⟩)
    (by simp [Protocols.ProxySignature.verifyDelegation,
      Protocols.ProxySignature.verifyDelegationWith, SigmaProtocol.schnorr,
      SigmaProtocol.linear, hd_eq])
    he hdw rfl hw rfl rfl
    (by
      simp only [verifyProxySigWith, SigmaProtocol.schnorr, SigmaProtocol.linear, proxyPubKey,
        LinearMap.toSpanSingleton_apply, id, decide_eq_true_eq]
      rw [hp₁]
      simp [smul_add, add_assoc])
    (by
      simp only [verifyProxySigWith, SigmaProtocol.schnorr, SigmaProtocol.linear, proxyPubKey,
        LinearMap.toSpanSingleton_apply, id, decide_eq_true_eq]
      rw [hp₂]
      simp [smul_add, add_assoc])
  simpa [extractProxySignerSk, extractProxySk, linearExtract] using hext

/-! ### Sampled native ROM oracle programs -/

/-- Native sampled warrant delegation oracle program (`WordOracleComp Unit WordDelegation`):
samples `k ← sampleExp n d`, queries `proxyHwPoint (warrant, pkP, K)` for `Hw`, and computes
`respSigma`. -/
@[expose] noncomputable def proxyDelegateROM (n : ℕ) (d : F.Desc) (m : ℕ)
    (skO pkP warrant : List Bool) : WordOracleComp Unit (List Bool) := do
  let k ← ProbOracleComp.sample (F.sampleExp n d)
  let kBits := (k % F.order d).bits
  let commitK := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, kBits)
  let hwOut ← List.take m <$> ProbOracleComp.query ((), proxyHwPoint (warrant, pkP, commitK))
  return encWordDelegation (F.proxyDelegateCoins (d, skO, pkP, warrant, kBits, hwOut))

/-- `proxyDelegateROM` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_proxyDelegateROM :
    IsOraclePPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary
      (encProd encBits (encProd encBits encBits))))) encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.proxyDelegateROM p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [DecodablePrimeOrderGroupFamily.proxyDelegateROM]

/-- Native sampled proxy signing oracle program (`WordOracleComp Unit (List Bool)`): samples
`r ← sampleExp n d`, queries `proxyHmPoint` for `Hm`, and returns `encWordProxySig`. -/
@[expose] noncomputable def proxySignROM (n : ℕ) (d : F.Desc) (m : ℕ)
    (skProxy : List Bool) (del : WordDelegation) (msg : List Bool) :
    WordOracleComp Unit (List Bool) := do
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let rBits := (r % F.order d).bits
  let sigR := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, rBits)
  let hmOut ← List.take m <$>
    ProbOracleComp.query ((), proxyHmPoint (del.warrant, del.commitK, msg, sigR))
  return encWordProxySig (F.proxySignCoins (d, skProxy, del, msg, rBits, hmOut))

/-- `proxySignROM` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_proxySignROM :
    IsOraclePPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary
      (encProd encBits (encProd encWordDelegation encBits))))) encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × WordDelegation × List Bool =>
        F.proxySignROM p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [DecodablePrimeOrderGroupFamily.proxySignROM]

/-- Native proxy signature verification oracle program: queries `proxyHwPoint` and `proxyHmPoint`
and invokes `proxyVerifyWord`. -/
@[expose] noncomputable def proxyVerifyROM (d : F.Desc) (m : ℕ)
    (pkO pkP msg sigWord : List Bool) : WordOracleComp Unit Bool := do
  let sig := decodeWordProxySig.decode sigWord
  let hwOut ← List.take m <$>
    ProbOracleComp.query ((), proxyHwPoint (sig.warrant, pkP, sig.commitK))
  let hmOut ← List.take m <$>
    ProbOracleComp.query ((), proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
  return F.proxyVerifyWord (d, pkO, pkP, msg, sig, hwOut, hmOut)

/-- Encoding of `(d, m, pkO, pkP, msg, sigWord)` for `proxyVerifyROM`. -/
abbrev encProxyVerifyROMInput :
    (F.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd F.encDesc
    (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))

/-- `proxyVerifyROM` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_proxyVerifyROM :
    IsOraclePPTOn F.encProxyVerifyROMInput encBool
      (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool × List Bool =>
        F.proxyVerifyROM p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [DecodablePrimeOrderGroupFamily.proxyVerifyROM]

@[simp] private theorem proxyDelegateCoins_warrant (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skO pkP warrant kBits hwOut : List Bool) :
    (F.proxyDelegateCoins (d, skO, pkP, warrant, kBits, hwOut)).warrant = warrant := rfl

@[simp] private theorem proxyDelegateCoins_commitK (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skO pkP warrant kBits hwOut : List Bool) :
    (F.proxyDelegateCoins (d, skO, pkP, warrant, kBits, hwOut)).commitK =
      F.toPrimeOrderGroupFamily.schnorrCommitBits (d, kBits) := rfl

@[simp] private theorem proxySignCoins_warrant (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skProxy : List Bool) (del : WordDelegation) (msg rBits hmOut : List Bool) :
    (F.proxySignCoins (d, skProxy, del, msg, rBits, hmOut)).warrant = del.warrant := rfl

@[simp] private theorem proxySignCoins_commitK (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skProxy : List Bool) (del : WordDelegation) (msg rBits hmOut : List Bool) :
    (F.proxySignCoins (d, skProxy, del, msg, rBits, hmOut)).commitK = del.commitK := rfl

@[simp] private theorem proxySignCoins_sigR (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skProxy : List Bool) (del : WordDelegation) (msg rBits hmOut : List Bool) :
    (F.proxySignCoins (d, skProxy, del, msg, rBits, hmOut)).sigR =
      F.toPrimeOrderGroupFamily.schnorrCommitBits (d, rBits) := rfl

/-- Native ROM completeness: for any scalars `xO, xP`, warrant, and message, running
`proxyDelegateROM`, deriving `skProxy`, running `proxySignROM`, and verifying with `proxyVerifyROM`
against a shared lazy random oracle accepts with probability `1`. -/
theorem eval_proxyVerifyROM_honest_eq_one (n : ℕ) (d : F.Desc) (m : ℕ)
    (xO xP : ZMod (F.order d)) (warrant msg : List Bool) :
    let pkO := F.encode d (xO • F.generator d)
    let skO := F.toPrimeOrderGroupFamily.encScalar d xO
    let pkP := F.encode d (xP • F.generator d)
    let skP := F.toPrimeOrderGroupFamily.encScalar d xP
    let reply : Unit × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
      fun q cache => ((oracle (BitString m) q.2).run cache).map (Prod.map List.ofFn id)
    ((ProbOracleComp.runWith reply (do
      let delWord ← F.proxyDelegateROM n d m skO pkP warrant
      let del := decodeWordDelegation.decode delWord
      let skProxy := F.proxyDeriveSkWord (d, skP, del)
      let sigWord ← F.proxySignROM n d m skProxy del msg
      F.proxyVerifyROM d m pkO pkP msg sigWord) []).map Prod.fst) true = 1 := by
  dsimp only
  simp only [proxyDelegateROM, proxySignROM, proxyVerifyROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.pure_map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    decodeWordDelegation.decode_enc, decodeWordProxySig.decode_enc,
    proxyDelegateCoins_warrant, proxyDelegateCoins_commitK,
    proxySignCoins_warrant, proxySignCoins_commitK, proxySignCoins_sigR]
  let pkO := F.encode d (xO • F.generator d)
  let pkP := F.encode d (xP • F.generator d)
  let skO := F.toPrimeOrderGroupFamily.encScalar d xO
  let skP := F.toPrimeOrderGroupFamily.encScalar d xP
  suffices h : (do
      let k ← ProbComp.eval (F.sampleExp n d)
      let x ← (oracle (BitString m) (proxyHwPoint (warrant, pkP,
        F.toPrimeOrderGroupFamily.schnorrCommitBits (d, (k % F.order d).bits)))).run []
      let r ← ProbComp.eval (F.sampleExp n d)
      let y ← (oracle (BitString m) (proxyHmPoint (warrant,
        F.toPrimeOrderGroupFamily.schnorrCommitBits (d, (k % F.order d).bits), msg,
        F.toPrimeOrderGroupFamily.schnorrCommitBits (d, (r % F.order d).bits)))).run x.2
      let z₁ ← (oracle (BitString m) (proxyHwPoint (warrant, pkP,
        F.toPrimeOrderGroupFamily.schnorrCommitBits (d, (k % F.order d).bits)))).run y.2
      let z₂ ← (oracle (BitString m) (proxyHmPoint (warrant,
        F.toPrimeOrderGroupFamily.schnorrCommitBits (d, (k % F.order d).bits), msg,
        F.toPrimeOrderGroupFamily.schnorrCommitBits (d, (r % F.order d).bits)))).run z₁.2
      let del := F.proxyDelegateCoins (d, skO, pkP, warrant, (k % F.order d).bits,
        List.take m (List.ofFn x.1))
      return F.proxyVerifyWord (d, pkO, pkP, msg,
        F.proxySignCoins (d, F.proxyDeriveSkWord (d, skP, del), del, msg,
          (r % F.order d).bits, List.take m (List.ofFn y.1)),
        List.take m (List.ofFn z₁.1), List.take m (List.ofFn z₂.1))) = PMF.pure true by
    simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, id_eq, PMF.pure_apply,
      ite_true] using congrArg (fun p : PMF Bool => p true) h
  refine PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun x hx =>
      PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun y hy => ?_
  have hxw := lookup_of_mem_support_oracle hx
  have hym := lookup_of_mem_support_oracle hy
  have hyw := (lookup_mono_of_mem_support_oracle hy).1 _ _ hxw
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [run_oracle_of_lookup_eq_some hyw, PMF.pure_bind,
    run_oracle_of_lookup_eq_some hym, PMF.pure_bind]
  have hk : (k % F.order d).bits =
      F.toPrimeOrderGroupFamily.encScalar d (k : ZMod (F.order d)) := by
    simp [PrimeOrderGroupFamily.encScalar, ZMod.val_natCast]
  have hr : (r % F.order d).bits =
      F.toPrimeOrderGroupFamily.encScalar d (r : ZMod (F.order d)) := by
    simp [PrimeOrderGroupFamily.encScalar, ZMod.val_natCast]
  rw [hk, hr]
  exact congrArg PMF.pure (F.proxyVerifyWord_honest d xO xP k r warrant msg _ _).2

/-! ### Malicious-proxy warrant EUF-CMA schemes and games -/

/-- Actual native key generation returning encoded `(pkO, pkP, skP)` alongside encoded
`(skO, pkP)`. -/
@[expose] noncomputable def proxyWarrantNativeKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let o ← F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d
  let p ← F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d
  return (encProxyWarrantKeys ⟨o.1, p.1, p.2⟩, encProd encBits encBits (o.2, p.1))

/-- `proxyWarrantNativeKeyGen` is uniformly strict PPT. -/
theorem isPPTOn_proxyWarrantNativeKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun p => F.proxyWarrantNativeKeyGen p.1 p.2) := by
  unfold proxyWarrantNativeKeyGen
  have hkey := F.toPrimeOrderGroupFamily.isPPTOn_schnorrSigKeyGen
  have h2 := hkey.preprocess
    (ComputableInPolyTime.fst (encProd encUnary F.encDesc) (encProd encBits encBits))
  refine hkey.bind_with (h2.bind_with ?_)
  let E₁ := encProd encUnary F.encDesc
  let E₂ := encProd encBits encBits
  have hfst₁ := ComputableInPolyTime.fst (encProd E₁ E₂) E₂
  have hsnd₁ := ComputableInPolyTime.snd (encProd E₁ E₂) E₂
  have hkeypair := (ComputableInPolyTime.snd E₁ E₂).comp hfst₁
  have hpkO := (ComputableInPolyTime.fst encBits encBits).comp hkeypair
  have hskO := (ComputableInPolyTime.snd encBits encBits).comp hkeypair
  have hpkP := (ComputableInPolyTime.fst encBits encBits).comp hsnd₁
  have hskP := (ComputableInPolyTime.snd encBits encBits).comp hsnd₁
  have hp1 := ComputableInPolyTime.encoding_comp (hpkO.prod (hpkP.prod hskP))
  have hp2 := ComputableInPolyTime.encoding_comp (hskO.prod hpkP)
  have hout : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc) × List Bool × List Bool) × List Bool × List Bool =>
        (encProxyWarrantKeys ⟨q.1.2.1, q.2.1, q.2.2⟩, encProd encBits encBits (q.1.2.2, q.2.1)))
      (encProd (encProd E₁ E₂) E₂) (encProd encBits encBits) :=
    (hp1.prod hp2).of_enc_eq fun _ => by simp [encProxyWarrantKeys_apply]
  exact hout.isPPTOn

/-- Ideal encoded key distribution for the warrant-unforgeability game. -/
@[expose] noncomputable def proxyWarrantIdealKeyGen (d : F.Desc) :
    PMF (List Bool × List Bool) := do
  let o ← F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d
  let p ← F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d
  return (encProxyWarrantKeys ⟨o.1, p.1, p.2⟩, encProd encBits encBits (o.2, p.1))

/-- Replacing native key generation by ideal key generation loses at most `2 / 2 ^ n`. -/
theorem closeTo_proxyWarrantNativeKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.proxyWarrantNativeKeyGen n d)) (F.proxyWarrantIdealKeyGen d)
      (2 / 2 ^ n : ℝ≥0) := by
  unfold proxyWarrantNativeKeyGen proxyWarrantIdealKeyGen
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hstep : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + 0) =
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (by ring : (1 / 2 ^ n : ℝ≥0) + ((1 / 2 ^ n : ℝ≥0) + 0) = 2 / 2 ^ n)
  rw [← hstep]
  refine (F.toPrimeOrderGroupFamily.closeTo_schnorrSigKeyGen n d).symm.bind fun _ _ =>
    (F.toPrimeOrderGroupFamily.closeTo_schnorrSigKeyGen n d).symm.bind fun _ _ => CloseTo.refl _

/-- Concrete word-interface warrant-unforgeability ROM scheme with explicit key and nonce laws.
`sign` implements delegation `Delegate(w)` returning `encWordDelegation`; `verify` checks a decoded
`WordProxySig`. -/
@[expose] noncomputable def proxyWarrantEncodedROMScheme (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d))) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d)
  signCoins _ _ := nonceLaw
  sign skWord warrant k :=
    let sk := (Decoder.bits.pair Decoder.bits).decode skWord
    let commitK := F.toPrimeOrderGroupFamily.schnorrCommitBits
      (d, F.toPrimeOrderGroupFamily.encScalar d k)
    (fun c => encWordDelegation (F.proxyDelegateCoins
      (d, sk.1, sk.2, warrant, F.toPrimeOrderGroupFamily.encScalar d k, List.ofFn c))) <$>
      OracleComp.query (proxyHwPoint (warrant, sk.2, commitK))
  verify keysWord msg sigWord := do
    let keys := decodeProxyWarrantKeys.decode keysWord
    let sig := decodeWordProxySig.decode sigWord
    let cW ← OracleComp.query (proxyHwPoint (sig.warrant, keys.pkP, sig.commitK))
    let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
    return F.proxyVerifyWord (d, keys.pkO, keys.pkP, msg, sig, List.ofFn cW, List.ofFn eM)

/-- The native warrant-unforgeability proxy signature ROM scheme at security parameter `n`, group
description `d`, and challenge width `m`, using `schnorrSigKeyGen` and `sampleExp`. -/
@[expose] noncomputable def proxyWarrantNativeROMScheme (n : ℕ) (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) :=
  F.proxyWarrantEncodedROMScheme d m (ProbComp.eval (F.proxyWarrantNativeKeyGen n d))
    ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)

/-- **Warrant-EUF-CMA game of a native word forger** against a proxy signature scheme. The forger
receives `encProxyWarrantKeys ⟨pkO, pkP, skP⟩`, queries `Delegate(w)` on channel `false` and the
shared tagged random oracle on channel `true`, and outputs `(msg, sigWord)`. It wins when
`sigWord` verifies under `(pkO, pkP)` and `sig.warrant` was never queried to `Delegate`. -/
@[expose] noncomputable def wordProxyWarrantEufCmaGame {SK Digest : Type} [Fintype Digest]
    [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (forger : List Bool → WordOracleComp Bool (List Bool × List Bool)) : Game :=
  worldGame scheme (fun pk => routeWordProgram digestEncoding (forger pk))
    (fun verified msig pairs =>
      verified && !(pairs.map Prod.fst).contains (decodeWordProxySig.decode msig.2).warrant)

/-- **Asymptotic malicious-proxy warrant EUF-CMA security** in the random-oracle model for a
deterministic group description family `description` and challenge width `width`: every uniform
oracle-PPT forger holding `(pkO, pkP, skP)` with adaptive `Delegate` and shared-ROM oracle access
wins `wordProxyWarrantEufCmaGame` with negligible probability. -/
@[expose] def ProxyWarrantEUFCMA (description : ℕ → F.Desc) (width : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun forger n => wordProxyWarrantEufCmaGame (encBitString (width n))
      (F.proxyWarrantNativeROMScheme n (description n) (width n)) (forger n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Custom warrant-fresh EUF-CMA game on an explicit-coin `ROMSignature.Forger`. -/
@[expose] noncomputable def typedProxyWarrantEufCmaGame {PK SK : Type} {m : ℕ}
    (scheme : ROMSignature.Scheme PK SK (List Bool) (List Bool) (List Bool) (BitString m))
    (forger : Forger PK (List Bool) (List Bool) (List Bool) (BitString m)) : Game := do
  let keys ← scheme.keyGen
  let coins ← forger.coins
  let (msig, (roLog, delLog)) ← (interpret (handler scheme keys.2)
    (forger.forge keys.1 coins)).run ([], [])
  let verified ← (interpret (oracle (BitString m))
    (scheme.verify keys.1 msig.1 msig.2)).run roLog
  return verified.1 &&
    !(delLog.contains (decodeWordProxySig.decode msig.2).warrant)

/-- Equivalence between `typedProxyWarrantEufCmaGame` and `worldGame` with warrant freshness. -/
theorem typedProxyWarrantEufCmaGame_eq_worldGame {PK SK : Type} {m : ℕ}
    (scheme : ROMSignature.Scheme PK SK (List Bool) (List Bool) (List Bool) (BitString m))
    (forger : Forger PK (List Bool) (List Bool) (List Bool) (BitString m)) :
    typedProxyWarrantEufCmaGame scheme forger = (do
      let keys ← scheme.keyGen
      let coins ← forger.coins
      Interactive.World.eval (world scheme keys.2)
        (worldRealize scheme keys.1 (liftOracleForger (forger.forge keys.1 coins))
          (fun verified msig pairs =>
            verified &&
              !(pairs.map Prod.fst).contains (decodeWordProxySig.decode msig.2).warrant))) := by
  unfold typedProxyWarrantEufCmaGame
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  rw [eval_world_worldRealize_liftOracleForger,
    ← runWith_world_runLoggedForger_liftOracleForger]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  rfl

/-- Canonical word-carrier scheme for `ProxyWarrantEUFCMA` (`PK = Carrier d × Carrier d × ZMod q`,
`SK = ZMod q × Carrier d`, `Sig = List Bool`). -/
@[expose] noncomputable def proxyWarrantWordROMScheme (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (ZMod (F.order d) × F.Carrier d) (List Bool) (List Bool) (List Bool) (BitString m) where
  keyGen := do
    let xO ← PMF.uniformOfFintype (ZMod (F.order d))
    let xP ← PMF.uniformOfFintype (ZMod (F.order d))
    return ((xO • F.generator d, xP • F.generator d, xP), (xO, xP • F.generator d))
  SignCoins := ZMod (F.order d)
  signCoins _ _ := PMF.uniformOfFintype (ZMod (F.order d))
  sign sk warrant k :=
    (fun c => encWordDelegation ⟨warrant, F.encode d (k • F.generator d),
      F.toPrimeOrderGroupFamily.encScalar d
        (k + (ofBits (List.ofFn c) : ZMod (F.order d)) * sk.1)⟩) <$>
      OracleComp.query (proxyHwPoint (warrant, F.encode d sk.2, F.encode d (k • F.generator d)))
  verify pk msg sigWord := do
    let (uO, uP, _) := pk
    let sig := decodeWordProxySig.decode sigWord
    let cW ← OracleComp.query (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK))
    let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
    return F.proxyVerifyWord
      (d, F.encode d uO, F.encode d uP, msg, sig, List.ofFn cW, List.ofFn eM)

/-- Wrap a native word forger into an explicit-coin typed forger on `(uO, uP, xP)`. -/
@[expose] def proxyWarrantDecodedForger (d : F.Desc) {m : ℕ}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) :
    Forger (F.Carrier d × F.Carrier d × ZMod (F.order d)) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  Coins := A.Coins
  coins := A.coins
  forge pk coins :=
    let (uO, uP, xP) := pk
    A.forge (encProxyWarrantKeys ⟨F.encode d uO, F.encode d uP,
      F.toPrimeOrderGroupFamily.encScalar d xP⟩) coins

/-- `proxyWarrantDecodedForger` preserves both call budgets. -/
theorem callBounded_proxyWarrantDecodedForger (d : F.Desc) {m : ℕ}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.proxyWarrantDecodedForger d A).CallBounded Qs Qro :=
  fun _ _ => hA _ _

/-- Ideal representation bridge between `proxyWarrantEncodedROMScheme` and
`proxyWarrantWordROMScheme`. -/
theorem eufCmaGame_proxyWarrantEncodedROMScheme_eq (d : F.Desc) (m : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) :
    typedProxyWarrantEufCmaGame
        (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
          (PMF.uniformOfFintype (ZMod (F.order d)))) A =
      typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m)
        (F.proxyWarrantDecodedForger d A) := by
  unfold typedProxyWarrantEufCmaGame proxyWarrantDecodedForger
  have hkg1 : (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d)))).keyGen =
      (do
        let xO ← PMF.uniformOfFintype (ZMod (F.order d))
        let xP ← PMF.uniformOfFintype (ZMod (F.order d))
        return (encProxyWarrantKeys ⟨F.encode d (xO • F.generator d),
          F.encode d (xP • F.generator d), F.toPrimeOrderGroupFamily.encScalar d xP⟩,
          encProd encBits encBits
            (F.toPrimeOrderGroupFamily.encScalar d xO, F.encode d (xP • F.generator d)))) := by
    simp only [proxyWarrantEncodedROMScheme, proxyWarrantIdealKeyGen,
      PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_map, Function.comp_def]
  have hkg2 : (F.proxyWarrantWordROMScheme d m).keyGen =
      (do
        let xO ← PMF.uniformOfFintype (ZMod (F.order d))
        let xP ← PMF.uniformOfFintype (ZMod (F.order d))
        return ((xO • F.generator d, xP • F.generator d, xP),
          (xO, xP • F.generator d))) := rfl
  rw [hkg1, hkg2]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun xO _ =>
    PMF.bind_congr_on_support _ _ _ fun xP _ =>
      PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  have hhandler :
      handler (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
        (PMF.uniformOfFintype (ZMod (F.order d))))
        (encProd encBits encBits
          (F.toPrimeOrderGroupFamily.encScalar d xO, F.encode d (xP • F.generator d))) =
      handler (F.proxyWarrantWordROMScheme d m) (xO, xP • F.generator d) := by
    funext q st
    cases q with
    | inl w =>
      simp only [handler, proxyWarrantEncodedROMScheme, proxyWarrantWordROMScheme,
        (Decoder.bits.pair Decoder.bits).decode_enc]
      simp only [proxyDelegateCoins_encScalar, encodeDelegation]
      simp only [PrimeOrderGroupFamily.schnorrCommitBits, PrimeOrderGroupFamily.encScalar,
        Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.natCast_zmod_val,
        F.smul_encode]
    | inr x => rfl
  have hv1 (msg sigWord : List Bool) :
      (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
        (PMF.uniformOfFintype (ZMod (F.order d)))).verify
        (encProxyWarrantKeys ⟨F.encode d (xO • F.generator d),
          F.encode d (xP • F.generator d), F.toPrimeOrderGroupFamily.encScalar d xP⟩)
        msg sigWord =
      (F.proxyWarrantWordROMScheme d m).verify
        (xO • F.generator d, xP • F.generator d, xP) msg sigWord := by
    simp only [proxyWarrantEncodedROMScheme, proxyWarrantWordROMScheme,
      decodeProxyWarrantKeys_apply_enc]
  rw [hhandler]
  simp only [hv1]
where
  decodeProxyWarrantKeys_apply_enc (k : ProxyWarrantKeys) :
      decodeProxyWarrantKeys.decode (encProxyWarrantKeys k) = k :=
    decodeProxyWarrantKeys.decode_enc k

/-- Native adaptive delegation sampling pays `1 / 2 ^ n` per delegation call, preserving state. -/
theorem closeTo_runWith_proxyWarrantEncodedROMScheme (d : F.Desc) (n m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool)
    {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.proxyWarrantEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk) program state)
      (runWith (handler (F.proxyWarrantEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk) program state)
      (Qs * (1 / 2 ^ n : ℝ≥0)) := by
  apply IsCostBounded.closeTo_runWith (h := h)
  intro q st
  cases q with
  | inl w =>
    simpa only [signingCost, Nat.cast_one, one_mul, handler, proxyWarrantEncodedROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, OracleComp.runWith_eq_run_interpret] using
      (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp n d).symm.bind_left fun k => do
        let signed ← runWith (oracle (BitString m))
          ((F.proxyWarrantEncodedROMScheme d m keyLaw
            (PMF.uniformOfFintype (ZMod (F.order d)))).sign sk w k) st.1
        return (signed.1, (signed.2, w :: st.2))
  | inr word =>
    simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using
      CloseTo.refl (handler (F.proxyWarrantEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk (Sum.inr word) st)

/-- Statistical transport from `proxyWarrantNativeROMScheme` to `proxyWarrantWordROMScheme`. -/
theorem closeTo_eufCmaGame_proxyWarrantNativeROMScheme (d : F.Desc) (n m : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo
      (typedProxyWarrantEufCmaGame (F.proxyWarrantNativeROMScheme n d m) A)
      (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m)
        (F.proxyWarrantDecodedForger d A))
      ((Qs + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  unfold proxyWarrantNativeROMScheme
  rw [← F.eufCmaGame_proxyWarrantEncodedROMScheme_eq d m A]
  have hhandler (sk : List Bool) :
      handler (F.proxyWarrantEncodedROMScheme d m (ProbComp.eval (F.proxyWarrantNativeKeyGen n d))
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk =
      handler (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk :=
    funext fun q => funext fun _ => by cases q <;> rfl
  unfold typedProxyWarrantEufCmaGame
  simp only [PMF.monad_bind_eq_bind, hhandler]
  have hloss : ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ↑Qs * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      (Qs + 2 : ℕ) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    exact_mod_cast (by push_cast; ring :
      (2 / 2 ^ n : ℝ≥0) + (Qs : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) = (Qs + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0))
  rw [← hloss]
  simpa only [proxyWarrantEncodedROMScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    OracleComp.runWith_eq_run_interpret] using
    (F.closeTo_proxyWarrantNativeKeyGen n d).bind (δ := Qs * (1 / 2 ^ n : ℝ≥0)) fun keys _ =>
      CloseTo.bind_right A.coins fun coins _ =>
        (F.closeTo_runWith_proxyWarrantEncodedROMScheme d n m (F.proxyWarrantIdealKeyGen d)
          keys.2 (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left fun forged => do
            let verified ← runWith (oracle (BitString m))
              ((F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
                (PMF.uniformOfFintype (ZMod (F.order d)))).verify
                keys.1 forged.1.1 forged.1.2) forged.2.1
            return verified.1 &&
              !(forged.2.2.contains (decodeWordProxySig.decode forged.1.2).warrant)

/-- Convert any native oracle-PPT forger into a call-bounded typed-game forger with uniform
polynomial query budget and `(budget + 2) / 2 ^ n` statistical closeness. -/
theorem exists_closeTo_wordProxyWarrantEufCmaGame
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ)
    {program : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordProxyWarrantEufCmaGame (encBitString (width n))
            (F.proxyWarrantNativeROMScheme n (description n) (width n)) (program n))
          (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme (description n) (width n))
            (F.proxyWarrantDecodedForger (description n) A))
          ((budget + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_proxyWarrantNativeKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]; fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hrun⟩ :=
    exists_savedCoinForger (gen := fun n => F.proxyWarrantNativeKeyGen n (description n))
      (keyC := keyC) (keyD := keyD)
      (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgenLength (n, description n) keys hkeys).trans (hinputBound n)))
      hprogram
  refine ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n => ?_⟩
  let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
  refine ⟨callBounded_savedCoinForger machine (encBitString (width n)) c e keyC keyD n, ?_⟩
  have hworld :
      wordProxyWarrantEufCmaGame (encBitString (width n))
          (F.proxyWarrantNativeROMScheme n (description n) (width n)) (program n) =
        typedProxyWarrantEufCmaGame (F.proxyWarrantNativeROMScheme n (description n) (width n))
          A := by
    rw [typedProxyWarrantEufCmaGame_eq_worldGame]
    unfold wordProxyWarrantEufCmaGame worldGame proxyWarrantNativeROMScheme
      proxyWarrantEncodedROMScheme
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    exact eval_worldRealize_eq_bind _ keys.1 keys.2 _ _ _
      (hrun n keys hkeys (BitString (width n)) (encBitString (width n))) _
  rw [hworld]
  exact F.closeTo_eufCmaGame_proxyWarrantNativeROMScheme (description n) n (width n) A
    (callBounded_savedCoinForger machine _ c e keyC keyD n)

/-! ### Rogue-original-signer attack refuting KPW97 proxy protection -/

/-- Minimal proxy-protection game against a corrupt original signer: `O` generates `(pkO, skO)`
and `P` generates `(pkP, skP)`; an adversary receiving `encProd encBits (encProd encBits encBits)
(pkO, skO, pkP)` (without `skP`) and random-oracle access wins when its output `(msg, sigWord)`
passes `proxyVerifyROM`. -/
@[expose] noncomputable def wordProxyProtectionGame (d : F.Desc) (m n : ℕ)
    (forger : List Bool → WordOracleComp Bool (List Bool × List Bool)) :
    Game := do
  let o ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
  let p ← ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)
  let keysWord := encProd encBits (encProd encBits encBits) (o.1, o.2, p.1)
  let reply (ι : Type) : ι × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
    fun q cache => ((oracle (BitString m) q.2).run cache).map (Prod.map List.ofFn id)
  let ((msg, sigWord), roLog) ← ProbOracleComp.runWith (reply Bool) (forger keysWord) []
  let verified ← ProbOracleComp.runWith (reply Unit)
    (F.proxyVerifyROM d m o.1 p.1 msg sigWord) roLog
  return verified.1

/-- Explicit KPW97 rogue-original-signer cancellation attack (`ProxySignature.lean`,
Boldyreva, Palacio, and Warinschi, ACM CCS 2003): decodes `(pkO, skO, pkP)`, sets
`commitK = 0 - pkP` so `+ pkP` cancels out of `proxyPubKeyWord`, then answers `Hw(w, pkP, commitK)`
with `skForge = c * skO` and signs with `sigR = 0`, never using `skP`. -/
@[expose] noncomputable def originalSignerCancellationForger (d : F.Desc) (m : ℕ)
    (keysWord : List Bool) : WordOracleComp Bool (List Bool × List Bool) := do
  let (_, skO, pkP) := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode keysWord
  let zeroPt := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, [])
  let commitK := F.add (d, zeroPt, F.smul (d, F.order d - 1, pkP))
  let hwOut ← List.take m <$> ProbOracleComp.query (true, proxyHwPoint ([], pkP, commitK))
  let skForge := F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skO, [], hwOut)
  let hmOut ← List.take m <$> ProbOracleComp.query (true, proxyHmPoint ([], commitK, [], zeroPt))
  let sigS := F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skForge, [], hmOut)
  return ([], encWordProxySig ⟨[], commitK, zeroPt, sigS⟩)

/-- `originalSignerCancellationForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_originalSignerCancellationForger :
    IsOraclePPTOn (encProd F.encDesc (encProd encUnary encBits)) (encProd encBits encBits)
      (fun p : F.Desc × ℕ × List Bool =>
        F.originalSignerCancellationForger p.1 p.2.1 p.2.2) := by
  let core : F.Desc × ℕ × List Bool × List Bool →
      WordOracleComp Bool (List Bool × List Bool) := fun p => do
    let zeroPt := F.toPrimeOrderGroupFamily.schnorrCommitBits (p.1, [])
    let commitK := F.add (p.1, zeroPt, F.smul (p.1, F.order p.1 - 1, p.2.2.2))
    let hwOut ← List.take p.2.1 <$>
      ProbOracleComp.query (true, proxyHwPoint ([], p.2.2.2, commitK))
    let skForge := F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, p.2.2.1, [], hwOut)
    let hmOut ← List.take p.2.1 <$>
      ProbOracleComp.query (true, proxyHmPoint ([], commitK, [], zeroPt))
    let sigS := F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, skForge, [], hmOut)
    return ([], encWordProxySig ⟨[], commitK, zeroPt, sigS⟩)
  have hcore : IsOraclePPTOn (encProd F.encDesc (encProd encUnary (encProd encBits encBits)))
      (encProd encBits encBits) core := by
    ppt [core]
  have hprep : ComputableInPolyTime
      (fun p : F.Desc × ℕ × List Bool =>
        let keys := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode p.2.2
        (p.1, p.2.1, keys.2.1, keys.2.2))
      (encProd F.encDesc (encProd encUnary encBits))
      (encProd F.encDesc (encProd encUnary (encProd encBits encBits))) := by
    fun_prop
  have heq : (fun p : F.Desc × ℕ × List Bool =>
      F.originalSignerCancellationForger p.1 p.2.1 p.2.2) =
      core ∘ (fun p : F.Desc × ℕ × List Bool =>
        let keys := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode p.2.2
        (p.1, p.2.1, keys.2.1, keys.2.2)) := by
    funext p
    dsimp only [originalSignerCancellationForger, Function.comp_def, core]
  rw [heq]
  exact hcore.preprocess hprep

/-- The rogue-original-signer cancellation attack wins `wordProxyProtectionGame` with probability
`1` for every `d`, `m`, and `n`. Hence the two-Schnorr KPW97 construction fails proxy protection
against dishonest original signers even in the random-oracle model. -/
theorem succProbability_originalSignerCancellation_eq_one (d : F.Desc) (m n : ℕ) :
    Game.succProbability (F.wordProxyProtectionGame d m n
      (F.originalSignerCancellationForger d m)) = 1 := by
  suffices h : F.wordProxyProtectionGame d m n
      (F.originalSignerCancellationForger d m) = PMF.pure true by
    simp [Game.succProbability, h]
  unfold wordProxyProtectionGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun o ho =>
    PMF.bind_eq_pure_of_forall_mem_support fun p hp => ?_
  obtain ⟨kO, _, rfl⟩ := by
    simpa [PrimeOrderGroupFamily.schnorrSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure] using ho
  obtain ⟨kP, _, rfl⟩ := by
    simpa [PrimeOrderGroupFamily.schnorrSigKeyGen, ProbComp.eval_bind, ProbComp.eval_pure] using hp
  dsimp only
  simp only [originalSignerCancellationForger, proxyVerifyROM,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_pure, PMF.map_comp, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc,
    decodeWordProxySig.decode_enc]
  refine PMF.bind_eq_pure_of_forall_mem_support fun cW hcW =>
    PMF.bind_eq_pure_of_forall_mem_support fun eM heM => ?_
  have hcWlu : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq _ cW.2 = some cW.1 :=
    lookup_of_mem_support_oracle hcW
  have heMlu : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq _ eM.2 = some eM.1 :=
    lookup_of_mem_support_oracle heM
  have hcWlu' := (lookup_mono_of_mem_support_oracle heM).1 _ _ hcWlu
  rw [run_oracle_of_lookup_eq_some hcWlu', PMF.pure_bind,
    run_oracle_of_lookup_eq_some heMlu, PMF.pure_bind]
  have hzero : F.toPrimeOrderGroupFamily.schnorrCommitBits (d, []) = F.encode d 0 := by
    have hnil : ofBits [] = 0 := rfl
    simp [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode, hnil]
  have hneg : F.add (d, F.encode d 0,
      F.smul (d, F.order d - 1, F.smul (d, kP, F.encode d (F.generator d)))) =
      F.encode d (-(kP : ZMod (F.order d)) • F.generator d) := by
    simp only [F.smul_encode, F.add_encode, zero_add]
    rw [Nat.cast_sub (F.prime_order d).pos, ZMod.natCast_self, zero_sub, Nat.cast_one,
      neg_one_smul, ← neg_smul]
  have ht1 : List.take m (List.ofFn cW.1) = List.ofFn cW.1 :=
    List.take_of_length_le (by simp)
  have ht2 : List.take m (List.ofFn eM.1) = List.ofFn eM.1 :=
    List.take_of_length_le (by simp)
  rw [hzero, hneg, ht1, ht2, F.smul_encode, F.smul_encode]
  have hverify : F.proxyVerifyWord
      (d, F.encode d ((kO : ZMod (F.order d)) • F.generator d),
        F.encode d ((kP : ZMod (F.order d)) • F.generator d), [],
        ⟨[], F.encode d (-(kP : ZMod (F.order d)) • F.generator d), F.encode d 0,
          F.toPrimeOrderGroupFamily.schnorrRespondBits (d,
            F.toPrimeOrderGroupFamily.schnorrRespondBits (d, (kO % F.order d).bits, [],
              List.ofFn cW.1), [], List.ofFn eM.1)⟩,
        List.ofFn cW.1, List.ofFn eM.1) = true := by
    rw [F.proxyVerifyWord_encode]
    refine ⟨-(kP : ZMod (F.order d)) • F.generator d, 0, rfl, rfl, ?_⟩
    have hnil : ofBits [] = 0 := rfl
    simp only [PrimeOrderGroupFamily.schnorrRespondBits, hnil, ofBits_bits,
      ZMod.natCast_mod, Nat.cast_mul, mul_smul, neg_smul, zero_add]
    congr 1
    abel
  exact congrArg PMF.pure hverify

/-- The instantiated cancellation adversary for a computable description and width is uniform
oracle PPT. -/
private theorem isOraclePPT_originalSignerCancellationForger {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (fun n keys => F.originalSignerCancellationForger (description n) (width n) keys) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (description p.1, width p.1, p.2))
      (encProd encUnary encBits) (encProd F.encDesc (encProd encUnary encBits)) :=
    (hdesc.comp (ComputableInPolyTime.fst encUnary encBits)).prod
      ((hwidth.comp (ComputableInPolyTime.fst encUnary encBits)).prod
        (ComputableInPolyTime.snd encUnary encBits))
  exact (F.isOraclePPTOn_originalSignerCancellationForger.preprocess hprep).isOraclePPT.congr
    fun _ _ _ _ _ => rfl

/-- Corollary: the two-Schnorr KPW97 construction is unconditionally **not** proxy-protected
against dishonest original signers whenever `description` and `width` are computable in
polynomial time (including any constant group `d`). -/
theorem not_proxyProtected_kpw97 {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ¬ (∀ forger : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool),
        IsOraclePPT (encProd encBits encBits) forger →
        Negligible fun n => Game.succProbability
          (F.wordProxyProtectionGame (description n) (width n) n (forger n))) := by
  intro h
  have hneg := h _ (F.isOraclePPT_originalSignerCancellationForger hdesc hwidth)
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
    negligible_of_le hneg fun n =>
      (F.succProbability_originalSignerCancellation_eq_one (description n) (width n) n).ge
  exact not_negligible_const one_ne_zero hconst

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
